module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miklos Bona, Ovidiu Costin, Boris Pittel,
   "The likely maximum size of twin subtrees in a large random tree", arXiv:2312.01190,
   https://arxiv.org/abs/2312.01190. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Papers.arxiv_2312_01190.Defs
public import Papers.arxiv_2312_01190.GenFun

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Generating Function Products, Cauchy Integral Formula, and Chernoff Bounds

This module establishes the bivariate generating-function product expansion `\eqref{3.1}`, the
two-variable Cauchy integral formula `\eqref{3.105}` (in both angular and `circleIntegral` forms),
the absolute-value Cauchy integral upper bound `\eqref{???}`, and the Chernoff bounds
`\eqref{3.2}` and `\eqref{3.3}` for `twinCountDegLT` ($N_{< d}(k)$) and `twinCount` ($N(k)$) in
Bóna–Costin–Pittel (`arXiv:2312.01190`) under standard Lean axioms.

## Main declarations

* `genFunDegLT`, `genFunRealDegLT`, `genFunInf`, `genFunRealInf`: finite-degree and infinite
  generating function products $\prod_{j < d} H(z_1 z_2^j / (j!)^2)$ and
  $\prod_{j \ge 0} H(z_1 z_2^j / (j!)^2)$, together with convergence, uniform convergence on
  polydiscs, continuity, and exponential upper bounds.
* `genFunDegLT_eq_tsum`, `summable_norm_genFunDegLT_series`, `twinCountDegLT_eq_sum_coeff`:
  bivariate power series expansion `\eqref{3.1}` and coefficient extraction.
* `integral_exp_I_mul_int`, `twinCountDegLT_eq_cauchy_ang`, `twinCount_eq_cauchy_ang`,
  `twinCount_eq_cauchy_ang_inf`, `twinCountDegLT_eq_circleIntegral`,
  `twinCount_eq_circleIntegral`, `twinCount_eq_circleIntegral_inf`:
  Fourier orthogonality and the Cauchy integral representation `\eqref{3.105}`.
* `twinCountDegLT_le_integral_norm`, `twinCount_le_integral_norm`,
  `twinCount_le_integral_norm_inf`:
  absolute-value Cauchy integral bounds `\eqref{???}`.
* `twinCountDegLT_le_chernoff`, `twinCount_le_chernoff`, `twinCount_le_chernoff_inf`,
  `twinCount_le_chernoff_exp`, `twinCount_le_chernoff_opt`:
  Chernoff bounds `\eqref{3.2}` and `\eqref{3.3}` at generic radii and at `(x1Opt k, x2Opt k)`.

## Source correspondence

* `arXiv:2312.01190`, `main.tex`:
  * Eq. `\eqref{3.1}` (lines 149–157): `genFunDegLT_eq_tsum`, `twinCountDegLT_eq_sum_coeff`.
  * Eq. `\eqref{3.2}` (lines 166–168): `twinCountDegLT_le_chernoff`, `twinCount_le_chernoff`,
    `twinCount_le_chernoff_inf`.
  * Display (lines 178–181): `genFunRealInf_le_exp`, `twinCount_le_chernoff_exp`.
  * Eq. `\eqref{3.3}` (lines 182–186): `twinCount_le_chernoff_opt`.
  * Eq. `\eqref{3.105}` (lines 191–194): `twinCountDegLT_eq_cauchy_ang`,
    `twinCount_eq_cauchy_ang`, `twinCount_eq_cauchy_ang_inf`, `twinCountDegLT_eq_circleIntegral`,
    `twinCount_eq_circleIntegral`.
  * Eq. `\eqref{???}` (lines 195–198): `twinCountDegLT_le_integral_norm`,
    `twinCount_le_integral_norm`, `twinCount_le_integral_norm_inf`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Nat Real

namespace Papers.arxiv_2312_01190

/-! ### 1. Generating Function Products and Uniform Convergence -/

section GeneratingProducts

/-- Finite-degree generating function product
$\prod_{j < d} H(z_1 z_2^j / (j!)^2)$ on $\mathbb{C} \times \mathbb{C}$. -/
noncomputable def genFunDegLT (d : ℕ) (z₁ z₂ : ℂ) : ℂ :=
  ∏ j ∈ Finset.range d, H (z₁ * z₂ ^ j / ((j ! : ℂ) ^ 2))

/-- Definitional expansion of `genFunDegLT`. -/
theorem genFunDegLT_def (d : ℕ) (z₁ z₂ : ℂ) :
    genFunDegLT d z₁ z₂ = ∏ j ∈ Finset.range d, H (z₁ * z₂ ^ j / ((j ! : ℂ) ^ 2)) := by
  rfl

/-- Evaluation of `genFunDegLT` at `d = 0`. -/
@[simp]
theorem genFunDegLT_zero (z₁ z₂ : ℂ) : genFunDegLT 0 z₁ z₂ = 1 := by
  simp [genFunDegLT_def]

/-- Inductive step for `genFunDegLT`. -/
theorem genFunDegLT_succ (d : ℕ) (z₁ z₂ : ℂ) :
    genFunDegLT (d + 1) z₁ z₂ =
      genFunDegLT d z₁ z₂ * H (z₁ * z₂ ^ d / ((d ! : ℂ) ^ 2)) := by
  rw [genFunDegLT_def, Finset.prod_range_succ, genFunDegLT_def]

/-- Continuity of `(z₁, z₂) ↦ genFunDegLT d z₁ z₂` on `ℂ × ℂ`. -/
@[fun_prop]
theorem continuous_genFunDegLT (d : ℕ) :
    Continuous (fun p : ℂ × ℂ ↦ genFunDegLT d p.1 p.2) := by
  induction d with
  | zero => simp [continuous_const]
  | succ d ih =>
    simp_rw [genFunDegLT_succ]
    refine ih.mul (continuous_H.comp ?_)
    fun_prop

/-- Real finite-degree generating function product
$\prod_{j < d} H_{\mathbb{R}}(x_1 x_2^j / (j!)^2)$. -/
noncomputable def genFunRealDegLT (d : ℕ) (x₁ x₂ : ℝ) : ℝ :=
  ∏ j ∈ Finset.range d, HReal (x₁ * x₂ ^ j / ((j ! : ℝ) ^ 2))

/-- Definitional expansion of `genFunRealDegLT`. -/
theorem genFunRealDegLT_def (d : ℕ) (x₁ x₂ : ℝ) :
    genFunRealDegLT d x₁ x₂ = ∏ j ∈ Finset.range d, HReal (x₁ * x₂ ^ j / ((j ! : ℝ) ^ 2)) := by
  rfl

/-- Evaluation of `genFunRealDegLT` at `d = 0`. -/
@[simp]
theorem genFunRealDegLT_zero (x₁ x₂ : ℝ) : genFunRealDegLT 0 x₁ x₂ = 1 := by
  simp [genFunRealDegLT_def]

/-- Inductive step for `genFunRealDegLT`. -/
theorem genFunRealDegLT_succ (d : ℕ) (x₁ x₂ : ℝ) :
    genFunRealDegLT (d + 1) x₁ x₂ =
      genFunRealDegLT d x₁ x₂ * HReal (x₁ * x₂ ^ d / ((d ! : ℝ) ^ 2)) := by
  rw [genFunRealDegLT_def, Finset.prod_range_succ, genFunRealDegLT_def]

/-- Compatibility between `genFunRealDegLT` and `genFunDegLT` on real arguments. -/
theorem ofReal_genFunRealDegLT (d : ℕ) (x₁ x₂ : ℝ) :
    (genFunRealDegLT d x₁ x₂ : ℂ) = genFunDegLT d (x₁ : ℂ) (x₂ : ℂ) := by
  rw [genFunRealDegLT_def, genFunDegLT_def, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [ofReal_HReal]
  push_cast
  rfl

/-- Nonnegativity of `genFunRealDegLT d x₁ x₂` for `0 ≤ x₁`, `0 ≤ x₂`. -/
theorem genFunRealDegLT_nonneg (d : ℕ) {x₁ x₂ : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) :
    0 ≤ genFunRealDegLT d x₁ x₂ := by
  rw [genFunRealDegLT_def]
  exact Finset.prod_nonneg fun j _ ↦ HReal_nonneg (by positivity)

/-- Lower bound `1 ≤ genFunRealDegLT d x₁ x₂` for `0 ≤ x₁`, `0 ≤ x₂`. -/
theorem one_le_genFunRealDegLT (d : ℕ) {x₁ x₂ : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) :
    1 ≤ genFunRealDegLT d x₁ x₂ := by
  rw [genFunRealDegLT_def]
  exact Finset.one_le_prod₀ fun j _ ↦ one_le_HReal (by positivity)

private theorem HReal_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : HReal x ≤ HReal y := by
  rw [HReal_def, HReal_def]
  refine (summable_HReal_term x).tsum_le_tsum (fun r ↦ ?_) (summable_HReal_term y)
  gcongr

private theorem genFunRealDegLT_mono (d : ℕ) {x₁ x₂ y₁ y₂ : ℝ}
    (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (h₁ : x₁ ≤ y₁) (h₂ : x₂ ≤ y₂) :
    genFunRealDegLT d x₁ x₂ ≤ genFunRealDegLT d y₁ y₂ := by
  rw [genFunRealDegLT_def, genFunRealDegLT_def]
  refine Finset.prod_le_prod₀ (fun j _ ↦ HReal_nonneg (by positivity)) fun j _ ↦ ?_
  have hy₁ : 0 ≤ y₁ := hx₁.trans h₁
  refine HReal_mono (by positivity) ?_
  gcongr

/-- Majorant bound `‖genFunDegLT d z₁ z₂‖ ≤ genFunRealDegLT d ‖z₁‖ ‖z₂‖`. -/
theorem norm_genFunDegLT_le_genFunRealDegLT (d : ℕ) (z₁ z₂ : ℂ) :
    ‖genFunDegLT d z₁ z₂‖ ≤ genFunRealDegLT d ‖z₁‖ ‖z₂‖ := by
  rw [genFunDegLT_def, genFunRealDegLT_def, norm_prod]
  refine Finset.prod_le_prod₀ (fun j _ ↦ norm_nonneg _) fun j _ ↦ ?_
  refine (norm_H_le_HReal _).trans_eq ?_
  congr 1
  rw [norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_natCast]

private theorem sqrt_pow_of_nonneg {x : ℝ} (hx : 0 ≤ x) (j : ℕ) :
    Real.sqrt (x ^ j) = Real.sqrt x ^ j :=
  (sq_eq_sq₀ (Real.sqrt_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) j)).mp (by
    rw [Real.sq_sqrt (pow_nonneg hx j), ← pow_mul, mul_comm j 2, pow_mul, Real.sq_sqrt hx])

/-- Exponential bound for `genFunRealDegLT` when `0 ≤ x₁`, `0 ≤ x₂`. -/
theorem genFunRealDegLT_le_exp (d : ℕ) {x₁ x₂ : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) :
    genFunRealDegLT d x₁ x₂ ≤ Real.exp (2 * Real.sqrt x₁ * Real.exp (Real.sqrt x₂)) := by
  rw [genFunRealDegLT_def]
  have hprod :
      ∏ j ∈ Finset.range d, HReal (x₁ * x₂ ^ j / ((j ! : ℝ) ^ 2)) ≤
        ∏ j ∈ Finset.range d, Real.exp (2 * Real.sqrt (x₁ * x₂ ^ j / ((j ! : ℝ) ^ 2))) :=
    Finset.prod_le_prod₀ (fun j _ ↦ HReal_nonneg (by positivity))
      fun j _ ↦ HReal_le_exp_two_sqrt (by positivity)
  refine hprod.trans ?_
  rw [← Real.exp_sum, Real.exp_le_exp]
  have hterm :
      ∑ j ∈ Finset.range d, 2 * Real.sqrt (x₁ * x₂ ^ j / ((j ! : ℝ) ^ 2)) =
        2 * Real.sqrt x₁ * ∑ j ∈ Finset.range d, Real.sqrt x₂ ^ j / (j ! : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul hx₁, Real.sqrt_sq (by positivity),
      sqrt_pow_of_nonneg hx₂ j]
    ring
  have hexp :
      ∑ j ∈ Finset.range d, Real.sqrt x₂ ^ j / (j ! : ℝ) ≤ Real.exp (Real.sqrt x₂) := by
    have hs : HasSum (fun j : ℕ ↦ Real.sqrt x₂ ^ j / (j ! : ℝ)) (Real.exp (Real.sqrt x₂)) := by
      simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (Real.sqrt x₂)
    exact (hs.summable.sum_le_tsum (Finset.range d) fun j _ ↦ by positivity).trans_eq hs.tsum_eq
  rw [hterm]
  gcongr

/-- Infinite generating function product $\prod_{j \ge 0} H(z_1 z_2^j / (j!)^2)$ on `ℂ × ℂ`. -/
noncomputable def genFunInf (z₁ z₂ : ℂ) : ℂ :=
  ∏' j : ℕ, H (z₁ * z₂ ^ j / ((j ! : ℂ) ^ 2))

/-- Definitional expansion of `genFunInf`. -/
theorem genFunInf_def (z₁ z₂ : ℂ) :
    genFunInf z₁ z₂ = ∏' j : ℕ, H (z₁ * z₂ ^ j / ((j ! : ℂ) ^ 2)) := by
  rfl

/-- Real infinite generating function product
$\prod_{j \ge 0} H_{\mathbb{R}}(x_1 x_2^j / (j!)^2)$. -/
noncomputable def genFunRealInf (x₁ x₂ : ℝ) : ℝ :=
  ∏' j : ℕ, HReal (x₁ * x₂ ^ j / ((j ! : ℝ) ^ 2))

/-- Definitional expansion of `genFunRealInf`. -/
theorem genFunRealInf_def (x₁ x₂ : ℝ) :
    genFunRealInf x₁ x₂ = ∏' j : ℕ, HReal (x₁ * x₂ ^ j / ((j ! : ℝ) ^ 2)) := by
  rfl

private theorem norm_H_sub_one_le (w : ℂ) :
    ‖H w - 1‖ ≤ ‖w‖ * Real.exp (2 * Real.sqrt ‖w‖) := by
  have hsub : H w - 1 = ∑' r : ℕ, w ^ (r + 1) / (((r + 1)! : ℂ) ^ 2) := by
    have hsplit : H w = 1 + ∑' r : ℕ, w ^ (r + 1) / (((r + 1)! : ℂ) ^ 2) := by
      rw [H_def]
      simpa using (summable_H_term w).tsum_eq_zero_add
    rw [hsplit]; ring
  have hsumm_norm : Summable (fun r : ℕ ↦ ‖w ^ (r + 1) / (((r + 1)! : ℂ) ^ 2)‖) := by
    simpa [Function.comp_def] using (summable_norm_H_term w).comp_injective Nat.succ_injective
  have hterm_le :
      ∑' r : ℕ, ‖w ^ (r + 1) / (((r + 1)! : ℂ) ^ 2)‖ ≤
        ∑' r : ℕ, ‖w‖ * (‖w‖ ^ r / ((r ! : ℝ) ^ 2)) := by
    refine hsumm_norm.tsum_le_tsum (fun r ↦ ?_) ((summable_HReal_term ‖w‖).mul_left ‖w‖)
    rw [norm_div, norm_pow, norm_pow, Complex.norm_natCast]
    have hfac : (r ! : ℝ) ≤ ((r + 1)! : ℝ) := by exact_mod_cast Nat.factorial_le (Nat.le_succ r)
    have hfac_sq : (r ! : ℝ) ^ 2 ≤ ((r + 1)! : ℝ) ^ 2 := by gcongr
    have hfac_pos : (0 : ℝ) < (r ! : ℝ) ^ 2 := by positivity
    rw [pow_succ', mul_div_assoc]
    gcongr
  have hnorm_le : ‖H w - 1‖ ≤ ∑' r : ℕ, ‖w ^ (r + 1) / (((r + 1)! : ℂ) ^ 2)‖ := by
    rw [hsub]; exact norm_tsum_le_tsum_norm hsumm_norm
  refine (hnorm_le.trans hterm_le).trans ?_
  rw [tsum_mul_left, ← HReal_def]
  gcongr
  exact HReal_le_exp_two_sqrt (norm_nonneg w)

private noncomputable def genFunDom (R₁ R₂ : ℝ) (j : ℕ) : ℝ :=
  R₁ * Real.exp (2 * Real.sqrt R₁ * Real.exp (Real.sqrt R₂)) * (R₂ ^ j / (j ! : ℝ))

private theorem genFunDom_nonneg {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (j : ℕ) :
    0 ≤ genFunDom R₁ R₂ j := by
  rw [genFunDom]; positivity

private theorem summable_genFunDom (R₁ R₂ : ℝ) : Summable (genFunDom R₁ R₂) :=
  (Real.summable_pow_div_factorial R₂).mul_left
    (R₁ * Real.exp (2 * Real.sqrt R₁ * Real.exp (Real.sqrt R₂)))

private theorem norm_H_term_sub_one_le {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    {z₁ z₂ : ℂ} (hz₁ : ‖z₁‖ ≤ R₁) (hz₂ : ‖z₂‖ ≤ R₂) (j : ℕ) :
    ‖H (z₁ * z₂ ^ j / ((j ! : ℂ) ^ 2)) - 1‖ ≤ genFunDom R₁ R₂ j := by
  have hw : ‖z₁ * z₂ ^ j / ((j ! : ℂ) ^ 2)‖ ≤ R₁ * R₂ ^ j / ((j ! : ℝ) ^ 2) := by
    rw [norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_natCast]
    gcongr
  have hw_fac : R₁ * R₂ ^ j / ((j ! : ℝ) ^ 2) ≤ R₁ * (R₂ ^ j / (j ! : ℝ)) := by
    have hpos : (0 : ℝ) < (j ! : ℝ) := by positivity
    have hfac_ge_one : (1 : ℝ) ≤ (j ! : ℝ) := by exact_mod_cast Nat.factorial_pos j
    have hdiv : R₂ ^ j / ((j ! : ℝ) * (j ! : ℝ)) ≤ R₂ ^ j / (j ! : ℝ) :=
      div_le_div_of_nonneg_left (pow_nonneg hR₂ j) hpos
        (le_mul_of_one_le_left hpos.le hfac_ge_one)
    rw [mul_div_assoc, sq]; gcongr
  have hsqrt_le :
      Real.sqrt ‖z₁ * z₂ ^ j / ((j ! : ℂ) ^ 2)‖ ≤ Real.sqrt R₁ * Real.exp (Real.sqrt R₂) := by
    have hs2 :
        Real.sqrt (R₁ * R₂ ^ j / ((j ! : ℝ) ^ 2)) =
          Real.sqrt R₁ * (Real.sqrt R₂ ^ j / (j ! : ℝ)) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul hR₁, Real.sqrt_sq (by positivity),
        sqrt_pow_of_nonneg hR₂ j, mul_div_assoc]
    have hexp_term : Real.sqrt R₂ ^ j / (j ! : ℝ) ≤ Real.exp (Real.sqrt R₂) := by
      have hs :
          HasSum (fun n : ℕ ↦ Real.sqrt R₂ ^ n / (n ! : ℝ)) (Real.exp (Real.sqrt R₂)) := by
        simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (Real.sqrt R₂)
      exact (hs.summable.le_tsum j (fun n _ ↦ by positivity)).trans_eq hs.tsum_eq
    refine (Real.sqrt_le_sqrt hw).trans ?_
    rw [hs2]; gcongr
  refine (norm_H_sub_one_le _).trans ?_
  rw [genFunDom, mul_assoc 2 (Real.sqrt R₁) (Real.exp (Real.sqrt R₂))]
  have hterm :
      ‖z₁ * z₂ ^ j / ((j ! : ℂ) ^ 2)‖ *
          Real.exp (2 * Real.sqrt ‖z₁ * z₂ ^ j / ((j ! : ℂ) ^ 2)‖) ≤
        (R₁ * (R₂ ^ j / (j ! : ℝ))) *
          Real.exp (2 * (Real.sqrt R₁ * Real.exp (Real.sqrt R₂))) := by
    gcongr; exact hw.trans hw_fac
  exact hterm.trans_eq (by ring)

/-- Summability of `‖H (z₁ * z₂ ^ j / (j!)^2) - 1‖` over `j : ℕ`. -/
theorem summable_norm_genFunTerm_sub_one (z₁ z₂ : ℂ) :
    Summable (fun j : ℕ ↦ ‖H (z₁ * z₂ ^ j / ((j ! : ℂ) ^ 2)) - 1‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun j ↦ norm_H_term_sub_one_le (norm_nonneg z₁) (norm_nonneg z₂) le_rfl le_rfl j)
    (summable_genFunDom ‖z₁‖ ‖z₂‖)

/-- Multipliability of the complex generating function product `∏' j, H (z₁ * z₂^j / (j!)^2)`. -/
theorem multipliable_genFunTerm (z₁ z₂ : ℂ) :
    Multipliable (fun j : ℕ ↦ H (z₁ * z₂ ^ j / ((j ! : ℂ) ^ 2))) := by
  have hsum : Summable (fun j : ℕ ↦ H (z₁ * z₂ ^ j / ((j ! : ℂ) ^ 2)) - 1) :=
    (summable_norm_genFunTerm_sub_one z₁ z₂).of_norm
  simpa using Complex.multipliable_one_add_of_summable hsum

/-- Multipliability of the real generating function product
`∏' j, HReal (x₁ * x₂^j / (j!)^2)`. -/
theorem multipliable_genFunRealTerm (x₁ x₂ : ℝ) :
    Multipliable (fun j : ℕ ↦ HReal (x₁ * x₂ ^ j / ((j ! : ℝ) ^ 2))) := by
  have hsum_norm : Summable (fun j : ℕ ↦ ‖HReal (x₁ * x₂ ^ j / ((j ! : ℝ) ^ 2)) - 1‖) := by
    refine (summable_norm_genFunTerm_sub_one (x₁ : ℂ) (x₂ : ℂ)).congr fun j ↦ ?_
    have hc :
        ((HReal (x₁ * x₂ ^ j / ((j ! : ℝ) ^ 2)) - 1 : ℝ) : ℂ) =
          H ((x₁ : ℂ) * (x₂ : ℂ) ^ j / ((j ! : ℂ) ^ 2)) - 1 := by
      rw [Complex.ofReal_sub, Complex.ofReal_one, ofReal_HReal]
      push_cast
      rfl
    rw [← Complex.norm_real, hc]
  simpa using Real.multipliable_one_add_of_summable hsum_norm.of_norm

/-- Convergence of finite-degree generating function products
`genFunDegLT d z₁ z₂ → genFunInf z₁ z₂`. -/
theorem tendsto_genFunDegLT (z₁ z₂ : ℂ) :
    Tendsto (fun d : ℕ ↦ genFunDegLT d z₁ z₂) atTop (𝓝 (genFunInf z₁ z₂)) := by
  simpa [genFunDegLT_def, genFunInf_def] using
    (multipliable_genFunTerm z₁ z₂).hasProd.tendsto_prod_nat

/-- Uniform convergence of `genFunDegLT d` to `genFunInf` on every bounded polydisc
`{(z₁, z₂) | ‖z₁‖ ≤ R₁ ∧ ‖z₂‖ ≤ R₂}`. -/
theorem tendstoUniformlyOn_genFunDegLT {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) :
    TendstoUniformlyOn (fun d (p : ℂ × ℂ) ↦ genFunDegLT d p.1 p.2)
      (fun p : ℂ × ℂ ↦ genFunInf p.1 p.2) atTop {p : ℂ × ℂ | ‖p.1‖ ≤ R₁ ∧ ‖p.2‖ ≤ R₂} := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let C : ℝ := Real.exp (2 * Real.sqrt R₁ * Real.exp (Real.sqrt R₂))
  have htail_lim :
      Tendsto (fun d : ℕ ↦ C * (Real.exp (∑' j : ℕ, genFunDom R₁ R₂ (j + d)) - 1))
        atTop (𝓝 0) := by
    have h1 := Tendsto.const_mul C
      ((Real.continuous_exp.tendsto 0).comp (tendsto_sum_nat_add (genFunDom R₁ R₂)) |>.sub
        (tendsto_const_nhds (x := (1 : ℝ))))
    simpa using h1
  filter_upwards [htail_lim.eventually (gt_mem_nhds hε)] with d hd p hp
  have hdist_le :
      dist (genFunInf p.1 p.2) (genFunDegLT d p.1 p.2) ≤
        C * (Real.exp (∑' j : ℕ, genFunDom R₁ R₂ (j + d)) - 1) := by
    refine le_of_tendsto
      ((tendsto_genFunDegLT p.1 p.2).dist (tendsto_const_nhds (x := genFunDegLT d p.1 p.2))) ?_
    filter_upwards [eventually_ge_atTop d] with m hdm
    rw [dist_eq_norm, genFunDegLT_def, genFunDegLT_def, ← Finset.prod_range_mul_prod_Ico _ hdm,
      ← mul_sub_one, norm_mul]
    have hbase : ‖∏ j ∈ Finset.range d, H (p.1 * p.2 ^ j / ((j ! : ℂ) ^ 2))‖ ≤ C := by
      rw [← genFunDegLT_def]
      exact (norm_genFunDegLT_le_genFunRealDegLT d p.1 p.2).trans
        ((genFunRealDegLT_mono d (norm_nonneg p.1) (norm_nonneg p.2) hp.1 hp.2).trans
          (genFunRealDegLT_le_exp d hR₁ hR₂))
    have htail_one_add :
        ‖∏ j ∈ Finset.Ico d m, H (p.1 * p.2 ^ j / ((j ! : ℂ) ^ 2)) - 1‖ ≤
          Real.exp (∑' j : ℕ, genFunDom R₁ R₂ (j + d)) - 1 := by
      let f : ℕ → ℂ := fun j ↦ H (p.1 * p.2 ^ j / ((j ! : ℂ) ^ 2)) - 1
      have hf_eq :
          ∏ j ∈ Finset.Ico d m, H (p.1 * p.2 ^ j / ((j ! : ℂ) ^ 2)) =
            ∏ j ∈ Finset.Ico d m, (1 + f j) :=
        Finset.prod_congr rfl fun j _ ↦ by simp [f]
      rw [hf_eq]
      refine (Finset.Ico d m |>.norm_prod_one_add_sub_one_le f).trans
        (sub_le_sub_right (Real.exp_le_exp.mpr ?_) 1)
      have hsum_dom : ∑ j ∈ Finset.Ico d m, ‖f j‖ ≤ ∑ j ∈ Finset.Ico d m, genFunDom R₁ R₂ j :=
        Finset.sum_le_sum fun j _ ↦ norm_H_term_sub_one_le hR₁ hR₂ hp.1 hp.2 j
      refine hsum_dom.trans ?_
      have hsub_rng :
          ∑ j ∈ Finset.Ico d m, genFunDom R₁ R₂ j =
            ∑ j ∈ Finset.range (m - d), genFunDom R₁ R₂ (j + d) := by
        rw [Finset.sum_Ico_eq_sum_range]
        exact Finset.sum_congr rfl fun j _ ↦ by ring_nf
      rw [hsub_rng]
      exact ((summable_genFunDom R₁ R₂).comp_injective (add_left_injective d)).sum_le_tsum
        (Finset.range (m - d)) fun j _ ↦ genFunDom_nonneg hR₁ hR₂ (j + d)
    exact mul_le_mul hbase htail_one_add (norm_nonneg _) (Real.exp_pos _).le
  exact hdist_le.trans_lt hd

/-- Continuity of `(z₁, z₂) ↦ genFunInf z₁ z₂` on `ℂ × ℂ`. -/
@[fun_prop]
theorem continuous_genFunInf : Continuous (fun p : ℂ × ℂ ↦ genFunInf p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  let R : ℝ := max ‖p.1‖ ‖p.2‖ + 1
  let s : Set (ℂ × ℂ) := {q : ℂ × ℂ | ‖q.1‖ ≤ R ∧ ‖q.2‖ ≤ R}
  have hcont_on : ContinuousOn (fun q : ℂ × ℂ ↦ genFunInf q.1 q.2) s :=
    (tendstoUniformlyOn_genFunDegLT (by positivity) (by positivity)).continuousOn
      (Eventually.of_forall fun d ↦ (continuous_genFunDegLT d).continuousOn).frequently
  have h1 : {q : ℂ × ℂ | ‖q.1‖ < R} ∈ 𝓝 p :=
    (continuous_fst.norm).continuousAt.preimage_mem_nhds
      (Iio_mem_nhds (lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)))
  have h2 : {q : ℂ × ℂ | ‖q.2‖ < R} ∈ 𝓝 p :=
    (continuous_snd.norm).continuousAt.preimage_mem_nhds
      (Iio_mem_nhds (lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)))
  exact hcont_on.continuousAt (by filter_upwards [h1, h2] with q hq1 hq2; exact ⟨hq1.le, hq2.le⟩)

private theorem tendsto_genFunRealDegLT (x₁ x₂ : ℝ) :
    Tendsto (fun d : ℕ ↦ genFunRealDegLT d x₁ x₂) atTop (𝓝 (genFunRealInf x₁ x₂)) := by
  simpa [genFunRealDegLT_def, genFunRealInf_def] using
    (multipliable_genFunRealTerm x₁ x₂).hasProd.tendsto_prod_nat

/-- Compatibility between `genFunRealInf` and `genFunInf` on real arguments. -/
theorem ofReal_genFunRealInf (x₁ x₂ : ℝ) :
    (genFunRealInf x₁ x₂ : ℂ) = genFunInf (x₁ : ℂ) (x₂ : ℂ) := by
  have hcomplex :
      Tendsto (fun d : ℕ ↦ genFunDegLT d (x₁ : ℂ) (x₂ : ℂ)) atTop
        (𝓝 (genFunRealInf x₁ x₂ : ℂ)) :=
    ((Complex.continuous_ofReal.tendsto (genFunRealInf x₁ x₂)).comp
      (tendsto_genFunRealDegLT x₁ x₂)).congr fun d ↦ ofReal_genFunRealDegLT d x₁ x₂
  exact (tendsto_nhds_unique (tendsto_genFunDegLT (x₁ : ℂ) (x₂ : ℂ)) hcomplex).symm

/-- Nonnegativity of `genFunRealInf x₁ x₂` for `0 ≤ x₁`, `0 ≤ x₂`. -/
theorem genFunRealInf_nonneg {x₁ x₂ : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) :
    0 ≤ genFunRealInf x₁ x₂ :=
  ge_of_tendsto (tendsto_genFunRealDegLT x₁ x₂)
    (Eventually.of_forall fun d ↦ genFunRealDegLT_nonneg d hx₁ hx₂)

/-- Majorant bound `‖genFunInf z₁ z₂‖ ≤ genFunRealInf ‖z₁‖ ‖z₂‖`. -/
theorem norm_genFunInf_le_genFunRealInf (z₁ z₂ : ℂ) :
    ‖genFunInf z₁ z₂‖ ≤ genFunRealInf ‖z₁‖ ‖z₂‖ :=
  le_of_tendsto_of_tendsto' (tendsto_genFunDegLT z₁ z₂).norm (tendsto_genFunRealDegLT ‖z₁‖ ‖z₂‖)
    fun d ↦ norm_genFunDegLT_le_genFunRealDegLT d z₁ z₂

/-- Exponential bound `\eqref{3.21}` for the infinite generating function product:
$\prod_{j \ge 0} H_{\mathbb{R}}(x_1 x_2^j / (j!)^2) \le \exp(2 \sqrt{x_1} e^{\sqrt{x_2}})$
for `0 ≤ x₁`, `0 ≤ x₂`. -/
theorem genFunRealInf_le_exp {x₁ x₂ : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) :
    genFunRealInf x₁ x₂ ≤ Real.exp (2 * Real.sqrt x₁ * Real.exp (Real.sqrt x₂)) := by
  rw [genFunRealInf_def]
  exact (multipliable_genFunRealTerm x₁ x₂).tprod_le_of_prod_range_le
    fun d ↦ genFunRealDegLT_le_exp d hx₁ hx₂

/-- Exponential bound on `‖genFunInf z₁ z₂‖` for all `z₁, z₂ : ℂ`. -/
theorem norm_genFunInf_le_exp (z₁ z₂ : ℂ) :
    ‖genFunInf z₁ z₂‖ ≤ Real.exp (2 * Real.sqrt ‖z₁‖ * Real.exp (Real.sqrt ‖z₂‖)) :=
  (norm_genFunInf_le_genFunRealInf z₁ z₂).trans
    (genFunRealInf_le_exp (norm_nonneg z₁) (norm_nonneg z₂))

end GeneratingProducts

/-! ### 2. Bivariate Power Series Expansion `\eqref{3.1}` -/

section PowerSeriesExpansion

private theorem summable_norm_fin_prod {d : ℕ} (F : Fin d → ℕ → ℂ)
    (hF : ∀ j : Fin d, Summable (fun m : ℕ ↦ ‖F j m‖)) :
    Summable (fun r : Fin d → ℕ ↦ ‖∏ j : Fin d, F j (r j)‖) := by
  induction d with
  | zero => exact (hasSum_fintype _).summable
  | succ d ih =>
    have htail := ih (fun i ↦ F i.succ) (fun i ↦ hF i.succ)
    have hprod := (hF 0).mul_norm htail
    rw [← (Fin.consEquiv (fun _ : Fin (d + 1) ↦ ℕ)).summable_iff]
    refine hprod.congr fun x ↦ ?_
    simp only [Function.comp_apply, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero,
      Fin.cons_succ]

private theorem prod_tsum_fin {d : ℕ} (F : Fin d → ℕ → ℂ)
    (hF : ∀ j : Fin d, Summable (fun m : ℕ ↦ ‖F j m‖)) :
    ∏ j : Fin d, (∑' m : ℕ, F j m) = ∑' r : Fin d → ℕ, ∏ j : Fin d, F j (r j) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have htail_norm := summable_norm_fin_prod (fun i ↦ F i.succ) (fun i ↦ hF i.succ)
    have htail_eq := ih (fun i ↦ F i.succ) (fun i ↦ hF i.succ)
    rw [Fin.prod_univ_succ, htail_eq, tsum_mul_tsum_of_summable_norm (hF 0) htail_norm]
    rw [← (Fin.consEquiv (fun _ : Fin (d + 1) ↦ ℕ)).tsum_eq]
    refine tsum_congr fun x ↦ ?_
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]

private noncomputable def genFunSeriesFactor (z₁ z₂ : ℂ) (j m : ℕ) : ℂ :=
  ((j ! : ℂ) ^ m * (m ! : ℂ))⁻¹ ^ 2 * z₁ ^ m * z₂ ^ (j * m)

private theorem genFunSeriesFactor_eq (z₁ z₂ : ℂ) (j m : ℕ) :
    genFunSeriesFactor z₁ z₂ j m = (z₁ * z₂ ^ j / ((j ! : ℂ) ^ 2)) ^ m / ((m ! : ℂ) ^ 2) := by
  simp only [genFunSeriesFactor, inv_pow, mul_pow, div_pow, ← pow_mul, mul_comm m 2]
  ring

private theorem summable_norm_genFunSeriesFactor (z₁ z₂ : ℂ) (j : ℕ) :
    Summable (fun m : ℕ ↦ ‖genFunSeriesFactor z₁ z₂ j m‖) :=
  (summable_norm_H_term (z₁ * z₂ ^ j / ((j ! : ℂ) ^ 2))).congr
    fun m ↦ by rw [← genFunSeriesFactor_eq]

private theorem prod_genFunSeriesFactor {d : ℕ} (z₁ z₂ : ℂ) (r : Fin d → ℕ) :
    ∏ j : Fin d, genFunSeriesFactor z₁ z₂ j.1 (r j) =
      (∏ j : Fin d, ((j ! : ℂ) ^ r j * ((r j)! : ℂ))⁻¹ ^ 2) *
        z₁ ^ (∑ j : Fin d, r j) * z₂ ^ (∑ j : Fin d, j.1 * r j) := by
  simp only [genFunSeriesFactor, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

/-- Absolute summability of the bivariate power series expansion `\eqref{3.1}` of
`genFunDegLT d z₁ z₂`. -/
theorem summable_norm_genFunDegLT_series (d : ℕ) (z₁ z₂ : ℂ) :
    Summable fun r : Fin d → ℕ ↦
      ‖(∏ j : Fin d, ((j ! : ℂ) ^ r j * ((r j)! : ℂ))⁻¹ ^ 2) *
        z₁ ^ (∑ j : Fin d, r j) * z₂ ^ (∑ j : Fin d, j.1 * r j)‖ := by
  refine (summable_norm_fin_prod (fun j : Fin d ↦ genFunSeriesFactor z₁ z₂ j.1)
    (fun j ↦ summable_norm_genFunSeriesFactor z₁ z₂ j.1)).congr fun r ↦ ?_
  rw [prod_genFunSeriesFactor]

/-- Bivariate power series expansion `\eqref{3.1}` for `genFunDegLT d z₁ z₂`. -/
theorem genFunDegLT_eq_tsum (d : ℕ) (z₁ z₂ : ℂ) :
    genFunDegLT d z₁ z₂ =
      ∑' r : Fin d → ℕ,
        ((∏ j : Fin d, ((j ! : ℂ) ^ r j * ((r j)! : ℂ))⁻¹ ^ 2) *
          z₁ ^ (∑ j : Fin d, r j) * z₂ ^ (∑ j : Fin d, j.1 * r j)) := by
  calc
    genFunDegLT d z₁ z₂
        = ∏ j : Fin d, H (z₁ * z₂ ^ j.1 / ((j.1 ! : ℂ) ^ 2)) := by
          rw [genFunDegLT_def, ← Fin.prod_univ_eq_prod_range]
    _ = ∏ j : Fin d, ∑' m : ℕ, genFunSeriesFactor z₁ z₂ j.1 m := by
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [H_def]
          exact tsum_congr fun m ↦ (genFunSeriesFactor_eq z₁ z₂ j.1 m).symm
    _ = ∑' r : Fin d → ℕ, ∏ j : Fin d, genFunSeriesFactor z₁ z₂ j.1 (r j) :=
          prod_tsum_fin (fun j : Fin d ↦ genFunSeriesFactor z₁ z₂ j.1)
            (fun j ↦ summable_norm_genFunSeriesFactor z₁ z₂ j.1)
    _ = ∑' r : Fin d → ℕ,
          ((∏ j : Fin d, ((j ! : ℂ) ^ r j * ((r j)! : ℂ))⁻¹ ^ 2) *
            z₁ ^ (∑ j : Fin d, r j) * z₂ ^ (∑ j : Fin d, j.1 * r j)) :=
          tsum_congr fun r ↦ prod_genFunSeriesFactor z₁ z₂ r

private theorem eq_zero_of_sum_mul_eq_sub_one {d k : ℕ} (hk : 1 ≤ k) {r : Fin d → ℕ}
    (hsum : ∑ j : Fin d, j.1 * r j = k - 1) {j : Fin d} (hj : k ≤ j.1) : r j = 0 := by
  by_contra hr
  have hr_pos : 1 ≤ r j := Nat.pos_of_ne_zero hr
  have hle : j.1 * r j ≤ ∑ i : Fin d, i.1 * r i :=
    Finset.single_le_sum (f := fun i : Fin d ↦ i.1 * r i) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ j)
  have hmul : k ≤ j.1 * r j := le_trans hj (Nat.le_mul_of_pos_right j.1 hr_pos)
  omega

private theorem sum_range_eq_min {f : ℕ → ℕ} {d k : ℕ}
    (hf : ∀ m : ℕ, min d k ≤ m → f m = 0) :
    ∑ m ∈ Finset.range k, f m = ∑ m ∈ Finset.range d, f m := by
  have hsub_k : ∑ m ∈ Finset.range (min d k), f m = ∑ m ∈ Finset.range k, f m :=
    Finset.sum_subset (Finset.range_mono (min_le_right d k)) fun m _ hm₂ ↦
      hf m (not_lt.mp (Finset.mem_range.not.mp hm₂))
  have hsub_d : ∑ m ∈ Finset.range (min d k), f m = ∑ m ∈ Finset.range d, f m :=
    Finset.sum_subset (Finset.range_mono (min_le_left d k)) fun m _ hm₂ ↦
      hf m (not_lt.mp (Finset.mem_range.not.mp hm₂))
  exact hsub_k.symm.trans hsub_d

private theorem prod_range_eq_min {f : ℕ → ℝ} {d k : ℕ}
    (hf : ∀ m : ℕ, min d k ≤ m → f m = 1) :
    ∏ j ∈ Finset.range k, f j = ∏ j ∈ Finset.range d, f j := by
  have hsub_k : ∏ j ∈ Finset.range (min d k), f j = ∏ j ∈ Finset.range k, f j :=
    Finset.prod_subset (Finset.range_mono (min_le_right d k)) fun j _ hj₂ ↦
      hf j (not_lt.mp (Finset.mem_range.not.mp hj₂))
  have hsub_d : ∏ j ∈ Finset.range (min d k), f j = ∏ j ∈ Finset.range d, f j :=
    Finset.prod_subset (Finset.range_mono (min_le_left d k)) fun j _ hj₂ ↦
      hf j (not_lt.mp (Finset.mem_range.not.mp hj₂))
  exact hsub_k.symm.trans hsub_d

private theorem seqOfFin_eq_zero_of_min {d k : ℕ} {a : Fin k → ℕ}
    (ha : a ∈ validCountFinsetDegLT d k) {m : ℕ} (hm : min d k ≤ m) : seqOfFin a m = 0 := by
  rw [mem_validCountFinsetDegLT_iff] at ha
  rcases lt_or_ge m k with hmk | hkm
  · rw [seqOfFin_of_lt _ hmk]
    rcases min_le_iff.mp hm with hdm | hkm'
    · exact ha.2 ⟨m, hmk⟩ hdm
    · omega
  · exact seqOfFin_of_le _ hkm

/-- Extraction of `(twinCountDegLT d k : ℝ)` from the `(k, k - 1)` coefficient of the bivariate
generating function `\eqref{3.1}`. -/
theorem twinCountDegLT_eq_sum_coeff {d k : ℕ} (hk : 1 ≤ k) :
    (twinCountDegLT d k : ℝ) =
      ((k ! * (k - 1)! : ℝ) ^ 2) *
        ∑' r : Fin d → ℕ,
          if ∑ j : Fin d, r j = k ∧ ∑ j : Fin d, j.1 * r j = k - 1 then
            ∏ j : Fin d, ((j ! : ℝ) ^ r j * ((r j)! : ℝ))⁻¹ ^ 2
          else 0 := by
  classical
  let S : Finset (Fin d → ℕ) :=
    (Fintype.piFinset fun _ : Fin d ↦ Finset.range (k + 1)).filter fun r ↦
      ∑ j : Fin d, r j = k ∧ ∑ j : Fin d, j.1 * r j = k - 1
  have hmem_S :
      ∀ r : Fin d → ℕ, r ∈ S ↔ ∑ j : Fin d, r j = k ∧ ∑ j : Fin d, j.1 * r j = k - 1 := by
    intro r
    simp only [S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
      and_iff_right_iff_imp]
    rintro ⟨hr₁, _⟩ j
    have hle : r j ≤ ∑ i : Fin d, r i :=
      Finset.single_le_sum (f := r) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    omega
  have htsum_eq_fin :
      (∑' r : Fin d → ℕ,
        if ∑ j : Fin d, r j = k ∧ ∑ j : Fin d, j.1 * r j = k - 1 then
          ∏ j : Fin d, ((j ! : ℝ) ^ r j * ((r j)! : ℝ))⁻¹ ^ 2
        else 0) =
        ∑ r ∈ S, ∏ j : Fin d, ((j ! : ℝ) ^ r j * ((r j)! : ℝ))⁻¹ ^ 2 := by
    rw [tsum_eq_sum (s := S) fun r hr ↦ ite_eq_right_iff.mpr fun h ↦ absurd ((hmem_S r).mpr h) hr]
    refine Finset.sum_congr rfl fun r hr ↦ ite_eq_left_iff.mpr fun h ↦ absurd ((hmem_S r).mp hr) h
  rw [htsum_eq_fin, Finset.mul_sum, twinCountDegLT_def, Nat.cast_sum]
  refine Finset.sum_bij (fun a _ j ↦ seqOfFin a j.1) ?_ ?_ ?_ ?_
  · intro a ha
    have hzero_min : ∀ m : ℕ, min d k ≤ m → seqOfFin a m = 0 :=
      fun _ hm ↦ seqOfFin_eq_zero_of_min ha hm
    rw [mem_validCountFinsetDegLT_iff] at ha
    have hseq_prop := (SimpleGraph.isOutDegreeCountSeq_iff k (seqOfFin a)).mp ha.1
    have hsum1 : ∑ j : Fin d, seqOfFin a j.1 = ∑ m ∈ Finset.range k, seqOfFin a m := by
      rw [Fin.sum_univ_eq_sum_range]
      exact (sum_range_eq_min hzero_min).symm
    have hsum2 : ∑ j : Fin d, j.1 * seqOfFin a j.1 = ∑ m ∈ Finset.range k, m * seqOfFin a m := by
      rw [Fin.sum_univ_eq_sum_range (fun m ↦ m * seqOfFin a m) d]
      exact (sum_range_eq_min fun m hm ↦ by simp [hzero_min m hm]).symm
    rw [hmem_S]
    exact ⟨hsum1.trans hseq_prop.1, hsum2.trans hseq_prop.2.1⟩
  · intro a₁ ha₁ a₂ ha₂ heq
    rw [mem_validCountFinsetDegLT_iff] at ha₁ ha₂
    ext i
    rcases lt_or_ge i.1 d with hid | hdi
    · simpa [seqOfFin_of_lt _ i.2] using congrFun heq ⟨i.1, hid⟩
    · rw [ha₁.2 i hdi, ha₂.2 i hdi]
  · intro r hr
    rw [hmem_S] at hr
    obtain ⟨hr₁, hr₂⟩ := hr
    let a : Fin k → ℕ := fun i ↦ if hi : i.1 < d then r ⟨i.1, hi⟩ else 0
    have hseq_a : ∀ m : ℕ, seqOfFin a m = if hm : m < d then r ⟨m, hm⟩ else 0 := fun m ↦ by
      rcases lt_or_ge m k with hmk | hkm
      · rw [seqOfFin_of_lt _ hmk]
      · rw [seqOfFin_of_le _ hkm]
        split_ifs with hmd
        · exact (eq_zero_of_sum_mul_eq_sub_one hk hr₂ hkm).symm
        · rfl
    have hzero_a : ∀ m : ℕ, min d k ≤ m → seqOfFin a m = 0 := fun m hm ↦ by
      rw [hseq_a]
      split_ifs with hmd
      · rcases min_le_iff.mp hm with hdm | hkm
        · omega
        · exact eq_zero_of_sum_mul_eq_sub_one hk hr₂ (j := ⟨m, hmd⟩) hkm
      · rfl
    have ha_mem : a ∈ validCountFinsetDegLT d k := by
      rw [mem_validCountFinsetDegLT_iff]
      refine ⟨(SimpleGraph.isOutDegreeCountSeq_iff k (seqOfFin a)).mpr ⟨?_, ?_, ?_⟩, ?_⟩
      · rw [sum_range_eq_min hzero_a, ← Fin.sum_univ_eq_sum_range]
        simpa [hseq_a] using hr₁
      · rw [sum_range_eq_min fun m hm ↦ by simp [hzero_a m hm]]
        rw [← Fin.sum_univ_eq_sum_range (fun m ↦ m * seqOfFin a m) d]
        simpa [hseq_a] using hr₂
      · exact fun j hj ↦ seqOfFin_of_le a hj
      · intro i hi
        simp [a, not_lt.mpr hi]
    refine ⟨a, ha_mem, ?_⟩
    ext j
    simp [hseq_a j.1, j.2]
  · intro a ha
    have hg_zero : ∀ m : ℕ, min d k ≤ m →
        (m ! : ℝ) ^ seqOfFin a m * ((seqOfFin a m)! : ℝ) = 1 := fun m hm ↦ by
      simp [seqOfFin_eq_zero_of_min ha hm]
    rw [mem_validCountFinsetDegLT_iff] at ha
    rw [Nat.cast_pow, MCount_real_eq hk ha.1]
    have hdenom_eq :
        (∏ j ∈ Finset.range k, (j ! : ℝ) ^ seqOfFin a j) *
            (∏ j ∈ Finset.range k, ((seqOfFin a j)! : ℝ)) =
          ∏ j : Fin d, ((j.1 ! : ℝ) ^ seqOfFin a j.1 * ((seqOfFin a j.1)! : ℝ)) := by
      rw [← Finset.prod_mul_distrib]
      exact (prod_range_eq_min hg_zero).trans (Fin.prod_univ_eq_prod_range _ d).symm
    rw [hdenom_eq, div_eq_mul_inv, mul_pow, mul_comm ((k - 1)! : ℝ) (k ! : ℝ)]
    have hnum_eq : (((k ! : ℝ) * ((k - 1)! : ℝ)) ^ 2) = ((k ! * (k - 1)! : ℝ) ^ 2) := rfl
    rw [hnum_eq, ← Finset.prod_inv_distrib, ← Finset.prod_pow]

end PowerSeriesExpansion

/-! ### 3. Fourier Orthogonality and Cauchy Integral Formula `\eqref{3.105}` -/

section CauchyIntegralFormula

private noncomputable def circlePt (x ξ : ℝ) : ℂ :=
  (x : ℂ) * Complex.exp (Complex.I * (ξ : ℂ))

private theorem continuous_circlePt (x : ℝ) : Continuous (circlePt x) :=
  continuous_const.mul
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))

private theorem norm_circlePt {x : ℝ} (hx : 0 ≤ x) (ξ : ℝ) : ‖circlePt x ξ‖ = x := by
  simp [circlePt, Complex.norm_exp_I_mul_ofReal, Real.norm_of_nonneg hx]

private theorem circlePt_ne_zero {x : ℝ} (hx : 0 < x) (ξ : ℝ) : circlePt x ξ ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_circlePt hx.le]
  exact hx.ne'

private theorem periodic_circlePt (x : ℝ) : Function.Periodic (circlePt x) (2 * Real.pi) := by
  intro ξ
  have h2pi : Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    rw [show Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_two_pi_mul_I]
  simp only [circlePt, Complex.ofReal_add, mul_add, Complex.exp_add, h2pi, mul_one]

/-- Fourier orthogonality on `[-π, π]`:
$\int_{-\pi}^{\pi} e^{i m \xi}\,d\xi = 2\pi$ if $m = 0$, else $0$. -/
theorem integral_exp_I_mul_int (m : ℤ) :
    ∫ ξ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (m : ℂ) * (ξ : ℂ)) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, ite_true]
    rw [intervalIntegral.integral_const, Complex.real_smul]
    push_cast
    ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]
    have hc : Complex.I * (m : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
    have hint := integral_exp_mul_complex (a := -Real.pi) (b := Real.pi) hc
    simp only [Complex.ofReal_neg] at hint
    have hper :
        Complex.exp (Complex.I * (m : ℂ) * (Real.pi : ℂ)) =
          Complex.exp (Complex.I * (m : ℂ) * -(Real.pi : ℂ)) := by
      have hexp_eq :
          Complex.I * (m : ℂ) * (Real.pi : ℂ) =
            Complex.I * (m : ℂ) * -(Real.pi : ℂ) + (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        ring
      rw [hexp_eq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I m, mul_one]
    rw [hint, hper, sub_self, zero_div]

private theorem circlePt_pow_inv_mul_pow {x : ℝ} (n k : ℕ) (ξ : ℝ) :
    (circlePt x ξ ^ k)⁻¹ * circlePt x ξ ^ n =
      ((x : ℂ) ^ k)⁻¹ * (x : ℂ) ^ n *
        Complex.exp (Complex.I * (((n : ℤ) - (k : ℤ) : ℤ) : ℂ) * (ξ : ℂ)) := by
  simp only [circlePt, mul_pow, mul_inv, ← Complex.exp_nat_mul]
  rw [← Complex.exp_neg]
  have h :
      ((x : ℂ) ^ k)⁻¹ * Complex.exp (-((k : ℂ) * (Complex.I * (ξ : ℂ)))) *
          ((x : ℂ) ^ n * Complex.exp ((n : ℂ) * (Complex.I * (ξ : ℂ)))) =
        ((x : ℂ) ^ k)⁻¹ * (x : ℂ) ^ n *
          (Complex.exp (-((k : ℂ) * (Complex.I * (ξ : ℂ)))) *
            Complex.exp ((n : ℂ) * (Complex.I * (ξ : ℂ)))) := by
    ring
  rw [h, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Angular Cauchy integral representation `\eqref{3.105}` for `twinCountDegLT d k`
when `1 ≤ k`, `0 < x₁`, and `0 < x₂`. -/
theorem twinCountDegLT_eq_cauchy_ang {d k : ℕ} (hk : 1 ≤ k) {x₁ x₂ : ℝ}
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    (twinCountDegLT d k : ℂ) =
      ((k ! * (k - 1)! : ℝ) : ℂ) ^ 2 / ((2 * Real.pi : ℂ) ^ 2) *
        ∫ ξ₁ in (-Real.pi)..Real.pi, ∫ ξ₂ in (-Real.pi)..Real.pi,
          (((x₁ : ℂ) * Complex.exp (Complex.I * (ξ₁ : ℂ))) ^ k)⁻¹ *
          (((x₂ : ℂ) * Complex.exp (Complex.I * (ξ₂ : ℂ))) ^ (k - 1))⁻¹ *
          genFunDegLT d ((x₁ : ℂ) * Complex.exp (Complex.I * (ξ₁ : ℂ)))
            ((x₂ : ℂ) * Complex.exp (Complex.I * (ξ₂ : ℂ))) := by
  let coeffC : (Fin d → ℕ) → ℂ :=
    fun r ↦ ∏ j : Fin d, ((j ! : ℂ) ^ r j * ((r j)! : ℂ))⁻¹ ^ 2
  let c : (Fin d → ℕ) → ℂ :=
    fun r ↦
      coeffC r * ((x₁ : ℂ) ^ k)⁻¹ * (x₁ : ℂ) ^ (∑ j : Fin d, r j) *
        ((x₂ : ℂ) ^ (k - 1))⁻¹ * (x₂ : ℂ) ^ (∑ j : Fin d, j.1 * r j)
  let m₁ : (Fin d → ℕ) → ℤ := fun r ↦ ((∑ j : Fin d, r j : ℕ) : ℤ) - (k : ℤ)
  let m₂ : (Fin d → ℕ) → ℤ := fun r ↦ ((∑ j : Fin d, j.1 * r j : ℕ) : ℤ) - ((k - 1 : ℕ) : ℤ)
  have hnorm_c : Summable (fun r : Fin d → ℕ ↦ ‖c r‖) := by
    refine ((summable_norm_genFunDegLT_series d (x₁ : ℂ) (x₂ : ℂ)).mul_left
      ((x₁ ^ k)⁻¹ * (x₂ ^ (k - 1))⁻¹)).congr fun r ↦ ?_
    simp only [c, coeffC, norm_mul, norm_inv, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hx₁.le, Real.norm_of_nonneg hx₂.le]
    ring
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hvol_Ioc : volume.real (Set.Ioc (-Real.pi) Real.pi) = 2 * Real.pi := by
    rw [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
    ring
  let F : (Fin d → ℕ) → ℝ → ℝ → ℂ :=
    fun r ξ₁ ξ₂ ↦
      c r * Complex.exp (Complex.I * (m₁ r : ℂ) * (ξ₁ : ℂ)) *
        Complex.exp (Complex.I * (m₂ r : ℂ) * (ξ₂ : ℂ))
  have hexp_int_norm : ∀ (m : ℤ) (ξ : ℝ), ‖Complex.exp (Complex.I * (m : ℂ) * (ξ : ℂ))‖ = 1 :=
    fun m ξ ↦ by
      have hcast : Complex.I * (m : ℂ) * (ξ : ℂ) = Complex.I * (((m : ℝ) * ξ : ℝ) : ℂ) := by
        push_cast; ring
      rw [hcast, Complex.norm_exp_I_mul_ofReal]
  have hF_norm : ∀ r ξ₁ ξ₂, ‖F r ξ₁ ξ₂‖ = ‖c r‖ := fun r ξ₁ ξ₂ ↦ by
    simp only [F, norm_mul, hexp_int_norm, mul_one]
  have hF_eq :
      ∀ ξ₁ ξ₂,
        (circlePt x₁ ξ₁ ^ k)⁻¹ * (circlePt x₂ ξ₂ ^ (k - 1))⁻¹ *
            genFunDegLT d (circlePt x₁ ξ₁) (circlePt x₂ ξ₂) =
          ∑' r : Fin d → ℕ, F r ξ₁ ξ₂ := by
    intro ξ₁ ξ₂
    rw [genFunDegLT_eq_tsum, ← tsum_mul_left]
    refine tsum_congr fun r ↦ ?_
    have hmul :
        (circlePt x₁ ξ₁ ^ k)⁻¹ * (circlePt x₂ ξ₂ ^ (k - 1))⁻¹ *
            (coeffC r * circlePt x₁ ξ₁ ^ (∑ j : Fin d, r j) *
              circlePt x₂ ξ₂ ^ (∑ j : Fin d, j.1 * r j)) =
          coeffC r * ((circlePt x₁ ξ₁ ^ k)⁻¹ * circlePt x₁ ξ₁ ^ (∑ j : Fin d, r j)) *
            ((circlePt x₂ ξ₂ ^ (k - 1))⁻¹ * circlePt x₂ ξ₂ ^ (∑ j : Fin d, j.1 * r j)) := by
      ring
    rw [hmul, circlePt_pow_inv_mul_pow (x := x₁), circlePt_pow_inv_mul_pow (x := x₂)]
    simp only [F, c, m₁, m₂]
    ring
  have hinner_swap :
      ∀ ξ₁ : ℝ,
        ∫ ξ₂ in (-Real.pi)..Real.pi, (∑' r : Fin d → ℕ, F r ξ₁ ξ₂) =
          ∑' r : Fin d → ℕ, ∫ ξ₂ in (-Real.pi)..Real.pi, F r ξ₁ ξ₂ := by
    intro ξ₁
    simp_rw [intervalIntegral.integral_of_le hpi_le]
    refine (MeasureTheory.integral_tsum_of_summable_integral_norm ?_ ?_).symm
    · intro r
      exact ((by fun_prop : Continuous fun ξ₂ : ℝ ↦ F r ξ₁ ξ₂).intervalIntegrable
        (-Real.pi) Real.pi).1
    · have hint_norm :
          ∀ r, ∫ ξ₂ in Set.Ioc (-Real.pi) Real.pi, ‖F r ξ₁ ξ₂‖ =
            (2 * Real.pi) * ‖c r‖ := fun r ↦ by
        simp_rw [hF_norm, setIntegral_const, smul_eq_mul, hvol_Ioc]
      simp_rw [hint_norm]
      exact hnorm_c.mul_left (2 * Real.pi)
  let g : (Fin d → ℕ) → ℝ → ℂ :=
    fun r ξ₁ ↦
      (c r * (if m₂ r = 0 then (2 * Real.pi : ℂ) else 0)) *
        Complex.exp (Complex.I * (m₁ r : ℂ) * (ξ₁ : ℂ))
  have hinner_eval :
      ∀ r ξ₁, ∫ ξ₂ in (-Real.pi)..Real.pi, F r ξ₁ ξ₂ = g r ξ₁ := fun r ξ₁ ↦ by
    dsimp only [F, g]
    rw [intervalIntegral.integral_const_mul, integral_exp_I_mul_int (m₂ r)]
    ring
  have houter_swap :
      ∫ ξ₁ in (-Real.pi)..Real.pi, (∑' r : Fin d → ℕ, g r ξ₁) =
        ∑' r : Fin d → ℕ, ∫ ξ₁ in (-Real.pi)..Real.pi, g r ξ₁ := by
    simp_rw [intervalIntegral.integral_of_le hpi_le]
    refine (MeasureTheory.integral_tsum_of_summable_integral_norm ?_ ?_).symm
    · exact fun r ↦ ((by fun_prop : Continuous fun ξ₁ : ℝ ↦ g r ξ₁).intervalIntegrable
        (-Real.pi) Real.pi).1
    · have hle_term :
          ∀ r : Fin d → ℕ,
            (∫ ξ₁ in Set.Ioc (-Real.pi) Real.pi, ‖g r ξ₁‖) ≤
              (2 * Real.pi) * ((2 * Real.pi) * ‖c r‖) := fun r ↦ by
        have hconst : ∀ ξ₁ : ℝ, ‖g r ξ₁‖ ≤ (2 * Real.pi) * ‖c r‖ := fun ξ₁ ↦ by
          dsimp only [g]
          rw [norm_mul, hexp_int_norm, mul_one, norm_mul]
          split_ifs
          · have h2pi : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
              rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
                Complex.norm_real, Real.norm_of_nonneg (by positivity)]
            rw [h2pi, mul_comm]
          · simp only [norm_zero, mul_zero]; positivity
        refine (setIntegral_mono_on
          ((by fun_prop : Continuous fun ξ₁ : ℝ ↦ ‖g r ξ₁‖).continuousOn
            |>.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          (integrableOn_const (by simp)) measurableSet_Ioc fun ξ₁ _ ↦ hconst ξ₁).trans_eq ?_
        rw [setIntegral_const, smul_eq_mul, hvol_Ioc]
      exact Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        hle_term ((hnorm_c.mul_left (2 * Real.pi)).mul_left (2 * Real.pi))
  have houter_eval :
      ∀ r : Fin d → ℕ,
        ∫ ξ₁ in (-Real.pi)..Real.pi, g r ξ₁ =
          (2 * Real.pi : ℂ) ^ 2 *
            (if ∑ j : Fin d, r j = k ∧ ∑ j : Fin d, j.1 * r j = k - 1 then coeffC r else 0) := by
    intro r
    dsimp only [g]
    rw [intervalIntegral.integral_const_mul, integral_exp_I_mul_int (m₁ r)]
    have hm1 : m₁ r = 0 ↔ ∑ j : Fin d, r j = k := by simp only [m₁, sub_eq_zero, Int.ofNat_inj]
    have hm2 : m₂ r = 0 ↔ ∑ j : Fin d, j.1 * r j = k - 1 := by
      simp only [m₂, sub_eq_zero, Int.ofNat_inj]
    simp only [hm1, hm2]
    by_cases hcond : ∑ j : Fin d, r j = k ∧ ∑ j : Fin d, j.1 * r j = k - 1
    · have hc_eq : c r = coeffC r := by
        simp only [c, hcond.1, hcond.2]
        rw [mul_assoc (coeffC r),
          inv_mul_cancel₀ (pow_ne_zero k (Complex.ofReal_ne_zero.mpr hx₁.ne')), mul_one,
          mul_assoc (coeffC r),
          inv_mul_cancel₀ (pow_ne_zero (k - 1) (Complex.ofReal_ne_zero.mpr hx₂.ne')), mul_one]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hcond.1 h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hcond.2 h), hc_eq]
      ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
      by_cases h1 : ∑ j : Fin d, r j = k
      · simp [show ¬ ∑ j : Fin d, j.1 * r j = k - 1 from fun h2 ↦ hcond ⟨h1, h2⟩]
      · simp [h1]
  have hint_total :
      ∫ ξ₁ in (-Real.pi)..Real.pi, ∫ ξ₂ in (-Real.pi)..Real.pi,
          (circlePt x₁ ξ₁ ^ k)⁻¹ * (circlePt x₂ ξ₂ ^ (k - 1))⁻¹ *
            genFunDegLT d (circlePt x₁ ξ₁) (circlePt x₂ ξ₂) =
        (2 * Real.pi : ℂ) ^ 2 *
          ∑' r : Fin d → ℕ,
            if ∑ j : Fin d, r j = k ∧ ∑ j : Fin d, j.1 * r j = k - 1 then coeffC r else 0 := by
    have h1 :
        ∫ ξ₁ in (-Real.pi)..Real.pi, ∫ ξ₂ in (-Real.pi)..Real.pi,
            (circlePt x₁ ξ₁ ^ k)⁻¹ * (circlePt x₂ ξ₂ ^ (k - 1))⁻¹ *
              genFunDegLT d (circlePt x₁ ξ₁) (circlePt x₂ ξ₂) =
          ∫ ξ₁ in (-Real.pi)..Real.pi, ∑' r : Fin d → ℕ, g r ξ₁ := by
      refine intervalIntegral.integral_congr fun ξ₁ _ ↦ ?_
      rw [intervalIntegral.integral_congr fun ξ₂ _ ↦ hF_eq ξ₁ ξ₂, hinner_swap]
      exact tsum_congr fun r ↦ hinner_eval r ξ₁
    rw [h1, houter_swap, tsum_congr houter_eval, tsum_mul_left]
  have hpi_ne : ((2 * Real.pi : ℂ) ^ 2) ≠ 0 :=
    pow_ne_zero 2 (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have hcast := congrArg (fun x : ℝ ↦ (x : ℂ)) (twinCountDegLT_eq_sum_coeff (d := d) hk)
  rw [Complex.ofReal_natCast] at hcast
  dsimp only [circlePt] at hint_total
  rw [hint_total, ← mul_assoc, div_mul_cancel₀ _ hpi_ne]
  refine hcast.trans ?_
  rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_tsum]
  congr 1
  refine tsum_congr fun r ↦ ?_
  split_ifs
  · simp only [coeffC, Complex.ofReal_prod, Complex.ofReal_pow, Complex.ofReal_inv,
      Complex.ofReal_mul, Complex.ofReal_natCast]
  · simp

/-- Angular Cauchy integral representation `\eqref{3.105}` for `twinCount k` using the finite
product `genFunDegLT k`. -/
theorem twinCount_eq_cauchy_ang {k : ℕ} (hk : 1 ≤ k) {x₁ x₂ : ℝ}
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    (twinCount k : ℂ) =
      ((k ! * (k - 1)! : ℝ) : ℂ) ^ 2 / ((2 * Real.pi : ℂ) ^ 2) *
        ∫ ξ₁ in (-Real.pi)..Real.pi, ∫ ξ₂ in (-Real.pi)..Real.pi,
          (((x₁ : ℂ) * Complex.exp (Complex.I * (ξ₁ : ℂ))) ^ k)⁻¹ *
          (((x₂ : ℂ) * Complex.exp (Complex.I * (ξ₂ : ℂ))) ^ (k - 1))⁻¹ *
          genFunDegLT k ((x₁ : ℂ) * Complex.exp (Complex.I * (ξ₁ : ℂ)))
            ((x₂ : ℂ) * Complex.exp (Complex.I * (ξ₂ : ℂ))) := by
  simpa [twinCountDegLT_eq_twinCount le_rfl] using
    twinCountDegLT_eq_cauchy_ang (d := k) hk hx₁ hx₂

private theorem continuous_ang_integrand {k : ℕ} {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂)
    {G : ℂ → ℂ → ℂ} (hG : Continuous (fun p : ℂ × ℂ ↦ G p.1 p.2)) :
    Continuous (fun p : ℝ × ℝ ↦
      (circlePt x₁ p.1 ^ k)⁻¹ * (circlePt x₂ p.2 ^ (k - 1))⁻¹ *
        G (circlePt x₁ p.1) (circlePt x₂ p.2)) := by
  have hc1 : Continuous (fun ξ₁ : ℝ ↦ (circlePt x₁ ξ₁ ^ k)⁻¹) :=
    Continuous.inv₀ ((continuous_circlePt x₁).pow k)
      fun ξ₁ ↦ pow_ne_zero k (circlePt_ne_zero hx₁ ξ₁)
  have hc2 : Continuous (fun ξ₂ : ℝ ↦ (circlePt x₂ ξ₂ ^ (k - 1))⁻¹) :=
    Continuous.inv₀ ((continuous_circlePt x₂).pow (k - 1))
      fun ξ₂ ↦ pow_ne_zero (k - 1) (circlePt_ne_zero hx₂ ξ₂)
  exact ((hc1.comp continuous_fst).mul (hc2.comp continuous_snd)).mul
    (hG.comp ((continuous_circlePt x₁).prodMap (continuous_circlePt x₂)))

/-- Angular Cauchy integral representation `\eqref{3.105}` for `twinCount k` using the infinite
product `genFunInf`. -/
theorem twinCount_eq_cauchy_ang_inf {k : ℕ} (hk : 1 ≤ k) {x₁ x₂ : ℝ}
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    (twinCount k : ℂ) =
      ((k ! * (k - 1)! : ℝ) : ℂ) ^ 2 / ((2 * Real.pi : ℂ) ^ 2) *
        ∫ ξ₁ in (-Real.pi)..Real.pi, ∫ ξ₂ in (-Real.pi)..Real.pi,
          (((x₁ : ℂ) * Complex.exp (Complex.I * (ξ₁ : ℂ))) ^ k)⁻¹ *
          (((x₂ : ℂ) * Complex.exp (Complex.I * (ξ₂ : ℂ))) ^ (k - 1))⁻¹ *
          genFunInf ((x₁ : ℂ) * Complex.exp (Complex.I * (ξ₁ : ℂ)))
            ((x₂ : ℂ) * Complex.exp (Complex.I * (ξ₂ : ℂ))) := by
  let I_d : ℕ → ℝ → ℝ → ℂ := fun d ξ₁ ξ₂ ↦
    (circlePt x₁ ξ₁ ^ k)⁻¹ * (circlePt x₂ ξ₂ ^ (k - 1))⁻¹ *
      genFunDegLT d (circlePt x₁ ξ₁) (circlePt x₂ ξ₂)
  let I_inf : ℝ → ℝ → ℂ := fun ξ₁ ξ₂ ↦
    (circlePt x₁ ξ₁ ^ k)⁻¹ * (circlePt x₂ ξ₂ ^ (k - 1))⁻¹ *
      genFunInf (circlePt x₁ ξ₁) (circlePt x₂ ξ₂)
  let K : ℝ :=
    (x₁ ^ k * x₂ ^ (k - 1))⁻¹ * Real.exp (2 * Real.sqrt x₁ * Real.exp (Real.sqrt x₂))
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hbound : ∀ d ξ₁ ξ₂, ‖I_d d ξ₁ ξ₂‖ ≤ K := fun d ξ₁ ξ₂ ↦ by
    have hgen : ‖genFunDegLT d (circlePt x₁ ξ₁) (circlePt x₂ ξ₂)‖ ≤
        Real.exp (2 * Real.sqrt x₁ * Real.exp (Real.sqrt x₂)) := by
      refine (norm_genFunDegLT_le_genFunRealDegLT d _ _).trans ?_
      rw [norm_circlePt hx₁.le, norm_circlePt hx₂.le]
      exact genFunRealDegLT_le_exp d hx₁.le hx₂.le
    have hnorm :
        ‖I_d d ξ₁ ξ₂‖ =
          (x₁ ^ k * x₂ ^ (k - 1))⁻¹ * ‖genFunDegLT d (circlePt x₁ ξ₁) (circlePt x₂ ξ₂)‖ := by
      simp only [I_d, norm_mul, norm_inv, norm_pow, norm_circlePt hx₁.le, norm_circlePt hx₂.le]
      ring
    rw [hnorm]
    dsimp only [K]
    gcongr
  have hcont_d : ∀ d : ℕ, Continuous (fun p : ℝ × ℝ ↦ I_d d p.1 p.2) :=
    fun d ↦ continuous_ang_integrand hx₁ hx₂ (continuous_genFunDegLT d)
  have hinner_tendsto :
      ∀ ξ₁ : ℝ,
        Tendsto (fun d : ℕ ↦ ∫ ξ₂ in (-Real.pi)..Real.pi, I_d d ξ₁ ξ₂) atTop
          (𝓝 (∫ ξ₂ in (-Real.pi)..Real.pi, I_inf ξ₁ ξ₂)) := by
    intro ξ₁
    simp_rw [intervalIntegral.integral_of_le hpi_le]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ K)
      (fun d ↦ ((hcont_d d).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (integrableOn_const (by simp)) (fun d ↦ Eventually.of_forall fun ξ₂ ↦ hbound d ξ₁ ξ₂)
      (Eventually.of_forall fun ξ₂ ↦
        tendsto_const_nhds.mul (tendsto_genFunDegLT (circlePt x₁ ξ₁) (circlePt x₂ ξ₂)))
  have houter_tendsto :
      Tendsto (fun d : ℕ ↦ ∫ ξ₁ in (-Real.pi)..Real.pi, ∫ ξ₂ in (-Real.pi)..Real.pi, I_d d ξ₁ ξ₂)
        atTop
        (𝓝 (∫ ξ₁ in (-Real.pi)..Real.pi, ∫ ξ₂ in (-Real.pi)..Real.pi, I_inf ξ₁ ξ₂)) := by
    simp_rw [intervalIntegral.integral_of_le hpi_le]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun _ ↦ K * |Real.pi - -Real.pi|) ?_ (integrableOn_const (by simp)) ?_
      (Eventually.of_forall fun ξ₁ ↦ by
        simpa only [← intervalIntegral.integral_of_le hpi_le] using hinner_tendsto ξ₁)
    · intro d
      have hcont_outer :
          Continuous (fun ξ₁ ↦ ∫ ξ₂ in Set.Ioc (-Real.pi) Real.pi, I_d d ξ₁ ξ₂) := by
        simpa only [← intervalIntegral.integral_of_le hpi_le] using
          intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (hcont_d d) (-Real.pi) Real.pi
      exact hcont_outer.aestronglyMeasurable
    · intro d
      refine Eventually.of_forall fun ξ₁ ↦ ?_
      rw [← intervalIntegral.integral_of_le hpi_le]
      exact intervalIntegral.norm_integral_le_of_norm_le_const fun ξ₂ _ ↦ hbound d ξ₁ ξ₂
  have hlhs_tendsto :
      Tendsto
        (fun d : ℕ ↦
          ((k ! * (k - 1)! : ℝ) : ℂ) ^ 2 / ((2 * Real.pi : ℂ) ^ 2) *
            ∫ ξ₁ in (-Real.pi)..Real.pi, ∫ ξ₂ in (-Real.pi)..Real.pi, I_d d ξ₁ ξ₂)
        atTop (𝓝 (twinCount k : ℂ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop k] with d hd
    dsimp only [I_d, circlePt]
    rw [← twinCountDegLT_eq_cauchy_ang (d := d) hk hx₁ hx₂, twinCountDegLT_eq_twinCount hd]
  exact tendsto_nhds_unique hlhs_tendsto (houter_tendsto.const_mul _)

private theorem circleIntegral_double_eq_ang {k : ℕ} (hk : 1 ≤ k) {x₁ x₂ : ℝ}
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (G : ℂ → ℂ → ℂ) :
    ((2 * Real.pi * Complex.I) ^ 2)⁻¹ *
        (∮ z₁ in C(0, x₁), ∮ z₂ in C(0, x₂), (z₁ ^ (k + 1) * z₂ ^ k)⁻¹ * G z₁ z₂) =
      ((2 * Real.pi : ℂ) ^ 2)⁻¹ *
        ∫ ξ₁ in (-Real.pi)..Real.pi, ∫ ξ₂ in (-Real.pi)..Real.pi,
          (((x₁ : ℂ) * Complex.exp (Complex.I * (ξ₁ : ℂ))) ^ k)⁻¹ *
          (((x₂ : ℂ) * Complex.exp (Complex.I * (ξ₂ : ℂ))) ^ (k - 1))⁻¹ *
          G ((x₁ : ℂ) * Complex.exp (Complex.I * (ξ₁ : ℂ)))
            ((x₂ : ℂ) * Complex.exp (Complex.I * (ξ₂ : ℂ))) := by
  let F : ℝ → ℝ → ℂ := fun ξ₁ ξ₂ ↦
    (circlePt x₁ ξ₁ ^ k)⁻¹ * (circlePt x₂ ξ₂ ^ (k - 1))⁻¹ *
      G (circlePt x₁ ξ₁) (circlePt x₂ ξ₂)
  have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
  have hcircle_map : ∀ (R θ : ℝ), circleMap 0 R θ = circlePt R θ := fun R θ ↦ by
    simp [circleMap, circlePt, mul_comm (θ : ℂ) Complex.I]
  have hderiv_map :
      ∀ (R θ : ℝ), deriv (circleMap 0 R) θ = circlePt R θ * Complex.I := fun R θ ↦ by
    rw [(hasDerivAt_circleMap 0 R θ).deriv, hcircle_map]
  have hpointwise :
      ∀ ξ₁ ξ₂ : ℝ,
        deriv (circleMap 0 x₁) ξ₁ *
            (deriv (circleMap 0 x₂) ξ₂ *
              ((circleMap 0 x₁ ξ₁ ^ (k + 1) * circleMap 0 x₂ ξ₂ ^ k)⁻¹ *
                G (circleMap 0 x₁ ξ₁) (circleMap 0 x₂ ξ₂))) =
          Complex.I ^ 2 * F ξ₁ ξ₂ := by
    intro ξ₁ ξ₂
    rw [hderiv_map x₁ ξ₁, hderiv_map x₂ ξ₂, hcircle_map x₁ ξ₁, hcircle_map x₂ ξ₂]
    have h1 : circlePt x₁ ξ₁ * (circlePt x₁ ξ₁ ^ (k + 1))⁻¹ = (circlePt x₁ ξ₁ ^ k)⁻¹ := by
      rw [pow_succ', mul_inv]
      field_simp [circlePt_ne_zero hx₁ ξ₁]
    have h2 : circlePt x₂ ξ₂ * (circlePt x₂ ξ₂ ^ k)⁻¹ = (circlePt x₂ ξ₂ ^ (k - 1))⁻¹ := by
      conv_lhs => rw [hk_eq, pow_succ']
      rw [mul_inv]
      field_simp [circlePt_ne_zero hx₂ ξ₂]
    calc
      circlePt x₁ ξ₁ * Complex.I *
          (circlePt x₂ ξ₂ * Complex.I *
            ((circlePt x₁ ξ₁ ^ (k + 1) * circlePt x₂ ξ₂ ^ k)⁻¹ *
              G (circlePt x₁ ξ₁) (circlePt x₂ ξ₂)))
          = Complex.I ^ 2 *
              ((circlePt x₁ ξ₁ * (circlePt x₁ ξ₁ ^ (k + 1))⁻¹) *
                (circlePt x₂ ξ₂ * (circlePt x₂ ξ₂ ^ k)⁻¹) *
                G (circlePt x₁ ξ₁) (circlePt x₂ ξ₂)) := by
            rw [mul_inv]; ring
      _ = Complex.I ^ 2 * F ξ₁ ξ₂ := by rw [h1, h2]
  have hcircle_expand :
      ∮ z₁ in C(0, x₁), ∮ z₂ in C(0, x₂), (z₁ ^ (k + 1) * z₂ ^ k)⁻¹ * G z₁ z₂ =
        Complex.I ^ 2 *
          ∫ ξ₁ in (0 : ℝ)..(2 * Real.pi), ∫ ξ₂ in (0 : ℝ)..(2 * Real.pi), F ξ₁ ξ₂ := by
    simp only [circleIntegral, smul_eq_mul]
    calc
      ∫ ξ₁ in (0 : ℝ)..(2 * Real.pi),
          deriv (circleMap 0 x₁) ξ₁ *
            ∫ ξ₂ in (0 : ℝ)..(2 * Real.pi),
              deriv (circleMap 0 x₂) ξ₂ *
                ((circleMap 0 x₁ ξ₁ ^ (k + 1) * circleMap 0 x₂ ξ₂ ^ k)⁻¹ *
                  G (circleMap 0 x₁ ξ₁) (circleMap 0 x₂ ξ₂))
          = ∫ ξ₁ in (0 : ℝ)..(2 * Real.pi), ∫ ξ₂ in (0 : ℝ)..(2 * Real.pi),
              Complex.I ^ 2 * F ξ₁ ξ₂ := by
            refine intervalIntegral.integral_congr fun ξ₁ _ ↦ ?_
            rw [← intervalIntegral.integral_const_mul]
            exact intervalIntegral.integral_congr fun ξ₂ _ ↦ hpointwise ξ₁ ξ₂
      _ = Complex.I ^ 2 *
            ∫ ξ₁ in (0 : ℝ)..(2 * Real.pi), ∫ ξ₂ in (0 : ℝ)..(2 * Real.pi), F ξ₁ ξ₂ := by
            simp_rw [intervalIntegral.integral_const_mul]
  have hneg_add : -Real.pi + 2 * Real.pi = Real.pi := by ring
  have hzero_add : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi := by ring
  have hper_inner :
      ∀ ξ₁ : ℝ,
        ∫ ξ₂ in (0 : ℝ)..(2 * Real.pi), F ξ₁ ξ₂ =
          ∫ ξ₂ in (-Real.pi)..Real.pi, F ξ₁ ξ₂ := fun ξ₁ ↦ by
    have hper : Function.Periodic (F ξ₁) (2 * Real.pi) := fun ξ₂ ↦ by
      dsimp only [F]
      rw [periodic_circlePt x₂ ξ₂]
    have hshift := hper.intervalIntegral_add_eq (-Real.pi) 0
    rw [hneg_add, hzero_add] at hshift
    exact hshift.symm
  have hper_outer :
      ∫ ξ₁ in (0 : ℝ)..(2 * Real.pi), ∫ ξ₂ in (-Real.pi)..Real.pi, F ξ₁ ξ₂ =
        ∫ ξ₁ in (-Real.pi)..Real.pi, ∫ ξ₂ in (-Real.pi)..Real.pi, F ξ₁ ξ₂ := by
    have hper :
        Function.Periodic (fun ξ₁ ↦ ∫ ξ₂ in (-Real.pi)..Real.pi, F ξ₁ ξ₂) (2 * Real.pi) :=
      fun ξ₁ ↦ by
        dsimp only [F]
        simp_rw [periodic_circlePt x₁ ξ₁]
    have hshift := hper.intervalIntegral_add_eq (-Real.pi) 0
    rw [hneg_add, hzero_add] at hshift
    exact hshift.symm
  have hint_eq :
      ∫ ξ₁ in (0 : ℝ)..(2 * Real.pi), ∫ ξ₂ in (0 : ℝ)..(2 * Real.pi), F ξ₁ ξ₂ =
        ∫ ξ₁ in (-Real.pi)..Real.pi, ∫ ξ₂ in (-Real.pi)..Real.pi, F ξ₁ ξ₂ :=
    (intervalIntegral.integral_congr fun ξ₁ _ ↦ hper_inner ξ₁).trans hper_outer
  have hI_cancel :
      ((2 * Real.pi * Complex.I) ^ 2)⁻¹ * Complex.I ^ 2 = ((2 * Real.pi : ℂ) ^ 2)⁻¹ := by
    rw [mul_pow, mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 Complex.I_ne_zero), mul_one]
  rw [hcircle_expand, hint_eq, ← mul_assoc, hI_cancel]
  rfl

/-- Circle-integral form `\eqref{3.105}` of `twinCountDegLT d k`. -/
theorem twinCountDegLT_eq_circleIntegral {d k : ℕ} (hk : 1 ≤ k) {x₁ x₂ : ℝ}
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    (twinCountDegLT d k : ℂ) =
      ((k ! * (k - 1)! : ℝ) : ℂ) ^ 2 * ((2 * Real.pi * Complex.I) ^ 2)⁻¹ *
        ∮ z₁ in C(0, x₁), ∮ z₂ in C(0, x₂), (z₁ ^ (k + 1) * z₂ ^ k)⁻¹ * genFunDegLT d z₁ z₂ := by
  rw [twinCountDegLT_eq_cauchy_ang hk hx₁ hx₂, div_eq_mul_inv,
    mul_assoc _ ((2 * Real.pi : ℂ) ^ 2)⁻¹,
    ← circleIntegral_double_eq_ang hk hx₁ hx₂ (genFunDegLT d), ← mul_assoc]

/-- Circle-integral form `\eqref{3.105}` of `twinCount k` using `genFunDegLT k`. -/
theorem twinCount_eq_circleIntegral {k : ℕ} (hk : 1 ≤ k) {x₁ x₂ : ℝ}
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    (twinCount k : ℂ) =
      ((k ! * (k - 1)! : ℝ) : ℂ) ^ 2 * ((2 * Real.pi * Complex.I) ^ 2)⁻¹ *
        ∮ z₁ in C(0, x₁), ∮ z₂ in C(0, x₂), (z₁ ^ (k + 1) * z₂ ^ k)⁻¹ * genFunDegLT k z₁ z₂ := by
  simpa [twinCountDegLT_eq_twinCount le_rfl] using
    twinCountDegLT_eq_circleIntegral (d := k) hk hx₁ hx₂

/-- Circle-integral form `\eqref{3.105}` of `twinCount k` using `genFunInf`. -/
theorem twinCount_eq_circleIntegral_inf {k : ℕ} (hk : 1 ≤ k) {x₁ x₂ : ℝ}
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    (twinCount k : ℂ) =
      ((k ! * (k - 1)! : ℝ) : ℂ) ^ 2 * ((2 * Real.pi * Complex.I) ^ 2)⁻¹ *
        ∮ z₁ in C(0, x₁), ∮ z₂ in C(0, x₂), (z₁ ^ (k + 1) * z₂ ^ k)⁻¹ * genFunInf z₁ z₂ := by
  rw [twinCount_eq_cauchy_ang_inf hk hx₁ hx₂, div_eq_mul_inv,
    mul_assoc _ ((2 * Real.pi : ℂ) ^ 2)⁻¹,
    ← circleIntegral_double_eq_ang hk hx₁ hx₂ genFunInf, ← mul_assoc]

end CauchyIntegralFormula

/-! ### 4. Absolute-Value Cauchy Integral Bounds `\eqref{???}` -/

section CauchyNormBounds

private theorem twinCount_ang_norm_bound {k : ℕ} {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂)
    {G : ℂ → ℂ → ℂ} (hG : Continuous (fun p : ℂ × ℂ ↦ G p.1 p.2)) :
    ‖((k ! * (k - 1)! : ℝ) : ℂ) ^ 2 / ((2 * Real.pi : ℂ) ^ 2) *
        ∫ ξ₁ in (-Real.pi)..Real.pi, ∫ ξ₂ in (-Real.pi)..Real.pi,
          (circlePt x₁ ξ₁ ^ k)⁻¹ * (circlePt x₂ ξ₂ ^ (k - 1))⁻¹ *
            G (circlePt x₁ ξ₁) (circlePt x₂ ξ₂)‖ ≤
      ((k ! * (k - 1)! : ℝ) ^ 2) / ((2 * Real.pi) ^ 2 * x₁ ^ k * x₂ ^ (k - 1)) *
        ∫ ξ₁ in (-Real.pi)..Real.pi, ∫ ξ₂ in (-Real.pi)..Real.pi,
          ‖G (circlePt x₁ ξ₁) (circlePt x₂ ξ₂)‖ := by
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  let F : ℝ → ℝ → ℂ :=
    fun ξ₁ ξ₂ ↦ (circlePt x₁ ξ₁ ^ k)⁻¹ * (circlePt x₂ ξ₂ ^ (k - 1))⁻¹ *
      G (circlePt x₁ ξ₁) (circlePt x₂ ξ₂)
  have hF_norm :
      ∀ ξ₁ ξ₂ : ℝ,
        ‖F ξ₁ ξ₂‖ = (x₁ ^ k * x₂ ^ (k - 1))⁻¹ * ‖G (circlePt x₁ ξ₁) (circlePt x₂ ξ₂)‖ :=
    fun ξ₁ ξ₂ ↦ by
      simp only [F, norm_mul, norm_inv, norm_pow, norm_circlePt hx₁.le, norm_circlePt hx₂.le]
      ring
  have hcont_F : Continuous (fun p : ℝ × ℝ ↦ F p.1 p.2) :=
    continuous_ang_integrand hx₁ hx₂ hG
  have hint_le :
      ‖∫ ξ₁ in (-Real.pi)..Real.pi, ∫ ξ₂ in (-Real.pi)..Real.pi, F ξ₁ ξ₂‖ ≤
        ∫ ξ₁ in (-Real.pi)..Real.pi, ∫ ξ₂ in (-Real.pi)..Real.pi, ‖F ξ₁ ξ₂‖ := by
    refine (intervalIntegral.norm_integral_le_integral_norm hpi_le).trans ?_
    refine intervalIntegral.integral_mono_on hpi_le
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        hcont_F (-Real.pi) Real.pi).norm.intervalIntegrable (-Real.pi) Real.pi)
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        hcont_F.norm (-Real.pi) Real.pi).intervalIntegrable (-Real.pi) Real.pi)
      fun ξ₁ _ ↦ intervalIntegral.norm_integral_le_integral_norm hpi_le
  have hpull :
      ∫ ξ₁ in (-Real.pi)..Real.pi, ∫ ξ₂ in (-Real.pi)..Real.pi, ‖F ξ₁ ξ₂‖ =
        (x₁ ^ k * x₂ ^ (k - 1))⁻¹ *
          ∫ ξ₁ in (-Real.pi)..Real.pi, ∫ ξ₂ in (-Real.pi)..Real.pi,
            ‖G (circlePt x₁ ξ₁) (circlePt x₂ ξ₂)‖ := by
    simp_rw [hF_norm, intervalIntegral.integral_const_mul]
  have hpre :
      ‖((k ! * (k - 1)! : ℝ) : ℂ) ^ 2 / ((2 * Real.pi : ℂ) ^ 2)‖ =
        ((k ! * (k - 1)! : ℝ) ^ 2) / (2 * Real.pi) ^ 2 := by
    rw [norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  rw [norm_mul, hpre]
  calc
    ((k ! * (k - 1)! : ℝ) ^ 2) / (2 * Real.pi) ^ 2 *
        ‖∫ ξ₁ in (-Real.pi)..Real.pi, ∫ ξ₂ in (-Real.pi)..Real.pi, F ξ₁ ξ₂‖
        ≤ ((k ! * (k - 1)! : ℝ) ^ 2) / (2 * Real.pi) ^ 2 *
            ∫ ξ₁ in (-Real.pi)..Real.pi, ∫ ξ₂ in (-Real.pi)..Real.pi, ‖F ξ₁ ξ₂‖ := by
          gcongr
    _ = ((k ! * (k - 1)! : ℝ) ^ 2) / ((2 * Real.pi) ^ 2 * x₁ ^ k * x₂ ^ (k - 1)) *
          ∫ ξ₁ in (-Real.pi)..Real.pi, ∫ ξ₂ in (-Real.pi)..Real.pi,
            ‖G (circlePt x₁ ξ₁) (circlePt x₂ ξ₂)‖ := by
          rw [hpull]
          ring

/-- Absolute-value Cauchy integral bound `\eqref{???}` for `twinCountDegLT d k`. -/
theorem twinCountDegLT_le_integral_norm {d k : ℕ} (hk : 1 ≤ k) {x₁ x₂ : ℝ}
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    (twinCountDegLT d k : ℝ) ≤
      ((k ! * (k - 1)! : ℝ) ^ 2) / ((2 * Real.pi) ^ 2 * x₁ ^ k * x₂ ^ (k - 1)) *
        ∫ ξ₁ in (-Real.pi)..Real.pi, ∫ ξ₂ in (-Real.pi)..Real.pi,
          ∏ j ∈ Finset.range d,
            ‖H ((x₁ : ℂ) * Complex.exp (Complex.I * (ξ₁ : ℂ)) *
              ((x₂ : ℂ) * Complex.exp (Complex.I * (ξ₂ : ℂ))) ^ j / ((j ! : ℂ) ^ 2))‖ := by
  have hnorm_lhs : (twinCountDegLT d k : ℝ) = ‖(twinCountDegLT d k : ℂ)‖ :=
    (Complex.norm_natCast (twinCountDegLT d k)).symm
  rw [hnorm_lhs, twinCountDegLT_eq_cauchy_ang hk hx₁ hx₂]
  refine (twinCount_ang_norm_bound hx₁ hx₂ (continuous_genFunDegLT d)).trans_eq ?_
  congr 1
  refine intervalIntegral.integral_congr fun ξ₁ _ ↦
    intervalIntegral.integral_congr fun ξ₂ _ ↦ ?_
  simp only [circlePt, genFunDegLT_def, norm_prod]

/-- Absolute-value Cauchy integral bound `\eqref{???}` for `twinCount k` with `d = k`. -/
theorem twinCount_le_integral_norm {k : ℕ} (hk : 1 ≤ k) {x₁ x₂ : ℝ}
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    (twinCount k : ℝ) ≤
      ((k ! * (k - 1)! : ℝ) ^ 2) / ((2 * Real.pi) ^ 2 * x₁ ^ k * x₂ ^ (k - 1)) *
        ∫ ξ₁ in (-Real.pi)..Real.pi, ∫ ξ₂ in (-Real.pi)..Real.pi,
          ∏ j ∈ Finset.range k,
            ‖H ((x₁ : ℂ) * Complex.exp (Complex.I * (ξ₁ : ℂ)) *
              ((x₂ : ℂ) * Complex.exp (Complex.I * (ξ₂ : ℂ))) ^ j / ((j ! : ℂ) ^ 2))‖ := by
  simpa [twinCountDegLT_eq_twinCount le_rfl] using
    twinCountDegLT_le_integral_norm (d := k) hk hx₁ hx₂

/-- Absolute-value Cauchy integral bound `\eqref{???}` for `twinCount k` using `genFunInf`. -/
theorem twinCount_le_integral_norm_inf {k : ℕ} (hk : 1 ≤ k) {x₁ x₂ : ℝ}
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    (twinCount k : ℝ) ≤
      ((k ! * (k - 1)! : ℝ) ^ 2) / ((2 * Real.pi) ^ 2 * x₁ ^ k * x₂ ^ (k - 1)) *
        ∫ ξ₁ in (-Real.pi)..Real.pi, ∫ ξ₂ in (-Real.pi)..Real.pi,
          ‖genFunInf ((x₁ : ℂ) * Complex.exp (Complex.I * (ξ₁ : ℂ)))
            ((x₂ : ℂ) * Complex.exp (Complex.I * (ξ₂ : ℂ)))‖ := by
  have hnorm_lhs : (twinCount k : ℝ) = ‖(twinCount k : ℂ)‖ :=
    (Complex.norm_natCast (twinCount k)).symm
  rw [hnorm_lhs, twinCount_eq_cauchy_ang_inf hk hx₁ hx₂]
  exact twinCount_ang_norm_bound hx₁ hx₂ continuous_genFunInf

end CauchyNormBounds

/-! ### 5. Chernoff Bounds `\eqref{3.2}` and `\eqref{3.3}` -/

section ChernoffBounds

private theorem integral_norm_double_le_const {x₁ x₂ M : ℝ}
    {G : ℂ → ℂ → ℂ} (hG : Continuous (fun p : ℂ × ℂ ↦ G p.1 p.2))
    (hM : ∀ ξ₁ ξ₂ : ℝ, ‖G (circlePt x₁ ξ₁) (circlePt x₂ ξ₂)‖ ≤ M) :
    ∫ ξ₁ in (-Real.pi)..Real.pi, ∫ ξ₂ in (-Real.pi)..Real.pi,
        ‖G (circlePt x₁ ξ₁) (circlePt x₂ ξ₂)‖ ≤
      (2 * Real.pi) ^ 2 * M := by
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hcont_inner : Continuous (fun p : ℝ × ℝ ↦ ‖G (circlePt x₁ p.1) (circlePt x₂ p.2)‖) :=
    (hG.comp ((continuous_circlePt x₁).prodMap (continuous_circlePt x₂))).norm
  have hcont_outer :
      Continuous (fun ξ₁ : ℝ ↦
        ∫ ξ₂ in (-Real.pi)..Real.pi, ‖G (circlePt x₁ ξ₁) (circlePt x₂ ξ₂)‖) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hcont_inner (-Real.pi) Real.pi
  have hinner :
      ∀ ξ₁ : ℝ,
        ∫ ξ₂ in (-Real.pi)..Real.pi, ‖G (circlePt x₁ ξ₁) (circlePt x₂ ξ₂)‖ ≤
          (2 * Real.pi) * M := fun ξ₁ ↦ by
    have hle :
        ∫ ξ₂ in (-Real.pi)..Real.pi, ‖G (circlePt x₁ ξ₁) (circlePt x₂ ξ₂)‖ ≤
          ∫ _ξ₂ in (-Real.pi)..Real.pi, M :=
      intervalIntegral.integral_mono_on hpi_le
        ((hcont_inner.comp (continuous_const.prodMk continuous_id)).intervalIntegrable
          (-Real.pi) Real.pi)
        intervalIntegrable_const fun ξ₂ _ ↦ hM ξ₁ ξ₂
    simpa [intervalIntegral.integral_const, smul_eq_mul, sub_neg_eq_add, two_mul] using hle
  have houter :
      ∫ ξ₁ in (-Real.pi)..Real.pi,
          ∫ ξ₂ in (-Real.pi)..Real.pi, ‖G (circlePt x₁ ξ₁) (circlePt x₂ ξ₂)‖ ≤
        ∫ _ξ₁ in (-Real.pi)..Real.pi, ((2 * Real.pi) * M) :=
    intervalIntegral.integral_mono_on hpi_le
      (hcont_outer.intervalIntegrable (-Real.pi) Real.pi)
      intervalIntegrable_const fun ξ₁ _ ↦ hinner ξ₁
  refine houter.trans_eq ?_
  rw [intervalIntegral.integral_const, smul_eq_mul]
  ring

private theorem twinCount_le_chernoff_of_ang {n k : ℕ} {x₁ x₂ M : ℝ}
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) {G : ℂ → ℂ → ℂ}
    (hG : Continuous (fun p : ℂ × ℂ ↦ G p.1 p.2))
    (hM : ∀ ξ₁ ξ₂ : ℝ, ‖G (circlePt x₁ ξ₁) (circlePt x₂ ξ₂)‖ ≤ M)
    (heq :
      (n : ℂ) =
        ((k ! * (k - 1)! : ℝ) : ℂ) ^ 2 / ((2 * Real.pi : ℂ) ^ 2) *
          ∫ ξ₁ in (-Real.pi)..Real.pi, ∫ ξ₂ in (-Real.pi)..Real.pi,
            (circlePt x₁ ξ₁ ^ k)⁻¹ * (circlePt x₂ ξ₂ ^ (k - 1))⁻¹ *
              G (circlePt x₁ ξ₁) (circlePt x₂ ξ₂)) :
    (n : ℝ) ≤ ((k ! * (k - 1)! : ℝ) ^ 2) / (x₁ ^ k * x₂ ^ (k - 1)) * M := by
  have hnorm_lhs : (n : ℝ) = ‖(n : ℂ)‖ := (Complex.norm_natCast n).symm
  have hcauchy :
      (n : ℝ) ≤
        ((k ! * (k - 1)! : ℝ) ^ 2) / ((2 * Real.pi) ^ 2 * x₁ ^ k * x₂ ^ (k - 1)) *
          ∫ ξ₁ in (-Real.pi)..Real.pi, ∫ ξ₂ in (-Real.pi)..Real.pi,
            ‖G (circlePt x₁ ξ₁) (circlePt x₂ ξ₂)‖ := by
    rw [hnorm_lhs, heq]
    exact twinCount_ang_norm_bound hx₁ hx₂ hG
  have hint_le := integral_norm_double_le_const hG hM
  have hpi_ne : (2 * Real.pi) ^ 2 ≠ 0 := pow_ne_zero 2 (by positivity)
  calc
    (n : ℝ)
        ≤ ((k ! * (k - 1)! : ℝ) ^ 2) / ((2 * Real.pi) ^ 2 * x₁ ^ k * x₂ ^ (k - 1)) *
            ((2 * Real.pi) ^ 2 * M) := hcauchy.trans (by gcongr)
    _ = ((k ! * (k - 1)! : ℝ) ^ 2) / (x₁ ^ k * x₂ ^ (k - 1)) * M := by field_simp [hpi_ne]

/-- Chernoff upper bound `\eqref{3.2}` for `twinCountDegLT d k`. -/
theorem twinCountDegLT_le_chernoff {d k : ℕ} (hk : 1 ≤ k) {x₁ x₂ : ℝ}
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    (twinCountDegLT d k : ℝ) ≤
      ((k ! * (k - 1)! : ℝ) ^ 2) / (x₁ ^ k * x₂ ^ (k - 1)) * genFunRealDegLT d x₁ x₂ :=
  twinCount_le_chernoff_of_ang hx₁ hx₂ (continuous_genFunDegLT d)
    (fun ξ₁ ξ₂ ↦ by
      simpa [norm_circlePt hx₁.le, norm_circlePt hx₂.le] using
        norm_genFunDegLT_le_genFunRealDegLT d (circlePt x₁ ξ₁) (circlePt x₂ ξ₂))
    (twinCountDegLT_eq_cauchy_ang hk hx₁ hx₂)

/-- Chernoff upper bound `\eqref{3.2}` for `twinCount k` using `genFunRealDegLT k x₁ x₂`. -/
theorem twinCount_le_chernoff {k : ℕ} (hk : 1 ≤ k) {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    (twinCount k : ℝ) ≤
      ((k ! * (k - 1)! : ℝ) ^ 2) / (x₁ ^ k * x₂ ^ (k - 1)) * genFunRealDegLT k x₁ x₂ := by
  simpa [twinCountDegLT_eq_twinCount le_rfl] using
    twinCountDegLT_le_chernoff (d := k) hk hx₁ hx₂

/-- Infinite-product Chernoff upper bound `\eqref{3.2}` for `twinCount k` using
`genFunRealInf x₁ x₂`. -/
theorem twinCount_le_chernoff_inf {k : ℕ} (hk : 1 ≤ k) {x₁ x₂ : ℝ}
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    (twinCount k : ℝ) ≤
      ((k ! * (k - 1)! : ℝ) ^ 2) / (x₁ ^ k * x₂ ^ (k - 1)) * genFunRealInf x₁ x₂ :=
  twinCount_le_chernoff_of_ang hx₁ hx₂ continuous_genFunInf
    (fun ξ₁ ξ₂ ↦ by
      simpa [norm_circlePt hx₁.le, norm_circlePt hx₂.le] using
        norm_genFunInf_le_genFunRealInf (circlePt x₁ ξ₁) (circlePt x₂ ξ₂))
    (twinCount_eq_cauchy_ang_inf hk hx₁ hx₂)

/-- Exponential Chernoff bound (display before `\eqref{3.3}`):
$N(k) \le \frac{(k!(k-1)!)^2}{x_1^k x_2^{k-1}} \exp(2\sqrt{x_1} e^{\sqrt{x_2}})$
for `1 ≤ k`, `0 < x₁`, and `0 < x₂`. -/
theorem twinCount_le_chernoff_exp {k : ℕ} (hk : 1 ≤ k) {x₁ x₂ : ℝ}
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    (twinCount k : ℝ) ≤
      ((k ! * (k - 1)! : ℝ) ^ 2) / (x₁ ^ k * x₂ ^ (k - 1)) *
        Real.exp (2 * Real.sqrt x₁ * Real.exp (Real.sqrt x₂)) := by
  refine (twinCount_le_chernoff_inf hk hx₁ hx₂).trans ?_
  gcongr
  exact genFunRealInf_le_exp hx₁.le hx₂.le

/-- Quantitative Chernoff bound `\eqref{3.3}` obtained by specializing at the saddle-point radii
`(x1Opt k, x2Opt k)` for `2 ≤ k`:
$N(k) \le (k!)^4 e^{4k} / k^{2k + 2}$. -/
theorem twinCount_le_chernoff_opt {k : ℕ} (hk : 2 ≤ k) :
    (twinCount k : ℝ) ≤ (k ! : ℝ) ^ 4 * Real.exp (4 * (k : ℝ)) / (k : ℝ) ^ (2 * k + 2) := by
  have hk1 : 1 ≤ k := le_trans (by decide : 1 ≤ 2) hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hchern := twinCount_le_chernoff_exp hk1 (x1Opt_pos hk1) (x2Opt_pos hk)
  have hpow_le := le_x1Opt_pow_mul_x2Opt_pow hk
  have hfac : ((k - 1)! : ℝ) = (k ! : ℝ) / (k : ℝ) := by
    have hreal : (k : ℝ) * ((k - 1)! : ℝ) = (k ! : ℝ) := by
      exact_mod_cast Nat.mul_factorial_pred (by omega)
    rw [← hreal, mul_div_cancel_left₀ _ hk_pos.ne']
  refine hchern.trans ?_
  rw [mul_assoc 2 (Real.sqrt (x1Opt k)) (Real.exp (Real.sqrt (x2Opt k))),
    sqrt_x1Opt_mul_exp_sqrt_x2Opt hk1]
  calc
    ((k ! * (k - 1)! : ℝ) ^ 2) / (x1Opt k ^ k * x2Opt k ^ (k - 1)) * Real.exp (2 * (k : ℝ))
        = ((k ! * (k - 1)! : ℝ) ^ 2) * (x1Opt k ^ k * x2Opt k ^ (k - 1))⁻¹ *
            Real.exp (2 * (k : ℝ)) := by rw [div_eq_mul_inv]
    _ ≤ ((k ! * (k - 1)! : ℝ) ^ 2) * ((k : ℝ) ^ (2 * k) * Real.exp (-2 * (k : ℝ)))⁻¹ *
          Real.exp (2 * (k : ℝ)) := by gcongr
    _ = (k ! : ℝ) ^ 4 * Real.exp (4 * (k : ℝ)) / (k : ℝ) ^ (2 * k + 2) := by
          rw [hfac]
          have hexp_inv : (Real.exp (-2 * (k : ℝ)))⁻¹ = Real.exp (2 * (k : ℝ)) := by
            rw [← Real.exp_neg]
            congr 1
            ring
          have hexp4 :
              Real.exp (2 * (k : ℝ)) * Real.exp (2 * (k : ℝ)) = Real.exp (4 * (k : ℝ)) := by
            rw [← Real.exp_add]
            congr 1
            ring
          rw [mul_inv, hexp_inv, pow_add, ← hexp4]
          field_simp [hk_pos.ne']

end ChernoffBounds

end Papers.arxiv_2312_01190
