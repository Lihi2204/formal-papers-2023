module

/- Source paper attribution (adapted work):
   Authors: Hari Mohan Srivastava, Pishtiwan Othman Sabir, Sevtap Sümer Eker,
   Abbas Kareem Wanas, Pshtiwan Othman Mohammed, Nejmeddine Chorfi, and Dumitru Baleanu.
   Title: "Some m-Fold Symmetric Bi-Univalent Function Classes and Their Associated
   Taylor-Maclaurin Coefficient Bounds", arXiv:2304.11571 (v1, 2023-04-23),
   https://arxiv.org/abs/2304.11571v1.
   Copyright © 2023 Hari Mohan Srivastava, Pishtiwan Othman Sabir, Sevtap Sümer Eker,
   Abbas Kareem Wanas, Pshtiwan Othman Mohammed, Nejmeddine Chorfi, and Dumitru Baleanu.
   Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
   https://creativecommons.org/licenses/by/4.0/
   (legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
   Disclaimer of warranties: provided "as-is" without warranties of any kind (CC BY 4.0 §5).
   Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: this adaptation does not imply endorsement by the original authors. -/

public import PaperLib.Analysis.Complex.BiUnivalent.Symmetry
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# The $m$-Fold Ruscheweyh Derivative Operator and Linear Differential Combination

This module develops the analytic and Taylor-series foundations on the open unit disc
`Metric.ball (0 : ℂ) 1` for Srivastava, Sabir, Eker, Wanas, Mohammed, Chorfi, and Baleanu,
*Some $m$-Fold Symmetric Bi-Univalent Function Classes and Their Associated Taylor-Maclaurin
Coefficient Bounds* (`arXiv:2304.11571v1`):

1. **Normalized Carathéodory class $\mathcal{P}$ and Carathéodory coefficient bound**: strict
   positivity characterization on `Metric.ball (0 : ℂ) 1` and the bound
   `‖taylorCoeffZero h k‖ ≤ 2` for `1 ≤ k`.
2. **Classical and $m$-fold Ruscheweyh derivative operators**: Gamma-ratio weights
   `ruscheweyhGammaWeight`, binomial-coefficient evaluation, the $m$-fold Ruscheweyh kernel
   `mFoldRuscheweyhKernel` and Hadamard operator `mFoldRuscheweyhOp`, Taylor coefficients,
   Gamma-series expansions, rotational equivariance, and the $\delta = 0$ and $m = 1$
   specializations.
3. **Auxiliary polynomials and linear differential combination**: the polynomials `phiOne`,
   `psiOne`, and `phiTwo`, the second-order Ruscheweyh differential combination
   `ruscheweyhLinearComb`, its analyticity, rotational invariance, exact Taylor coefficients at $m$
   and $2m$, parameter specializations, and uniform small-radius perturbation bound on
   `Metric.ball (0 : ℂ) 1`.

## Main declarations

- `Papers.arxiv_2304_11571.isNormalizedCaratheodory_iff_re_pos`,
  `Papers.arxiv_2304_11571.norm_taylorCoeffZero_le_two_of_isNormalizedCaratheodory`.
- `Papers.arxiv_2304_11571.ruscheweyhGammaWeight`,
  `Papers.arxiv_2304_11571.ruscheweyhGammaWeight_add_one`,
  `Papers.arxiv_2304_11571.hasSum_ruscheweyhOp_gamma`.
- `Papers.arxiv_2304_11571.mFoldRuscheweyhKernel`,
  `Papers.arxiv_2304_11571.mFoldRuscheweyhOp`,
  `Papers.arxiv_2304_11571.differentiableOn_mFoldRuscheweyhKernel`,
  `Papers.arxiv_2304_11571.taylorCoeffZero_mFoldRuscheweyhKernel_mul_add_one`,
  `Papers.arxiv_2304_11571.taylorCoeffZero_mFoldRuscheweyhKernel_of_forall_ne`,
  `Papers.arxiv_2304_11571.differentiableOn_mFoldRuscheweyhOp`,
  `Papers.arxiv_2304_11571.analyticOnNhd_mFoldRuscheweyhOp`,
  `Papers.arxiv_2304_11571.taylorCoeffZero_mFoldRuscheweyhOp_mul_add_one`,
  `Papers.arxiv_2304_11571.taylorCoeffZero_mFoldRuscheweyhOp_of_forall_ne`,
  `Papers.arxiv_2304_11571.isNormalizedAnalytic_mFoldRuscheweyhOp`,
  `Papers.arxiv_2304_11571.isMFoldSymmetricAnalytic_mFoldRuscheweyhOp`,
  `Papers.arxiv_2304_11571.hasSum_mFoldRuscheweyhOp_gamma`,
  `Papers.arxiv_2304_11571.mFoldRuscheweyhOp_mul_of_pow_eq_one`,
  `Papers.arxiv_2304_11571.mFoldRuscheweyhOp_zero_eqOn`,
  `Papers.arxiv_2304_11571.mFoldRuscheweyhOp_one_eqOn`,
  `Papers.arxiv_2304_11571.mFoldRuscheweyhOp_congr`.
- `Papers.arxiv_2304_11571.phiOne`, `Papers.arxiv_2304_11571.psiOne`,
  `Papers.arxiv_2304_11571.phiTwo`, `Papers.arxiv_2304_11571.phiOne_pos`,
  `Papers.arxiv_2304_11571.psiOne_pos`, `Papers.arxiv_2304_11571.phiTwo_pos`,
  `Papers.arxiv_2304_11571.sqrt_phiTwo`, `Papers.arxiv_2304_11571.phiOne_one`,
  `Papers.arxiv_2304_11571.psiOne_one`, `Papers.arxiv_2304_11571.phiTwo_one`,
  `Papers.arxiv_2304_11571.phiOne_zero_right`,
  `Papers.arxiv_2304_11571.psiOne_zero_right`,
  `Papers.arxiv_2304_11571.phiTwo_zero_right`.
- `Papers.arxiv_2304_11571.ruscheweyhLinearComb`,
  `Papers.arxiv_2304_11571.dslope_mFoldRuscheweyhOp_eq_div`,
  `Papers.arxiv_2304_11571.differentiableOn_ruscheweyhLinearComb`,
  `Papers.arxiv_2304_11571.ruscheweyhLinearComb_zero`,
  `Papers.arxiv_2304_11571.ruscheweyhLinearComb_congr`,
  `Papers.arxiv_2304_11571.ruscheweyhLinearComb_mul_of_pow_eq_one`,
  `Papers.arxiv_2304_11571.taylorCoeffZero_ruscheweyhLinearComb_of_not_dvd`,
  `Papers.arxiv_2304_11571.taylorCoeffZero_ruscheweyhLinearComb_self`,
  `Papers.arxiv_2304_11571.taylorCoeffZero_ruscheweyhLinearComb_two_mul`,
  `Papers.arxiv_2304_11571.ruscheweyhLinearComb_zero_eqOn`,
  `Papers.arxiv_2304_11571.ruscheweyhLinearComb_zero_zero_eqOn`,
  `Papers.arxiv_2304_11571.ruscheweyhLinearComb_one_one_zero_zero_eqOn`,
  `Papers.arxiv_2304_11571.ruscheweyhLinearComb_id`,
  `Papers.arxiv_2304_11571.exists_norm_ruscheweyhLinearComb_sub_one_lt`.

## Source correspondence

In `main.tex` (`arXiv:2304.11571v1`):

- Equation `\label{1.2}` (lines 135–141): `isNormalizedCaratheodory_iff_re_pos`.
- Lemma 1 (`\label{lem1}`, line 243): `norm_taylorCoeffZero_le_two_of_isNormalizedCaratheodory`.
- Classical Ruscheweyh derivative (lines 143–153): `ruscheweyhGammaWeight`,
  `ruscheweyhGammaWeight_add_one`, `hasSum_ruscheweyhOp_gamma`.
- $m$-fold Ruscheweyh derivative operator (lines 229–233): `mFoldRuscheweyhKernel`,
  `mFoldRuscheweyhOp`, `isNormalizedAnalytic_mFoldRuscheweyhOp`,
  `isMFoldSymmetricAnalytic_mFoldRuscheweyhOp`, `hasSum_mFoldRuscheweyhOp_gamma`,
  `mFoldRuscheweyhOp_mul_of_pow_eq_one`, `mFoldRuscheweyhOp_zero_eqOn`,
  `mFoldRuscheweyhOp_one_eqOn`, `mFoldRuscheweyhOp_congr`.
- Auxiliary polynomials $\Phi_1, \Phi_2$ (lines 300, 306) and Corollaries 1–9 simplifications:
  `phiOne`, `psiOne`, `phiTwo`, and their positivity and specialization identities.
- Equations `\label{2.1}`, Remark 1, and Remark 7 (lines 264–267,
  354–358, 460–463, 653–666, 798–808): `ruscheweyhLinearComb`, `ruscheweyhLinearComb_congr`,
  `taylorCoeffZero_ruscheweyhLinearComb_self`, `taylorCoeffZero_ruscheweyhLinearComb_two_mul`,
  `ruscheweyhLinearComb_zero_eqOn`, `ruscheweyhLinearComb_zero_zero_eqOn`,
  `ruscheweyhLinearComb_one_one_zero_zero_eqOn`, `ruscheweyhLinearComb_id`,
  `exists_norm_ruscheweyhLinearComb_sub_one_lt`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2304_11571

open Complex PaperLib PaperLib.Complex Filter Metric Set Topology

/-! ### Carathéodory class $\mathcal{P}$ and Taylor coefficient bound -/

section Caratheodory

/-- Characterization of `Complex.IsNormalizedCaratheodory` by holomorphicity on
`Metric.ball (0 : ℂ) 1`, normalization `h 0 = 1`, and strict real-part positivity `0 < (h z).re`
throughout `Metric.ball (0 : ℂ) 1`. -/
theorem isNormalizedCaratheodory_iff_re_pos {h : ℂ → ℂ} :
    IsNormalizedCaratheodory h ↔
      DifferentiableOn ℂ h (Metric.ball 0 1) ∧ h 0 = 1 ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (h z).re := by
  refine ⟨fun hh ↦ ?_, fun ⟨hdiff, h0, hpos⟩ ↦ ?_⟩
  · obtain ⟨hdisc, h0⟩ := isNormalizedCaratheodory_iff.mp hh
    exact ⟨(isCaratheodoryOnDisc_iff.mp hdisc).1, h0, fun _ hz ↦ hh.re_pos hz⟩
  · exact isNormalizedCaratheodory_iff.mpr
      ⟨isCaratheodoryOnDisc_iff.mpr ⟨hdiff, fun z hz ↦ (hpos z hz).le⟩, h0⟩

/-- Every function `h` in the normalized Carathéodory class $\mathcal{P}$ satisfies
`‖taylorCoeffZero h k‖ ≤ 2` for every positive index `1 ≤ k`. -/
theorem norm_taylorCoeffZero_le_two_of_isNormalizedCaratheodory {h : ℂ → ℂ}
    (hh : IsNormalizedCaratheodory h) {k : ℕ} (hk : 1 ≤ k) :
    ‖taylorCoeffZero h k‖ ≤ 2 := by
  rw [taylorCoeffZero_def]
  exact hh.norm_iteratedDeriv_zero_div_factorial_le hk

end Caratheodory

/-! ### Classical and $m$-fold Ruscheweyh derivative operators -/

section RuscheweyhOperator

/-- The Gamma-ratio weight $\Omega(\delta, k) = \Gamma(\delta + k) / (\Gamma(k)\Gamma(\delta + 1))$
in the Taylor series of the Ruscheweyh derivative of order $\delta \in \mathbb{N}$. -/
noncomputable def ruscheweyhGammaWeight (δ k : ℕ) : ℂ :=
  Complex.Gamma ((δ : ℂ) + (k : ℂ)) / (Complex.Gamma (k : ℂ) * Complex.Gamma ((δ : ℂ) + 1))

/-- Definitional formula for `ruscheweyhGammaWeight`. -/
theorem ruscheweyhGammaWeight_def (δ k : ℕ) :
    ruscheweyhGammaWeight δ k =
      Complex.Gamma ((δ : ℂ) + (k : ℂ)) /
        (Complex.Gamma (k : ℂ) * Complex.Gamma ((δ : ℂ) + 1)) := by rfl

@[simp, grind =]
theorem ruscheweyhGammaWeight_apply (δ k : ℕ) :
    ruscheweyhGammaWeight δ k =
      Complex.Gamma ((δ : ℂ) + (k : ℂ)) /
        (Complex.Gamma (k : ℂ) * Complex.Gamma ((δ : ℂ) + 1)) := by rfl

/-- For natural numbers `δ` and `k`, the Ruscheweyh Gamma weight at `k + 1` equals the binomial
coefficient `Nat.choose (δ + k) δ`. -/
theorem ruscheweyhGammaWeight_add_one (δ k : ℕ) :
    ruscheweyhGammaWeight δ (k + 1) = (Nat.choose (δ + k) δ : ℂ) := by
  rw [ruscheweyhGammaWeight_apply]
  have h1 : (δ : ℂ) + ((k + 1 : ℕ) : ℂ) = ((δ + k : ℕ) : ℂ) + 1 := by push_cast; ring
  have h2 : ((k + 1 : ℕ) : ℂ) = (k : ℂ) + 1 := by push_cast; ring
  rw [h1, h2, Complex.Gamma_nat_eq_factorial (δ + k), Complex.Gamma_nat_eq_factorial k,
    Complex.Gamma_nat_eq_factorial δ]
  have hk_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hδ_ne : (δ.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero δ)
  rw [div_eq_iff (mul_ne_zero hk_ne hδ_ne)]
  have hchoose : Nat.choose (δ + k) δ * δ.factorial * k.factorial = (δ + k).factorial := by
    simpa [Nat.add_sub_cancel_left] using
      Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right δ k)
  have hcast : ((Nat.choose (δ + k) δ * δ.factorial * k.factorial : ℕ) : ℂ) =
      ((δ + k).factorial : ℂ) := by exact_mod_cast hchoose
  push_cast at hcast
  linear_combination -hcast

private lemma ascPochhammer_eval_nat_add_one_div_factorial (δ n : ℕ) :
    (ascPochhammer ℝ n).eval ((δ : ℝ) + 1) / (n.factorial : ℝ) =
      (Nat.choose (δ + n) δ : ℝ) := by
  have hpoch : (ascPochhammer ℝ n).eval ((δ : ℝ) + 1) * (δ.factorial : ℝ) =
      ((δ + n).factorial : ℝ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ascPochhammer_succ_eval, mul_right_comm, ih,
        show δ + (n + 1) = (δ + n) + 1 by omega, Nat.factorial_succ]
      push_cast
      ring
  have hn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hδ_ne : (δ.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero δ)
  rw [div_eq_iff hn_ne]
  apply mul_right_cancel₀ hδ_ne
  have hchoose : Nat.choose (δ + n) δ * δ.factorial * n.factorial = (δ + n).factorial := by
    simpa [Nat.add_sub_cancel_left] using
      Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right δ n)
  have hcast : ((Nat.choose (δ + n) δ * δ.factorial * n.factorial : ℕ) : ℝ) =
      ((δ + n).factorial : ℝ) := by exact_mod_cast hchoose
  push_cast at hcast
  linarith

/-- Series expansion of the classical Ruscheweyh derivative `ruscheweyhOp ((δ : ℝ) + 1) f` on
`Metric.ball (0 : ℂ) 1` for `f` in the normalized analytic class $\mathcal{A}$. -/
theorem hasSum_ruscheweyhOp_gamma (δ : ℕ) {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun k : ℕ ↦
      ruscheweyhGammaWeight δ (k + 2) * taylorCoeffZero f (k + 2) * z ^ (k + 2))
      (ruscheweyhOp ((δ : ℝ) + 1) f z - z) := by
  have hsum := hasSum_ruscheweyhOp ((δ : ℝ) + 1) hf.differentiableOn hz
  rw [← hasSum_nat_add_iff' 1] at hsum
  simp only [Finset.sum_range_one, zero_add, ascPochhammer_zero, Polynomial.eval_one,
    Nat.factorial_zero, Nat.cast_one, div_one, ofReal_one, taylorCoeffZero_one, hf.deriv_zero,
    one_mul, pow_one] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  rw [show k + 1 + 1 = k + 2 by omega, ascPochhammer_eval_nat_add_one_div_factorial,
    ofReal_natCast, ← ruscheweyhGammaWeight_add_one δ (k + 1)]

/-- The $m$-fold symmetric Ruscheweyh convolution kernel
$K_{m,\delta}(z) = z / (1 - z^m)^{\delta + 1}$. -/
noncomputable def mFoldRuscheweyhKernel (m δ : ℕ) (z : ℂ) : ℂ :=
  z / (1 - z ^ m) ^ (δ + 1)

/-- Definitional formula for `mFoldRuscheweyhKernel`. -/
theorem mFoldRuscheweyhKernel_def (m δ : ℕ) :
    mFoldRuscheweyhKernel m δ = fun z ↦ z / (1 - z ^ m) ^ (δ + 1) := by rfl

@[simp, grind =]
theorem mFoldRuscheweyhKernel_apply (m δ : ℕ) (z : ℂ) :
    mFoldRuscheweyhKernel m δ z = z / (1 - z ^ m) ^ (δ + 1) := by rfl

/-- The $m$-fold Ruscheweyh derivative operator $\mathcal{R}^\delta f = K_{m,\delta} \odot f$
defined by Hadamard convolution with `mFoldRuscheweyhKernel m δ`. -/
noncomputable def mFoldRuscheweyhOp (m δ : ℕ) (f : ℂ → ℂ) : ℂ → ℂ :=
  hadamardProd (mFoldRuscheweyhKernel m δ) f

/-- Definitional formula for `mFoldRuscheweyhOp`. -/
theorem mFoldRuscheweyhOp_def (m δ : ℕ) (f : ℂ → ℂ) :
    mFoldRuscheweyhOp m δ f = hadamardProd (mFoldRuscheweyhKernel m δ) f := by rfl

@[simp, grind =]
theorem mFoldRuscheweyhOp_apply (m δ : ℕ) (f : ℂ → ℂ) (z : ℂ) :
    mFoldRuscheweyhOp m δ f z = hadamardProd (mFoldRuscheweyhKernel m δ) f z := by rfl

private lemma pow_mem_ball_zero_one {m : ℕ} (hm : 1 ≤ m) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : z ^ m ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_pow]
  exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) (by omega)

/-- For `1 ≤ m` and any `δ : ℕ`, `mFoldRuscheweyhKernel m δ` is complex differentiable on
`Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_mFoldRuscheweyhKernel {m : ℕ} (hm : 1 ≤ m) (δ : ℕ) :
    DifferentiableOn ℂ (mFoldRuscheweyhKernel m δ) (Metric.ball 0 1) := by
  rw [mFoldRuscheweyhKernel_def]
  refine differentiableOn_id.div
    (((differentiableOn_const (1 : ℂ)).sub (differentiableOn_id.pow m)).pow (δ + 1)) fun z hz ↦ ?_
  exact pow_ne_zero (δ + 1)
    (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp (pow_mem_ball_zero_one hm hz))).ne_zero

/-- Convergent lacunary binomial power series of `mFoldRuscheweyhKernel m δ` on
`Metric.ball (0 : ℂ) 1` for `1 ≤ m`. -/
theorem hasSum_mFoldRuscheweyhKernel {m : ℕ} (hm : 1 ≤ m) (δ : ℕ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun k : ℕ ↦ (Nat.choose (δ + k) δ : ℂ) * z ^ (m * k + 1))
      (mFoldRuscheweyhKernel m δ z) := by
  have hzm := pow_mem_ball_zero_one hm hz
  have hbin := hasSum_one_sub_cpow_neg ((δ : ℝ) + 1) hzm
  have hpow : (1 - z ^ m) ^ (-(((δ : ℝ) + 1 : ℝ) : ℂ)) = ((1 - z ^ m) ^ (δ + 1))⁻¹ := by
    rw [show (((δ : ℝ) + 1 : ℝ) : ℂ) = ((δ + 1 : ℕ) : ℂ) by push_cast; ring,
      cpow_neg, cpow_natCast]
  rw [hpow] at hbin
  have hmul := hbin.mul_left z
  rw [← div_eq_mul_inv, ← mFoldRuscheweyhKernel_apply] at hmul
  refine hmul.congr_fun fun k ↦ ?_
  rw [ascPochhammer_eval_nat_add_one_div_factorial, ofReal_natCast, ← pow_mul, pow_succ]
  ring

private lemma hasSum_extend_lacunary {φ : ℕ → ℕ} (hφ : Function.Injective φ) {c : ℕ → ℂ}
    {F : ℂ → ℂ} {z : ℂ} (hsum : HasSum (fun k : ℕ ↦ c k * z ^ φ k) (F z)) :
    HasSum (fun n : ℕ ↦ Function.extend φ c 0 n * z ^ n) (F z) := by
  classical
  let g : ℕ → ℂ := fun n ↦ Function.extend φ c 0 n * z ^ n
  have hsupp : ∀ n ∉ Set.range φ, g n = 0 := fun n hn ↦ by
    dsimp only [g]
    rw [Function.extend_apply' _ _ _ hn, Pi.zero_apply, zero_mul]
  exact (hφ.hasSum_iff hsupp).mp (hsum.congr_fun fun k ↦ by
    dsimp only [g, Function.comp_apply]
    rw [hφ.extend_apply])

private lemma mul_add_one_injective {m : ℕ} (hm : 1 ≤ m) :
    Function.Injective (fun k : ℕ ↦ m * k + 1) := by
  intro k₁ k₂ h
  exact Nat.mul_left_cancel hm (Nat.add_right_cancel h)

/-- The `(m * k + 1)`-th Taylor coefficient at `0` of `mFoldRuscheweyhKernel m δ` equals
`Nat.choose (δ + k) δ` for `1 ≤ m`. -/
theorem taylorCoeffZero_mFoldRuscheweyhKernel_mul_add_one {m : ℕ} (hm : 1 ≤ m) (δ k : ℕ) :
    taylorCoeffZero (mFoldRuscheweyhKernel m δ) (m * k + 1) = (Nat.choose (δ + k) δ : ℂ) := by
  classical
  have hinj := mul_add_one_injective hm
  have h := taylorCoeffZero_eq_of_hasSum_on_ball
    (fun _ hz ↦ hasSum_extend_lacunary hinj (hasSum_mFoldRuscheweyhKernel hm δ hz)) (m * k + 1)
  rwa [hinj.extend_apply] at h

/-- Every Taylor coefficient of `mFoldRuscheweyhKernel m δ` outside indices of the form
`m * k + 1` vanishes for `1 ≤ m`. -/
theorem taylorCoeffZero_mFoldRuscheweyhKernel_of_forall_ne {m : ℕ} (hm : 1 ≤ m) (δ : ℕ)
    {n : ℕ} (hn : ∀ k : ℕ, n ≠ m * k + 1) :
    taylorCoeffZero (mFoldRuscheweyhKernel m δ) n = 0 := by
  classical
  have hinj := mul_add_one_injective hm
  have h := taylorCoeffZero_eq_of_hasSum_on_ball
    (fun _ hz ↦ hasSum_extend_lacunary hinj (hasSum_mFoldRuscheweyhKernel hm δ hz)) n
  have hnot : n ∉ Set.range (fun k : ℕ ↦ m * k + 1) := by
    rintro ⟨k, rfl⟩
    exact hn k rfl
  rw [h, Function.extend_apply' _ _ _ hnot, Pi.zero_apply]

/-- For `1 ≤ m` and `f` holomorphic on `Metric.ball (0 : ℂ) 1`, `mFoldRuscheweyhOp m δ f`
is analytic on `Metric.ball (0 : ℂ) 1`. -/
theorem analyticOnNhd_mFoldRuscheweyhOp {m : ℕ} (hm : 1 ≤ m) (δ : ℕ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) :
    AnalyticOnNhd ℂ (mFoldRuscheweyhOp m δ f) (Metric.ball 0 1) := by
  rw [mFoldRuscheweyhOp_def]
  exact analyticOnNhd_hadamardProd (differentiableOn_mFoldRuscheweyhKernel hm δ) hf

/-- For `1 ≤ m` and `f` holomorphic on `Metric.ball (0 : ℂ) 1`, `mFoldRuscheweyhOp m δ f`
is complex differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_mFoldRuscheweyhOp {m : ℕ} (hm : 1 ≤ m) (δ : ℕ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) :
    DifferentiableOn ℂ (mFoldRuscheweyhOp m δ f) (Metric.ball 0 1) :=
  (analyticOnNhd_mFoldRuscheweyhOp hm δ hf).differentiableOn

/-- The `(m * k + 1)`-th Taylor coefficient at `0` of `mFoldRuscheweyhOp m δ f` equals
`(Nat.choose (δ + k) δ : ℂ) * taylorCoeffZero f (m * k + 1)`. -/
theorem taylorCoeffZero_mFoldRuscheweyhOp_mul_add_one {m : ℕ} (hm : 1 ≤ m) (δ : ℕ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (k : ℕ) :
    taylorCoeffZero (mFoldRuscheweyhOp m δ f) (m * k + 1) =
      (Nat.choose (δ + k) δ : ℂ) * taylorCoeffZero f (m * k + 1) := by
  rw [mFoldRuscheweyhOp_def,
    taylorCoeffZero_hadamardProd (differentiableOn_mFoldRuscheweyhKernel hm δ) hf,
    taylorCoeffZero_mFoldRuscheweyhKernel_mul_add_one hm δ k]

/-- Every Taylor coefficient of `mFoldRuscheweyhOp m δ f` outside indices of the form
`m * k + 1` vanishes for `1 ≤ m` and holomorphic `f`. -/
theorem taylorCoeffZero_mFoldRuscheweyhOp_of_forall_ne {m : ℕ} (hm : 1 ≤ m) (δ : ℕ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {n : ℕ} (hn : ∀ k : ℕ, n ≠ m * k + 1) :
    taylorCoeffZero (mFoldRuscheweyhOp m δ f) n = 0 := by
  rw [mFoldRuscheweyhOp_def,
    taylorCoeffZero_hadamardProd (differentiableOn_mFoldRuscheweyhKernel hm δ) hf,
    taylorCoeffZero_mFoldRuscheweyhKernel_of_forall_ne hm δ hn, zero_mul]

/-- Convergent lacunary Taylor series of `mFoldRuscheweyhOp m δ f` on
`Metric.ball (0 : ℂ) 1` for `1 ≤ m` and holomorphic `f`. -/
theorem hasSum_mFoldRuscheweyhOp {m : ℕ} (hm : 1 ≤ m) (δ : ℕ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun k : ℕ ↦
      (Nat.choose (δ + k) δ : ℂ) * taylorCoeffZero f (m * k + 1) * z ^ (m * k + 1))
      (mFoldRuscheweyhOp m δ f z) := by
  have hhad := hasSum_hadamardProd (differentiableOn_mFoldRuscheweyhKernel hm δ) hf hz
  rw [← mFoldRuscheweyhOp_apply] at hhad
  have hinj := mul_add_one_injective hm
  have hsupp : ∀ n ∉ Set.range (fun k : ℕ ↦ m * k + 1),
      taylorCoeffZero (mFoldRuscheweyhKernel m δ) n * taylorCoeffZero f n * z ^ n = 0 := by
    intro n hn
    have hne : ∀ k : ℕ, n ≠ m * k + 1 := fun k hk ↦ hn ⟨k, hk.symm⟩
    rw [taylorCoeffZero_mFoldRuscheweyhKernel_of_forall_ne hm δ hne, zero_mul, zero_mul]
  exact ((hinj.hasSum_iff hsupp).mpr hhad).congr_fun fun k ↦ by
    dsimp only [Function.comp_apply]
    rw [taylorCoeffZero_mFoldRuscheweyhKernel_mul_add_one hm δ k]

/-- For `1 ≤ m`, `mFoldRuscheweyhOp m δ` preserves `Complex.IsNormalizedAnalytic`. -/
theorem isNormalizedAnalytic_mFoldRuscheweyhOp {m : ℕ} (hm : 1 ≤ m) (δ : ℕ) {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) :
    IsNormalizedAnalytic (mFoldRuscheweyhOp m δ f) := by
  rw [isNormalizedAnalytic_iff]
  refine ⟨differentiableOn_mFoldRuscheweyhOp hm δ hf.differentiableOn, ?_, ?_⟩
  · rw [← taylorCoeffZero_zero (mFoldRuscheweyhOp m δ f)]
    exact taylorCoeffZero_mFoldRuscheweyhOp_of_forall_ne hm δ hf.differentiableOn fun k ↦ by omega
  · rw [← taylorCoeffZero_one (mFoldRuscheweyhOp m δ f), show (1 : ℕ) = m * 0 + 1 by simp,
      taylorCoeffZero_mFoldRuscheweyhOp_mul_add_one hm δ hf.differentiableOn 0]
    simp [hf.deriv_zero]

/-- For every `δ : ℕ`, `mFoldRuscheweyhOp m δ` preserves
`Complex.IsMFoldSymmetricAnalytic m`. -/
theorem isMFoldSymmetricAnalytic_mFoldRuscheweyhOp {m : ℕ} (δ : ℕ) {f : ℂ → ℂ}
    (hf : IsMFoldSymmetricAnalytic m f) :
    IsMFoldSymmetricAnalytic m (mFoldRuscheweyhOp m δ f) :=
  isMFoldSymmetricAnalytic_iff.mpr
    ⟨hf.one_le, isNormalizedAnalytic_mFoldRuscheweyhOp hf.one_le δ hf.isNormalizedAnalytic,
      fun _ hn ↦ taylorCoeffZero_mFoldRuscheweyhOp_of_forall_ne hf.one_le δ
        hf.isNormalizedAnalytic.differentiableOn hn⟩

/-- Gamma-series expansion of `mFoldRuscheweyhOp m δ f` on `Metric.ball (0 : ℂ) 1` for
`1 ≤ m` and `f` in `Complex.IsNormalizedAnalytic`. -/
theorem hasSum_mFoldRuscheweyhOp_gamma {m : ℕ} (hm : 1 ≤ m) (δ : ℕ) {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun k : ℕ ↦
      (Complex.Gamma ((δ : ℂ) + (k + 1 : ℕ) + 1) /
          (Complex.Gamma ((k + 1 : ℕ) + 1) * Complex.Gamma ((δ : ℂ) + 1))) *
        taylorCoeffZero f (m * (k + 1) + 1) * z ^ (m * (k + 1) + 1))
      (mFoldRuscheweyhOp m δ f z - z) := by
  have hsum := hasSum_mFoldRuscheweyhOp hm δ hf.differentiableOn hz
  rw [← hasSum_nat_add_iff' 1] at hsum
  simp only [Finset.sum_range_one, add_zero, Nat.choose_self, Nat.cast_one, mul_zero, zero_add,
    taylorCoeffZero_one, hf.deriv_zero, mul_one, one_mul, pow_one] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  have hgam : Complex.Gamma ((δ : ℂ) + (k + 1 : ℕ) + 1) /
      (Complex.Gamma ((k + 1 : ℕ) + 1) * Complex.Gamma ((δ : ℂ) + 1)) =
      (Nat.choose (δ + (k + 1)) δ : ℂ) := by
    rw [← ruscheweyhGammaWeight_add_one δ (k + 1), ruscheweyhGammaWeight_apply]
    congr 2 <;> push_cast <;> ring
  rw [hgam]

private lemma mul_mem_ball_of_pow_eq_one {m : ℕ} (hm : 1 ≤ m) {ζ : ℂ} (hζ : ζ ^ m = 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : ζ * z ∈ Metric.ball (0 : ℂ) 1 := by
  have hnorm_pow : ‖ζ‖ ^ m = 1 := by rw [← norm_pow, hζ, norm_one]
  have hnorm : ‖ζ‖ = 1 := by
    rcases lt_trichotomy ‖ζ‖ 1 with hlt | heq | hgt
    · exact absurd hnorm_pow (pow_lt_one₀ (norm_nonneg ζ) hlt (by omega)).ne
    · exact heq
    · have hgt' : 1 < ‖ζ‖ ^ m := one_lt_pow₀ hgt (by omega)
      linarith
  rw [mem_ball_zero_iff, norm_mul, hnorm, one_mul]
  exact mem_ball_zero_iff.mp hz

/-- Rotational equivariance of `mFoldRuscheweyhOp m δ f` on `Metric.ball (0 : ℂ) 1` under
multiplication by any $m$-th root of unity `ζ ^ m = 1`. -/
theorem mFoldRuscheweyhOp_mul_of_pow_eq_one {m : ℕ} (hm : 1 ≤ m) (δ : ℕ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {ζ : ℂ} (hζ : ζ ^ m = 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    mFoldRuscheweyhOp m δ f (ζ * z) = ζ * mFoldRuscheweyhOp m δ f z := by
  have hLHS := hasSum_mFoldRuscheweyhOp hm δ hf (mul_mem_ball_of_pow_eq_one hm hζ hz)
  have hRHS := (hasSum_mFoldRuscheweyhOp hm δ hf hz).mul_left ζ
  refine hLHS.unique (hRHS.congr_fun fun k ↦ ?_)
  rw [mul_pow, pow_succ, pow_mul, hζ, one_pow, one_mul]
  ring

/-- When `δ = 0` and all Taylor coefficients of `f` vanish outside indices `m * k + 1`,
`mFoldRuscheweyhOp m 0 f` agrees with `f` on `Metric.ball (0 : ℂ) 1`. -/
theorem mFoldRuscheweyhOp_zero_eqOn {m : ℕ} (hm : 1 ≤ m) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hgap : ∀ n : ℕ, (∀ k : ℕ, n ≠ m * k + 1) → taylorCoeffZero f n = 0) :
    Set.EqOn (mFoldRuscheweyhOp m 0 f) f (Metric.ball 0 1) := fun z hz ↦ by
  have h1 := hasSum_mFoldRuscheweyhOp hm 0 hf hz
  have h2 := hasSum_taylorCoeffZero_mul_pow hf hz
  have hinj := mul_add_one_injective hm
  have hsupp : ∀ n ∉ Set.range (fun k : ℕ ↦ m * k + 1), taylorCoeffZero f n * z ^ n = 0 := by
    intro n hn
    rw [hgap n (fun k hk ↦ hn ⟨k, hk.symm⟩), zero_mul]
  exact h1.unique (((hinj.hasSum_iff hsupp).mpr h2).congr_fun fun k ↦ by
    dsimp only [Function.comp_apply]
    simp)

/-- For `m = 1`, `mFoldRuscheweyhOp 1 δ f` agrees on `Metric.ball (0 : ℂ) 1` with the
classical Ruscheweyh convolution operator `Complex.ruscheweyhOp ((δ : ℝ) + 1) f`. -/
theorem mFoldRuscheweyhOp_one_eqOn (δ : ℕ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) :
    Set.EqOn (mFoldRuscheweyhOp 1 δ f) (ruscheweyhOp ((δ : ℝ) + 1) f) (Metric.ball 0 1) :=
  fun z hz ↦ by
    have h1 := hasSum_mFoldRuscheweyhOp le_rfl δ hf hz
    have h2 := hasSum_ruscheweyhOp ((δ : ℝ) + 1) hf hz
    exact h1.unique (h2.congr_fun fun k ↦ by
      rw [one_mul, ascPochhammer_eval_nat_add_one_div_factorial, ofReal_natCast])

/-- For `1 ≤ m` and `f₁` holomorphic on `Metric.ball (0 : ℂ) 1`, `mFoldRuscheweyhOp m δ`
is preserved under `Set.EqOn` agreement on `Metric.ball (0 : ℂ) 1`. -/
theorem mFoldRuscheweyhOp_congr {m : ℕ} (hm : 1 ≤ m) (δ : ℕ) {f₁ f₂ : ℂ → ℂ}
    (hf₁ : DifferentiableOn ℂ f₁ (Metric.ball 0 1)) (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    Set.EqOn (mFoldRuscheweyhOp m δ f₁) (mFoldRuscheweyhOp m δ f₂) (Metric.ball 0 1) :=
  fun z hz ↦ by
    have hev := heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))
    exact (hasSum_mFoldRuscheweyhOp hm δ hf₁ hz).unique
      ((hasSum_mFoldRuscheweyhOp hm δ (hf₁.congr heq.symm) hz).congr_fun fun _ ↦ by
        rw [taylorCoeffZero_def, taylorCoeffZero_def, hev.iteratedDeriv_eq])

end RuscheweyhOperator

/-! ### Auxiliary coefficient polynomials $\Phi_1$, $\Psi_1$, and $\Phi_2$ -/

section AuxiliaryPolynomials

/-- The auxiliary polynomial
$\Phi_1(\lambda, \gamma, m) = 1 + 2(\lambda + \gamma)m + \lambda\gamma((2m + 1)^2 + 1)$
governing the $(2m + 1)$-th Taylor coefficient weight. -/
def phiOne (lam gam : ℝ) (m : ℕ) : ℝ :=
  1 + 2 * (lam + gam) * (m : ℝ) + lam * gam * (((2 * m + 1 : ℕ) : ℝ) ^ 2 + 1)

/-- Definitional formula for `phiOne`. -/
theorem phiOne_def (lam gam : ℝ) (m : ℕ) :
    phiOne lam gam m =
      1 + 2 * (lam + gam) * (m : ℝ) + lam * gam * (((2 * m + 1 : ℕ) : ℝ) ^ 2 + 1) := by rfl

@[simp, grind =]
theorem phiOne_apply (lam gam : ℝ) (m : ℕ) :
    phiOne lam gam m =
      1 + 2 * (lam + gam) * (m : ℝ) + lam * gam * (((2 * m + 1 : ℕ) : ℝ) ^ 2 + 1) := by rfl

/-- The linear-factor polynomial
$\Psi_1(\lambda, \gamma, m) = 1 + (\lambda + \gamma)m + \lambda\gamma((m + 1)^2 + 1)$
governing the $(m + 1)$-th Taylor coefficient weight. -/
def psiOne (lam gam : ℝ) (m : ℕ) : ℝ :=
  1 + (lam + gam) * (m : ℝ) + lam * gam * (((m + 1 : ℕ) : ℝ) ^ 2 + 1)

/-- Definitional formula for `psiOne`. -/
theorem psiOne_def (lam gam : ℝ) (m : ℕ) :
    psiOne lam gam m =
      1 + (lam + gam) * (m : ℝ) + lam * gam * (((m + 1 : ℕ) : ℝ) ^ 2 + 1) := by rfl

@[simp, grind =]
theorem psiOne_apply (lam gam : ℝ) (m : ℕ) :
    psiOne lam gam m =
      1 + (lam + gam) * (m : ℝ) + lam * gam * (((m + 1 : ℕ) : ℝ) ^ 2 + 1) := by rfl

/-- The squared auxiliary polynomial $\Phi_2(\lambda, \gamma, m) = \Psi_1(\lambda, \gamma, m)^2$. -/
def phiTwo (lam gam : ℝ) (m : ℕ) : ℝ := (psiOne lam gam m) ^ 2

/-- Definitional formula for `phiTwo`. -/
theorem phiTwo_def (lam gam : ℝ) (m : ℕ) : phiTwo lam gam m = (psiOne lam gam m) ^ 2 := by rfl

@[simp, grind =]
theorem phiTwo_apply (lam gam : ℝ) (m : ℕ) : phiTwo lam gam m = (psiOne lam gam m) ^ 2 := by rfl

/-- Strict positivity of `phiOne` for `0 ≤ lam` and `0 ≤ gam`. -/
theorem phiOne_pos {lam gam : ℝ} (hlam : 0 ≤ lam) (hgam : 0 ≤ gam) (m : ℕ) :
    0 < phiOne lam gam m := by rw [phiOne_apply]; positivity

/-- Strict positivity of `psiOne` for `0 ≤ lam` and `0 ≤ gam`. -/
theorem psiOne_pos {lam gam : ℝ} (hlam : 0 ≤ lam) (hgam : 0 ≤ gam) (m : ℕ) :
    0 < psiOne lam gam m := by rw [psiOne_apply]; positivity

/-- Strict positivity of `phiTwo` for `0 ≤ lam` and `0 ≤ gam`. -/
theorem phiTwo_pos {lam gam : ℝ} (hlam : 0 ≤ lam) (hgam : 0 ≤ gam) (m : ℕ) :
    0 < phiTwo lam gam m := by rw [phiTwo_apply]; exact sq_pos_of_pos (psiOne_pos hlam hgam m)

/-- For `0 ≤ lam` and `0 ≤ gam`, the nonnegative square root of `phiTwo lam gam m` equals
`psiOne lam gam m`. -/
theorem sqrt_phiTwo {lam gam : ℝ} (hlam : 0 ≤ lam) (hgam : 0 ≤ gam) (m : ℕ) :
    Real.sqrt (phiTwo lam gam m) = psiOne lam gam m := by
  rw [phiTwo_apply]; exact Real.sqrt_sq (psiOne_pos hlam hgam m).le

/-- Specialization of `phiOne` at `m = 1`. -/
theorem phiOne_one (lam gam : ℝ) :
    phiOne lam gam 1 = 1 + 2 * (lam + gam + 5 * lam * gam) := by
  rw [phiOne_apply]; push_cast; ring

/-- Specialization of `psiOne` at `m = 1`. -/
theorem psiOne_one (lam gam : ℝ) : psiOne lam gam 1 = 1 + lam + gam + 5 * lam * gam := by
  rw [psiOne_apply]; push_cast; ring

/-- Specialization of `phiTwo` at `m = 1`. -/
theorem phiTwo_one (lam gam : ℝ) : phiTwo lam gam 1 = (1 + lam + gam + 5 * lam * gam) ^ 2 := by
  rw [phiTwo_apply, psiOne_one]

/-- Specialization of `phiOne` at `gam = 0`. -/
theorem phiOne_zero_right (lam : ℝ) (m : ℕ) : phiOne lam 0 m = 1 + 2 * (m : ℝ) * lam := by
  rw [phiOne_apply]; ring

/-- Specialization of `psiOne` at `gam = 0`. -/
theorem psiOne_zero_right (lam : ℝ) (m : ℕ) : psiOne lam 0 m = 1 + (m : ℝ) * lam := by
  rw [psiOne_apply]; ring

/-- Specialization of `phiTwo` at `gam = 0`. -/
theorem phiTwo_zero_right (lam : ℝ) (m : ℕ) : phiTwo lam 0 m = (1 + (m : ℝ) * lam) ^ 2 := by
  rw [phiTwo_apply, psiOne_zero_right]

end AuxiliaryPolynomials

/-! ### Second-order Ruscheweyh differential combination -/

section LinearComb

/-- The normalized second-order differential combination associated to the $m$-fold Ruscheweyh
operator $\mathcal{R}^\delta f$, defined across the origin via `dslope`:
$$1 + \tau^{-1}\bigl[(1-\lambda)(1-\gamma)\,\mathrm{dslope}(\mathcal{R}^\delta f, 0)(z)
  + (\lambda(\gamma+1)+\gamma)(\mathcal{R}^\delta f)'(z)
  + \lambda\gamma\bigl(z(\mathcal{R}^\delta f)''(z) - 2\bigr) - 1\bigr].$$ -/
noncomputable def ruscheweyhLinearComb (m : ℕ) (τ : ℂ) (lam gam : ℝ) (δ : ℕ) (f : ℂ → ℂ)
    (z : ℂ) : ℂ :=
  1 + τ⁻¹ * ((((1 - lam) * (1 - gam) : ℝ) : ℂ) * dslope (mFoldRuscheweyhOp m δ f) 0 z +
    (((lam * (gam + 1) + gam) : ℝ) : ℂ) * deriv (mFoldRuscheweyhOp m δ f) z +
    ((lam * gam : ℝ) : ℂ) * (z * deriv (deriv (mFoldRuscheweyhOp m δ f)) z - 2) - 1)

/-- Definitional formula for `ruscheweyhLinearComb`. -/
theorem ruscheweyhLinearComb_def (m : ℕ) (τ : ℂ) (lam gam : ℝ) (δ : ℕ) (f : ℂ → ℂ) :
    ruscheweyhLinearComb m τ lam gam δ f = fun z ↦
      1 + τ⁻¹ * ((((1 - lam) * (1 - gam) : ℝ) : ℂ) * dslope (mFoldRuscheweyhOp m δ f) 0 z +
        (((lam * (gam + 1) + gam) : ℝ) : ℂ) * deriv (mFoldRuscheweyhOp m δ f) z +
        ((lam * gam : ℝ) : ℂ) * (z * deriv (deriv (mFoldRuscheweyhOp m δ f)) z - 2) - 1) := by
  rfl

@[simp, grind =]
theorem ruscheweyhLinearComb_apply (m : ℕ) (τ : ℂ) (lam gam : ℝ) (δ : ℕ) (f : ℂ → ℂ) (z : ℂ) :
    ruscheweyhLinearComb m τ lam gam δ f z =
      1 + τ⁻¹ * ((((1 - lam) * (1 - gam) : ℝ) : ℂ) * dslope (mFoldRuscheweyhOp m δ f) 0 z +
        (((lam * (gam + 1) + gam) : ℝ) : ℂ) * deriv (mFoldRuscheweyhOp m δ f) z +
        ((lam * gam : ℝ) : ℂ) * (z * deriv (deriv (mFoldRuscheweyhOp m δ f)) z - 2) - 1) := by
  rfl

/-- Away from `0`, `dslope (mFoldRuscheweyhOp m δ f) 0 z` equals the quotient
`mFoldRuscheweyhOp m δ f z / z` for `1 ≤ m` and `f` in `Complex.IsNormalizedAnalytic`. -/
theorem dslope_mFoldRuscheweyhOp_eq_div {m : ℕ} (hm : 1 ≤ m) (δ : ℕ) {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) {z : ℂ} (hz : z ≠ 0) :
    dslope (mFoldRuscheweyhOp m δ f) 0 z = mFoldRuscheweyhOp m δ f z / z :=
  (isNormalizedAnalytic_mFoldRuscheweyhOp hm δ hf).dslope_eq_div hz

/-- For `1 ≤ m` and `f` in `Complex.IsNormalizedAnalytic`, `ruscheweyhLinearComb` is
complex differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_ruscheweyhLinearComb {m : ℕ} (hm : 1 ≤ m) (τ : ℂ) (lam gam : ℝ) (δ : ℕ)
    {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    DifferentiableOn ℂ (ruscheweyhLinearComb m τ lam gam δ f) (Metric.ball 0 1) := by
  have hG := isNormalizedAnalytic_mFoldRuscheweyhOp hm δ hf
  have hd0 := hG.differentiableOn_dslope
  have hd1 := hG.differentiableOn.deriv isOpen_ball
  have hd2 := hd1.deriv isOpen_ball
  rw [ruscheweyhLinearComb_def]
  exact (differentiableOn_const (1 : ℂ)).add <|
    ((((hd0.const_mul _).add (hd1.const_mul _)).add
      (((differentiableOn_id.mul hd2).sub (differentiableOn_const (2 : ℂ))).const_mul _)).sub
      (differentiableOn_const (1 : ℂ))).const_mul _

/-- At the origin `z = 0`, `ruscheweyhLinearComb` evaluates to `1` for `1 ≤ m` and `f` in
`Complex.IsNormalizedAnalytic`. -/
theorem ruscheweyhLinearComb_zero {m : ℕ} (hm : 1 ≤ m) (τ : ℂ) (lam gam : ℝ) (δ : ℕ)
    {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    ruscheweyhLinearComb m τ lam gam δ f 0 = 1 := by
  have hG := isNormalizedAnalytic_mFoldRuscheweyhOp hm δ hf
  rw [ruscheweyhLinearComb_apply, hG.dslope_zero, hG.deriv_zero, zero_mul, zero_sub]
  have hcancel :
      (((1 - lam) * (1 - gam) : ℝ) : ℂ) * 1 + (((lam * (gam + 1) + gam) : ℝ) : ℂ) * 1 +
        ((lam * gam : ℝ) : ℂ) * (-2) - 1 = 0 := by
    push_cast
    ring
  rw [hcancel, mul_zero, add_zero]

private lemma eqOn_dslope_deriv_deriv {g₁ g₂ : ℂ → ℂ} (heq : Set.EqOn g₁ g₂ (Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    dslope g₁ 0 z = dslope g₂ 0 z ∧ deriv g₁ z = deriv g₂ z ∧
      deriv (deriv g₁) z = deriv (deriv g₂) z := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hd1 : Set.EqOn (deriv g₁) (deriv g₂) (Metric.ball 0 1) := fun _ hw ↦
    (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hw)).deriv_eq
  have hdslope : dslope g₁ 0 z = dslope g₂ 0 z := by
    by_cases hz0 : z = 0
    · subst hz0
      rw [dslope_same, dslope_same, hd1 h0]
    · rw [dslope_of_ne _ hz0, dslope_of_ne _ hz0, slope_def_field, slope_def_field,
        heq hz, heq h0]
  exact ⟨hdslope, hd1 hz, (hd1.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq⟩

/-- For `1 ≤ m` and `f₁` holomorphic on `Metric.ball (0 : ℂ) 1`,
`ruscheweyhLinearComb m τ lam gam δ` is preserved under `Set.EqOn` agreement on
`Metric.ball (0 : ℂ) 1`. -/
theorem ruscheweyhLinearComb_congr {m : ℕ} (hm : 1 ≤ m) (τ : ℂ) (lam gam : ℝ) (δ : ℕ)
    {f₁ f₂ : ℂ → ℂ} (hf₁ : DifferentiableOn ℂ f₁ (Metric.ball 0 1))
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    Set.EqOn (ruscheweyhLinearComb m τ lam gam δ f₁)
      (ruscheweyhLinearComb m τ lam gam δ f₂) (Metric.ball 0 1) := fun _ hz ↦ by
  obtain ⟨hd0, hd1, hd2⟩ := eqOn_dslope_deriv_deriv (mFoldRuscheweyhOp_congr hm δ hf₁ heq) hz
  rw [ruscheweyhLinearComb_apply, ruscheweyhLinearComb_apply, hd0, hd1, hd2]

private lemma taylorCoeffZero_add_on_ball {f₁ f₂ : ℂ → ℂ}
    (hf₁ : DifferentiableOn ℂ f₁ (Metric.ball 0 1))
    (hf₂ : DifferentiableOn ℂ f₂ (Metric.ball 0 1)) (n : ℕ) :
    taylorCoeffZero (fun z ↦ f₁ z + f₂ z) n = taylorCoeffZero f₁ n + taylorCoeffZero f₂ n :=
  taylorCoeffZero_eq_of_hasSum_on_ball
    (a := fun k ↦ taylorCoeffZero f₁ k + taylorCoeffZero f₂ k) (fun _ hz ↦
      ((hasSum_taylorCoeffZero_mul_pow hf₁ hz).add
        (hasSum_taylorCoeffZero_mul_pow hf₂ hz)).congr_fun fun _ ↦ by ring) n

private lemma taylorCoeffZero_sub_on_ball {f₁ f₂ : ℂ → ℂ}
    (hf₁ : DifferentiableOn ℂ f₁ (Metric.ball 0 1))
    (hf₂ : DifferentiableOn ℂ f₂ (Metric.ball 0 1)) (n : ℕ) :
    taylorCoeffZero (fun z ↦ f₁ z - f₂ z) n = taylorCoeffZero f₁ n - taylorCoeffZero f₂ n :=
  taylorCoeffZero_eq_of_hasSum_on_ball
    (a := fun k ↦ taylorCoeffZero f₁ k - taylorCoeffZero f₂ k) (fun _ hz ↦
      ((hasSum_taylorCoeffZero_mul_pow hf₁ hz).sub
        (hasSum_taylorCoeffZero_mul_pow hf₂ hz)).congr_fun fun _ ↦ by ring) n

private lemma taylorCoeffZero_const_mul_on_ball (c : ℂ) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (n : ℕ) :
    taylorCoeffZero (fun z ↦ c * g z) n = c * taylorCoeffZero g n :=
  taylorCoeffZero_eq_of_hasSum_on_ball (a := fun k ↦ c * taylorCoeffZero g k) (fun _ hz ↦
    ((hasSum_taylorCoeffZero_mul_pow hg hz).mul_left c).congr_fun fun _ ↦ by ring) n

private lemma taylorCoeffZero_const_of_ne_zero (c : ℂ) {n : ℕ} (hn : n ≠ 0) :
    taylorCoeffZero (fun _ : ℂ ↦ c) n = 0 := by
  have h := taylorCoeffZero_eq_of_hasSum_on_ball (a := fun k ↦ if k = 0 then c else 0)
    (fun z _ ↦ (hasSum_ite_eq (0 : ℕ) c).congr_fun fun k ↦ by
      by_cases hk : k = 0 <;> simp [hk]) n
  simpa [hn] using h

private lemma taylorCoeffZero_mul_id_succ {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (n : ℕ) :
    taylorCoeffZero (fun z ↦ z * g z) (n + 1) = taylorCoeffZero g n := by
  let a : ℕ → ℂ := fun k ↦ match k with | 0 => 0 | k + 1 => taylorCoeffZero g k
  refine taylorCoeffZero_eq_of_hasSum_on_ball (a := a) (fun z hz ↦ ?_) (n + 1)
  have hs : HasSum (fun k : ℕ ↦ taylorCoeffZero g k * z ^ (k + 1)) (z * g z) :=
    ((hasSum_taylorCoeffZero_mul_pow hg hz).mul_left z).congr_fun fun _ ↦ by rw [pow_succ]; ring
  exact (hasSum_nat_add_iff' (f := fun k ↦ a k * z ^ k) 1).mp (by simpa [a] using hs)

private lemma taylorCoeffZero_deriv_eq (g : ℂ → ℂ) (n : ℕ) :
    taylorCoeffZero (deriv g) n = ((n + 1 : ℕ) : ℂ) * taylorCoeffZero g (n + 1) := by
  rw [taylorCoeffZero_def, taylorCoeffZero_def, ← iteratedDeriv_succ', Nat.factorial_succ,
    Nat.cast_mul]
  field_simp [show ((n + 1 : ℕ) : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)]

private lemma taylorCoeffZero_dslope_of_isNormalizedAnalytic {g : ℂ → ℂ}
    (hg : IsNormalizedAnalytic g) (n : ℕ) :
    taylorCoeffZero (dslope g 0) n = taylorCoeffZero g (n + 1) := by
  have hmul := taylorCoeffZero_mul_id_succ hg.differentiableOn_dslope n
  have heq : (fun z ↦ z * dslope g 0 z) = g := funext fun z ↦ (hg.eq_mul_dslope z).symm
  rw [heq] at hmul
  exact hmul.symm

private lemma taylorCoeffZero_ruscheweyhLinearComb_of_ne_zero {m : ℕ} (hm : 1 ≤ m) (τ : ℂ)
    (lam gam : ℝ) (δ : ℕ) {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) {n : ℕ} (hn : n ≠ 0) :
    taylorCoeffZero (ruscheweyhLinearComb m τ lam gam δ f) n =
      τ⁻¹ * (((1 + (lam + gam) * (n : ℝ) +
          lam * gam * (((n + 1 : ℕ) : ℝ) ^ 2 + 1) : ℝ) : ℂ) *
        taylorCoeffZero (mFoldRuscheweyhOp m δ f) (n + 1)) := by
  set G := mFoldRuscheweyhOp m δ f
  have hG := isNormalizedAnalytic_mFoldRuscheweyhOp hm δ hf
  have hd0 := hG.differentiableOn_dslope
  have hd1 := hG.differentiableOn.deriv isOpen_ball
  have hd2 := hd1.deriv isOpen_ball
  have hzd2 : DifferentiableOn ℂ (fun z ↦ z * deriv (deriv G) z) (Metric.ball 0 1) :=
    differentiableOn_id.mul hd2
  have hzd2_sub : DifferentiableOn ℂ (fun z ↦ z * deriv (deriv G) z - 2) (Metric.ball 0 1) :=
    hzd2.sub (differentiableOn_const (2 : ℂ))
  have hpart12 : DifferentiableOn ℂ (fun z ↦
      (((1 - lam) * (1 - gam) : ℝ) : ℂ) * dslope G 0 z +
        (((lam * (gam + 1) + gam) : ℝ) : ℂ) * deriv G z) (Metric.ball 0 1) :=
    (hd0.const_mul _).add (hd1.const_mul _)
  have hpart123 : DifferentiableOn ℂ (fun z ↦
      ((((1 - lam) * (1 - gam) : ℝ) : ℂ) * dslope G 0 z +
        (((lam * (gam + 1) + gam) : ℝ) : ℂ) * deriv G z) +
        ((lam * gam : ℝ) : ℂ) * (z * deriv (deriv G) z - 2)) (Metric.ball 0 1) :=
    hpart12.add (hzd2_sub.const_mul _)
  have hinner : DifferentiableOn ℂ (fun z ↦
      ((((1 - lam) * (1 - gam) : ℝ) : ℂ) * dslope G 0 z +
        (((lam * (gam + 1) + gam) : ℝ) : ℂ) * deriv G z +
        ((lam * gam : ℝ) : ℂ) * (z * deriv (deriv G) z - 2)) - 1) (Metric.ball 0 1) :=
    hpart123.sub (differentiableOn_const (1 : ℂ))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [ruscheweyhLinearComb_def,
    taylorCoeffZero_add_on_ball (differentiableOn_const (1 : ℂ)) (hinner.const_mul _) (k + 1),
    taylorCoeffZero_const_of_ne_zero 1 hn, zero_add,
    taylorCoeffZero_const_mul_on_ball τ⁻¹ hinner (k + 1),
    taylorCoeffZero_sub_on_ball hpart123 (differentiableOn_const (1 : ℂ)) (k + 1),
    taylorCoeffZero_const_of_ne_zero 1 hn, sub_zero,
    taylorCoeffZero_add_on_ball hpart12 (hzd2_sub.const_mul _) (k + 1),
    taylorCoeffZero_add_on_ball (hd0.const_mul _) (hd1.const_mul _) (k + 1),
    taylorCoeffZero_const_mul_on_ball _ hd0 (k + 1),
    taylorCoeffZero_const_mul_on_ball _ hd1 (k + 1),
    taylorCoeffZero_const_mul_on_ball _ hzd2_sub (k + 1),
    taylorCoeffZero_sub_on_ball hzd2 (differentiableOn_const (2 : ℂ)) (k + 1),
    taylorCoeffZero_const_of_ne_zero 2 hn, sub_zero,
    taylorCoeffZero_dslope_of_isNormalizedAnalytic hG (k + 1),
    taylorCoeffZero_deriv_eq G (k + 1),
    taylorCoeffZero_mul_id_succ hd2 k,
    taylorCoeffZero_deriv_eq (deriv G) k,
    taylorCoeffZero_deriv_eq G (k + 1)]
  push_cast
  ring

/-- Every Taylor coefficient of `ruscheweyhLinearComb` at an index `n` not divisible by `m`
vanishes for `1 ≤ m` and `f` in `Complex.IsNormalizedAnalytic`. -/
theorem taylorCoeffZero_ruscheweyhLinearComb_of_not_dvd {m : ℕ} (hm : 1 ≤ m) (τ : ℂ)
    (lam gam : ℝ) (δ : ℕ) {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) {n : ℕ} (hn : ¬ (m ∣ n)) :
    taylorCoeffZero (ruscheweyhLinearComb m τ lam gam δ f) n = 0 := by
  have hn0 : n ≠ 0 := fun h0 ↦ hn (h0 ▸ dvd_zero m)
  rw [taylorCoeffZero_ruscheweyhLinearComb_of_ne_zero hm τ lam gam δ hf hn0,
    taylorCoeffZero_mFoldRuscheweyhOp_of_forall_ne hm δ hf.differentiableOn, mul_zero, mul_zero]
  intro k hk
  exact hn ⟨k, Nat.add_right_cancel hk⟩

/-- Convergent $m$-fold power series expansion of `ruscheweyhLinearComb` on
`Metric.ball (0 : ℂ) 1` for `1 ≤ m` and `f` in `Complex.IsNormalizedAnalytic`. -/
private lemma hasSum_ruscheweyhLinearComb_mul_pow {m : ℕ} (hm : 1 ≤ m) (τ : ℂ) (lam gam : ℝ)
    (δ : ℕ) {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun k : ℕ ↦
      taylorCoeffZero (ruscheweyhLinearComb m τ lam gam δ f) (m * k) * z ^ (m * k))
      (ruscheweyhLinearComb m τ lam gam δ f z) := by
  have hsum := hasSum_taylorCoeffZero_mul_pow
    (differentiableOn_ruscheweyhLinearComb hm τ lam gam δ hf) hz
  have hinj : Function.Injective (fun k : ℕ ↦ m * k) := fun _ _ h ↦ Nat.mul_left_cancel hm h
  have hsupp : ∀ n ∉ Set.range (fun k : ℕ ↦ m * k),
      taylorCoeffZero (ruscheweyhLinearComb m τ lam gam δ f) n * z ^ n = 0 := by
    intro n hn
    have hndvd : ¬ (m ∣ n) := fun ⟨k, hk⟩ ↦ hn ⟨k, hk.symm⟩
    rw [taylorCoeffZero_ruscheweyhLinearComb_of_not_dvd hm τ lam gam δ hf hndvd, zero_mul]
  exact (hinj.hasSum_iff hsupp).mpr hsum

/-- Rotational invariance of `ruscheweyhLinearComb` on `Metric.ball (0 : ℂ) 1` under
multiplication by any $m$-th root of unity `ζ ^ m = 1`. -/
theorem ruscheweyhLinearComb_mul_of_pow_eq_one {m : ℕ} (hm : 1 ≤ m) (τ : ℂ) (lam gam : ℝ)
    (δ : ℕ) {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) {ζ : ℂ} (hζ : ζ ^ m = 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ruscheweyhLinearComb m τ lam gam δ f (ζ * z) =
      ruscheweyhLinearComb m τ lam gam δ f z := by
  have hLHS := hasSum_ruscheweyhLinearComb_mul_pow hm τ lam gam δ hf
    (mul_mem_ball_of_pow_eq_one hm hζ hz)
  have hRHS := hasSum_ruscheweyhLinearComb_mul_pow hm τ lam gam δ hf hz
  refine hLHS.unique (hRHS.congr_fun fun k ↦ ?_)
  rw [mul_pow, pow_mul ζ, hζ, one_pow, one_mul]

/-- The $m$-th Taylor coefficient at `0` of `ruscheweyhLinearComb` equals
`((psiOne lam gam m : ℂ) * ((δ + 1 : ℕ) : ℂ) / τ) * taylorCoeffZero f (m + 1)`. -/
theorem taylorCoeffZero_ruscheweyhLinearComb_self {m : ℕ} (hm : 1 ≤ m) (τ : ℂ) (lam gam : ℝ)
    (δ : ℕ) {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    taylorCoeffZero (ruscheweyhLinearComb m τ lam gam δ f) m =
      ((psiOne lam gam m : ℂ) * ((δ + 1 : ℕ) : ℂ) / τ) * taylorCoeffZero f (m + 1) := by
  rw [taylorCoeffZero_ruscheweyhLinearComb_of_ne_zero hm τ lam gam δ hf (by omega),
    show m + 1 = m * 1 + 1 by simp,
    taylorCoeffZero_mFoldRuscheweyhOp_mul_add_one hm δ hf.differentiableOn 1,
    Nat.choose_succ_self_right δ, mul_one m, ← psiOne_apply, div_eq_mul_inv]
  ring

private lemma two_mul_choose_add_two (δ : ℕ) :
    2 * Nat.choose (δ + 2) δ = (δ + 1) * (δ + 2) := by
  induction δ with
  | zero => simp
  | succ δ ih =>
    rw [show δ + 1 + 2 = (δ + 2) + 1 by omega, Nat.choose_succ_succ, Nat.choose_succ_self_right,
      mul_add, ih]
    ring

/-- The `(2 * m)`-th Taylor coefficient at `0` of `ruscheweyhLinearComb` equals
`((phiOne lam gam m : ℂ) * ((δ + 1 : ℕ) : ℂ) * ((δ + 2 : ℕ) : ℂ) / (2 * τ)) *
taylorCoeffZero f (2 * m + 1)`. -/
theorem taylorCoeffZero_ruscheweyhLinearComb_two_mul {m : ℕ} (hm : 1 ≤ m) (τ : ℂ) (lam gam : ℝ)
    (δ : ℕ) {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    taylorCoeffZero (ruscheweyhLinearComb m τ lam gam δ f) (2 * m) =
      ((phiOne lam gam m : ℂ) * ((δ + 1 : ℕ) : ℂ) * ((δ + 2 : ℕ) : ℂ) / (2 * τ)) *
        taylorCoeffZero f (2 * m + 1) := by
  rw [taylorCoeffZero_ruscheweyhLinearComb_of_ne_zero hm τ lam gam δ hf (by omega),
    show 2 * m + 1 = m * 2 + 1 by ring,
    taylorCoeffZero_mFoldRuscheweyhOp_mul_add_one hm δ hf.differentiableOn 2,
    show m * 2 + 1 = 2 * m + 1 by ring]
  have hphi : (1 + (lam + gam) * ((2 * m : ℕ) : ℝ) +
      lam * gam * (((2 * m + 1 : ℕ) : ℝ) ^ 2 + 1) : ℝ) = phiOne lam gam m := by
    rw [phiOne_apply]
    push_cast
    ring
  have hch : (Nat.choose (δ + 2) δ : ℂ) = ((δ + 1 : ℕ) : ℂ) * ((δ + 2 : ℕ) : ℂ) / 2 := by
    rw [eq_div_iff two_ne_zero]
    have h := two_mul_choose_add_two δ
    have hcast : ((2 * Nat.choose (δ + 2) δ : ℕ) : ℂ) = (((δ + 1) * (δ + 2) : ℕ) : ℂ) := by
      exact_mod_cast h
    push_cast at hcast ⊢
    linear_combination hcast
  rw [hphi, hch, div_eq_mul_inv _ (2 * τ), mul_inv_rev, div_eq_mul_inv]
  ring

/-- When `1 ≤ m`, `δ = 0`, `f` is in `Complex.IsNormalizedAnalytic`, and all Taylor coefficients
of `f` vanish outside indices `m * k + 1`, `ruscheweyhLinearComb m τ lam gam 0 f` agrees
on `Metric.ball (0 : ℂ) 1` with the second-order combination
`1 + τ⁻¹ * ((1 - lam) * (1 - gam) * dslope f 0 z + (lam * (gam + 1) + gam) * deriv f z +
lam * gam * (z * deriv (deriv f) z - 2) - 1)`. -/
theorem ruscheweyhLinearComb_zero_eqOn {m : ℕ} (hm : 1 ≤ m) (τ : ℂ) (lam gam : ℝ) {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f)
    (hgap : ∀ n : ℕ, (∀ k : ℕ, n ≠ m * k + 1) → taylorCoeffZero f n = 0) :
    Set.EqOn (ruscheweyhLinearComb m τ lam gam 0 f)
      (fun z ↦ 1 + τ⁻¹ * ((((1 - lam) * (1 - gam) : ℝ) : ℂ) * dslope f 0 z +
        (((lam * (gam + 1) + gam) : ℝ) : ℂ) * deriv f z +
        ((lam * gam : ℝ) : ℂ) * (z * deriv (deriv f) z - 2) - 1))
      (Metric.ball 0 1) := fun _ hz ↦ by
  obtain ⟨hd0, hd1, hd2⟩ :=
    eqOn_dslope_deriv_deriv (mFoldRuscheweyhOp_zero_eqOn hm hf.differentiableOn hgap) hz
  rw [ruscheweyhLinearComb_apply, hd0, hd1, hd2]

/-- For `δ = 0`, `gam = 0`, and an $m$-fold symmetric normalized analytic function `f`,
`ruscheweyhLinearComb m τ lam 0 0 f` reduces on `Metric.ball (0 : ℂ) 1` to the first-order
combination `1 + τ⁻¹ * ((1 - lam) * dslope f 0 z + lam * deriv f z - 1)`. -/
theorem ruscheweyhLinearComb_zero_zero_eqOn {m : ℕ} (hm : 1 ≤ m) (τ : ℂ) (lam : ℝ) {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f)
    (hgap : ∀ n : ℕ, (∀ k : ℕ, n ≠ m * k + 1) → taylorCoeffZero f n = 0) :
    Set.EqOn (ruscheweyhLinearComb m τ lam 0 0 f)
      (fun z ↦ 1 + τ⁻¹ * (((1 - lam : ℝ) : ℂ) * dslope f 0 z + (lam : ℂ) * deriv f z - 1))
      (Metric.ball 0 1) := fun z hz ↦ by
  rw [ruscheweyhLinearComb_zero_eqOn hm τ lam 0 hf hgap hz]
  push_cast
  ring

/-- For `δ = 0`, `gam = 0`, `lam = 1`, `τ = 1`, and an $m$-fold symmetric normalized analytic
function `f`, `ruscheweyhLinearComb m 1 1 0 0 f` reduces on `Metric.ball (0 : ℂ) 1` to
`deriv f`. -/
theorem ruscheweyhLinearComb_one_one_zero_zero_eqOn {m : ℕ} (hm : 1 ≤ m) {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f)
    (hgap : ∀ n : ℕ, (∀ k : ℕ, n ≠ m * k + 1) → taylorCoeffZero f n = 0) :
    Set.EqOn (ruscheweyhLinearComb m 1 1 0 0 f) (deriv f) (Metric.ball 0 1) := fun z hz ↦ by
  rw [ruscheweyhLinearComb_zero_zero_eqOn hm 1 1 hf hgap hz]
  push_cast
  ring

/-- Evaluated on the identity function `id`, `ruscheweyhLinearComb` is identically `1` on
`Metric.ball (0 : ℂ) 1` for `1 ≤ m`. -/
theorem ruscheweyhLinearComb_id {m : ℕ} (hm : 1 ≤ m) (τ : ℂ) (lam gam : ℝ) (δ : ℕ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ruscheweyhLinearComb m τ lam gam δ id z = 1 := by
  have hid_coeff : ∀ k : ℕ, 1 ≤ k → taylorCoeffZero id (m * k + 1) = 0 := fun k hk ↦ by
    have h := taylorCoeffZero_eq_of_hasSum_on_ball (f := id)
      (a := fun n ↦ if n = 1 then (1 : ℂ) else 0)
      (fun w _ ↦ (hasSum_ite_eq (1 : ℕ) w).congr_fun fun n ↦ by
        by_cases hn : n = 1 <;> simp [hn]) (m * k + 1)
    have hne : m * k + 1 ≠ 1 := by have := Nat.mul_le_mul hm hk; omega
    rw [h, ite_eq_right hne]
  have hsum := hasSum_ruscheweyhLinearComb_mul_pow hm τ lam gam δ isNormalizedAnalytic_id hz
  have h0 : taylorCoeffZero (ruscheweyhLinearComb m τ lam gam δ id) (m * 0) * z ^ (m * 0) = 1 := by
    rw [mul_zero, pow_zero, mul_one, taylorCoeffZero_zero,
      ruscheweyhLinearComb_zero hm τ lam gam δ isNormalizedAnalytic_id]
  refine hsum.unique (h0 ▸ hasSum_single 0 fun k hk ↦ ?_)
  rw [taylorCoeffZero_ruscheweyhLinearComb_of_ne_zero hm τ lam gam δ isNormalizedAnalytic_id
      (Nat.mul_ne_zero (by omega) hk),
    taylorCoeffZero_mFoldRuscheweyhOp_mul_add_one hm δ differentiableOn_id k,
    hid_coeff k (Nat.one_le_iff_ne_zero.mpr hk), mul_zero, mul_zero, mul_zero, zero_mul]

private lemma add_one_sq_le_four_pow (j : ℕ) : (j + 1) ^ 2 ≤ 4 ^ (j + 1) := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    have hstep : (j + 1 + 1) ^ 2 ≤ 4 * (j + 1) ^ 2 := by
      calc (j + 1 + 1) ^ 2 = j * j + 4 * j + 4 := by ring
        _ ≤ 4 * (j * j) + 8 * j + 4 := by omega
        _ = 4 * (j + 1) ^ 2 := by ring
    exact hstep.trans ((Nat.mul_le_mul_left 4 ih).trans_eq (by ring))

private lemma abs_weight_mul_choose_le (m : ℕ) (lam gam : ℝ) (δ j : ℕ) :
    |1 + (lam + gam) * ((m * j : ℕ) : ℝ) +
        lam * gam * (((m * j + 1 : ℕ) : ℝ) ^ 2 + 1)| * (Nat.choose (δ + j) δ : ℝ) ≤
      (4 * (1 + (|lam| + |gam|) * (m : ℝ) + 2 * |lam| * |gam| * ((m : ℝ) + 1) ^ 2) *
        (2 ^ δ : ℝ)) * (8 : ℝ) ^ j := by
  set C₀ : ℝ := 1 + (|lam| + |gam|) * (m : ℝ) + 2 * |lam| * |gam| * ((m : ℝ) + 1) ^ 2
  have hmj_le : ((m * j : ℕ) : ℝ) ≤ (m : ℝ) * ((j : ℝ) + 1) ^ 2 := by
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left
      (by nlinarith [sq_nonneg (j : ℝ), Nat.cast_nonneg (α := ℝ) j]) (Nat.cast_nonneg m)
  have hmj1_le : ((m * j + 1 : ℕ) : ℝ) ≤ ((m : ℝ) + 1) * ((j : ℝ) + 1) := by
    push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) j]
  have hsq_le : ((m * j + 1 : ℕ) : ℝ) ^ 2 + 1 ≤ 2 * ((m : ℝ) + 1) ^ 2 * ((j : ℝ) + 1) ^ 2 := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hmj1_le 2
    have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    nlinarith
  have hw_le : |1 + (lam + gam) * ((m * j : ℕ) : ℝ) +
      lam * gam * (((m * j + 1 : ℕ) : ℝ) ^ 2 + 1)| ≤ C₀ * ((j : ℝ) + 1) ^ 2 := by
    have htri1 := abs_add_le (1 + (lam + gam) * ((m * j : ℕ) : ℝ))
      (lam * gam * (((m * j + 1 : ℕ) : ℝ) ^ 2 + 1))
    have htri2 := abs_add_le (1 : ℝ) ((lam + gam) * ((m * j : ℕ) : ℝ))
    have htri3 := abs_add_le lam gam
    rw [abs_mul (lam * gam), abs_mul lam gam,
      abs_of_pos (by positivity : (0 : ℝ) < ((m * j + 1 : ℕ) : ℝ) ^ 2 + 1)] at htri1
    rw [abs_one, abs_mul (lam + gam),
      abs_of_nonneg (a := ((m * j : ℕ) : ℝ)) (Nat.cast_nonneg (m * j))] at htri2
    have hj1_sq : (1 : ℝ) ≤ ((j : ℝ) + 1) ^ 2 := by
      nlinarith [sq_nonneg (j : ℝ), Nat.cast_nonneg (α := ℝ) j]
    have hterm2 : |lam + gam| * ((m * j : ℕ) : ℝ) ≤
        (|lam| + |gam|) * (m : ℝ) * ((j : ℝ) + 1) ^ 2 :=
      (mul_le_mul_of_nonneg_right htri3 (Nat.cast_nonneg _)).trans
        ((mul_le_mul_of_nonneg_left hmj_le (by positivity)).trans_eq (by ring))
    have hterm3 : |lam| * |gam| * (((m * j + 1 : ℕ) : ℝ) ^ 2 + 1) ≤
        2 * |lam| * |gam| * ((m : ℝ) + 1) ^ 2 * ((j : ℝ) + 1) ^ 2 :=
      (mul_le_mul_of_nonneg_left hsq_le (by positivity)).trans_eq (by ring)
    dsimp only [C₀]; linarith
  have hj_pow : ((j : ℝ) + 1) ^ 2 ≤ 4 * (4 : ℝ) ^ j := by
    have hnat : (((j + 1) ^ 2 : ℕ) : ℝ) ≤ ((4 ^ (j + 1) : ℕ) : ℝ) := by
      exact_mod_cast add_one_sq_le_four_pow j
    push_cast at hnat; linarith [show (4 : ℝ) ^ (j + 1) = 4 * (4 : ℝ) ^ j by ring]
  have hch_pow : (Nat.choose (δ + j) δ : ℝ) ≤ (2 ^ δ : ℝ) * (2 : ℝ) ^ j := by
    have hnat : (Nat.choose (δ + j) δ : ℝ) ≤ ((2 ^ (δ + j) : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_le_two_pow (δ + j) δ
    push_cast at hnat
    linarith [show (2 : ℝ) ^ (δ + j) = (2 ^ δ : ℝ) * (2 : ℝ) ^ j by rw [pow_add]]
  calc |1 + (lam + gam) * ((m * j : ℕ) : ℝ) +
          lam * gam * (((m * j + 1 : ℕ) : ℝ) ^ 2 + 1)| * (Nat.choose (δ + j) δ : ℝ)
      ≤ (C₀ * (4 * (4 : ℝ) ^ j)) * ((2 ^ δ : ℝ) * (2 : ℝ) ^ j) :=
        mul_le_mul (hw_le.trans (mul_le_mul_of_nonneg_left hj_pow (by positivity))) hch_pow
          (Nat.cast_nonneg _) (by positivity)
    _ = (4 * C₀ * (2 ^ δ : ℝ)) * (8 : ℝ) ^ j := by
        rw [show (8 : ℝ) ^ j = (4 : ℝ) ^ j * (2 : ℝ) ^ j by rw [← mul_pow]; norm_num]; ring

/-- Uniform small-radius perturbation bound for `ruscheweyhLinearComb` on
`Metric.ball (0 : ℂ) 1`: given `1 ≤ m`, `τ ≠ 0`, and `0 < ε`, there exists `r₀ ∈ (0, 1)` such that
every normalized analytic function `f` satisfying `‖taylorCoeffZero f (m * k + 1)‖ ≤ r ^ k` for
`1 ≤ k` with `r ∈ [0, r₀]` satisfies `‖ruscheweyhLinearComb m τ lam gam δ f z - 1‖ < ε` throughout
`Metric.ball (0 : ℂ) 1`. -/
theorem exists_norm_ruscheweyhLinearComb_sub_one_lt {m : ℕ} (hm : 1 ≤ m) {τ : ℂ} (hτ : τ ≠ 0)
    (lam gam : ℝ) (δ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ r ∈ Set.Icc (0 : ℝ) r₀, ∀ f : ℂ → ℂ,
      IsNormalizedAnalytic f →
      (∀ k : ℕ, 1 ≤ k → ‖taylorCoeffZero f (m * k + 1)‖ ≤ r ^ k) →
      ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖ruscheweyhLinearComb m τ lam gam δ f z - 1‖ < ε := by
  have hτ_pos : 0 < ‖τ‖ := norm_pos_iff.mpr hτ
  let C₀ : ℝ := 1 + (|lam| + |gam|) * (m : ℝ) + 2 * |lam| * |gam| * ((m : ℝ) + 1) ^ 2
  have hC0_pos : 0 < C₀ := by positivity
  let M : ℝ := 4 * C₀ * (2 ^ δ : ℝ) * ‖τ‖⁻¹
  have hM_pos : 0 < M := by positivity
  let r₀ : ℝ := min (1 / 16) (ε / (32 * M))
  refine ⟨r₀, ⟨lt_min (by norm_num) (div_pos hε (by positivity)),
    (min_le_left _ _).trans_lt (by norm_num)⟩, fun r hr f hf hcoeff z hz ↦ ?_⟩
  have hr_nonneg : 0 ≤ r := hr.1
  have hr_le_16 : r ≤ 1 / 16 := hr.2.trans (min_le_left _ _)
  have hr_le_ε : r ≤ ε / (32 * M) := hr.2.trans (min_le_right _ _)
  have hsum := hasSum_ruscheweyhLinearComb_mul_pow hm τ lam gam δ hf hz
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, mul_zero, pow_zero, mul_one,
    taylorCoeffZero_zero, ruscheweyhLinearComb_zero hm τ lam gam δ hf] at hsum
  let u : ℕ → ℂ := fun k ↦
    taylorCoeffZero (ruscheweyhLinearComb m τ lam gam δ f) (m * (k + 1)) * z ^ (m * (k + 1))
  let v : ℕ → ℝ := fun k ↦ M * (8 * r) * (8 * r) ^ k
  have hv_sum : HasSum v (M * (8 * r) / (1 - 8 * r)) := by
    simpa [v, div_eq_mul_inv] using
      (hasSum_geometric_of_lt_one (by linarith) (by linarith)).mul_left (M * (8 * r))
  have hu_le : ∀ k : ℕ, ‖u k‖ ≤ v k := fun k ↦ by
    set j := k + 1
    have hj1 : 1 ≤ j := Nat.succ_le_succ (Nat.zero_le k)
    have hmj_ne : m * j ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
    have hz_pow : ‖z ^ (m * j)‖ ≤ 1 :=
      (norm_pow z (m * j)).trans_le (pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le)
    dsimp only [u]
    rw [show m * (k + 1) = m * j from rfl,
      taylorCoeffZero_ruscheweyhLinearComb_of_ne_zero hm τ lam gam δ hf hmj_ne,
      taylorCoeffZero_mFoldRuscheweyhOp_mul_add_one hm δ hf.differentiableOn j,
      norm_mul, norm_mul, norm_inv, norm_mul, norm_mul, norm_real, Real.norm_eq_abs, norm_natCast]
    have hmid : |1 + (lam + gam) * ((m * j : ℕ) : ℝ) +
            lam * gam * (((m * j + 1 : ℕ) : ℝ) ^ 2 + 1)| *
          ((Nat.choose (δ + j) δ : ℝ) * ‖taylorCoeffZero f (m * j + 1)‖) ≤
        ((4 * C₀ * (2 ^ δ : ℝ)) * (8 : ℝ) ^ j) * r ^ j := by
      rw [← mul_assoc]
      exact mul_le_mul (abs_weight_mul_choose_le m lam gam δ j) (hcoeff j hj1)
        (norm_nonneg _) (by positivity)
    calc ‖τ‖⁻¹ * (|1 + (lam + gam) * ((m * j : ℕ) : ℝ) +
            lam * gam * (((m * j + 1 : ℕ) : ℝ) ^ 2 + 1)| *
          ((Nat.choose (δ + j) δ : ℝ) * ‖taylorCoeffZero f (m * j + 1)‖)) * ‖z ^ (m * j)‖
        ≤ (‖τ‖⁻¹ * (((4 * C₀ * (2 ^ δ : ℝ)) * (8 : ℝ) ^ j) * r ^ j)) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hmid (inv_nonneg.mpr (norm_nonneg τ))) hz_pow
            (norm_nonneg _) (by positivity)
      _ = v k := by
          dsimp only [v, M, j]
          rw [mul_pow, pow_succ (8 : ℝ) k, pow_succ r k]; ring
  have hu_norm_sum : Summable (fun k : ℕ ↦ ‖u k‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hu_le hv_sum.summable
  have htsum_le : ‖ruscheweyhLinearComb m τ lam gam δ f z - 1‖ ≤ M * (8 * r) / (1 - 8 * r) := by
    rw [← hsum.tsum_eq]
    exact (norm_tsum_le_tsum_norm hu_norm_sum).trans
      ((Summable.tsum_le_tsum hu_le hu_norm_sum hv_sum.summable).trans_eq hv_sum.tsum_eq)
  have hdiv_le : M * (8 * r) / (1 - 8 * r) ≤ 16 * M * r := by
    rw [div_le_iff₀ (by linarith)]
    exact (show M * (8 * r) = (16 * M * r) * (1 / 2) by ring).trans_le
      (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by positivity) hr_nonneg))
  have h16_le : 16 * M * r ≤ ε / 2 :=
    (mul_le_mul_of_nonneg_left hr_le_ε (by positivity)).trans_eq (by field_simp [hM_pos.ne']; ring)
  linarith

end LinearComb
end Papers.arxiv_2304_11571
