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

public import Papers.arxiv_2312_01190.GenFun
public import Papers.arxiv_2312_01190.BesselBound
public import Papers.arxiv_2312_01190.PartAEstimates
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Part (b) Outer Integral Bound, Inner Factorization, and Quadratic Taylor Expansion

This module develops the outer-region integral estimate, inner-disk angle control, exact
Laplace factorization, and quadratic saddle-point prefactor expansion for Part (b) of Theorem
`\ref{thmStar}` in Bóna–Costin–Pittel (`arXiv:2312.01190`, Section 2.2) under standard Lean
axioms.

## Main declarations

* `dCutB`, `rCut`, `z1Ang`, `z2Ang`, `XSqrt`, `ZTerm`, `quadFormB`:
  the Part (b) truncation index $d(k) = \lfloor 2\log k / \log\log k \rfloor$, inner-disk
  radius $r(k, \varepsilon) = k^{-1/2 + \varepsilon}$, angular saddle-point coordinates
  $z_1 = x_1 e^{i\xi_1}$ and $z_2 = x_2 e^{i\xi_2}$, half-angle terms $Z_j(k, \xi_1, \xi_2)$,
  and the positive-definite quadratic form
  $Q_k(\xi_1, \xi_2) = \xi_1^2 + 2\sqrt{x_2}\xi_1\xi_2 + (x_2 + \sqrt{x_2})\xi_2^2$.
* `cpow_half_z1Ang_mul_z2Ang_pow_re`, `norm_H_z1Ang_mul_z2Ang_pow_le`, `prod_norm_H_le_exp_quad`:
  half-angle exponent identity and uniform outer quadratic bound on $\prod_{j < d} |H(\cdot)|$.
* `outer_integral_real_norm_le`, `outer_integral_norm_le`:
  repaired half-angle outer-region bound `\eqref{onestar}`.
* `inner_angle_small`, `cpow_half_z1Ang_mul_z2Ang_pow_eq_ZTerm`,
  `H_z1Ang_mul_z2Ang_pow_eq_GLaplace`:
  inner-disk angle bound and exact factorization `\eqref{3.055}`.
* `prefactorTail_norm_le`, `tendsto_prefactorTail_dCutB`, `prefactorErr`,
  `prefactor_eq_exp_quadFormB_mul`, `prefactorErr_tendsto_zero`:
  truncation error decay and repaired quadratic Taylor expansion `\eqref{3.06}`–`\eqref{3.07}`.

## Source correspondence

* `arXiv:2312.01190`, `main.tex`, Section 2.2:
  * Outer bound `\eqref{onestar}` (repaired half-angle form):
    `prod_norm_H_le_exp_quad`, `outer_integral_real_norm_le`, `outer_integral_norm_le`.
  * Inner factorization `\eqref{3.055}`:
    `inner_angle_small`, `cpow_half_z1Ang_mul_z2Ang_pow_eq_ZTerm`,
    `H_z1Ang_mul_z2Ang_pow_eq_GLaplace`.
  * Prefactor truncation and quadratic expansion `\eqref{3.06}`–`\eqref{3.07}`:
    `prefactorTail_norm_le`, `tendsto_prefactorTail_dCutB`,
    `prefactor_eq_exp_quadFormB_mul`, `prefactorErr_tendsto_zero`.

## Formalization Notes

* Equation `\eqref{onestar}` in `main.tex` omits the half-angle factor from Lemma `\ref{lem1}`;
  it is proved here using the exact `phaseHalfCos` quadratic bound from `PartAEstimates`.
* The quadratic form in `\eqref{3.07}` in `main.tex` is printed with $-2\xi_1\xi_2 x_2^{1/2}$,
  contradicting the preceding expansion on line 494; here `quadFormB` uses the true sign
  $+2\sqrt{x_2}\,\xi_1\xi_2$.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Nat

namespace Papers.arxiv_2312_01190

/-! ### Part (b) truncation index, inner radius, angular points, and quadratic form -/

/-- Part (b) truncation index $d(k) = \lfloor 2\log k / \log\log k \rfloor$. -/
noncomputable def dCutB (k : ℕ) : ℕ :=
  ⌊2 * Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))⌋₊

/-- Definitional formula for `dCutB`. -/
theorem dCutB_def (k : ℕ) :
    dCutB k = ⌊2 * Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))⌋₊ := by rfl

/-- Evaluation of `dCutB` at `k = 0`. -/
@[simp]
theorem dCutB_zero : dCutB 0 = 0 := by simp [dCutB_def]

/-- Evaluation of `dCutB` at `k = 1`. -/
@[simp]
theorem dCutB_one : dCutB 1 = 0 := by simp [dCutB_def]

/-- Floor upper bound for `dCutB` whenever its argument is nonnegative. -/
theorem dCutB_le {k : ℕ}
    (hnn : 0 ≤ 2 * Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))) :
    (dCutB k : ℝ) ≤ 2 * Real.log (k : ℝ) / Real.log (Real.log (k : ℝ)) := by
  rw [dCutB_def]
  exact Nat.floor_le hnn

/-- Floor upper bound for `dCutB` for all `3 ≤ k`. -/
theorem dCutB_le_of_three_le {k : ℕ} (hk : 3 ≤ k) :
    (dCutB k : ℝ) ≤ 2 * Real.log (k : ℝ) / Real.log (Real.log (k : ℝ)) := by
  have hk3 : Real.exp 1 < (k : ℝ) := lt_of_lt_of_le Real.exp_one_lt_three (by exact_mod_cast hk)
  have hlog_gt1 : 1 < Real.log (k : ℝ) := by
    have hlt := Real.log_lt_log (Real.exp_pos 1) hk3
    rwa [Real.log_exp] at hlt
  exact dCutB_le (div_nonneg (by positivity) (Real.log_pos hlog_gt1).le)

private theorem tendsto_log_div_log_log_atTop :
    Tendsto (fun k : ℕ ↦ Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))) atTop atTop := by
  have hlog_nat : Tendsto (fun k : ℕ ↦ Real.log (k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll_nat : Tendsto (fun k : ℕ ↦ Real.log (Real.log (k : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_nat
  have hratio : Tendsto (fun k : ℕ ↦ Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ))
      atTop (nhds 0) :=
    tendsto_log_div_self_atTop.comp hlog_nat
  refine tendsto_atTop.mpr fun M ↦ ?_
  let δ : ℝ := (max M 1)⁻¹
  have hδ : 0 < δ := by positivity
  filter_upwards [hlog_nat.eventually_gt_atTop 1, hll_nat.eventually_gt_atTop 0,
    (tendsto_order.mp hratio).2 δ hδ] with k hk_log hk_ll hk_lt
  have hdiv_pos : 0 < Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ) :=
    div_pos hk_ll (by linarith)
  have hinv := inv_strictAnti₀ hdiv_pos hk_lt
  rw [inv_div] at hinv
  exact (le_trans (le_max_left M 1) (by dsimp [δ]; rw [inv_inv])).trans hinv.le

/-- Divergence `dCutB k → ∞` as `k → ∞`. -/
theorem tendsto_dCutB_atTop : Tendsto dCutB atTop atTop := by
  have h2 :
      Tendsto (fun k : ℕ ↦ 2 * Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))) atTop atTop := by
    simpa only [mul_div_assoc] using tendsto_log_div_log_log_atTop.const_mul_atTop two_pos
  rw [show dCutB = fun k : ℕ ↦ ⌊2 * Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))⌋₊ from
    funext dCutB_def]
  exact tendsto_nat_floor_atTop.comp h2

/-- Eventually `2 ≤ dCutB k` as `k → ∞`. -/
theorem eventually_two_le_dCutB : ∀ᶠ k : ℕ in atTop, 2 ≤ dCutB k :=
  tendsto_dCutB_atTop.eventually_ge_atTop 2

/-- Inner-disk angular radius $r(k, \varepsilon) = k^{-1/2 + \varepsilon}$. -/
noncomputable def rCut (k : ℕ) (ε : ℝ) : ℝ :=
  (k : ℝ) ^ (-(1 / 2 : ℝ) + ε)

/-- Definitional formula for `rCut`. -/
theorem rCut_def (k : ℕ) (ε : ℝ) :
    rCut k ε = (k : ℝ) ^ (-(1 / 2 : ℝ) + ε) := by rfl

/-- Nonnegativity of `rCut k ε`. -/
theorem rCut_nonneg (k : ℕ) (ε : ℝ) : 0 ≤ rCut k ε := by
  rw [rCut_def]
  exact Real.rpow_nonneg (Nat.cast_nonneg k) _

/-- Positivity of `rCut k ε` for `1 ≤ k`. -/
theorem rCut_pos {k : ℕ} (hk : 1 ≤ k) (ε : ℝ) : 0 < rCut k ε := by
  rw [rCut_def]
  exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk) _

/-- Square identity `rCut k ε ^ 2 = k ^ (-1 + 2 * ε)`. -/
theorem rCut_sq (k : ℕ) (ε : ℝ) :
    rCut k ε ^ 2 = (k : ℝ) ^ (-1 + 2 * ε) := by
  rw [rCut_def, ← Real.rpow_natCast ((k : ℝ) ^ (-(1 / 2 : ℝ) + ε)) 2,
    ← Real.rpow_mul (Nat.cast_nonneg k)]
  congr 1
  norm_num
  ring

/-- Angular saddle-point coordinate $z_1(k, \xi_1) = x_1(k) e^{i\xi_1}$. -/
noncomputable def z1Ang (k : ℕ) (ξ₁ : ℝ) : ℂ :=
  (x1Opt k : ℂ) * Complex.exp (Complex.I * (ξ₁ : ℂ))

/-- Definitional formula for `z1Ang`. -/
theorem z1Ang_def (k : ℕ) (ξ₁ : ℝ) :
    z1Ang k ξ₁ = (x1Opt k : ℂ) * Complex.exp (Complex.I * (ξ₁ : ℂ)) := by rfl

/-- Evaluation of `z1Ang` at zero angle. -/
@[simp]
theorem z1Ang_zero_ang (k : ℕ) : z1Ang k 0 = (x1Opt k : ℂ) := by simp [z1Ang_def]

/-- Norm of `z1Ang k ξ₁`. -/
@[simp]
theorem norm_z1Ang (k : ℕ) (ξ₁ : ℝ) : ‖z1Ang k ξ₁‖ = x1Opt k := by
  rw [z1Ang_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg (x1Opt_nonneg k),
    mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Nonvanishing of `z1Ang k ξ₁` for `1 ≤ k`. -/
theorem z1Ang_ne_zero {k : ℕ} (hk : 1 ≤ k) (ξ₁ : ℝ) : z1Ang k ξ₁ ≠ 0 := by
  rw [z1Ang_def]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (x1Opt_pos hk).ne') (Complex.exp_ne_zero _)

/-- Angular saddle-point coordinate $z_2(k, \xi_2) = x_2(k) e^{i\xi_2}$. -/
noncomputable def z2Ang (k : ℕ) (ξ₂ : ℝ) : ℂ :=
  (x2Opt k : ℂ) * Complex.exp (Complex.I * (ξ₂ : ℂ))

/-- Definitional formula for `z2Ang`. -/
theorem z2Ang_def (k : ℕ) (ξ₂ : ℝ) :
    z2Ang k ξ₂ = (x2Opt k : ℂ) * Complex.exp (Complex.I * (ξ₂ : ℂ)) := by rfl

/-- Evaluation of `z2Ang` at zero angle. -/
@[simp]
theorem z2Ang_zero_ang (k : ℕ) : z2Ang k 0 = (x2Opt k : ℂ) := by simp [z2Ang_def]

/-- Norm of `z2Ang k ξ₂`. -/
@[simp]
theorem norm_z2Ang (k : ℕ) (ξ₂ : ℝ) : ‖z2Ang k ξ₂‖ = x2Opt k := by
  rw [z2Ang_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg (x2Opt_nonneg k),
    mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Nonvanishing of `z2Ang k ξ₂` for `2 ≤ k`. -/
theorem z2Ang_ne_zero {k : ℕ} (hk : 2 ≤ k) (ξ₂ : ℝ) : z2Ang k ξ₂ ≠ 0 := by
  rw [z2Ang_def]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (x2Opt_pos hk).ne') (Complex.exp_ne_zero _)

/-- Square root of the `j`-th term magnitude $\sqrt{X_j(k)}$. -/
noncomputable def XSqrt (k j : ℕ) : ℝ :=
  Real.sqrt (XTerm k j)

/-- Definitional formula for `XSqrt`. -/
theorem XSqrt_def (k j : ℕ) : XSqrt k j = Real.sqrt (XTerm k j) := by rfl

/-- Evaluation of `XSqrt` at `k = 0`. -/
@[simp]
theorem XSqrt_zero_left (j : ℕ) : XSqrt 0 j = 0 := by simp [XSqrt_def, XTerm_def]

/-- Evaluation of `XSqrt` at `j = 0`. -/
@[simp]
theorem XSqrt_zero (k : ℕ) : XSqrt k 0 = Real.sqrt (x1Opt k) := by simp [XSqrt_def]

/-- Nonnegativity of `XSqrt k j`. -/
theorem XSqrt_nonneg (k j : ℕ) : 0 ≤ XSqrt k j := by
  rw [XSqrt_def]
  exact Real.sqrt_nonneg _

/-- Positivity of `XSqrt k j` for `2 ≤ k`. -/
theorem XSqrt_pos {k : ℕ} (hk : 2 ≤ k) (j : ℕ) : 0 < XSqrt k j := by
  rw [XSqrt_def]
  exact Real.sqrt_pos.mpr (XTerm_pos hk j)

/-- Square of `XSqrt k j`. -/
theorem XSqrt_sq (k j : ℕ) : XSqrt k j ^ 2 = XTerm k j := by
  rw [XSqrt_def]
  exact Real.sq_sqrt (XTerm_nonneg k j)

/-- Factored form `XSqrt k j = √(x1Opt k) * √(x2Opt k) ^ j / j!`. -/
theorem XSqrt_eq_mul_pow (k j : ℕ) :
    XSqrt k j = Real.sqrt (x1Opt k) * Real.sqrt (x2Opt k) ^ j / (j ! : ℝ) := by
  have hx1 : 0 ≤ x1Opt k := x1Opt_nonneg k
  have hx2 : 0 ≤ x2Opt k := x2Opt_nonneg k
  have hj_nn : (0 : ℝ) ≤ j ! := by positivity
  have hpow_sqrt : Real.sqrt (x2Opt k ^ j) = Real.sqrt (x2Opt k) ^ j := by
    have hsq : Real.sqrt (x2Opt k ^ j) ^ 2 = (Real.sqrt (x2Opt k) ^ j) ^ 2 := by
      rw [Real.sq_sqrt (pow_nonneg hx2 j), ← pow_mul, mul_comm j 2, pow_mul, Real.sq_sqrt hx2]
    exact (sq_eq_sq₀ (Real.sqrt_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) j)).mp hsq
  rw [XSqrt_def, XTerm_def, Real.sqrt_div (by positivity), Real.sqrt_mul hx1,
    Real.sqrt_sq hj_nn, hpow_sqrt]

/-- Series identity $\sum_{j \ge 0} \sqrt{X_j(k)} = k$ for `1 ≤ k`. -/
theorem hasSum_XSqrt {k : ℕ} (hk : 1 ≤ k) : HasSum (fun j : ℕ ↦ XSqrt k j) k := by
  simpa only [XSqrt_def] using hasSum_sqrt_XTerm hk

/-- Sum identity $\sum_{j \ge 0} \sqrt{X_j(k)} = k$ for `1 ≤ k`. -/
theorem tsum_XSqrt {k : ℕ} (hk : 1 ≤ k) : ∑' j : ℕ, XSqrt k j = k := by
  simpa only [XSqrt_def] using tsum_sqrt_XTerm hk

/-- Factorial upper bound `XSqrt k j ≤ k / j!` for `1 ≤ k`. -/
theorem XSqrt_le_div_factorial {k : ℕ} (hk : 1 ≤ k) (j : ℕ) :
    XSqrt k j ≤ (k : ℝ) / (j ! : ℝ) := by
  have hsx1_le : Real.sqrt (x1Opt k) ≤ (k : ℝ) := by
    have hmul := sqrt_x1Opt_mul_exp_sqrt_x2Opt hk
    have hexp_ge : 1 ≤ Real.exp (Real.sqrt (x2Opt k)) := Real.one_le_exp (Real.sqrt_nonneg _)
    nlinarith [Real.sqrt_nonneg (x1Opt k)]
  have hpow_le : Real.sqrt (x2Opt k) ^ j ≤ 1 :=
    pow_le_one₀ (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr (x2Opt_le_one k))
  rw [XSqrt_eq_mul_pow]
  have hnum : Real.sqrt (x1Opt k) * Real.sqrt (x2Opt k) ^ j ≤ (k : ℝ) * 1 :=
    mul_le_mul hsx1_le hpow_le (pow_nonneg (Real.sqrt_nonneg _) j) (Nat.cast_nonneg k)
  rw [mul_one] at hnum
  exact div_le_div_of_nonneg_right hnum (by positivity)

/-- Monotonicity: `j ↦ XSqrt k j` is antitone for `2 ≤ k`. -/
theorem XSqrt_antitone {k : ℕ} (hk : 2 ≤ k) : Antitone (XSqrt k) := by
  refine antitone_nat_of_succ_le fun j ↦ ?_
  have hsx2_le : Real.sqrt (x2Opt k) ≤ 1 :=
    Real.sqrt_le_one.mpr (x2Opt_lt_one (le_trans (by decide : 1 ≤ 2) hk)).le
  have hj1_ge : (1 : ℝ) ≤ (j + 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ j + 1)
  have hfac_eq : ((j + 1)! : ℝ) = (j ! : ℝ) * ((j + 1 : ℕ) : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, mul_comm]
  have hstep : XSqrt k (j + 1) = XSqrt k j * (Real.sqrt (x2Opt k) / ((j + 1 : ℕ) : ℝ)) := by
    rw [XSqrt_eq_mul_pow, XSqrt_eq_mul_pow, pow_succ, hfac_eq]
    ring
  rw [hstep]
  exact mul_le_of_le_one_right (XSqrt_nonneg k j)
    ((div_le_one (by positivity)).mpr (hsx2_le.trans hj1_ge))

/-- Complex half-angle term $Z_j(k, \xi_1, \xi_2) = \sqrt{X_j(k)} e^{i(\xi_1 + j\xi_2)/2}$. -/
noncomputable def ZTerm (k : ℕ) (ξ₁ ξ₂ : ℝ) (j : ℕ) : ℂ :=
  (XSqrt k j : ℂ) * Complex.exp (Complex.I * (((ξ₁ + (j : ℝ) * ξ₂ : ℝ) / 2 : ℝ) : ℂ))

/-- Definitional formula for `ZTerm`. -/
theorem ZTerm_def (k : ℕ) (ξ₁ ξ₂ : ℝ) (j : ℕ) :
    ZTerm k ξ₁ ξ₂ j =
      (XSqrt k j : ℂ) * Complex.exp (Complex.I * (((ξ₁ + (j : ℝ) * ξ₂ : ℝ) / 2 : ℝ) : ℂ)) := by
  rfl

/-- Evaluation of `ZTerm` at zero angles. -/
@[simp]
theorem ZTerm_zero_ang (k j : ℕ) : ZTerm k 0 0 j = (XSqrt k j : ℂ) := by simp [ZTerm_def]

/-- Norm of `ZTerm k ξ₁ ξ₂ j`. -/
@[simp]
theorem norm_ZTerm (k : ℕ) (ξ₁ ξ₂ : ℝ) (j : ℕ) : ‖ZTerm k ξ₁ ξ₂ j‖ = XSqrt k j := by
  rw [ZTerm_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg (XSqrt_nonneg k j),
    mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Real part of `ZTerm k ξ₁ ξ₂ j`. -/
theorem ZTerm_re (k : ℕ) (ξ₁ ξ₂ : ℝ) (j : ℕ) :
    (ZTerm k ξ₁ ξ₂ j).re = XSqrt k j * Real.cos ((ξ₁ + (j : ℝ) * ξ₂) / 2) := by
  rw [ZTerm_def, mul_comm Complex.I _, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- Repaired Part (b) quadratic form `\eqref{3.07}`:
$Q_k(\xi_1, \xi_2) = \xi_1^2 + 2\sqrt{x_2(k)}\,\xi_1\xi_2 + (x_2(k) + \sqrt{x_2(k)})\xi_2^2$. -/
noncomputable def quadFormB (k : ℕ) (ξ₁ ξ₂ : ℝ) : ℝ :=
  ξ₁ ^ 2 + 2 * Real.sqrt (x2Opt k) * ξ₁ * ξ₂ + (x2Opt k + Real.sqrt (x2Opt k)) * ξ₂ ^ 2

/-- Definitional formula for `quadFormB`. -/
theorem quadFormB_def (k : ℕ) (ξ₁ ξ₂ : ℝ) :
    quadFormB k ξ₁ ξ₂ =
      ξ₁ ^ 2 + 2 * Real.sqrt (x2Opt k) * ξ₁ * ξ₂ +
        (x2Opt k + Real.sqrt (x2Opt k)) * ξ₂ ^ 2 := by rfl

/-- Evaluation of `quadFormB` at `(0, 0)`. -/
@[simp]
theorem quadFormB_zero_ang (k : ℕ) : quadFormB k 0 0 = 0 := by simp [quadFormB_def]

/-- Sum-of-squares representation of `quadFormB`. -/
theorem quadFormB_eq_sq_add (k : ℕ) (ξ₁ ξ₂ : ℝ) :
    quadFormB k ξ₁ ξ₂ = (ξ₁ + Real.sqrt (x2Opt k) * ξ₂) ^ 2 + Real.sqrt (x2Opt k) * ξ₂ ^ 2 := by
  rw [quadFormB_def]
  linear_combination -ξ₂ ^ 2 * Real.sq_sqrt (x2Opt_nonneg k)

/-- Nonnegativity of `quadFormB k ξ₁ ξ₂`. -/
theorem quadFormB_nonneg (k : ℕ) (ξ₁ ξ₂ : ℝ) : 0 ≤ quadFormB k ξ₁ ξ₂ := by
  rw [quadFormB_eq_sq_add]
  exact add_nonneg (sq_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))

/-- Upper quadratic bound `quadFormB k ξ₁ ξ₂ ≤ 4 * (ξ₁ ^ 2 + ξ₂ ^ 2)` for `1 ≤ k`. -/
theorem quadFormB_le {k : ℕ} (hk : 1 ≤ k) (ξ₁ ξ₂ : ℝ) :
    quadFormB k ξ₁ ξ₂ ≤ 4 * (ξ₁ ^ 2 + ξ₂ ^ 2) := by
  have hs_nn : 0 ≤ Real.sqrt (x2Opt k) := Real.sqrt_nonneg _
  have hs_le : Real.sqrt (x2Opt k) ≤ 1 := Real.sqrt_le_one.mpr (x2Opt_lt_one hk).le
  rw [quadFormB_eq_sq_add]
  have h1 : (ξ₁ + Real.sqrt (x2Opt k) * ξ₂) ^ 2 ≤
      2 * (ξ₁ ^ 2 + (Real.sqrt (x2Opt k) * ξ₂) ^ 2) := by
    nlinarith [sq_nonneg (ξ₁ - Real.sqrt (x2Opt k) * ξ₂)]
  have h2 : (Real.sqrt (x2Opt k) * ξ₂) ^ 2 ≤ ξ₂ ^ 2 := by
    rw [mul_pow]
    nlinarith [sq_nonneg ξ₂, mul_le_mul_of_nonneg_right hs_le hs_nn]
  have h3 : Real.sqrt (x2Opt k) * ξ₂ ^ 2 ≤ ξ₂ ^ 2 := by nlinarith [sq_nonneg ξ₂]
  linarith [sq_nonneg ξ₁, sq_nonneg ξ₂]

/-- Coercive lower bound `(1 / 4) * (ξ₁ ^ 2 + ξ₂ ^ 2) ≤ quadFormB k ξ₁ ξ₂` for `2 ≤ k`. -/
theorem quadFormB_ge {k : ℕ} (hk : 2 ≤ k) (ξ₁ ξ₂ : ℝ) :
    (1 / 4 : ℝ) * (ξ₁ ^ 2 + ξ₂ ^ 2) ≤ quadFormB k ξ₁ ξ₂ := by
  let s : ℝ := Real.sqrt (x2Opt k)
  have hk1 : 1 ≤ k := le_trans (by decide : 1 ≤ 2) hk
  have hs_ge : (1 / 2 : ℝ) ≤ s := by
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    rw [show s = ((k : ℝ) - 1) / k from sqrt_x2Opt hk1, le_div_iff₀ (by linarith)]
    linarith
  have hs_le : s ≤ 1 := Real.sqrt_le_one.mpr (x2Opt_le_one k)
  have hdiff :
      quadFormB k ξ₁ ξ₂ - (1 / 4 : ℝ) * (ξ₁ ^ 2 + ξ₂ ^ 2) =
        (3 / 4 : ℝ) * (ξ₁ + (4 / 3 : ℝ) * s * ξ₂) ^ 2 +
          (((s - 1 / 2) * (5 / 2 - s) + 1 / 2) / 3) * ξ₂ ^ 2 := by
    rw [quadFormB_def]
    change ξ₁ ^ 2 + 2 * s * ξ₁ * ξ₂ + (x2Opt k + s) * ξ₂ ^ 2 - _ = _
    linear_combination -ξ₂ ^ 2 * Real.sq_sqrt (x2Opt_nonneg k)
  have hrem_nn : 0 ≤ ((s - 1 / 2) * (5 / 2 - s) + 1 / 2) / 3 := by
    linarith [mul_nonneg (by linarith : 0 ≤ s - 1 / 2) (by linarith : 0 ≤ 5 / 2 - s)]
  linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) (sq_nonneg (ξ₁ + (4 / 3 : ℝ) * s * ξ₂)),
    mul_nonneg hrem_nn (sq_nonneg ξ₂)]

/-! ### Half-angle complex exponent identity and pointwise outer bound -/

/-- Polar decomposition of the `j`-th generating-function argument. -/
theorem z1Ang_mul_z2Ang_pow_div_eq (k : ℕ) (ξ₁ ξ₂ : ℝ) (j : ℕ) :
    z1Ang k ξ₁ * z2Ang k ξ₂ ^ j / ((j ! : ℂ) ^ 2) =
      (XTerm k j : ℂ) * Complex.exp (Complex.I * ((ξ₁ + (j : ℝ) * ξ₂ : ℝ) : ℂ)) := by
  rw [z1Ang_def, z2Ang_def, mul_pow, ← Complex.exp_nat_mul]
  have hexp :
      Complex.exp (Complex.I * (ξ₁ : ℂ)) * Complex.exp ((j : ℕ) * (Complex.I * (ξ₂ : ℂ))) =
        Complex.exp (Complex.I * ((ξ₁ + (j : ℝ) * ξ₂ : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc
    (x1Opt k : ℂ) * Complex.exp (Complex.I * (ξ₁ : ℂ)) *
        ((x2Opt k : ℂ) ^ j * Complex.exp ((j : ℕ) * (Complex.I * (ξ₂ : ℂ)))) /
        ((j ! : ℂ) ^ 2)
        = (((x1Opt k * x2Opt k ^ j / ((j ! : ℝ) ^ 2) : ℝ) : ℂ)) *
            (Complex.exp (Complex.I * (ξ₁ : ℂ)) *
              Complex.exp ((j : ℕ) * (Complex.I * (ξ₂ : ℂ)))) := by
          push_cast
          ring
    _ = (XTerm k j : ℂ) * Complex.exp (Complex.I * ((ξ₁ + (j : ℝ) * ξ₂ : ℝ) : ℂ)) := by
          rw [← XTerm_def, hexp]

/-- Real part of the principal square root of the `j`-th argument in terms of `phaseHalfCos`. -/
theorem cpow_half_z1Ang_mul_z2Ang_pow_re (k : ℕ) (ξ₁ ξ₂ : ℝ) (j : ℕ) :
    ((z1Ang k ξ₁ * z2Ang k ξ₂ ^ j / ((j ! : ℂ) ^ 2)) ^ ((1 / 2 : ℝ) : ℂ)).re =
      XSqrt k j * phaseHalfCos (ξ₁ + (j : ℝ) * ξ₂) := by
  let θ : ℝ := ξ₁ + (j : ℝ) * ξ₂
  let u : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  rw [z1Ang_mul_z2Ang_pow_div_eq, TauCeti.ofReal_mul_cpow (XTerm_nonneg k j)]
  have hofReal : (XTerm k j : ℂ) ^ ((1 / 2 : ℝ) : ℂ) = (XSqrt k j : ℂ) := by
    rw [← Complex.ofReal_cpow (XTerm_nonneg k j) (1 / 2), ← Real.sqrt_eq_rpow, XSqrt_def]
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I]
  have hu_re : (u ^ ((1 / 2 : ℝ) : ℂ)).re = phaseHalfCos θ := by
    change ((Complex.exp (Complex.I * (θ : ℂ))) ^ ((1 / 2 : ℝ) : ℂ)).re = phaseHalfCos θ
    rw [Complex.cpow_ofReal_re, hu_norm, Real.one_rpow, one_mul, mul_one_div, phaseHalfCos_def]
  rw [hofReal, Complex.re_ofReal_mul, hu_re]

/-- Pointwise Bessel bound on each factor `H (z1Ang k ξ₁ * z2Ang k ξ₂ ^ j / (j!)^2)`. -/
theorem norm_H_z1Ang_mul_z2Ang_pow_le (k : ℕ) (ξ₁ ξ₂ : ℝ) (j : ℕ) :
    ‖H (z1Ang k ξ₁ * z2Ang k ξ₂ ^ j / ((j ! : ℂ) ^ 2))‖ ≤
      Real.exp (2 * XSqrt k j * phaseHalfCos (ξ₁ + (j : ℝ) * ξ₂)) := by
  obtain ⟨α, _hα, hbd⟩ := lemma_one
  let z : ℂ := z1Ang k ξ₁ * z2Ang k ξ₂ ^ j / ((j ! : ℂ) ^ 2)
  have hle := (hbd z).trans (div_le_self (norm_nonneg _) (le_max_left 1 _))
  have hexp_re :
      ‖Complex.exp (2 * z ^ ((1 / 2 : ℝ) : ℂ))‖ =
        Real.exp (2 * XSqrt k j * phaseHalfCos (ξ₁ + (j : ℝ) * ξ₂)) := by
    rw [Complex.norm_exp]
    congr 1
    have hre : (2 * z ^ ((1 / 2 : ℝ) : ℂ)).re = 2 * (z ^ ((1 / 2 : ℝ) : ℂ)).re := by simp
    rw [hre, cpow_half_z1Ang_mul_z2Ang_pow_re, mul_assoc]
  exact hle.trans_eq hexp_re

/-- Uniform quadratic outer decay for `∏ j < d, ‖H (z1Ang k ξ₁ * z2Ang k ξ₂ ^ j / (j!)^2)‖`
on `[-π, π]^2` for `k ≥ 2` and `d ≥ 2`. -/
theorem prod_norm_H_le_exp_quad :
    ∃ d' > 0, ∀ k : ℕ, 2 ≤ k → ∀ d : ℕ, 2 ≤ d →
      ∀ ξ₁ ∈ Set.Icc (-Real.pi) Real.pi, ∀ ξ₂ ∈ Set.Icc (-Real.pi) Real.pi,
        ∏ j ∈ Finset.range d, ‖H (z1Ang k ξ₁ * z2Ang k ξ₂ ^ j / ((j ! : ℂ) ^ 2))‖ ≤
          Real.exp (2 * (k : ℝ) - d' * (k : ℝ) * (ξ₁ ^ 2 + ξ₂ ^ 2)) := by
  obtain ⟨d', hd'_pos, hquad⟩ := exists_quad_bound_phaseHalfCos
  refine ⟨d', hd'_pos, fun k hk2 d hd2 ξ₁ hξ₁ ξ₂ hξ₂ ↦ ?_⟩
  have hk1 : 1 ≤ k := le_trans (by decide : 1 ≤ 2) hk2
  have hprod_le :
      ∏ j ∈ Finset.range d, ‖H (z1Ang k ξ₁ * z2Ang k ξ₂ ^ j / ((j ! : ℂ) ^ 2))‖ ≤
        Real.exp (∑ j ∈ Finset.range d, 2 * XSqrt k j * phaseHalfCos (ξ₁ + (j : ℝ) * ξ₂)) := by
    calc
      ∏ j ∈ Finset.range d, ‖H (z1Ang k ξ₁ * z2Ang k ξ₂ ^ j / ((j ! : ℂ) ^ 2))‖
          ≤ ∏ j ∈ Finset.range d,
              Real.exp (2 * XSqrt k j * phaseHalfCos (ξ₁ + (j : ℝ) * ξ₂)) :=
            Finset.prod_le_prod₀ (fun j _ ↦ norm_nonneg _)
              (fun j _ ↦ norm_H_z1Ang_mul_z2Ang_pow_le k ξ₁ ξ₂ j)
      _ = Real.exp (∑ j ∈ Finset.range d, 2 * XSqrt k j * phaseHalfCos (ξ₁ + (j : ℝ) * ξ₂)) :=
            (Real.exp_sum (Finset.range d) _).symm
  refine hprod_le.trans (Real.exp_le_exp.mpr ?_)
  have hsum_le_diff :
      ∑ j ∈ Finset.range d, 2 * XSqrt k j * phaseHalfCos (ξ₁ + (j : ℝ) * ξ₂) ≤
        (∑ j ∈ Finset.range d, 2 * XSqrt k j) +
          (2 * XSqrt k 0 * (phaseHalfCos ξ₁ - 1) +
            2 * XSqrt k 1 * (phaseHalfCos (ξ₁ + ξ₂) - 1)) := by
    have hsplit_lhs :
        ∑ j ∈ Finset.range d, 2 * XSqrt k j * phaseHalfCos (ξ₁ + (j : ℝ) * ξ₂) =
          2 * XSqrt k 0 * phaseHalfCos ξ₁ + 2 * XSqrt k 1 * phaseHalfCos (ξ₁ + ξ₂) +
            ∑ j ∈ Finset.Ico 2 d, 2 * XSqrt k j * phaseHalfCos (ξ₁ + (j : ℝ) * ξ₂) := by
      rw [← Finset.sum_range_add_sum_Ico _ hd2, Finset.sum_range_succ, Finset.sum_range_one]
      simp [add_assoc]
    have hsplit_rhs :
        ∑ j ∈ Finset.range d, 2 * XSqrt k j =
          2 * XSqrt k 0 + 2 * XSqrt k 1 + ∑ j ∈ Finset.Ico 2 d, 2 * XSqrt k j := by
      rw [← Finset.sum_range_add_sum_Ico _ hd2, Finset.sum_range_succ, Finset.sum_range_one]
    have htail :
        ∑ j ∈ Finset.Ico 2 d, 2 * XSqrt k j * phaseHalfCos (ξ₁ + (j : ℝ) * ξ₂) ≤
          ∑ j ∈ Finset.Ico 2 d, 2 * XSqrt k j :=
      Finset.sum_le_sum fun j _ ↦
        mul_le_of_le_one_right (mul_nonneg zero_le_two (XSqrt_nonneg k j)) (phaseHalfCos_le_one _)
    linarith [hsplit_lhs, hsplit_rhs, htail]
  have hsum_X : ∑ j ∈ Finset.range d, 2 * XSqrt k j ≤ 2 * (k : ℝ) := by
    have hs := hasSum_XSqrt hk1
    have hle := (hs.summable.sum_le_tsum (Finset.range d) fun j _ ↦ XSqrt_nonneg k j).trans_eq
      hs.tsum_eq
    rw [← Finset.mul_sum]
    linarith
  have hq := hquad k hk2 ξ₁ hξ₁ ξ₂ hξ₂
  simp only [← XSqrt_def] at hq
  linarith

/-! ### Outer integral bound `\eqref{onestar}` -/

private theorem continuous_z1Ang (k : ℕ) : Continuous (z1Ang k) := by
  have h : z1Ang k = fun ξ₁ : ℝ ↦ (x1Opt k : ℂ) * Complex.exp (Complex.I * (ξ₁ : ℂ)) :=
    funext (z1Ang_def k)
  rw [h]
  fun_prop

private theorem continuous_z2Ang (k : ℕ) : Continuous (z2Ang k) := by
  have h : z2Ang k = fun ξ₂ : ℝ ↦ (x2Opt k : ℂ) * Complex.exp (Complex.I * (ξ₂ : ℂ)) :=
    funext (z2Ang_def k)
  rw [h]
  fun_prop

private theorem continuous_outerProd (k d : ℕ) :
    Continuous (fun p : ℝ × ℝ ↦
      ∏ j ∈ Finset.range d, H (z1Ang k p.1 * z2Ang k p.2 ^ j / ((j ! : ℂ) ^ 2))) := by
  induction d with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty]
    exact continuous_const
  | succ d ih =>
    simp_rw [Finset.prod_range_succ]
    refine ih.mul (continuous_H.comp ?_)
    have h1 : Continuous (fun p : ℝ × ℝ ↦ z1Ang k p.1) := (continuous_z1Ang k).comp continuous_fst
    have h2 : Continuous (fun p : ℝ × ℝ ↦ z2Ang k p.2) := (continuous_z2Ang k).comp continuous_snd
    exact (h1.mul (h2.pow d)).div_const ((d ! : ℂ) ^ 2)

private noncomputable def outerIntegrand (k : ℕ) (ε ξ₁ ξ₂ : ℝ) : ℂ :=
  if (rCut k ε) ^ 2 < ξ₁ ^ 2 + ξ₂ ^ 2 then
    (z1Ang k ξ₁ ^ k)⁻¹ * (z2Ang k ξ₂ ^ (k - 1))⁻¹ *
      ∏ j ∈ Finset.range (dCutB k), H (z1Ang k ξ₁ * z2Ang k ξ₂ ^ j / ((j ! : ℂ) ^ 2))
  else 0

private theorem outerIntegrand_measurable {k : ℕ} (hk2 : 2 ≤ k) (ε : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ outerIntegrand k ε p.1 p.2) := by
  have hk1 : 1 ≤ k := le_trans (by decide : 1 ≤ 2) hk2
  have hcont : Continuous (fun p : ℝ × ℝ ↦
      (z1Ang k p.1 ^ k)⁻¹ * (z2Ang k p.2 ^ (k - 1))⁻¹ *
        ∏ j ∈ Finset.range (dCutB k),
          H (z1Ang k p.1 * z2Ang k p.2 ^ j / ((j ! : ℂ) ^ 2))) := by
    have h1 : Continuous (fun p : ℝ × ℝ ↦ (z1Ang k p.1 ^ k)⁻¹) :=
      Continuous.inv₀ (((continuous_z1Ang k).comp continuous_fst).pow k)
        fun p ↦ pow_ne_zero k (z1Ang_ne_zero hk1 p.1)
    have h2 : Continuous (fun p : ℝ × ℝ ↦ (z2Ang k p.2 ^ (k - 1))⁻¹) :=
      Continuous.inv₀ (((continuous_z2Ang k).comp continuous_snd).pow (k - 1))
        fun p ↦ pow_ne_zero (k - 1) (z2Ang_ne_zero hk2 p.2)
    exact (h1.mul h2).mul (continuous_outerProd k (dCutB k))
  have hS : MeasurableSet {p : ℝ × ℝ | (rCut k ε) ^ 2 < p.1 ^ 2 + p.2 ^ 2} :=
    (isOpen_lt continuous_const
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2)).measurableSet
  have hind :
      (fun p : ℝ × ℝ ↦ outerIntegrand k ε p.1 p.2) =
        {p : ℝ × ℝ | (rCut k ε) ^ 2 < p.1 ^ 2 + p.2 ^ 2}.indicator
          (fun p : ℝ × ℝ ↦
            (z1Ang k p.1 ^ k)⁻¹ * (z2Ang k p.2 ^ (k - 1))⁻¹ *
              ∏ j ∈ Finset.range (dCutB k),
                H (z1Ang k p.1 * z2Ang k p.2 ^ j / ((j ! : ℂ) ^ 2))) := by
    ext p
    simp [outerIntegrand, Set.indicator_apply]
  rw [hind]
  exact hcont.measurable.indicator hS

private theorem outerIntegrand_norm_le {k : ℕ} (hk2 : 2 ≤ k) (ε ξ₁ ξ₂ : ℝ) :
    ‖outerIntegrand k ε ξ₁ ξ₂‖ ≤
      (x1Opt k ^ k * x2Opt k ^ (k - 1))⁻¹ * Real.exp (2 * (k : ℝ)) := by
  have hk1 : 1 ≤ k := le_trans (by decide : 1 ≤ 2) hk2
  have hx_pos : 0 < x1Opt k ^ k * x2Opt k ^ (k - 1) :=
    mul_pos (pow_pos (x1Opt_pos hk1) k) (pow_pos (x2Opt_pos hk2) (k - 1))
  dsimp only [outerIntegrand]
  split_ifs
  · have hnorm_pref :
        ‖(z1Ang k ξ₁ ^ k)⁻¹ * (z2Ang k ξ₂ ^ (k - 1))⁻¹‖ =
          (x1Opt k ^ k * x2Opt k ^ (k - 1))⁻¹ := by
      rw [norm_mul, norm_inv, norm_inv, norm_pow, norm_pow, norm_z1Ang, norm_z2Ang, ← mul_inv]
    have hnorm_prod :
        ‖∏ j ∈ Finset.range (dCutB k),
            H (z1Ang k ξ₁ * z2Ang k ξ₂ ^ j / ((j ! : ℂ) ^ 2))‖ ≤
          Real.exp (2 * (k : ℝ)) := by
      rw [norm_prod]
      calc
        ∏ j ∈ Finset.range (dCutB k),
            ‖H (z1Ang k ξ₁ * z2Ang k ξ₂ ^ j / ((j ! : ℂ) ^ 2))‖
            ≤ ∏ j ∈ Finset.range (dCutB k),
                Real.exp (2 * XSqrt k j * phaseHalfCos (ξ₁ + (j : ℝ) * ξ₂)) :=
              Finset.prod_le_prod₀ (fun j _ ↦ norm_nonneg _)
                (fun j _ ↦ norm_H_z1Ang_mul_z2Ang_pow_le k ξ₁ ξ₂ j)
        _ ≤ ∏ j ∈ Finset.range (dCutB k), Real.exp (2 * XSqrt k j) :=
              Finset.prod_le_prod₀ (fun j _ ↦ (Real.exp_pos _).le) fun j _ ↦
                Real.exp_le_exp.mpr (mul_le_of_le_one_right
                  (mul_nonneg zero_le_two (XSqrt_nonneg k j)) (phaseHalfCos_le_one _))
        _ = Real.exp (∑ j ∈ Finset.range (dCutB k), 2 * XSqrt k j) :=
              (Real.exp_sum (Finset.range (dCutB k)) _).symm
        _ ≤ Real.exp (2 * (k : ℝ)) := by
              refine Real.exp_le_exp.mpr ?_
              rw [← Finset.mul_sum]
              have hs := hasSum_XSqrt hk1
              have hle := (hs.summable.sum_le_tsum (Finset.range (dCutB k))
                fun j _ ↦ XSqrt_nonneg k j).trans_eq hs.tsum_eq
              linarith
    rw [norm_mul, hnorm_pref]
    exact mul_le_mul_of_nonneg_left hnorm_prod (inv_nonneg.mpr hx_pos.le)
  · simp only [norm_zero]
    positivity

private theorem norm_outerIntegrand (k : ℕ) (ε ξ₁ ξ₂ : ℝ) :
    ‖outerIntegrand k ε ξ₁ ξ₂‖ =
      if (rCut k ε) ^ 2 < ξ₁ ^ 2 + ξ₂ ^ 2 then
        ‖(z1Ang k ξ₁ ^ k)⁻¹ * (z2Ang k ξ₂ ^ (k - 1))⁻¹ *
          ∏ j ∈ Finset.range (dCutB k),
            H (z1Ang k ξ₁ * z2Ang k ξ₂ ^ j / ((j ! : ℂ) ^ 2))‖
      else 0 := by
  dsimp only [outerIntegrand]
  split_ifs <;> simp

private theorem outerIntegrand_prod_integrable {k : ℕ} (hk2 : 2 ≤ k) (ε : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ outerIntegrand k ε p.1 p.2)
      ((volume.restrict (Set.Ioc (-Real.pi) Real.pi)).prod
        (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc (-Real.pi) Real.pi)
  have : IsFiniteMeasure μ := ⟨by simp⟩
  exact Integrable.of_bound (outerIntegrand_measurable hk2 ε).aestronglyMeasurable
    ((x1Opt k ^ k * x2Opt k ^ (k - 1))⁻¹ * Real.exp (2 * (k : ℝ)))
    (ae_of_all _ fun p ↦ outerIntegrand_norm_le hk2 ε p.1 p.2)

private theorem outerIntegrand_norm_intervalIntegrable {k : ℕ} (hk2 : 2 ≤ k) (ε : ℝ) :
    IntervalIntegrable (fun ξ₁ ↦ ∫ ξ₂ in (-Real.pi)..Real.pi, ‖outerIntegrand k ε ξ₁ ξ₂‖)
      volume (-Real.pi) Real.pi := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpi, IntegrableOn]
  simpa only [intervalIntegral.integral_of_le hpi] using
    (outerIntegrand_prod_integrable hk2 ε).norm.integral_prod_left

/-- Real outer-integral bound `\eqref{onestar}` in repaired half-angle form. -/
theorem outer_integral_real_norm_le {ε : ℝ} (_hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ∃ c_out > 0, ∃ C_out > 0, ∀ᶠ k : ℕ in atTop,
      ∫ ξ₁ in (-Real.pi)..Real.pi, ∫ ξ₂ in (-Real.pi)..Real.pi,
          (if (rCut k ε) ^ 2 < ξ₁ ^ 2 + ξ₂ ^ 2 then
            ‖(z1Ang k ξ₁ ^ k)⁻¹ * (z2Ang k ξ₂ ^ (k - 1))⁻¹ *
              ∏ j ∈ Finset.range (dCutB k),
                H (z1Ang k ξ₁ * z2Ang k ξ₂ ^ j / ((j ! : ℂ) ^ 2))‖
          else 0) ≤
        C_out * Real.exp (2 * (k : ℝ) - c_out * (k : ℝ) ^ (2 * ε)) /
          (x1Opt k ^ k * x2Opt k ^ (k - 1) * (k : ℝ)) := by
  obtain ⟨d', hd'_pos, hquad⟩ := prod_norm_H_le_exp_quad
  refine ⟨d' / 2, half_pos hd'_pos, 2 * Real.pi / d', by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 2, eventually_two_le_dCutB] with k hk2 hd2
  have hk1 : 1 ≤ k := le_trans (by decide : 1 ≤ 2) hk2
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  let c : ℝ := (d' / 2) * (k : ℝ)
  have hc_pos : 0 < c := by positivity
  let pref : ℝ := (x1Opt k ^ k * x2Opt k ^ (k - 1))⁻¹
  have hx_pos : 0 < x1Opt k ^ k * x2Opt k ^ (k - 1) :=
    mul_pos (pow_pos (x1Opt_pos hk1) k) (pow_pos (x2Opt_pos hk2) (k - 1))
  let K : ℝ := pref * Real.exp (2 * (k : ℝ) - (d' / 2) * (k : ℝ) ^ (2 * ε))
  have hF_le : ∀ ξ₁ ∈ Set.Icc (-Real.pi) Real.pi, ∀ ξ₂ ∈ Set.Icc (-Real.pi) Real.pi,
      ‖outerIntegrand k ε ξ₁ ξ₂‖ ≤ K * Real.exp (-c * (ξ₁ ^ 2 + ξ₂ ^ 2)) := by
    intro ξ₁ hξ₁ ξ₂ hξ₂
    rw [norm_outerIntegrand]
    split_ifs with hgt
    · have hnorm_pref : ‖(z1Ang k ξ₁ ^ k)⁻¹ * (z2Ang k ξ₂ ^ (k - 1))⁻¹‖ = pref := by
        rw [norm_mul, norm_inv, norm_inv, norm_pow, norm_pow, norm_z1Ang, norm_z2Ang, ← mul_inv]
      have hk_rpow : (k : ℝ) * (rCut k ε) ^ 2 = (k : ℝ) ^ (2 * ε) := by
        rw [rCut_sq]
        nth_rw 1 [← Real.rpow_one (k : ℝ)]
        rw [← Real.rpow_add hk_pos]
        congr 1; ring
      have hgt_mul : (k : ℝ) ^ (2 * ε) ≤ (k : ℝ) * (ξ₁ ^ 2 + ξ₂ ^ 2) :=
        hk_rpow ▸ mul_le_mul_of_nonneg_left hgt.le hk_pos.le
      have hexp_split : 2 * (k : ℝ) - d' * (k : ℝ) * (ξ₁ ^ 2 + ξ₂ ^ 2) ≤
          (2 * (k : ℝ) - (d' / 2) * (k : ℝ) ^ (2 * ε)) + (-c * (ξ₁ ^ 2 + ξ₂ ^ 2)) := by
        have hd_split : d' * (k : ℝ) * (ξ₁ ^ 2 + ξ₂ ^ 2) =
            (d' / 2) * ((k : ℝ) * (ξ₁ ^ 2 + ξ₂ ^ 2)) + c * (ξ₁ ^ 2 + ξ₂ ^ 2) := by
          dsimp [c]; ring
        linarith [mul_le_mul_of_nonneg_left hgt_mul (by positivity : 0 ≤ d' / 2)]
      have hprod_exp :
          ‖∏ j ∈ Finset.range (dCutB k),
              H (z1Ang k ξ₁ * z2Ang k ξ₂ ^ j / ((j ! : ℂ) ^ 2))‖ ≤
            Real.exp (2 * (k : ℝ) - (d' / 2) * (k : ℝ) ^ (2 * ε)) *
              Real.exp (-c * (ξ₁ ^ 2 + ξ₂ ^ 2)) := by
        rw [norm_prod, ← Real.exp_add]
        exact (hquad k hk2 (dCutB k) hd2 ξ₁ hξ₁ ξ₂ hξ₂).trans (Real.exp_le_exp.mpr hexp_split)
      rw [norm_mul, hnorm_pref]
      exact (mul_le_mul_of_nonneg_left hprod_exp (inv_nonneg.mpr hx_pos.le)).trans_eq
        (by dsimp [K]; ring)
    · positivity
  have houter_gauss_int :
      IntervalIntegrable
        (fun ξ₁ ↦ ∫ ξ₂ in (-Real.pi)..Real.pi, K * Real.exp (-c * (ξ₁ ^ 2 + ξ₂ ^ 2)))
        volume (-Real.pi) Real.pi := by
    have heq :
        (fun ξ₁ ↦ ∫ ξ₂ in (-Real.pi)..Real.pi, K * Real.exp (-c * (ξ₁ ^ 2 + ξ₂ ^ 2))) =
          fun ξ₁ ↦ K * Real.exp (-c * ξ₁ ^ 2) *
            ∫ ξ₂ in (-Real.pi)..Real.pi, Real.exp (-c * ξ₂ ^ 2) := by
      ext ξ₁
      simp_rw [mul_add, Real.exp_add, ← mul_assoc, intervalIntegral.integral_const_mul]
    rw [heq]
    exact (by fun_prop : Continuous fun ξ₁ ↦
      K * Real.exp (-c * ξ₁ ^ 2) * ∫ ξ₂ in (-Real.pi)..Real.pi, Real.exp (-c * ξ₂ ^ 2)
      ).intervalIntegrable _ _
  have hmono_outer :
      ∫ ξ₁ in (-Real.pi)..Real.pi, ∫ ξ₂ in (-Real.pi)..Real.pi, ‖outerIntegrand k ε ξ₁ ξ₂‖ ≤
        ∫ ξ₁ in (-Real.pi)..Real.pi, ∫ ξ₂ in (-Real.pi)..Real.pi,
          K * Real.exp (-c * (ξ₁ ^ 2 + ξ₂ ^ 2)) := by
    refine intervalIntegral.integral_mono_on hpi
      (outerIntegrand_norm_intervalIntegrable hk2 ε) houter_gauss_int fun ξ₁ hξ₁ ↦ ?_
    have hinner_F_int :
        IntervalIntegrable (fun ξ₂ ↦ ‖outerIntegrand k ε ξ₁ ξ₂‖) volume (-Real.pi) Real.pi := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpi]
      have : IsFiniteMeasure (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := ⟨by simp⟩
      exact Integrable.of_bound
        ((outerIntegrand_measurable hk2 ε).comp
          (measurable_const.prodMk measurable_id)).norm.aestronglyMeasurable
        (pref * Real.exp (2 * (k : ℝ)))
        (ae_of_all _ fun ξ₂ ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact outerIntegrand_norm_le hk2 ε ξ₁ ξ₂)
    have hinner_gauss :
        IntervalIntegrable (fun ξ₂ ↦ K * Real.exp (-c * (ξ₁ ^ 2 + ξ₂ ^ 2)))
          volume (-Real.pi) Real.pi :=
      (by fun_prop : Continuous fun ξ₂ ↦ K * Real.exp (-c * (ξ₁ ^ 2 + ξ₂ ^ 2))).intervalIntegrable
        _ _
    exact intervalIntegral.integral_mono_on hpi hinner_F_int hinner_gauss fun ξ₂ hξ₂ ↦
      hF_le ξ₁ hξ₁ ξ₂ hξ₂
  have hgauss_pull :
      ∫ ξ₁ in (-Real.pi)..Real.pi, ∫ ξ₂ in (-Real.pi)..Real.pi,
          K * Real.exp (-c * (ξ₁ ^ 2 + ξ₂ ^ 2)) =
        K * ∫ ξ₁ in (-Real.pi)..Real.pi, ∫ ξ₂ in (-Real.pi)..Real.pi,
          Real.exp (-c * (ξ₁ ^ 2 + ξ₂ ^ 2)) := by
    simp_rw [intervalIntegral.integral_const_mul]
  have hfinal_eq : K * (Real.pi / c) =
      (2 * Real.pi / d') * Real.exp (2 * (k : ℝ) - (d' / 2) * (k : ℝ) ^ (2 * ε)) /
        (x1Opt k ^ k * x2Opt k ^ (k - 1) * (k : ℝ)) := by
    dsimp only [K, pref, c]
    field_simp [hd'_pos.ne', hk_pos.ne', hx_pos.ne']
  simp_rw [← norm_outerIntegrand]
  exact ((hmono_outer.trans_eq hgauss_pull).trans
    (mul_le_mul_of_nonneg_left (integral_exp_neg_mul_sq_box hc_pos) (by positivity))).trans_eq
    hfinal_eq

/-- Complex outer-integral bound `\eqref{onestar}` in repaired half-angle form. -/
theorem outer_integral_norm_le {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ∃ c_out > 0, ∃ C_out > 0, ∀ᶠ k : ℕ in atTop,
      ‖∫ ξ₁ in (-Real.pi)..Real.pi, ∫ ξ₂ in (-Real.pi)..Real.pi,
          if (rCut k ε) ^ 2 < ξ₁ ^ 2 + ξ₂ ^ 2 then
            ((z1Ang k ξ₁ ^ k)⁻¹ * (z2Ang k ξ₂ ^ (k - 1))⁻¹ *
              ∏ j ∈ Finset.range (dCutB k),
                H (z1Ang k ξ₁ * z2Ang k ξ₂ ^ j / ((j ! : ℂ) ^ 2)))
          else 0‖ ≤
        C_out * Real.exp (2 * (k : ℝ) - c_out * (k : ℝ) ^ (2 * ε)) /
          (x1Opt k ^ k * x2Opt k ^ (k - 1) * (k : ℝ)) := by
  obtain ⟨c_out, hc_pos, C_out, hC_pos, hev⟩ := outer_integral_real_norm_le hε
  refine ⟨c_out, hc_pos, C_out, hC_pos, ?_⟩
  filter_upwards [hev, eventually_ge_atTop 2] with k hk_bd hk2
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hint_outer1 :
      IntervalIntegrable (fun ξ₁ ↦ ‖∫ ξ₂ in (-Real.pi)..Real.pi, outerIntegrand k ε ξ₁ ξ₂‖)
        volume (-Real.pi) Real.pi := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpi, IntegrableOn]
    simpa only [intervalIntegral.integral_of_le hpi] using
      (outerIntegrand_prod_integrable hk2 ε).integral_prod_left.norm
  have h1 :
      ‖∫ ξ₁ in (-Real.pi)..Real.pi, ∫ ξ₂ in (-Real.pi)..Real.pi, outerIntegrand k ε ξ₁ ξ₂‖ ≤
        ∫ ξ₁ in (-Real.pi)..Real.pi,
          ‖∫ ξ₂ in (-Real.pi)..Real.pi, outerIntegrand k ε ξ₁ ξ₂‖ :=
    intervalIntegral.norm_integral_le_integral_norm hpi
  have h2 :
      ∫ ξ₁ in (-Real.pi)..Real.pi, ‖∫ ξ₂ in (-Real.pi)..Real.pi, outerIntegrand k ε ξ₁ ξ₂‖ ≤
        ∫ ξ₁ in (-Real.pi)..Real.pi, ∫ ξ₂ in (-Real.pi)..Real.pi,
          ‖outerIntegrand k ε ξ₁ ξ₂‖ :=
    intervalIntegral.integral_mono_on hpi hint_outer1
      (outerIntegrand_norm_intervalIntegrable hk2 ε) fun ξ₁ _ ↦
        intervalIntegral.norm_integral_le_integral_norm hpi
  have h3 := hk_bd
  simp_rw [← norm_outerIntegrand] at h3
  exact (h1.trans h2).trans h3

/-! ### Inner disk angle bound and exact `\eqref{3.055}` factorization -/

/-- Decay `rCut k ε → 0` for `ε < 1 / 2`. -/
theorem tendsto_rCut_zero {ε : ℝ} (hε : ε < 1 / 2) :
    Tendsto (fun k : ℕ ↦ rCut k ε) atTop (nhds 0) := by
  have h := (tendsto_rpow_neg_atTop (by linarith : 0 < 1 / 2 - ε)).comp
    tendsto_natCast_atTop_atTop
  refine h.congr fun k ↦ ?_
  dsimp [rCut]
  congr 1
  ring

/-- Decay `(dCutB k + 1) * rCut k ε → 0` for `ε < 1 / 2`. -/
theorem tendsto_dCutB_add_one_mul_rCut_zero {ε : ℝ} (hε : ε < 1 / 2) :
    Tendsto (fun k : ℕ ↦ ((dCutB k : ℝ) + 1) * rCut k ε) atTop (nhds 0) := by
  let δ : ℝ := 1 / 2 - ε
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hlog_rpow : Tendsto (fun x : ℝ ↦ Real.log x / x ^ δ) atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop hδ).tendsto_div_nhds_zero
  have hdom :
      Tendsto (fun k : ℕ ↦ 2 * (Real.log (k : ℝ) / (k : ℝ) ^ δ) + rCut k ε) atTop (nhds 0) := by
    have h1 := (hlog_rpow.comp tendsto_natCast_atTop_atTop).const_mul 2
    have h2 := tendsto_rCut_zero hε
    simpa only [Function.comp_def, mul_zero, add_zero] using h1.add h2
  refine squeeze_zero' (Filter.Eventually.of_forall fun k ↦
    mul_nonneg (by positivity) (rCut_nonneg k ε)) ?_ hdom
  have hll_nat : Tendsto (fun k : ℕ ↦ Real.log (Real.log (k : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 3, hll_nat.eventually_ge_atTop 1] with k hk3 hll1
  have hd_le : (dCutB k : ℝ) ≤ 2 * Real.log (k : ℝ) :=
    (dCutB_le_of_three_le hk3).trans (div_le_self (by positivity) hll1)
  have hr_eq : (k : ℝ) ^ (-δ) = rCut k ε := by
    rw [rCut_def]
    congr 1
    dsimp [δ]
    ring
  have hmul_eq : 2 * Real.log (k : ℝ) * rCut k ε = 2 * (Real.log (k : ℝ) / (k : ℝ) ^ δ) := by
    rw [← hr_eq, Real.rpow_neg (Nat.cast_nonneg k), div_eq_mul_inv]
    ring
  have hr_nn : 0 ≤ rCut k ε := rCut_nonneg k ε
  calc
    ((dCutB k : ℝ) + 1) * rCut k ε = (dCutB k : ℝ) * rCut k ε + rCut k ε := by ring
    _ ≤ 2 * Real.log (k : ℝ) * rCut k ε + rCut k ε := by gcongr
    _ = 2 * (Real.log (k : ℝ) / (k : ℝ) ^ δ) + rCut k ε := by rw [hmul_eq]

/-- Coordinatewise bounds on the inner disk `ξ₁ ^ 2 + ξ₂ ^ 2 ≤ rCut k ε ^ 2`. -/
theorem inner_coords_abs_le_rCut {k : ℕ} {ε ξ₁ ξ₂ : ℝ}
    (hξ : ξ₁ ^ 2 + ξ₂ ^ 2 ≤ (rCut k ε) ^ 2) :
    |ξ₁| ≤ rCut k ε ∧ |ξ₂| ≤ rCut k ε := by
  have hr_nn : 0 ≤ rCut k ε := rCut_nonneg k ε
  have h1 : |ξ₁| ^ 2 ≤ (rCut k ε) ^ 2 := by
    rw [sq_abs]
    linarith [sq_nonneg ξ₂]
  have h2 : |ξ₂| ^ 2 ≤ (rCut k ε) ^ 2 := by
    rw [sq_abs]
    linarith [sq_nonneg ξ₁]
  exact ⟨(sq_le_sq₀ (abs_nonneg _) hr_nn).mp h1, (sq_le_sq₀ (abs_nonneg _) hr_nn).mp h2⟩

/-- Inner-disk smallness of `rCut k ε` and the individual angles `|ξ₁|, |ξ₂|`. -/
theorem inner_coords_small {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 6)) :
    ∀ᶠ k : ℕ in atTop,
      (rCut k ε) ^ 2 ≤ (Real.pi / 2) ^ 2 ∧
        ∀ ξ₁ ξ₂ : ℝ, ξ₁ ^ 2 + ξ₂ ^ 2 ≤ (rCut k ε) ^ 2 →
          |ξ₁| < Real.pi / 4 ∧ |ξ₂| < Real.pi / 4 := by
  have hr_lim := tendsto_rCut_zero (by linarith [hε.2] : ε < 1 / 2)
  filter_upwards [(tendsto_order.mp hr_lim).2 (Real.pi / 4) (by positivity)] with k hlt
  have hsq : (rCut k ε) ^ 2 ≤ (Real.pi / 2) ^ 2 := by
    have hr_nn : 0 ≤ rCut k ε := rCut_nonneg k ε
    nlinarith [Real.pi_pos]
  refine ⟨hsq, fun ξ₁ ξ₂ hξ ↦ ?_⟩
  obtain ⟨h1, h2⟩ := inner_coords_abs_le_rCut hξ
  exact ⟨h1.trans_lt hlt, h2.trans_lt hlt⟩

/-- Inner-disk uniform bound `|ξ₁ + j * ξ₂| < π / 4` for all `j < dCutB k`. -/
theorem inner_angle_small {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 6)) :
    ∀ᶠ k : ℕ in atTop, ∀ ξ₁ ξ₂ : ℝ, ξ₁ ^ 2 + ξ₂ ^ 2 ≤ (rCut k ε) ^ 2 →
      ∀ j < dCutB k, |ξ₁ + (j : ℝ) * ξ₂| < Real.pi / 4 := by
  have hlim := tendsto_dCutB_add_one_mul_rCut_zero (by linarith [hε.2] : ε < 1 / 2)
  filter_upwards [(tendsto_order.mp hlim).2 (Real.pi / 4) (by positivity)]
    with k hlt ξ₁ ξ₂ hξ j hj
  obtain ⟨h1, h2⟩ := inner_coords_abs_le_rCut hξ
  have hj_le : (j : ℝ) ≤ dCutB k := by exact_mod_cast hj.le
  have hr_nn : 0 ≤ rCut k ε := rCut_nonneg k ε
  calc
    |ξ₁ + (j : ℝ) * ξ₂| ≤ |ξ₁| + |(j : ℝ) * ξ₂| := abs_add_le _ _
    _ = |ξ₁| + (j : ℝ) * |ξ₂| := by rw [abs_mul, Nat.abs_cast]
    _ ≤ rCut k ε + (dCutB k : ℝ) * rCut k ε := by gcongr
    _ = ((dCutB k : ℝ) + 1) * rCut k ε := by ring
    _ < Real.pi / 4 := hlt

/-- Exact principal square root `(z1Ang k ξ₁ * z2Ang k ξ₂ ^ j / (j!)^2)^(1/2) = ZTerm k ξ₁ ξ₂ j`
when `|ξ₁ + j * ξ₂| < π`. -/
theorem cpow_half_z1Ang_mul_z2Ang_pow_eq_ZTerm (k : ℕ) {ξ₁ ξ₂ : ℝ} {j : ℕ}
    (hθ : |ξ₁ + (j : ℝ) * ξ₂| < Real.pi) :
    (z1Ang k ξ₁ * z2Ang k ξ₂ ^ j / ((j ! : ℂ) ^ 2)) ^ ((1 / 2 : ℝ) : ℂ) =
      ZTerm k ξ₁ ξ₂ j := by
  let θ : ℝ := ξ₁ + (j : ℝ) * ξ₂
  rw [z1Ang_mul_z2Ang_pow_div_eq, TauCeti.ofReal_mul_cpow (XTerm_nonneg k j)]
  have hofReal : (XTerm k j : ℂ) ^ ((1 / 2 : ℝ) : ℂ) = (XSqrt k j : ℂ) := by
    rw [← Complex.ofReal_cpow (XTerm_nonneg k j) (1 / 2), ← Real.sqrt_eq_rpow, XSqrt_def]
  have him_lo : -Real.pi < (Complex.I * (θ : ℂ)).im := by
    simpa [Complex.mul_im] using (abs_lt.mp hθ).1
  have him_hi : (Complex.I * (θ : ℂ)).im ≤ Real.pi := by
    simpa [Complex.mul_im] using (abs_lt.mp hθ).2.le
  have hexp_half :
      (Complex.exp (Complex.I * (θ : ℂ))) ^ ((1 / 2 : ℝ) : ℂ) =
        Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _), Complex.log_exp him_lo him_hi]
    congr 1
    push_cast
    ring
  rw [hofReal, hexp_half, ZTerm_def]

/-- Exact inner-disk Laplace factorization `\eqref{3.055}` for each factor `H`. -/
theorem H_z1Ang_mul_z2Ang_pow_eq_GLaplace (k : ℕ) {ξ₁ ξ₂ : ℝ} {j : ℕ}
    (hθ : |ξ₁ + (j : ℝ) * ξ₂| < Real.pi) :
    H (z1Ang k ξ₁ * z2Ang k ξ₂ ^ j / ((j ! : ℂ) ^ 2)) =
      (Real.pi : ℂ)⁻¹ * Complex.exp (2 * ZTerm k ξ₁ ξ₂ j) * GLaplace (ZTerm k ξ₁ ξ₂ j) := by
  let z : ℂ := z1Ang k ξ₁ * z2Ang k ξ₂ ^ j / ((j ! : ℂ) ^ 2)
  have hw_sq : (z ^ ((1 / 2 : ℝ) : ℂ)) ^ 2 = z := by
    rw [show ((1 / 2 : ℝ) : ℂ) = ((2 : ℕ)⁻¹ : ℂ) by norm_num]
    exact Complex.cpow_nat_inv_pow z (by decide : 2 ≠ 0)
  have hZ := cpow_half_z1Ang_mul_z2Ang_pow_eq_ZTerm k hθ
  change H z = _
  rw [← hw_sq, H_sq_eq_besselI_zero, besselI_zero_two_mul_eq_div_pi_mul_GLaplace, hZ]

/-! ### Truncation tail and repaired quadratic Taylor expansion `\eqref{3.06}`–`\eqref{3.07}` -/

private theorem zTerm_eq_w1_mul_w2_pow_div (k : ℕ) (ξ₁ ξ₂ : ℝ) (j : ℕ) :
    ZTerm k ξ₁ ξ₂ j =
      ((Real.sqrt (x1Opt k) : ℂ) * Complex.exp (Complex.I * ((ξ₁ / 2 : ℝ) : ℂ))) *
        (((Real.sqrt (x2Opt k) : ℂ) * Complex.exp (Complex.I * ((ξ₂ / 2 : ℝ) : ℂ))) ^ j /
          (j ! : ℂ)) := by
  have hexp_eq :
      Complex.exp (Complex.I * (((ξ₁ + (j : ℝ) * ξ₂ : ℝ) / 2 : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((ξ₁ / 2 : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * ((ξ₂ / 2 : ℝ) : ℂ))) ^ j := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [ZTerm_def, XSqrt_eq_mul_pow, mul_pow, hexp_eq]
  push_cast
  ring

/-- Tail bound for truncating `2 * √x₁ * exp(iξ₁/2) * exp(√x₂ * exp(iξ₂/2))` at degree `d`. -/
theorem prefactorTail_norm_le {k : ℕ} (hk : 1 ≤ k) (d : ℕ) (ξ₁ ξ₂ : ℝ) :
    ‖2 * (Real.sqrt (x1Opt k) : ℂ) * Complex.exp (Complex.I * ((ξ₁ / 2 : ℝ) : ℂ)) *
          Complex.exp ((Real.sqrt (x2Opt k) : ℂ) * Complex.exp (Complex.I * ((ξ₂ / 2 : ℝ) : ℂ))) -
        2 * ∑ j ∈ Finset.range d, ZTerm k ξ₁ ξ₂ j‖ ≤
      2 * (k : ℝ) * (Real.sqrt (x2Opt k) ^ d / (d ! : ℝ)) := by
  let w₁ : ℂ := (Real.sqrt (x1Opt k) : ℂ) * Complex.exp (Complex.I * ((ξ₁ / 2 : ℝ) : ℂ))
  let w₂ : ℂ := (Real.sqrt (x2Opt k) : ℂ) * Complex.exp (Complex.I * ((ξ₂ / 2 : ℝ) : ℂ))
  let s : ℝ := Real.sqrt (x2Opt k)
  have hw₁_norm : ‖w₁‖ = Real.sqrt (x1Opt k) := by
    dsimp [w₁]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hw₂_norm : ‖w₂‖ = s := by
    dsimp [w₂, s]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hsum_Z :
      ∑ j ∈ Finset.range d, ZTerm k ξ₁ ξ₂ j = w₁ * ∑ j ∈ Finset.range d, w₂ ^ j / (j ! : ℂ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ zTerm_eq_w1_mul_w2_pow_div k ξ₁ ξ₂ j
  have hexp_hasSum : HasSum (fun j : ℕ ↦ w₂ ^ j / (j ! : ℂ)) (Complex.exp w₂) := by
    simpa [Complex.exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp w₂
  have htail_eq : Complex.exp w₂ - ∑ j ∈ Finset.range d, w₂ ^ j / (j ! : ℂ) =
      ∑' m : ℕ, w₂ ^ (m + d) / ((m + d)! : ℂ) := by
    have hsplit := hexp_hasSum.summable.sum_add_tsum_nat_add d
    rw [hexp_hasSum.tsum_eq] at hsplit
    exact sub_eq_of_eq_add' hsplit.symm
  have hreal_exp : HasSum (fun m : ℕ ↦ s ^ m / (m ! : ℝ)) (Real.exp s) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp s
  have htail_norm_summable : Summable (fun m : ℕ ↦ ‖w₂ ^ (m + d) / ((m + d)! : ℂ)‖) :=
    (summable_nat_add_iff d).mpr hexp_hasSum.summable.norm
  have hterm_le (m : ℕ) :
      ‖w₂ ^ (m + d) / ((m + d)! : ℂ)‖ ≤ (s ^ d / (d ! : ℝ)) * (s ^ m / (m ! : ℝ)) := by
    have hfac_ge : d ! * m ! ≤ (m + d)! := by
      have hch := Nat.add_choose_mul_factorial_mul_factorial m d
      have hpos : 1 ≤ (m + d).choose d := Nat.choose_pos (Nat.le_add_left d m)
      nlinarith
    have hfac_geR : (d ! : ℝ) * (m ! : ℝ) ≤ ((m + d)! : ℝ) := by exact_mod_cast hfac_ge
    rw [norm_div, norm_pow, Complex.norm_natCast, hw₂_norm, pow_add]
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hfac_geR).trans_eq (by ring)
  have htail_bound :
      ‖Complex.exp w₂ - ∑ j ∈ Finset.range d, w₂ ^ j / (j ! : ℂ)‖ ≤
        (s ^ d / (d ! : ℝ)) * Real.exp s := by
    rw [htail_eq]
    have h2 := htail_norm_summable.tsum_le_tsum hterm_le (hreal_exp.summable.mul_left _)
    have h3 : ∑' m : ℕ, (s ^ d / (d ! : ℝ)) * (s ^ m / (m ! : ℝ)) =
        (s ^ d / (d ! : ℝ)) * Real.exp s := by
      rw [tsum_mul_left, hreal_exp.tsum_eq]
    exact (norm_tsum_le_tsum_norm htail_norm_summable).trans (h2.trans_eq h3)
  have hfactor :
      2 * (Real.sqrt (x1Opt k) : ℂ) * Complex.exp (Complex.I * ((ξ₁ / 2 : ℝ) : ℂ)) *
          Complex.exp ((Real.sqrt (x2Opt k) : ℂ) * Complex.exp (Complex.I * ((ξ₂ / 2 : ℝ) : ℂ))) -
        2 * ∑ j ∈ Finset.range d, ZTerm k ξ₁ ξ₂ j =
      (2 : ℂ) * w₁ * (Complex.exp w₂ - ∑ j ∈ Finset.range d, w₂ ^ j / (j ! : ℂ)) := by
    rw [hsum_Z]
    dsimp only [w₁, w₂]
    ring
  rw [hfactor, norm_mul, norm_mul, Complex.norm_ofNat, hw₁_norm]
  calc
    2 * Real.sqrt (x1Opt k) * ‖Complex.exp w₂ - ∑ j ∈ Finset.range d, w₂ ^ j / (j ! : ℂ)‖
        ≤ 2 * Real.sqrt (x1Opt k) * ((s ^ d / (d ! : ℝ)) * Real.exp s) :=
          mul_le_mul_of_nonneg_left htail_bound (by positivity)
    _ = 2 * (Real.sqrt (x1Opt k) * Real.exp s) * (s ^ d / (d ! : ℝ)) := by ring
    _ = 2 * (k : ℝ) * (s ^ d / (d ! : ℝ)) := by
          rw [sqrt_x1Opt_mul_exp_sqrt_x2Opt hk]

/-- Vanishing of the degree-`dCutB k` truncation tail `2k √(x2Opt k)^d / d! → 0`. -/
theorem tendsto_prefactorTail_dCutB :
    Tendsto
      (fun k : ℕ ↦ 2 * (k : ℝ) * (Real.sqrt (x2Opt k) ^ (dCutB k) / ((dCutB k)! : ℝ)))
      atTop (nhds 0) := by
  have hlog_nat : Tendsto (fun k : ℕ ↦ Real.log (k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll_nat : Tendsto (fun k : ℕ ↦ Real.log (Real.log (k : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_nat
  have hratio_log : Tendsto (fun x : ℝ ↦ Real.log x / x ^ (1 / 4 : ℝ)) atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero
  have hdom_lim :
      Tendsto (fun k : ℕ ↦ 2 * Real.exp (-(1 / 8 : ℝ) * Real.log (k : ℝ))) atTop (nhds 0) := by
    have hmul := Tendsto.const_mul_atTop_of_neg (by norm_num : -(1 / 8 : ℝ) < 0) hlog_nat
    simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp hmul).const_mul 2
  refine squeeze_zero' (Filter.Eventually.of_forall fun k ↦ by positivity) ?_ hdom_lim
  let c0 : ℝ := 3 / (2 * Real.exp 1)
  have hc0_pos : 0 < c0 := by positivity
  filter_upwards [eventually_ge_atTop 3, eventually_two_le_dCutB,
    hlog_nat.eventually_gt_atTop 1, hll_nat.eventually_gt_atTop 0,
    tendsto_log_div_log_log_atTop.eventually_ge_atTop 2,
    (tendsto_order.mp (hratio_log.comp hlog_nat)).2 (c0 / 2) (by positivity)]
    with k hk3 hd2 hlog_gt1 hll_pos hL_LL2 hll_small
  let L : ℝ := Real.log (k : ℝ)
  let LL : ℝ := Real.log L
  have hd_ge_half : (3 / 2 : ℝ) * (L / LL) ≤ (dCutB k : ℝ) := by
    have hfl_gt : 2 * L / LL - 1 < (dCutB k : ℝ) := by
      dsimp [dCutB, L, LL]; exact Nat.sub_one_lt_floor _
    linarith [hL_LL2, show 2 * L / LL = 2 * (L / LL) by ring]
  have hd_div_ge : Real.exp ((3 / 4 : ℝ) * LL) ≤ (dCutB k : ℝ) / Real.exp 1 := by
    have hpow_eq : Real.exp ((3 / 4 : ℝ) * LL) = L ^ (3 / 4 : ℝ) := by
      dsimp [LL]; rw [mul_comm, Real.exp_mul, Real.exp_log (by linarith)]
    have hL_split : L = L ^ (1 / 4 : ℝ) * L ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add (by linarith)]; norm_num
    have hll_le_c0 : LL ≤ (c0 / 2) * L ^ (1 / 4 : ℝ) :=
      ((div_lt_iff₀ (Real.rpow_pos_of_pos (by linarith) _)).mp hll_small).le
    have hdiv_ge : L ^ (3 / 4 : ℝ) ≤ (3 / 2 : ℝ) / Real.exp 1 * (L / LL) := by
      rw [show L ^ (3 / 4 : ℝ) = ((3 / 2 : ℝ) / Real.exp 1) * (L ^ (3 / 4 : ℝ) / c0) by
        dsimp [c0]; field_simp [(Real.exp_pos 1).ne']]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [div_le_div_iff₀ hc0_pos hll_pos]
      calc L ^ (3 / 4 : ℝ) * LL
          ≤ L ^ (3 / 4 : ℝ) * ((c0 / 2) * L ^ (1 / 4 : ℝ)) := by gcongr
        _ = (c0 / 2) * (L ^ (1 / 4 : ℝ) * L ^ (3 / 4 : ℝ)) := by ring
        _ = (c0 / 2) * L := by rw [← hL_split]
        _ ≤ L * c0 := by nlinarith [show 0 ≤ c0 by positivity, show 0 ≤ L by linarith]
    have hstep : (3 / 2 : ℝ) / Real.exp 1 * (L / LL) ≤ (dCutB k : ℝ) / Real.exp 1 := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hd_ge_half (Real.exp_pos 1).le
    exact hpow_eq.symm ▸ hdiv_ge.trans hstep
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi * (dCutB k : ℝ)) := by
    rw [Real.one_le_sqrt]
    have hdR : (2 : ℝ) ≤ (dCutB k : ℝ) := by exact_mod_cast hd2
    nlinarith [Real.two_le_pi]
  have hst_le : ((dCutB k : ℝ) / Real.exp 1) ^ (dCutB k) ≤ ((dCutB k)! : ℝ) := by
    calc ((dCutB k : ℝ) / Real.exp 1) ^ (dCutB k)
        = 1 * ((dCutB k : ℝ) / Real.exp 1) ^ (dCutB k) := (one_mul _).symm
      _ ≤ Real.sqrt (2 * Real.pi * (dCutB k : ℝ)) *
            ((dCutB k : ℝ) / Real.exp 1) ^ (dCutB k) := by gcongr
      _ ≤ ((dCutB k)! : ℝ) := stirling_factorial_lower (dCutB k)
  have hpow_exp :
      (k : ℝ) * Real.exp ((1 / 8 : ℝ) * L) ≤ ((dCutB k : ℝ) / Real.exp 1) ^ (dCutB k) := by
    have h1 := pow_le_pow_left₀ (Real.exp_pos _).le hd_div_ge (dCutB k)
    have h2 : Real.exp ((dCutB k : ℝ) * ((3 / 4 : ℝ) * LL)) =
        (Real.exp ((3 / 4 : ℝ) * LL)) ^ (dCutB k) := Real.exp_nat_mul _ _
    have h3 : (9 / 8 : ℝ) * L ≤ (dCutB k : ℝ) * ((3 / 4 : ℝ) * LL) := by
      have hmul_cancel : ((3 / 2 : ℝ) * (L / LL)) * ((3 / 4 : ℝ) * LL) = (9 / 8 : ℝ) * L := by
        calc ((3 / 2 : ℝ) * (L / LL)) * ((3 / 4 : ℝ) * LL)
            = (9 / 8 : ℝ) * ((L / LL) * LL) := by ring
          _ = (9 / 8 : ℝ) * L := by rw [div_mul_cancel₀ _ hll_pos.ne']
      rw [← hmul_cancel]
      gcongr
    have hk_exp : (k : ℝ) = Real.exp L :=
      (Real.exp_log (by exact_mod_cast (by omega : 0 < k))).symm
    have h4 : (k : ℝ) * Real.exp ((1 / 8 : ℝ) * L) = Real.exp ((9 / 8 : ℝ) * L) := by
      rw [hk_exp, ← Real.exp_add]; congr 1; ring
    exact h4.symm ▸ (Real.exp_le_exp.mpr h3).trans (h2.symm ▸ h1)
  have hfac_ge : (k : ℝ) * Real.exp ((1 / 8 : ℝ) * L) ≤ ((dCutB k)! : ℝ) :=
    hpow_exp.trans hst_le
  have hsqrt_x2_le : Real.sqrt (x2Opt k) ^ (dCutB k) ≤ 1 :=
    pow_le_one₀ (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr (x2Opt_le_one k))
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hden_pos : (0 : ℝ) < (k : ℝ) * Real.exp ((1 / 8 : ℝ) * L) := by positivity
  calc 2 * (k : ℝ) * (Real.sqrt (x2Opt k) ^ (dCutB k) / ((dCutB k)! : ℝ))
      ≤ 2 * (k : ℝ) * (1 / ((dCutB k)! : ℝ)) := by gcongr
    _ ≤ 2 * (k : ℝ) * (1 / ((k : ℝ) * Real.exp ((1 / 8 : ℝ) * L))) := by gcongr
    _ = 2 * Real.exp (-(1 / 8 : ℝ) * Real.log (k : ℝ)) := by
          dsimp [L]; rw [neg_mul, Real.exp_neg]; field_simp [hk_ne]

/-- Quadratic Taylor remainder `prefactorErr k ξ₁ ξ₂` in `\eqref{3.07}`. -/
noncomputable def prefactorErr (k : ℕ) (ξ₁ ξ₂ : ℝ) : ℂ :=
  2 * (∑ j ∈ Finset.range (dCutB k), ZTerm k ξ₁ ξ₂ j) - (2 * (k : ℝ) : ℂ) -
    Complex.I * (((k : ℝ) * ξ₁ + ((k - 1 : ℕ) : ℝ) * ξ₂ : ℝ) : ℂ) +
    (((k : ℝ) / 4 * quadFormB k ξ₁ ξ₂ : ℝ) : ℂ)

/-- Definitional formula for `prefactorErr`. -/
theorem prefactorErr_def (k : ℕ) (ξ₁ ξ₂ : ℝ) :
    prefactorErr k ξ₁ ξ₂ =
      2 * (∑ j ∈ Finset.range (dCutB k), ZTerm k ξ₁ ξ₂ j) - (2 * (k : ℝ) : ℂ) -
        Complex.I * (((k : ℝ) * ξ₁ + ((k - 1 : ℕ) : ℝ) * ξ₂ : ℝ) : ℂ) +
        (((k : ℝ) / 4 * quadFormB k ξ₁ ξ₂ : ℝ) : ℂ) := by rfl

/-- Exact prefactor identity `\eqref{3.06}`–`\eqref{3.07}` with `prefactorErr`. -/
theorem prefactor_eq_exp_quadFormB_mul {k : ℕ} (_hk : 2 ≤ k) (ξ₁ ξ₂ : ℝ) :
    ((z1Ang k ξ₁ ^ k)⁻¹ * (z2Ang k ξ₂ ^ (k - 1))⁻¹ *
        ∏ j ∈ Finset.range (dCutB k), Complex.exp (2 * ZTerm k ξ₁ ξ₂ j)) =
      ((Real.exp (2 * (k : ℝ)) / (x1Opt k ^ k * x2Opt k ^ (k - 1)) *
          Real.exp (-(k : ℝ) / 4 * quadFormB k ξ₁ ξ₂) : ℝ) : ℂ) *
        Complex.exp (prefactorErr k ξ₁ ξ₂) := by
  have hz1_inv : (z1Ang k ξ₁ ^ k)⁻¹ =
      ((x1Opt k ^ k : ℝ)⁻¹ : ℂ) * Complex.exp (-Complex.I * ((k : ℝ) * ξ₁ : ℝ)) := by
    rw [z1Ang_def, mul_pow, ← Complex.exp_nat_mul, mul_inv, ← Complex.exp_neg]
    congr 1
    · push_cast; rfl
    · congr 1; push_cast; ring
  have hz2_inv : (z2Ang k ξ₂ ^ (k - 1))⁻¹ = ((x2Opt k ^ (k - 1) : ℝ)⁻¹ : ℂ) *
      Complex.exp (-Complex.I * (((k - 1 : ℕ) : ℝ) * ξ₂ : ℝ)) := by
    rw [z2Ang_def, mul_pow, ← Complex.exp_nat_mul, mul_inv, ← Complex.exp_neg]
    congr 1
    · push_cast; rfl
    · congr 1; push_cast; ring
  have hprod_exp : ∏ j ∈ Finset.range (dCutB k), Complex.exp (2 * ZTerm k ξ₁ ξ₂ j) =
      Complex.exp (2 * ∑ j ∈ Finset.range (dCutB k), ZTerm k ξ₁ ξ₂ j) := by
    rw [← Complex.exp_sum, ← Finset.mul_sum]
  have hrhs_real :
      ((Real.exp (2 * (k : ℝ)) / (x1Opt k ^ k * x2Opt k ^ (k - 1)) *
          Real.exp (-(k : ℝ) / 4 * quadFormB k ξ₁ ξ₂) : ℝ) : ℂ) =
        ((x1Opt k ^ k : ℝ)⁻¹ : ℂ) * ((x2Opt k ^ (k - 1) : ℝ)⁻¹ : ℂ) *
          (Complex.exp (2 * (k : ℝ) : ℂ) *
            Complex.exp (((-(k : ℝ) / 4 * quadFormB k ξ₁ ξ₂ : ℝ) : ℂ))) := by
    push_cast
    rw [div_eq_mul_inv, mul_inv]
    ring
  have hexp_sum :
      Complex.exp (-Complex.I * ((k : ℝ) * ξ₁ : ℝ)) *
          Complex.exp (-Complex.I * (((k - 1 : ℕ) : ℝ) * ξ₂ : ℝ)) *
          Complex.exp (2 * ∑ j ∈ Finset.range (dCutB k), ZTerm k ξ₁ ξ₂ j) =
        Complex.exp (2 * (k : ℝ) : ℂ) *
          Complex.exp (((-(k : ℝ) / 4 * quadFormB k ξ₁ ξ₂ : ℝ) : ℂ)) *
          Complex.exp (prefactorErr k ξ₁ ξ₂) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    rw [prefactorErr_def]
    push_cast
    ring
  rw [hz1_inv, hz2_inv, hprod_exp, hrhs_real]
  linear_combination ((x1Opt k ^ k : ℝ)⁻¹ : ℂ) * ((x2Opt k ^ (k - 1) : ℝ)⁻¹ : ℂ) * hexp_sum

private theorem norm_exp_sub_quad_le {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖Complex.exp z - (1 + z + z ^ 2 / 2)‖ ≤ ‖z‖ ^ 3 := by
  have hcb := Complex.exp_bound hz (n := 3) (by decide : 0 < 3)
  have hsum3 : ∑ m ∈ Finset.range 3, z ^ m / (m ! : ℂ) = 1 + z + z ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum3] at hcb
  have hcoeff : ((Nat.succ 3 : ℝ) * (3! * 3 : ℝ)⁻¹) ≤ 1 := by norm_num [Nat.factorial]
  exact hcb.trans ((mul_le_mul_of_nonneg_left hcoeff (pow_nonneg (norm_nonneg z) 3)).trans_eq
    (mul_one _))

/-- Uniform vanishing of `prefactorErr k ξ₁ ξ₂` on the inner disk `ξ₁^2 + ξ₂^2 ≤ rCut k ε ^ 2`
for `ε ∈ (0, 1 / 6)`. -/
theorem prefactorErr_tendsto_zero {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 6)) :
    ∃ E : ℕ → ℝ, Tendsto E atTop (nhds 0) ∧
      ∀ᶠ k : ℕ in atTop, ∀ ξ₁ ξ₂ : ℝ, ξ₁ ^ 2 + ξ₂ ^ 2 ≤ (rCut k ε) ^ 2 →
        ‖prefactorErr k ξ₁ ξ₂‖ ≤ E k := by
  let E : ℕ → ℝ := fun k ↦
    2 * (k : ℝ) * (Real.sqrt (x2Opt k) ^ (dCutB k) / ((dCutB k)! : ℝ)) +
      22 * (k : ℝ) * (rCut k ε) ^ 3
  refine ⟨E, ?_, ?_⟩
  · have hcube_lim : Tendsto (fun k : ℕ ↦ 22 * ((k : ℝ) * (rCut k ε) ^ 3)) atTop (nhds 0) := by
      have hrp : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (-(1 / 2 - 3 * ε))) atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop (by linarith [hε.2] : 0 < 1 / 2 - 3 * ε)).comp
          tendsto_natCast_atTop_atTop
      have hconst : Tendsto (fun k : ℕ ↦ 22 * (k : ℝ) ^ (-(1 / 2 - 3 * ε))) atTop (nhds 0) := by
        simpa only [mul_zero] using hrp.const_mul 22
      refine hconst.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with k hk1
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
      have hpow : (k : ℝ) * (rCut k ε) ^ 3 = (k : ℝ) ^ (-(1 / 2 - 3 * ε)) := by
        rw [rCut_def, ← Real.rpow_natCast ((k : ℝ) ^ (-(1 / 2 : ℝ) + ε)) 3,
          ← Real.rpow_mul hk_pos.le]
        nth_rw 1 [← Real.rpow_one (k : ℝ)]
        rw [← Real.rpow_add hk_pos]
        congr 1; norm_num; ring
      rw [hpow]
    simpa only [E, add_zero, mul_assoc] using tendsto_prefactorTail_dCutB.add hcube_lim
  · have hr_lim := tendsto_rCut_zero (by linarith [hε.2] : ε < 1 / 2)
    filter_upwards [eventually_ge_atTop 1,
      (tendsto_order.mp hr_lim).2 (1 / 2 : ℝ) (by norm_num)] with k hk1 hr_half ξ₁ ξ₂ hξ
    let r : ℝ := rCut k ε
    have hr_nn : 0 ≤ r := rCut_nonneg k ε
    have hr_le1 : r ≤ 1 := by linarith
    obtain ⟨hξ₁_le, hξ₂_le⟩ := inner_coords_abs_le_rCut hξ
    let s : ℝ := Real.sqrt (x2Opt k)
    have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
    have hs_le : s ≤ 1 := Real.sqrt_le_one.mpr (x2Opt_le_one k)
    have hks : (k : ℝ) * s = ((k - 1 : ℕ) : ℝ) := by
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp [s]
      rw [sqrt_x2Opt hk1, Nat.cast_sub hk1, Nat.cast_one]
      field_simp [hk_ne]
    let η₁ : ℂ := Complex.I * ((ξ₁ / 2 : ℝ) : ℂ)
    let η₂ : ℂ := Complex.I * ((ξ₂ / 2 : ℝ) : ℂ)
    let w : ℂ := η₁ + (s : ℂ) * (Complex.exp η₂ - 1)
    let T : ℂ :=
      2 * (Real.sqrt (x1Opt k) : ℂ) * Complex.exp (Complex.I * ((ξ₁ / 2 : ℝ) : ℂ)) *
        Complex.exp ((Real.sqrt (x2Opt k) : ℂ) * Complex.exp (Complex.I * ((ξ₂ / 2 : ℝ) : ℂ)))
    have hT_eq : T = (2 * (k : ℝ) : ℂ) * Complex.exp w := by
      have hk_exp : (Real.sqrt (x1Opt k) : ℂ) * Complex.exp (s : ℂ) = (k : ℂ) := by
        rw [← Complex.ofReal_exp, ← Complex.ofReal_mul, sqrt_x1Opt_mul_exp_sqrt_x2Opt hk1,
          Complex.ofReal_natCast]
      have hexp_eq : Complex.exp (Complex.I * ((ξ₁ / 2 : ℝ) : ℂ)) *
          Complex.exp ((Real.sqrt (x2Opt k) : ℂ) * Complex.exp (Complex.I * ((ξ₂ / 2 : ℝ) : ℂ))) =
          Complex.exp (s : ℂ) * Complex.exp w := by
        dsimp [w, η₁, η₂, s]
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1; ring
      dsimp [T]
      rw [mul_assoc (2 * (Real.sqrt (x1Opt k) : ℂ)), hexp_eq, ← mul_assoc, mul_assoc (2 : ℂ),
        hk_exp]
    let L : ℂ :=
      1 + Complex.I * (((ξ₁ + s * ξ₂) / 2 : ℝ) : ℂ) - ((quadFormB k ξ₁ ξ₂ / 8 : ℝ) : ℂ)
    have h2kL_eq : (2 * (k : ℝ) : ℂ) * L =
        (2 * (k : ℝ) : ℂ) + Complex.I * (((k : ℝ) * ξ₁ + ((k - 1 : ℕ) : ℝ) * ξ₂ : ℝ) : ℂ) -
          (((k : ℝ) / 4 * quadFormB k ξ₁ ξ₂ : ℝ) : ℂ) := by
      have hksC : ((k : ℝ) : ℂ) * (s : ℂ) = (((k - 1 : ℕ) : ℝ) : ℂ) := by exact_mod_cast hks
      dsimp [L]
      push_cast
      linear_combination Complex.I * (ξ₂ : ℂ) * hksC
    have hη₁_norm : ‖η₁‖ ≤ r / 2 := by
      dsimp [η₁]
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hη₂_norm : ‖η₂‖ ≤ r / 2 := by
      dsimp [η₂]
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    let e₂ : ℂ := Complex.exp η₂ - (1 + η₂ + η₂ ^ 2 / 2)
    have he₂_bd : ‖e₂‖ ≤ r ^ 3 :=
      (norm_exp_sub_quad_le (by linarith)).trans
        (pow_le_pow_left₀ (norm_nonneg _) (by linarith) 3)
    have hse₂_bd : ‖(s : ℂ) * e₂‖ ≤ r ^ 3 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_nn]
      exact (mul_le_mul hs_le he₂_bd (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    let u : ℂ := η₁ + (s : ℂ) * η₂
    let v : ℂ := (s : ℂ) * (η₂ ^ 2 / 2) + (s : ℂ) * e₂
    have hw_uv : w = u + v := by dsimp [w, u, v, e₂]; ring
    have hu_norm : ‖u‖ ≤ r := by
      have hsη : ‖(s : ℂ) * η₂‖ = s * ‖η₂‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_nn]
      have hadd := (norm_add_le η₁ ((s : ℂ) * η₂)).trans_eq (congrArg (‖η₁‖ + ·) hsη)
      have hmul := mul_le_mul hs_le hη₂_norm (norm_nonneg _) zero_le_one
      linarith
    have hv_norm : ‖v‖ ≤ r ^ 2 := by
      have h1 : ‖(s : ℂ) * (η₂ ^ 2 / 2)‖ ≤ r ^ 2 / 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_nn, norm_div, norm_pow,
          Complex.norm_ofNat]
        have hsq : ‖η₂‖ ^ 2 ≤ (r / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hη₂_norm 2
        have hle := mul_le_mul hs_le (div_le_div_of_nonneg_right hsq zero_le_two)
          (by positivity) zero_le_one
        nlinarith [sq_nonneg r]
      have hr3_le : r ^ 3 ≤ r ^ 2 / 2 := by nlinarith [sq_nonneg r]
      exact (norm_add_le _ _).trans (by linarith)
    have hw_norm : ‖w‖ ≤ 2 * r := by
      rw [hw_uv]
      have hr2_le : r ^ 2 ≤ r := by nlinarith
      exact (norm_add_le _ _).trans (by linarith)
    have hexp_w_bd : ‖Complex.exp w - (1 + w + w ^ 2 / 2)‖ ≤ 8 * r ^ 3 := by
      have hle := (norm_exp_sub_quad_le (by linarith)).trans
        (pow_le_pow_left₀ (norm_nonneg _) hw_norm 3)
      linarith [show (2 * r) ^ 3 = 8 * r ^ 3 by ring]
    have hpoly_id : 1 + w + w ^ 2 / 2 - L = (s : ℂ) * e₂ + u * v + v ^ 2 / 2 := by
      have hL_eq : L = 1 + u + (s : ℂ) * (η₂ ^ 2 / 2) + u ^ 2 / 2 := by
        have hq : ((quadFormB k ξ₁ ξ₂ : ℝ) : ℂ) =
            ((ξ₁ + s * ξ₂ : ℝ) : ℂ) ^ 2 + (s : ℂ) * (ξ₂ : ℂ) ^ 2 := by
          rw [quadFormB_eq_sq_add]; push_cast; rfl
        dsimp [L, u, η₁, η₂]
        push_cast
        rw [hq]
        push_cast
        linear_combination
          (-(ξ₁ + s * ξ₂ : ℂ) ^ 2 / 8 - (s : ℂ) * (ξ₂ : ℂ) ^ 2 / 8) * Complex.I_sq
      rw [hw_uv, hL_eq]
      dsimp [v]
      ring
    have hpoly_bd : ‖1 + w + w ^ 2 / 2 - L‖ ≤ 3 * r ^ 3 := by
      rw [hpoly_id]
      have h2 : ‖u * v‖ ≤ r ^ 3 := by
        rw [norm_mul]
        exact (mul_le_mul hu_norm hv_norm (norm_nonneg _) hr_nn).trans_eq (by ring)
      have h3 : ‖v ^ 2 / 2‖ ≤ r ^ 3 := by
        rw [norm_div, norm_pow, Complex.norm_ofNat]
        have hsq : ‖v‖ ^ 2 ≤ (r ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv_norm 2
        have hr4 : (r ^ 2) ^ 2 / 2 ≤ r ^ 3 := by nlinarith [sq_nonneg r]
        linarith
      exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) h3)).trans (by linarith)
    have hT_bd : ‖T - (2 * (k : ℝ) : ℂ) * L‖ ≤ 22 * (k : ℝ) * r ^ 3 := by
      have hnorm2k : ‖(2 * (k : ℝ) : ℂ)‖ = 2 * (k : ℝ) := by
        rw [show (2 * (k : ℝ) : ℂ) = (((2 * (k : ℝ)) : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [hT_eq, ← mul_sub, norm_mul, hnorm2k]
      have hexp_L : ‖Complex.exp w - L‖ ≤ 11 * r ^ 3 := by
        rw [show Complex.exp w - L =
          (Complex.exp w - (1 + w + w ^ 2 / 2)) + (1 + w + w ^ 2 / 2 - L) by ring]
        exact (norm_add_le _ _).trans (by linarith)
      nlinarith [mul_le_mul_of_nonneg_left hexp_L (by positivity : 0 ≤ 2 * (k : ℝ))]
    have htail_bd : ‖2 * ∑ j ∈ Finset.range (dCutB k), ZTerm k ξ₁ ξ₂ j - T‖ ≤
        2 * (k : ℝ) * (Real.sqrt (x2Opt k) ^ (dCutB k) / ((dCutB k)! : ℝ)) := by
      rw [norm_sub_rev]
      exact prefactorTail_norm_le hk1 (dCutB k) ξ₁ ξ₂
    rw [show prefactorErr k ξ₁ ξ₂ =
      (2 * ∑ j ∈ Finset.range (dCutB k), ZTerm k ξ₁ ξ₂ j - T) +
        (T - (2 * (k : ℝ) : ℂ) * L) by rw [prefactorErr_def, h2kL_eq]; ring]
    exact (norm_add_le _ _).trans (add_le_add htail_bd hT_bd)

end Papers.arxiv_2312_01190
