module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Reynolds, "Extended
   Blumberg-Dieckmann Series", arXiv:2306.12565, https://arxiv.org/abs/2306.12565. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12565.CubeRootTriplicationBounds
public import Papers.arxiv_2306_12565.CubeRootBranchBounds
public import Papers.arxiv_2306_12565.Ex6BranchBounds
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-!
# Log-Gamma and Digamma Cube-Root Evaluations (`arXiv:2306.12565`)

Formalizes Examples 5 (`0 < a.re`), 6 (disproof at $a = 3/2$ and sharp repair for
$2 < \mathrm{Re}(a)$ and real $2 < a$), 20 (exponential form on `0 < a.re`, logarithmic repair
on `1 / 2 < a.re` and real `0 < a`, and complex branch-cut counterexample), and 21 (`0 < a.re`)
from Robert Reynolds, *Extended Blumberg–Dieckmann Series* (`arXiv:2306.12565`) under standard
Lean axioms (see `Papers/arxiv_2306_12565/GammaRatioEvaluations.lean` for Examples 11, 26, 27,
and 30).

## Main declarations

- `Papers.arxiv_2306_12565.deriv_hurwitzLerchCont_cube_root_triplication`,
  `Papers.arxiv_2306_12565.deriv_hurwitzLerchCont_cube_root_triplication_real`: Example 5
  (`main.tex:268-276`).
- `Papers.arxiv_2306_12565.exp_deriv_hurwitzLerchCont_cube_root_log_gamma`,
  `Papers.arxiv_2306_12565.deriv_hurwitzLerchCont_cube_root_log_gamma`,
  `Papers.arxiv_2306_12565.deriv_hurwitzLerchCont_cube_root_log_gamma_real`,
  `Papers.arxiv_2306_12565.ex20_complex_counterexample`: Example 20 (`main.tex:510-520`).
- `Papers.arxiv_2306_12565.ex6_counterexample`,
  `Papers.arxiv_2306_12565.ex6_evaluation`,
  `Papers.arxiv_2306_12565.ex6_evaluation_complex`: Example 6 counterexample at $a = 3/2$
  and sharp evaluations for $2 < a$ and $2 < \mathrm{Re}(a)$ (`main.tex:281-293`).
- `Papers.arxiv_2306_12565.hurwitzLerchCont_cube_root_one_eq_digamma`: Example 21
  (`main.tex:525-532`).

## Source correspondence (`main.tex`)

- `main.tex:268-279` (Example 5), `main.tex:281-296` (Example 6),
  `main.tex:510-535` (Examples 20–21).

## Formalization Notes

See `README.md#formalization-notes` for Example 6 (`main.tex:281-293`, fails at $a = 3/2$ and
holds on $2 < \mathrm{Re}(a)$) and Example 20 (`main.tex:510-520`, fails on the strip
$0 < \mathrm{Re}(a) < 1/2$ and holds in complex log form on $1/2 < \mathrm{Re}(a)$).
-/

public section

open Complex Real Set Filter Topology MeasureTheory
open scoped BigOperators

namespace Papers.arxiv_2306_12565

/-- Alternating Hurwitz–Lerch evaluation at `z = -1, s = 1` in terms of `Complex.digamma`. -/
lemma hurwitzLerchCont_neg_one_one {a : ℂ} (ha : 0 < a.re) :
    Complex.hurwitzLerchCont (-1) 1 a =
      (Complex.digamma ((a + 1) / 2) - Complex.digamma (a / 2)) / 2 := by
  rw [hurwitzLerchCont_neg_one_eq_hurwitzZetaReg ha (by norm_num),
    Complex.hurwitzZetaReg_one_eq_neg_digamma (by simp; linarith),
    Complex.hurwitzZetaReg_one_eq_neg_digamma (by simp; linarith),
    Complex.cpow_neg, Complex.cpow_one]; ring

/-! ### Example 5 (`main.tex:268-276`) -/

/-- **Example 5 (`main.tex:268-276`)**: complex cube-root `hurwitzLerchCont` derivative identity
in terms of `Complex.log` and `Complex.Gamma` on `{a : ℂ | 0 < a.re}`. -/
theorem deriv_hurwitzLerchCont_cube_root_triplication {a : ℂ} (ha : 0 < a.re) :
    (-1 : ℂ) ^ (1 / 3 : ℂ) *
        deriv (fun s ↦ Complex.hurwitzLerchCont ((-1 : ℂ) ^ (2 / 3 : ℂ)) s a) 0 -
      (-1 : ℂ) ^ (2 / 3 : ℂ) *
        deriv (fun s ↦ Complex.hurwitzLerchCont (-(-1 : ℂ) ^ (1 / 3 : ℂ)) s a) 0 =
      Complex.log (2 * (Real.pi : ℂ) * (3 : ℂ) ^ (1 / 2 - a) * Complex.Gamma a /
        Complex.Gamma ((a + 1) / 3) ^ 3) := by
  have him := abs_lt.mp (abs_im_deriv_cube_root_triplication_lt_pi ha)
  rw [← exp_deriv_cube_root_triplication ha, Complex.log_exp him.1 him.2.le]

/-- **Example 5 Real Specialization (`main.tex:268-276`)**: real-logarithm form for `0 < a`. -/
theorem deriv_hurwitzLerchCont_cube_root_triplication_real {a : ℝ} (ha : 0 < a) :
    (-1 : ℂ) ^ (1 / 3 : ℂ) *
        deriv (fun s ↦ Complex.hurwitzLerchCont ((-1 : ℂ) ^ (2 / 3 : ℂ)) s (a : ℂ)) 0 -
      (-1 : ℂ) ^ (2 / 3 : ℂ) *
        deriv (fun s ↦ Complex.hurwitzLerchCont (-(-1 : ℂ) ^ (1 / 3 : ℂ)) s (a : ℂ)) 0 =
      ((Real.log (2 * Real.pi * (3 : ℝ) ^ (1 / 2 - a) * Real.Gamma a /
        Real.Gamma ((a + 1) / 3) ^ 3) : ℝ) : ℂ) := by
  rw [deriv_hurwitzLerchCont_cube_root_triplication (a := (a : ℂ)) (by simp [ha])]
  have hpow : (3 : ℂ) ^ (1 / 2 - (a : ℂ)) = (((3 : ℝ) ^ (1 / 2 - a) : ℝ) : ℂ) := by
    rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num,
      show (1 / 2 - (a : ℂ)) = ((1 / 2 - a : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by norm_num)]
  have hga : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
  have hga13 : 0 < Real.Gamma ((a + 1) / 3) := Real.Gamma_pos_of_pos (by positivity)
  rw [Complex.Gamma_ofReal, show ((a : ℂ) + 1) / 3 = (((a + 1) / 3 : ℝ) : ℂ) by push_cast; rfl,
    Complex.Gamma_ofReal, hpow,
    show 2 * (Real.pi : ℂ) * (((3 : ℝ) ^ (1 / 2 - a) : ℝ) : ℂ) * (Real.Gamma a : ℂ) /
        (Real.Gamma ((a + 1) / 3) : ℂ) ^ 3 =
      ((2 * Real.pi * (3 : ℝ) ^ (1 / 2 - a) * Real.Gamma a /
        Real.Gamma ((a + 1) / 3) ^ 3 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_log (by positivity)]

/-! ### Examples 20 and 21 (`main.tex:510-532`) -/

private lemma ex20_lhs_eq_zeta {a : ℂ} (ha : 0 < a.re) :
    (-1 : ℂ) ^ (2 / 3 : ℂ) *
        deriv (fun s ↦ Complex.hurwitzLerchCont ((-1 : ℂ) ^ (1 / 3 : ℂ)) s a) 0 -
      (-1 : ℂ) ^ (1 / 3 : ℂ) *
        deriv (fun s ↦ Complex.hurwitzLerchCont (-(-1 : ℂ) ^ (2 / 3 : ℂ)) s a) 0 =
      (Real.log (12 * Real.sqrt 3) : ℂ) +
        (deriv (fun s ↦ Complex.hurwitzZetaCont s ((a + 1) / 2)) 0 -
          deriv (fun s ↦ Complex.hurwitzZetaCont s (a / 2)) 0) +
        3 * (deriv (fun s ↦ Complex.hurwitzZetaCont s ((a + 4) / 6)) 0 -
          deriv (fun s ↦ Complex.hurwitzZetaCont s ((a + 1) / 6)) 0) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hη_norm, hη1, hω_norm, hω1⟩ := eta_cube_props
  have ha_ne : ∀ r : ℕ, (r : ℂ) + a ≠ 0 := natCast_add_ne_zero_of_re_pos ha
  have ha13_pos : 0 < ((a + 1) / 3).re := by simp; linarith
  have ha13_ne : ∀ r : ℕ, (r : ℂ) + (a + 1) / 3 ≠ 0 := natCast_add_ne_zero_of_re_pos ha13_pos
  have hfe : ∀ s : ℂ,
      (-1 : ℂ) ^ (2 / 3 : ℂ) * Complex.hurwitzLerchCont ((-1 : ℂ) ^ (1 / 3 : ℂ)) s a -
        (-1 : ℂ) ^ (1 / 3 : ℂ) *
          Complex.hurwitzLerchCont (-(-1 : ℂ) ^ (2 / 3 : ℂ)) s a =
      -Complex.hurwitzLerchCont (-1) s a -
        (3 : ℂ) ^ (1 - s) * Complex.hurwitzLerchCont (-1) s ((a + 1) / 3) := fun s ↦ by
    have hc := hurwitzLerchCont_cubic_fe (z := -1) (s := s) (a := a)
      (by norm_num) (by norm_num) ha_ne
    rw [show ((-1 : ℂ) ^ 3) = -1 by norm_num, mul_neg_one,
      show -(-1 : ℂ) ^ (1 / 3 : ℂ) * (-1 : ℂ) = (-1 : ℂ) ^ (1 / 3 : ℂ) by ring,
      show (-1 : ℂ) ^ (2 / 3 : ℂ) * (-1 : ℂ) = -(-1 : ℂ) ^ (2 / 3 : ℂ) by ring] at hc
    linear_combination hc
  have hd_pow3 : HasDerivAt (fun s : ℂ ↦ (3 : ℂ) ^ (1 - s)) (-3 * (Real.log 3 : ℂ)) 0 := by
    simpa only [Complex.ofReal_ofNat] using
      hasDerivAt_pos_cpow_one_sub (by norm_num : (0 : ℝ) < 3)
  have hd_lhs := (((Complex.differentiable_hurwitzLerchCont (Or.inr ⟨hη_norm.le, hη1⟩)
      ha_ne 0).hasDerivAt.const_mul ((-1 : ℂ) ^ (2 / 3 : ℂ))).fun_sub
    ((Complex.differentiable_hurwitzLerchCont (Or.inr ⟨hω_norm.le, hω1⟩)
      ha_ne 0).hasDerivAt.const_mul ((-1 : ℂ) ^ (1 / 3 : ℂ)))).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ (hfe s).symm)
  have heq := hd_lhs.unique ((Complex.differentiable_hurwitzLerchCont (z := -1)
    (Or.inr ⟨by norm_num, by norm_num⟩) ha_ne 0).hasDerivAt.fun_neg.fun_sub
    (hd_pow3.fun_mul (Complex.differentiable_hurwitzLerchCont (z := -1)
      (Or.inr ⟨by norm_num, by norm_num⟩) ha13_ne 0).hasDerivAt))
  rw [deriv_hurwitzLerchCont_neg_one_zero ha,
    deriv_hurwitzLerchCont_neg_one_zero ha13_pos,
    Complex.hurwitzLerchCont_zero_weight (Or.inr ⟨by norm_num, by norm_num⟩) ha13_ne,
    show (1 - (0 : ℂ)) = 1 by norm_num, Complex.cpow_one, show (1 : ℂ) - (-1 : ℂ) = 2 by norm_num,
    show (a + 1) / 3 / 2 = (a + 1) / 6 by ring,
    show ((a + 1) / 3 + 1) / 2 = (a + 4) / 6 by ring] at heq
  have h12 : Real.log (12 * Real.sqrt 3) = 2 * Real.log 2 + (3 / 2 : ℝ) * Real.log 3 := by
    rw [Real.log_mul (by norm_num) (Real.sqrt_ne_zero'.mpr (by norm_num)),
      show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.sqrt_eq_rpow, Real.log_rpow (by norm_num)]; ring
  rw [heq, h12]; push_cast; ring

/-- **Example 20 Exponential Form (`main.tex:510-520`)**: exponential evaluation across
`{a : ℂ | 0 < a.re}`. -/
theorem exp_deriv_hurwitzLerchCont_cube_root_log_gamma {a : ℂ} (ha : 0 < a.re) :
    Complex.exp ((-1 : ℂ) ^ (2 / 3 : ℂ) *
        deriv (fun s ↦ Complex.hurwitzLerchCont ((-1 : ℂ) ^ (1 / 3 : ℂ)) s a) 0 -
      (-1 : ℂ) ^ (1 / 3 : ℂ) *
        deriv (fun s ↦ Complex.hurwitzLerchCont (-(-1 : ℂ) ^ (2 / 3 : ℂ)) s a) 0) =
      12 * (Real.sqrt 3 : ℂ) * Complex.Gamma ((a + 1) / 2) * Complex.Gamma ((a + 4) / 6) ^ 3 /
        (Complex.Gamma (a / 2) * Complex.Gamma ((a + 1) / 6) ^ 3) :=
  exp_deriv_cube_root_log_gamma ha

/-- **Example 20 Complex Logarithmic Repair (`main.tex:510-520`)**: holds under principal-branch
`Complex.log` and `Complex.Gamma` on `{a : ℂ | 1 / 2 < a.re}`. -/
theorem deriv_hurwitzLerchCont_cube_root_log_gamma {a : ℂ} (ha : 1 / 2 < a.re) :
    (-1 : ℂ) ^ (2 / 3 : ℂ) *
        deriv (fun s ↦ Complex.hurwitzLerchCont ((-1 : ℂ) ^ (1 / 3 : ℂ)) s a) 0 -
      (-1 : ℂ) ^ (1 / 3 : ℂ) *
        deriv (fun s ↦ Complex.hurwitzLerchCont (-(-1 : ℂ) ^ (2 / 3 : ℂ)) s a) 0 =
      Complex.log (12 * (Real.sqrt 3 : ℂ) * Complex.Gamma ((a + 1) / 2) *
        Complex.Gamma ((a + 4) / 6) ^ 3 /
        (Complex.Gamma (a / 2) * Complex.Gamma ((a + 1) / 6) ^ 3)) := by
  have him := abs_lt.mp (abs_im_deriv_cube_root_log_gamma_lt_pi ha)
  rw [← exp_deriv_cube_root_log_gamma (by linarith), Complex.log_exp him.1 him.2.le]

/-- **Example 20 Real Specialization (`main.tex:510-520`)**: real-logarithm form for `0 < a`. -/
theorem deriv_hurwitzLerchCont_cube_root_log_gamma_real {a : ℝ} (ha : 0 < a) :
    (-1 : ℂ) ^ (2 / 3 : ℂ) *
        deriv (fun s ↦ Complex.hurwitzLerchCont ((-1 : ℂ) ^ (1 / 3 : ℂ)) s (a : ℂ)) 0 -
      (-1 : ℂ) ^ (1 / 3 : ℂ) *
        deriv (fun s ↦ Complex.hurwitzLerchCont (-(-1 : ℂ) ^ (2 / 3 : ℂ)) s (a : ℂ)) 0 =
      ((Real.log (12 * Real.sqrt 3 * Real.Gamma ((a + 1) / 2) * Real.Gamma ((a + 4) / 6) ^ 3 /
        (Real.Gamma (a / 2) * Real.Gamma ((a + 1) / 6) ^ 3)) : ℝ) : ℂ) := by
  rw [ex20_lhs_eq_zeta (a := (a : ℂ)) (by simp [ha]),
    show (((a : ℂ) + 1) / 2) = (((a + 1) / 2 : ℝ) : ℂ) by push_cast; rfl,
    show ((a : ℂ) / 2) = ((a / 2 : ℝ) : ℂ) by push_cast; rfl,
    show (((a : ℂ) + 4) / 6) = (((a + 4) / 6 : ℝ) : ℂ) by push_cast; rfl,
    show (((a : ℂ) + 1) / 6) = (((a + 1) / 6 : ℝ) : ℂ) by push_cast; rfl,
    Complex.deriv_hurwitzZetaCont_zero (by positivity),
    Complex.deriv_hurwitzZetaCont_zero (by positivity),
    Complex.deriv_hurwitzZetaCont_zero (by positivity),
    Complex.deriv_hurwitzZetaCont_zero (by positivity)]
  have gp : ∀ {u : ℝ}, 0 < u → Real.Gamma u ≠ 0 := fun hu ↦ (Real.Gamma_pos_of_pos hu).ne'
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (pow_ne_zero 3 (gp (by positivity))),
    Real.log_mul (by positivity) (gp (by positivity)),
    Real.log_mul (gp (by positivity)) (pow_ne_zero 3 (gp (by positivity))),
    Real.log_pow, Real.log_pow]
  push_cast; ring

/-- **Example 20 Counterexample (`main.tex:510-520`)**: there exists `a = 1 / 4 + y * I` in the
right half-plane `0 < a.re` avoiding all Gamma poles and zeros where the principal-branch
`Complex.log` identity fails (`π < Im(LHS a)`). -/
theorem ex20_complex_counterexample :
    ∃ a : ℂ, 0 < a.re ∧
      (∀ m : ℕ, a / 2 ≠ -(m : ℂ)) ∧
      (∀ m : ℕ, (a + 1) / 2 ≠ -(m : ℂ)) ∧
      (∀ m : ℕ, (a + 1) / 6 ≠ -(m : ℂ)) ∧
      (∀ m : ℕ, (a + 4) / 6 ≠ -(m : ℂ)) ∧
      Complex.Gamma (a / 2) ≠ 0 ∧
      Complex.Gamma ((a + 1) / 2) ≠ 0 ∧
      Complex.Gamma ((a + 1) / 6) ≠ 0 ∧
      Complex.Gamma ((a + 4) / 6) ≠ 0 ∧
      (12 * (Real.sqrt 3 : ℂ) * Complex.Gamma ((a + 1) / 2) *
          Complex.Gamma ((a + 4) / 6) ^ 3 /
        (Complex.Gamma (a / 2) * Complex.Gamma ((a + 1) / 6) ^ 3)) ≠ 0 ∧
      ((-1 : ℂ) ^ (2 / 3 : ℂ) *
          deriv (fun s ↦ Complex.hurwitzLerchCont ((-1 : ℂ) ^ (1 / 3 : ℂ)) s a) 0 -
        (-1 : ℂ) ^ (1 / 3 : ℂ) *
          deriv (fun s ↦ Complex.hurwitzLerchCont (-(-1 : ℂ) ^ (2 / 3 : ℂ)) s a) 0 ≠
        Complex.log (12 * (Real.sqrt 3 : ℂ) * Complex.Gamma ((a + 1) / 2) *
            Complex.Gamma ((a + 4) / 6) ^ 3 /
          (Complex.Gamma (a / 2) * Complex.Gamma ((a + 1) / 6) ^ 3))) := by
  have hev := (tendsto_ex20_im_sub_pi_mul_y.eventually
    (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and (eventually_gt_atTop (0 : ℝ))
  obtain ⟨y, hy_mul, hy_pos⟩ := hev.exists
  let a : ℂ := (1 / 4 : ℂ) + (y : ℂ) * Complex.I
  have ha_re : 0 < a.re := by simp [a]
  have hnonpole : ∀ {z : ℂ}, 0 < z.re → ∀ m : ℕ, z ≠ -(m : ℂ) := fun hz m h ↦ by
    have hr := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.natCast_re] at hr
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have h1 : 0 < (a / 2).re := by simp; linarith
  have h2 : 0 < ((a + 1) / 2).re := by simp; linarith
  have h3 : 0 < ((a + 1) / 6).re := by simp; linarith
  have h4 : 0 < ((a + 4) / 6).re := by simp; linarith
  have hg1 : Complex.Gamma (a / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos h1
  have hg2 : Complex.Gamma ((a + 1) / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos h2
  have hg3 : Complex.Gamma ((a + 1) / 6) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos h3
  have hg4 : Complex.Gamma ((a + 4) / 6) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos h4
  have hsq3 : (Real.sqrt 3 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hinner : (12 * (Real.sqrt 3 : ℂ) * Complex.Gamma ((a + 1) / 2) *
      Complex.Gamma ((a + 4) / 6) ^ 3 /
      (Complex.Gamma (a / 2) * Complex.Gamma ((a + 1) / 6) ^ 3)) ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hsq3) hg2) (pow_ne_zero 3 hg4))
      (mul_ne_zero hg1 (pow_ne_zero 3 hg3))
  refine ⟨a, ha_re, hnonpole h1, hnonpole h2, hnonpole h3, hnonpole h4,
    hg1, hg2, hg3, hg4, hinner, fun heq ↦ ?_⟩
  have him_gt : Real.pi < ((-1 : ℂ) ^ (2 / 3 : ℂ) *
      deriv (fun s ↦ Complex.hurwitzLerchCont ((-1 : ℂ) ^ (1 / 3 : ℂ)) s a) 0 -
    (-1 : ℂ) ^ (1 / 3 : ℂ) *
      deriv (fun s ↦ Complex.hurwitzLerchCont (-(-1 : ℂ) ^ (2 / 3 : ℂ)) s a) 0).im := by
    have hdiff := pos_of_mul_pos_right hy_mul hy_pos.le
    linarith
  have him_eq := congrArg Complex.im heq
  rw [Complex.log_im] at him_eq
  linarith [Complex.arg_le_pi (12 * (Real.sqrt 3 : ℂ) * Complex.Gamma ((a + 1) / 2) *
    Complex.Gamma ((a + 4) / 6) ^ 3 /
    (Complex.Gamma (a / 2) * Complex.Gamma ((a + 1) / 6) ^ 3))]

/-- **Example 21 (`main.tex:525-532`)**: cube-root `hurwitzLerchCont` evaluation at `s = 1` in
terms of `Complex.digamma`. -/
theorem hurwitzLerchCont_cube_root_one_eq_digamma {a : ℂ} (ha : 0 < a.re) :
    (1 - Complex.I * (Real.sqrt 3 : ℂ)) *
        Complex.hurwitzLerchCont ((-1 : ℂ) ^ (1 / 3 : ℂ)) 1 a +
      (1 + Complex.I * (Real.sqrt 3 : ℂ)) *
        Complex.hurwitzLerchCont (-(-1 : ℂ) ^ (2 / 3 : ℂ)) 1 a =
      -Complex.digamma (a / 2) - Complex.digamma ((a + 1) / 6) +
        Complex.digamma ((a + 1) / 2) + Complex.digamma ((a + 4) / 6) := by
  obtain ⟨_, _, _, _, _, _, _, hη_rect, hω_rect, _, _, _, _⟩ := eta_cube_props
  have hc := hurwitzLerchCont_cubic_fe (z := -1) (s := 1) (a := a)
    (by norm_num) (by norm_num) (natCast_add_ne_zero_of_re_pos ha)
  rw [show ((-1 : ℂ) ^ 3) = -1 by norm_num, sub_self, Complex.cpow_zero, one_mul,
    mul_neg_one, neg_neg,
    show (-1 : ℂ) ^ (2 / 3 : ℂ) * (-1 : ℂ) = -(-1 : ℂ) ^ (2 / 3 : ℂ) by ring] at hc
  have hcomb : (1 - Complex.I * (Real.sqrt 3 : ℂ)) *
        Complex.hurwitzLerchCont ((-1 : ℂ) ^ (1 / 3 : ℂ)) 1 a +
      (1 + Complex.I * (Real.sqrt 3 : ℂ)) *
        Complex.hurwitzLerchCont (-(-1 : ℂ) ^ (2 / 3 : ℂ)) 1 a =
      2 * Complex.hurwitzLerchCont (-1) 1 a +
        2 * Complex.hurwitzLerchCont (-1) 1 ((a + 1) / 3) := by
    rw [← show -2 * (-1 : ℂ) ^ (2 / 3 : ℂ) = 1 - Complex.I * (Real.sqrt 3 : ℂ) by
        rw [hω_rect]; ring,
      ← show 2 * (-1 : ℂ) ^ (1 / 3 : ℂ) = 1 + Complex.I * (Real.sqrt 3 : ℂ) by
        rw [hη_rect]; ring]
    linear_combination -2 * hc
  rw [hcomb, hurwitzLerchCont_neg_one_one ha, hurwitzLerchCont_neg_one_one (by
      simp only [Complex.div_ofNat_re, Complex.add_re, Complex.one_re]; linarith),
    show ((a + 1) / 3) / 2 = (a + 1) / 6 by ring,
    show ((a + 1) / 3 + 1) / 2 = (a + 4) / 6 by ring]
  ring

/-! ### Example 6: Counterexample and Sharp Repairs (`main.tex:281-293`) -/

private lemma neg_ofReal_cpow {r : ℝ} (hr : r < 0) (θ : ℝ) :
    ((r : ℂ)) ^ (θ : ℂ) = (((-r) ^ θ : ℝ) : ℂ) * Complex.exp ((θ * Real.pi : ℝ) * Complex.I) := by
  have hrp : 0 < -r := by linarith
  rw [show (r : ℂ) = ((-r : ℝ) : ℂ) * (-1 : ℂ) by push_cast; ring,
    ofReal_pos_mul_cpow hrp (by norm_num) (θ : ℂ), ← Complex.ofReal_cpow hrp.le,
    Complex.cpow_def_of_ne_zero (by norm_num), Complex.log_neg_one]
  push_cast; ring_nf

/-- **Example 6 Counterexample (`main.tex:281-293`)**: at `a = 3 / 2`, all Gamma arguments avoid
poles and the inner complex argument is nonzero, yet the literal complex right-hand side differs
from the left-hand side by `2 * Real.pi * I`. -/
theorem ex6_counterexample :
    ∃ a : ℝ, 0 < a ∧ 1 < a ∧ a - 2 ≠ 0 ∧
      (∀ m : ℕ, (a - 2) / 2 ≠ -(m : ℝ)) ∧
      (∀ m : ℕ, (a - 1) / 2 ≠ -(m : ℝ)) ∧
      (∀ m : ℕ, (a + 1) / 6 ≠ -(m : ℝ)) ∧
      (∀ m : ℕ, (a - 2) / 6 ≠ -(m : ℝ)) ∧
      Complex.Gamma (((a - 2) / 2 : ℝ) : ℂ) ≠ 0 ∧
      Complex.Gamma (((a - 1) / 2 : ℝ) : ℂ) ≠ 0 ∧
      Complex.Gamma (((a + 1) / 6 : ℝ) : ℂ) ≠ 0 ∧
      Complex.Gamma (((a - 2) / 6 : ℝ) : ℂ) ≠ 0 ∧
      ((Real.sqrt 3 : ℂ) *
          (Complex.Gamma (((a - 2) / 2 : ℝ) : ℂ) /
            Complex.Gamma (((a - 1) / 2 : ℝ) : ℂ)) ^ (1 / 3 : ℂ) *
          Complex.Gamma (((a + 1) / 6 : ℝ) : ℂ) /
          ((((a - 2 : ℝ) : ℂ) * (Real.sqrt (a - 1) : ℂ)) ^ (2 / 3 : ℂ) *
            Complex.Gamma (((a - 2) / 6 : ℝ) : ℂ))) ≠ 0 ∧
      ((-1 : ℂ) ^ (1 / 3 : ℂ) *
          deriv (fun s ↦ Complex.hurwitzLerchCont (-(-1 : ℂ) ^ (2 / 3 : ℂ)) s (a : ℂ)) 0 -
        (-1 : ℂ) ^ (2 / 3 : ℂ) *
          deriv (fun s ↦ Complex.hurwitzLerchCont ((-1 : ℂ) ^ (1 / 3 : ℂ)) s (a : ℂ)) 0 ≠
        3 * Complex.log ((Real.sqrt 3 : ℂ) *
          (Complex.Gamma (((a - 2) / 2 : ℝ) : ℂ) /
            Complex.Gamma (((a - 1) / 2 : ℝ) : ℂ)) ^ (1 / 3 : ℂ) *
          Complex.Gamma (((a + 1) / 6 : ℝ) : ℂ) /
          ((((a - 2 : ℝ) : ℂ) * (Real.sqrt (a - 1) : ℂ)) ^ (2 / 3 : ℂ) *
            Complex.Gamma (((a - 2) / 6 : ℝ) : ℂ))) +
          Complex.log 2) := by
  have hgn : ∀ {r : ℝ}, r < 0 → 0 < r + 1 → Real.Gamma r < 0 := fun {r} hr hr1 ↦ by
    have h := Real.Gamma_add_one hr.ne
    have hp := Real.Gamma_pos_of_pos hr1
    nlinarith
  have hg14 : 0 < Real.Gamma (1 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have hg512 : 0 < Real.Gamma (5 / 12) := Real.Gamma_pos_of_pos (by norm_num)
  have hgn14 : Real.Gamma (-1 / 4) < 0 := hgn (by norm_num) (by norm_num)
  have hgn112 : Real.Gamma (-1 / 12) < 0 := hgn (by norm_num) (by norm_num)
  let R₁ := -Real.Gamma (-1 / 4) / Real.Gamma (1 / 4)
  let R₂ := (1 / 2 : ℝ) * Real.sqrt (1 / 2)
  let R₃ := -Real.Gamma (-1 / 12)
  have hR₁ : 0 < R₁ := div_pos (neg_pos.mpr hgn14) hg14
  have hR₂ : 0 < R₂ := mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
  have hR₃ : 0 < R₃ := neg_pos.mpr hgn112
  let M : ℝ := Real.sqrt 3 * R₁ ^ (1 / 3 : ℝ) * Real.Gamma (5 / 12) / (R₂ ^ (2 / 3 : ℝ) * R₃)
  have hM : 0 < M := by dsimp [M]; positivity
  let U32 : ℂ := (Real.sqrt 3 : ℂ) *
    (Complex.Gamma (((3 / 2 - 2 : ℝ) / 2 : ℝ) : ℂ) /
      Complex.Gamma (((3 / 2 - 1 : ℝ) / 2 : ℝ) : ℂ)) ^ (1 / 3 : ℂ) *
    Complex.Gamma (((3 / 2 + 1 : ℝ) / 6 : ℝ) : ℂ) /
    ((((3 / 2 - 2 : ℝ) : ℂ) * (Real.sqrt (3 / 2 - 1) : ℂ)) ^ (2 / 3 : ℂ) *
      Complex.Gamma (((3 / 2 - 2 : ℝ) / 6 : ℝ) : ℂ))
  have hU_eq : U32 = (M : ℂ) * Complex.exp ((2 * Real.pi / 3 : ℝ) * Complex.I) := by
    dsimp [U32]
    rw [show (3 / 2 - 2 : ℝ) / 2 = -1 / 4 by norm_num,
      show (3 / 2 - 1 : ℝ) / 2 = 1 / 4 by norm_num,
      show (3 / 2 + 1 : ℝ) / 6 = 5 / 12 by norm_num,
      show (3 / 2 - 2 : ℝ) / 6 = -1 / 12 by norm_num,
      show (3 / 2 - 2 : ℝ) = -1 / 2 by norm_num, show (3 / 2 - 1 : ℝ) = 1 / 2 by norm_num,
      Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
      ← Complex.ofReal_div,
      show (Real.Gamma (-1 / 4) / Real.Gamma (1 / 4)) = -R₁ by dsimp [R₁]; ring,
      show (((-1 / 2 : ℝ) : ℂ) * (Real.sqrt (1 / 2) : ℂ)) = ((-R₂ : ℝ) : ℂ) by
        dsimp [R₂]; push_cast; ring,
      show Real.Gamma (-1 / 12) = -R₃ by dsimp [R₃]; ring,
      show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by norm_num,
      show (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) by norm_num,
      neg_ofReal_cpow (neg_lt_zero.mpr hR₁), neg_ofReal_cpow (neg_lt_zero.mpr hR₂),
      neg_neg, neg_neg,
      show ((-R₃ : ℝ) : ℂ) = (R₃ : ℂ) * Complex.exp ((Real.pi : ℝ) * Complex.I) by
        rw [Complex.exp_pi_mul_I]; push_cast; ring,
      ← show Complex.exp ((1 / 3 * Real.pi : ℝ) * Complex.I) /
          (Complex.exp ((2 / 3 * Real.pi : ℝ) * Complex.I) *
            Complex.exp ((Real.pi : ℝ) * Complex.I)) =
          Complex.exp ((2 * Real.pi / 3 : ℝ) * Complex.I) by
        rw [← Complex.exp_add, ← Complex.exp_sub,
          show ((1 / 3 * Real.pi : ℝ) * Complex.I -
            ((2 / 3 * Real.pi : ℝ) * Complex.I + (Real.pi : ℝ) * Complex.I)) =
            (2 * Real.pi / 3 : ℝ) * Complex.I - (2 * Real.pi * Complex.I) by push_cast; ring,
          Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]]
    dsimp [M]; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hR₂ _).ne',
      Complex.ofReal_ne_zero.mpr hR₃.ne', Complex.exp_ne_zero _, Complex.exp_ne_zero _]
  have hU_ne : U32 ≠ 0 := by
    rw [hU_eq]; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hM.ne') (Complex.exp_ne_zero _)
  have hneg_nat : ∀ {r : ℝ}, -1 < r → r < 0 → ∀ m : ℕ, r ≠ -(m : ℝ) := fun hr1 hr0 m h ↦ by
    rcases m with _ | m
    · simp only [Nat.cast_zero, neg_zero] at h; linarith
    · push_cast at h; linarith [Nat.cast_nonneg (α := ℝ) m]
  refine ⟨3 / 2, by norm_num, by norm_num, by norm_num, hneg_nat (by norm_num) (by norm_num),
    fun m h ↦ by linarith [Nat.cast_nonneg (α := ℝ) m],
    fun m h ↦ by linarith [Nat.cast_nonneg (α := ℝ) m], hneg_nat (by norm_num) (by norm_num),
    by rw [show (3 / 2 - 2 : ℝ) / 2 = -1 / 4 by norm_num, Complex.Gamma_ofReal]
       exact Complex.ofReal_ne_zero.mpr hgn14.ne,
    by rw [show (3 / 2 - 1 : ℝ) / 2 = 1 / 4 by norm_num, Complex.Gamma_ofReal]
       exact Complex.ofReal_ne_zero.mpr hg14.ne',
    by rw [show (3 / 2 + 1 : ℝ) / 6 = 5 / 12 by norm_num, Complex.Gamma_ofReal]
       exact Complex.ofReal_ne_zero.mpr hg512.ne',
    by rw [show (3 / 2 - 2 : ℝ) / 6 = -1 / 12 by norm_num, Complex.Gamma_ofReal]
       exact Complex.ofReal_ne_zero.mpr hgn112.ne,
    hU_ne, fun heq ↦ ?_⟩
  have him := congrArg Complex.im heq
  have hlhs : ((-1 : ℂ) ^ (1 / 3 : ℂ) *
        deriv (fun s ↦ Complex.hurwitzLerchCont (-(-1 : ℂ) ^ (2 / 3 : ℂ)) s ((3 / 2 : ℝ) : ℂ))
          0 -
      (-1 : ℂ) ^ (2 / 3 : ℂ) *
        deriv (fun s ↦ Complex.hurwitzLerchCont ((-1 : ℂ) ^ (1 / 3 : ℂ)) s ((3 / 2 : ℝ) : ℂ))
          0).im = 0 := by
    have h20 := congrArg (fun z : ℂ ↦ (-z).im)
      (deriv_hurwitzLerchCont_cube_root_log_gamma_real (by norm_num : (0 : ℝ) < 3 / 2))
    simpa [Complex.neg_im, Complex.ofReal_im, neg_zero] using h20
  have harg : Complex.arg ((M : ℂ) * Complex.exp ((2 * Real.pi / 3 : ℝ) * Complex.I)) =
      2 * Real.pi / 3 := by
    rw [Complex.exp_mul_I]
    exact Complex.arg_mul_cos_add_sin_mul_I hM
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hrhs_im : (3 * Complex.log U32 + Complex.log 2).im = 2 * Real.pi := by
    rw [hU_eq, Complex.add_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
      add_zero, Complex.log_im, harg, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_log (by norm_num), Complex.ofReal_im, add_zero]; ring
  change _ = (3 * Complex.log U32 + Complex.log 2).im at him
  rw [hlhs, hrhs_im] at him; exact Real.two_pi_pos.ne him

/-- **Example 6 Sharp Repair (`main.tex:281-293`)**: the real logarithmic evaluation holds on
the sharp positive domain `2 < a`. -/
theorem ex6_evaluation {a : ℝ} (ha : 2 < a) :
    (-1 : ℂ) ^ (1 / 3 : ℂ) *
        deriv (fun s ↦ Complex.hurwitzLerchCont (-(-1 : ℂ) ^ (2 / 3 : ℂ)) s (a : ℂ)) 0 -
      (-1 : ℂ) ^ (2 / 3 : ℂ) *
        deriv (fun s ↦ Complex.hurwitzLerchCont ((-1 : ℂ) ^ (1 / 3 : ℂ)) s (a : ℂ)) 0 =
      ((3 * Real.log (Real.sqrt 3 * (Real.Gamma ((a - 2) / 2) /
          Real.Gamma ((a - 1) / 2)) ^ (1 / 3 : ℝ) * Real.Gamma ((a + 1) / 6) /
          (((a - 2) * Real.sqrt (a - 1)) ^ (2 / 3 : ℝ) * Real.Gamma ((a - 2) / 6))) +
        Real.log 2 : ℝ) : ℂ) := by
  have h20 := congrArg Neg.neg
    (deriv_hurwitzLerchCont_cube_root_log_gamma_real (by linarith : (0 : ℝ) < a))
  rw [neg_sub, ← Complex.ofReal_neg] at h20; rw [h20]; congr 1
  have gp : ∀ {u : ℝ}, 0 < u → 0 < Real.Gamma u := @Real.Gamma_pos_of_pos
  let X : ℝ := Real.sqrt 3 * (Real.Gamma ((a - 2) / 2) / Real.Gamma ((a - 1) / 2)) ^ (1 / 3 : ℝ) *
    Real.Gamma ((a + 1) / 6) /
    (((a - 2) * Real.sqrt (a - 1)) ^ (2 / 3 : ℝ) * Real.Gamma ((a - 2) / 6))
  have hX : 0 < X := div_pos (mul_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num))
      (Real.rpow_pos_of_pos (div_pos (gp (by linarith)) (gp (by linarith))) _))
    (gp (by linarith))) (mul_pos (Real.rpow_pos_of_pos (mul_pos (by linarith)
      (Real.sqrt_pos.mpr (by linarith))) _) (gp (by linarith)))
  have hX3 : 2 * X ^ 3 = (Real.Gamma (a / 2) * Real.Gamma ((a + 1) / 6) ^ 3) /
      (12 * Real.sqrt 3 * Real.Gamma ((a + 1) / 2) * Real.Gamma ((a + 4) / 6) ^ 3) := by
    dsimp [X]
    rw [div_pow, mul_pow, mul_pow, mul_pow, pow_succ, Real.sq_sqrt (by norm_num),
      show ((Real.Gamma ((a - 2) / 2) / Real.Gamma ((a - 1) / 2)) ^ (1 / 3 : ℝ)) ^ 3 =
        Real.Gamma ((a - 2) / 2) / Real.Gamma ((a - 1) / 2) by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos (gp (by linarith))
          (gp (by linarith))).le]; norm_num,
      show (((a - 2) * Real.sqrt (a - 1)) ^ (2 / 3 : ℝ)) ^ 3 = (a - 2) ^ 2 * (a - 1) by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_pos (by linarith)
          (Real.sqrt_pos.mpr (by linarith))).le,
          show (2 / 3 : ℝ) * (3 : ℕ) = 2 by norm_num, Real.rpow_two, mul_pow,
          Real.sq_sqrt (by linarith)],
      show Real.Gamma (a / 2) = (a - 2) / 2 * Real.Gamma ((a - 2) / 2) by
        rw [show a / 2 = (a - 2) / 2 + 1 by ring, Real.Gamma_add_one (by linarith)],
      show Real.Gamma ((a + 1) / 2) = (a - 1) / 2 * Real.Gamma ((a - 1) / 2) by
        rw [show (a + 1) / 2 = (a - 1) / 2 + 1 by ring, Real.Gamma_add_one (by linarith)],
      show Real.Gamma ((a + 4) / 6) = (a - 2) / 6 * Real.Gamma ((a - 2) / 6) by
        rw [show (a + 4) / 6 = (a - 2) / 6 + 1 by ring, Real.Gamma_add_one (by linarith)]]
    field_simp [(gp (by linarith : 0 < (a - 1) / 2)).ne',
      (gp (by linarith : 0 < (a - 2) / 6)).ne', (by linarith : a - 2 ≠ 0),
      (by linarith : a - 1 ≠ 0), Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3)]
    rw [Real.sq_sqrt (by norm_num)]; ring
  rw [show (3 : ℝ) * Real.log X = Real.log (X ^ 3) by rw [Real.log_pow]; norm_num,
    ← Real.log_mul (pow_pos hX 3).ne' (by norm_num), show X ^ 3 * 2 = 2 * X ^ 3 by ring,
    hX3, ← Real.log_inv, inv_div]

/-- **Example 6 Sharp Repair (Complex Form, `main.tex:281-293`)**: complex-logarithm form
matching `ex6_counterexample` across `{a : ℂ | 2 < a.re}`. -/
theorem ex6_evaluation_complex {a : ℂ} (ha : 2 < a.re) :
    (-1 : ℂ) ^ (1 / 3 : ℂ) *
        deriv (fun s ↦ Complex.hurwitzLerchCont (-(-1 : ℂ) ^ (2 / 3 : ℂ)) s a) 0 -
      (-1 : ℂ) ^ (2 / 3 : ℂ) *
        deriv (fun s ↦ Complex.hurwitzLerchCont ((-1 : ℂ) ^ (1 / 3 : ℂ)) s a) 0 =
      3 * Complex.log ((Real.sqrt 3 : ℂ) *
        (Complex.Gamma ((a - 2) / 2) / Complex.Gamma ((a - 1) / 2)) ^ (1 / 3 : ℂ) *
        Complex.Gamma ((a + 1) / 6) /
        (((a - 2) * (a - 1) ^ (1 / 2 : ℂ)) ^ (2 / 3 : ℂ) *
          Complex.Gamma ((a - 2) / 6))) +
        Complex.log 2 := by
  let U : Set ℂ := {z : ℂ | 2 < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_pre : IsPreconnected U := (convex_halfSpace_re_gt 2).isPreconnected
  let f₁ : ℂ → ℂ := fun z ↦
    -((Real.log (12 * Real.sqrt 3) : ℂ) +
      (deriv (fun s ↦ Complex.hurwitzZetaCont s ((z + 1) / 2)) 0 -
        deriv (fun s ↦ Complex.hurwitzZetaCont s (z / 2)) 0) +
      3 * (deriv (fun s ↦ Complex.hurwitzZetaCont s ((z + 4) / 6)) 0 -
        deriv (fun s ↦ Complex.hurwitzZetaCont s ((z + 1) / 6)) 0))
  let f₂ : ℂ → ℂ := fun z ↦ 3 * Complex.log (ex6Inner z) + Complex.log 2
  have hpos_mem : ∀ {w : ℂ}, 0 < w.re → w ∈ {z : ℂ | 0 < z.re} := fun hw ↦ hw
  have hf₁_an : AnalyticOnNhd ℂ f₁ U :=
    DifferentiableOn.analyticOnNhd (fun z (hz : 2 < z.re) ↦ by
      have hU0 : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
      have hz1 : ((z + 1) / 2) ∈ {w : ℂ | 0 < w.re} :=
        hpos_mem (by simp only [Complex.div_ofNat_re, Complex.add_re, Complex.one_re]; linarith)
      have hz2 : (z / 2) ∈ {w : ℂ | 0 < w.re} :=
        hpos_mem (by simp only [Complex.div_ofNat_re]; linarith)
      have hz3 : ((z + 4) / 6) ∈ {w : ℂ | 0 < w.re} :=
        hpos_mem (by simp only [Complex.div_ofNat_re, Complex.add_re, Complex.re_ofNat]; linarith)
      have hz4 : ((z + 1) / 6) ∈ {w : ℂ | 0 < w.re} :=
        hpos_mem (by simp only [Complex.div_ofNat_re, Complex.add_re, Complex.one_re]; linarith)
      have d1 := (differentiableOn_deriv_hurwitzZetaCont_zero.differentiableAt
        (hU0.mem_nhds hz1)).comp z
        (((differentiableAt_id (𝕜 := ℂ)).add (differentiableAt_const (1 : ℂ))).div_const (2 : ℂ))
      have d2 := (differentiableOn_deriv_hurwitzZetaCont_zero.differentiableAt
        (hU0.mem_nhds hz2)).comp z ((differentiableAt_id (𝕜 := ℂ)).div_const (2 : ℂ))
      have d3 := (differentiableOn_deriv_hurwitzZetaCont_zero.differentiableAt
        (hU0.mem_nhds hz3)).comp z
        (((differentiableAt_id (𝕜 := ℂ)).add (differentiableAt_const (4 : ℂ))).div_const (6 : ℂ))
      have d4 := (differentiableOn_deriv_hurwitzZetaCont_zero.differentiableAt
        (hU0.mem_nhds hz4)).comp z
        (((differentiableAt_id (𝕜 := ℂ)).add (differentiableAt_const (1 : ℂ))).div_const (6 : ℂ))
      exact (((differentiableAt_const _).add (d1.sub d2)).add
        ((differentiableAt_const (3 : ℂ)).mul (d3.sub d4))).neg.differentiableWithinAt) hU_open
  have hf₂_an : AnalyticOnNhd ℂ f₂ U :=
    DifferentiableOn.analyticOnNhd (fun z (hz : 2 < z.re) ↦ by
      obtain ⟨hC_slit, hA_slit, hex_slit⟩ := ex6_slitPlane_data hz
      have hnp : ∀ {w : ℂ}, 0 < w.re → ∀ m : ℕ, w ≠ -(m : ℂ) := fun hw m h ↦ by
        have hr := congrArg Complex.re h
        simp only [Complex.neg_re, Complex.natCast_re] at hr
        linarith [Nat.cast_nonneg (α := ℝ) m]
      have hd_g1 : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.Gamma ((w - 2) / 2)) z :=
        (Complex.differentiableAt_Gamma ((z - 2) / 2) (hnp (by
          simp only [Complex.div_ofNat_re, Complex.sub_re, Complex.re_ofNat]
          linarith))).comp
          z (((differentiableAt_id (𝕜 := ℂ)).sub (differentiableAt_const (2 : ℂ))).div_const 2)
      have hd_g2 : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.Gamma ((w - 1) / 2)) z :=
        (Complex.differentiableAt_Gamma ((z - 1) / 2) (hnp (by
          simp only [Complex.div_ofNat_re, Complex.sub_re, Complex.one_re]
          linarith))).comp
          z (((differentiableAt_id (𝕜 := ℂ)).sub (differentiableAt_const (1 : ℂ))).div_const 2)
      have hd_g3 : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.Gamma ((w + 1) / 6)) z :=
        (Complex.differentiableAt_Gamma ((z + 1) / 6) (hnp (by
          simp only [Complex.div_ofNat_re, Complex.add_re, Complex.one_re]
          linarith))).comp
          z (((differentiableAt_id (𝕜 := ℂ)).add (differentiableAt_const (1 : ℂ))).div_const 6)
      have hd_g4 : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.Gamma ((w - 2) / 6)) z :=
        (Complex.differentiableAt_Gamma ((z - 2) / 6) (hnp (by
          simp only [Complex.div_ofNat_re, Complex.sub_re, Complex.re_ofNat]
          linarith))).comp
          z (((differentiableAt_id (𝕜 := ℂ)).sub (differentiableAt_const (2 : ℂ))).div_const 6)
      have hg2_ne : Complex.Gamma ((z - 1) / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos
        (by simp only [Complex.div_ofNat_re, Complex.sub_re, Complex.one_re]; linarith)
      have hg4_ne : Complex.Gamma ((z - 2) / 6) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos
        (by simp only [Complex.div_ofNat_re, Complex.sub_re, Complex.re_ofNat]; linarith)
      have hd_A : DifferentiableAt ℂ
          (fun w : ℂ ↦ Complex.Gamma ((w - 2) / 2) / Complex.Gamma ((w - 1) / 2)) z :=
        hd_g1.div hd_g2 hg2_ne
      have hd_powA := hd_A.cpow (differentiableAt_const (1 / 3 : ℂ)) hA_slit
      have hw1_slit : z - 1 ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
      have hd_sqrt := ((differentiableAt_id (𝕜 := ℂ)).sub
        (differentiableAt_const (1 : ℂ))).cpow (differentiableAt_const (1 / 2 : ℂ)) hw1_slit
      have hd_C := ((differentiableAt_id (𝕜 := ℂ)).sub
        (differentiableAt_const (2 : ℂ))).mul hd_sqrt
      have hd_powC := hd_C.cpow (differentiableAt_const (2 / 3 : ℂ)) hC_slit
      have hC_ne : ((z - 2) * (z - 1) ^ (1 / 2 : ℂ)) ^ (2 / 3 : ℂ) ≠ 0 :=
        Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.slitPlane_ne_zero hC_slit))
      have hd_in : DifferentiableAt ℂ ex6Inner z :=
        ((((differentiableAt_const (Real.sqrt 3 : ℂ)).mul hd_powA).mul hd_g3).div
          (hd_powC.mul hd_g4) (mul_ne_zero hC_ne hg4_ne)).congr_of_eventuallyEq
          (Eventually.of_forall fun w ↦ ex6Inner_eq w)
      exact (((differentiableAt_const (3 : ℂ)).mul (hd_in.clog hex_slit)).add
        (differentiableAt_const _)).differentiableWithinAt) hU_open
  let seq : ℕ → ℂ := fun k ↦ ((3 + 1 / ((k : ℝ) + 2) : ℝ) : ℂ)
  have hseq_tend : Tendsto seq atTop (𝓝[≠] (3 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]; refine ⟨?_, Eventually.of_forall fun k h ↦ ?_⟩
    · have ht0 : Tendsto (fun k : ℕ ↦ (3 : ℝ) + 1 / ((k : ℝ) + 2)) atTop (𝓝 3) := by
        simpa using (tendsto_const_nhds (x := (3 : ℝ))).add
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp ht0
    · have hr := congrArg Complex.re h; simp only [seq, Complex.ofReal_re, Complex.re_ofNat] at hr
      linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity]
  have hseq_eq : ∀ k : ℕ, f₁ (seq k) = f₂ (seq k) := fun k ↦ by
    set x : ℝ := 3 + 1 / ((k : ℝ) + 2)
    have hx : 2 < x := by dsimp [x]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity]
    have hlhs := congrArg Neg.neg
      (ex20_lhs_eq_zeta (a := (x : ℂ)) (by rw [Complex.ofReal_re]; linarith))
    rw [neg_sub] at hlhs
    have hreal := ex6_evaluation hx
    have hsqrt_eq : ((x : ℂ) - 1) ^ (1 / 2 : ℂ) = (Real.sqrt (x - 1) : ℂ) := by
      rw [show ((x : ℂ) - 1) = ((x - 1 : ℝ) : ℂ) by push_cast; rfl,
        show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow (by linarith), Real.sqrt_eq_rpow]
    have gp : ∀ {u : ℝ}, 0 < u → 0 < Real.Gamma u := @Real.Gamma_pos_of_pos
    have h1 : 0 < Real.Gamma ((x - 2) / 2) / Real.Gamma ((x - 1) / 2) :=
      div_pos (gp (by linarith)) (gp (by linarith))
    have h2 : 0 < (x - 2) * Real.sqrt (x - 1) :=
      mul_pos (by linarith) (Real.sqrt_pos.mpr (by linarith))
    have hX : 0 < Real.sqrt 3 * (Real.Gamma ((x - 2) / 2) /
          Real.Gamma ((x - 1) / 2)) ^ (1 / 3 : ℝ) *
        Real.Gamma ((x + 1) / 6) /
        (((x - 2) * Real.sqrt (x - 1)) ^ (2 / 3 : ℝ) * Real.Gamma ((x - 2) / 6)) :=
      div_pos (mul_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.rpow_pos_of_pos h1 _))
        (gp (by linarith))) (mul_pos (Real.rpow_pos_of_pos h2 _) (gp (by linarith)))
    have hR : ex6Inner (x : ℂ) = ((Real.sqrt 3 *
        (Real.Gamma ((x - 2) / 2) / Real.Gamma ((x - 1) / 2)) ^ (1 / 3 : ℝ) *
        Real.Gamma ((x + 1) / 6) /
        (((x - 2) * Real.sqrt (x - 1)) ^ (2 / 3 : ℝ) * Real.Gamma ((x - 2) / 6)) : ℝ) : ℂ) := by
      rw [ex6Inner_eq, hsqrt_eq,
        show ((x : ℂ) - 2) / 2 = (((x - 2) / 2 : ℝ) : ℂ) by push_cast; rfl,
        show ((x : ℂ) - 1) / 2 = (((x - 1) / 2 : ℝ) : ℂ) by push_cast; rfl,
        show ((x : ℂ) + 1) / 6 = (((x + 1) / 6 : ℝ) : ℂ) by push_cast; rfl,
        show ((x : ℂ) - 2) / 6 = (((x - 2) / 6 : ℝ) : ℂ) by push_cast; rfl,
        show ((x : ℂ) - 2) = ((x - 2 : ℝ) : ℂ) by push_cast; rfl,
        Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
        ← Complex.ofReal_div, ← Complex.ofReal_mul,
        show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by push_cast; rfl,
        show (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow h1.le, ← Complex.ofReal_cpow h2.le]
      simp_rw [← Complex.ofReal_mul, ← Complex.ofReal_div]
    change f₁ (x : ℂ) = f₂ (x : ℂ)
    dsimp [f₁, f₂]
    rw [← hlhs, hreal, hR, ← Complex.ofReal_log hX.le,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_log (by norm_num)]
    push_cast; ring
  have heq_f := hf₁_an.eqOn_of_preconnected_of_frequently_eq hf₂_an hU_pre
    (show (3 : ℂ) ∈ U by dsimp [U]; norm_num)
    (hseq_tend.frequently (Frequently.of_forall hseq_eq)) ha
  have hlhs := congrArg Neg.neg (ex20_lhs_eq_zeta (by linarith : 0 < a.re))
  rw [neg_sub] at hlhs
  have heq_f' : f₁ a =
      3 * Complex.log ((Real.sqrt 3 : ℂ) *
        (Complex.Gamma ((a - 2) / 2) / Complex.Gamma ((a - 1) / 2)) ^ (1 / 3 : ℂ) *
        Complex.Gamma ((a + 1) / 6) /
        (((a - 2) * (a - 1) ^ (1 / 2 : ℂ)) ^ (2 / 3 : ℂ) *
          Complex.Gamma ((a - 2) / 6))) +
        Complex.log 2 := by
    simpa only [f₂, ex6Inner_eq] using heq_f
  exact hlhs.trans heq_f'

end Papers.arxiv_2306_12565
