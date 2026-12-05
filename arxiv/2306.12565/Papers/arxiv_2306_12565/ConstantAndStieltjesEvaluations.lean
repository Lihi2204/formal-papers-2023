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

public import Papers.arxiv_2306_12565.FunctionalEquations
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.HurwitzZetaOdd

/-!
# Special Constants, Polylogarithm Derivatives, and Generalized Stieltjes Evaluations

Formalizes Examples 12–15, 17–19, 24, and 25 from Robert Reynolds,
*Extended Blumberg–Dieckmann Series* (`arXiv:2306.12565`), under standard Lean axioms.

## Main declarations

- `sum_deriv_hurwitzLerchCont_one_half`, `sum_deriv_hurwitzLerchCont_neg_one_half`,
  `sum_deriv_hurwitzLerchCont_neg_one_add_one`, `sum_deriv_hurwitzLerchCont_neg_two_add_one`:
  Examples 12–15 (`main.tex:415-460`).
- `polylogCont_cube_root_sum`, `sum_deriv_polylogCont_cube_root_zero`,
  `sum_deriv_polylogCont_cube_root_neg_one`, `sum_deriv_polylogCont_cube_root_one`:
  cube-root polylogarithm relation and Examples 17–19 (`main.tex:478-505`).
- `sum_deriv_hurwitzLerchCont_one_stieltjes`,
  `sum_deriv_deriv_hurwitzLerchCont_one_stieltjes`: Examples 24–25 (`main.tex:586-618`).
-/

public section

open Complex Real Set Filter Topology
open scoped BigOperators

namespace Papers.arxiv_2306_12565

/-! ### Shared Differentiation and Multisection Helpers -/

private lemma natCast_add_ne_zero_of_re_pos' {a : ℂ} (ha : 0 < a.re) (n : ℕ) :
    (n : ℂ) + a ≠ 0 := fun h ↦ by
  have hre := congrArg Complex.re h
  simp only [add_re, natCast_re, zero_re] at hre; linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma two_nat_add_one_ne_zero (n : ℕ) : (2 * (n : ℂ) + 1) ≠ 0 := by
  exact_mod_cast (show 2 * n + 1 ≠ 0 by omega)

private lemma clog_ofReal_pos {r : ℝ} (hr : 0 < r) :
    Complex.log (r : ℂ) = (Real.log r : ℂ) :=
  (Complex.ofReal_log hr.le).symm

private lemma norm_neg_exp_two_I_pi_div_le_one (n j : ℕ) :
    ‖-Complex.exp (2 * Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1))‖ ≤ 1 := by
  rw [norm_neg, show 2 * Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1) =
      ((2 * Real.pi * (j : ℝ) / (2 * (n : ℝ) + 1) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma neg_exp_two_I_pi_div_ne_one (n j : ℕ) :
    -Complex.exp (2 * Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1)) ≠ 1 := fun h ↦ by
  have hexp : Complex.exp (2 * Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1)) = -1 := by
    linear_combination -h
  have hpow := congrArg (fun z : ℂ ↦ z ^ (2 * n + 1)) hexp
  rw [← Complex.exp_nat_mul, show ((2 * n + 1 : ℕ) : ℂ) *
      (2 * Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1)) =
      (j : ℂ) * (2 * Real.pi * Complex.I) by
        push_cast; field_simp [two_nat_add_one_ne_zero n],
    Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, Odd.neg_one_pow ⟨n, rfl⟩] at hpow
  norm_num at hpow

private lemma hasDerivAt_cpow_one_sub {r : ℝ} (hr : 0 < r) (s₀ : ℂ) :
    HasDerivAt (fun s : ℂ ↦ (r : ℂ) ^ (1 - s))
      (-(r : ℂ) ^ (1 - s₀) * (Real.log r : ℂ)) s₀ := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  refine (((hasDerivAt_id' s₀).const_sub 1).const_cpow (Or.inl hrC)).congr_deriv ?_
  rw [← Complex.ofReal_log hr.le]; ring

private lemma deriv_hurwitzLerchCont_multisection_zero (n : ℕ) (v s₀ : ℂ)
    (hv : ∀ r : ℕ, (r : ℂ) + v ≠ 0) :
    ∑ j ∈ Finset.range (2 * n + 1),
      (-1 : ℂ) ^ j * Complex.exp (Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1)) *
        deriv (fun s ↦ Complex.hurwitzLerchCont
          (-Complex.exp (2 * Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1))) s v) s₀ =
      (-1 : ℂ) ^ n * (2 * (n : ℂ) + 1) ^ (1 - s₀) *
        (-(Real.log (2 * (n : ℝ) + 1) : ℂ) *
          Complex.hurwitzLerchCont (-1) s₀ ((v + (n : ℂ)) / (2 * (n : ℂ) + 1)) +
          deriv (fun s ↦ Complex.hurwitzLerchCont (-1) s
            ((v + (n : ℂ)) / (2 * (n : ℂ) + 1))) s₀) := by
  let v' : ℂ := (v + (n : ℂ)) / (2 * (n : ℂ) + 1)
  have hv' : ∀ q : ℕ, (q : ℂ) + v' ≠ 0 := fun q h ↦ hv ((2 * n + 1) * q + n) (by
    have hm := congrArg (fun x ↦ (2 * (n : ℂ) + 1) * x) h
    simp only [mul_zero] at hm; convert hm using 1
    dsimp [v']; push_cast; field_simp [two_nat_add_one_ne_zero n]; ring)
  let L : ℂ → ℂ := fun s ↦ ∑ j ∈ Finset.range (2 * n + 1),
    (-1 : ℂ) ^ j * Complex.exp (Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1)) *
      Complex.hurwitzLerchCont
        (-Complex.exp (2 * Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1))) s v
  have heq : L = fun s : ℂ ↦ (-1 : ℂ) ^ n * (2 * (n : ℂ) + 1) ^ (1 - s) *
      Complex.hurwitzLerchCont (-1) s v' := by
    ext s; simpa [L, v', mul_div_assoc, mul_assoc] using
      hurwitzLerchCont_multisection n s v 0 (by simp) (by simp) hv
  have hd_lhs : HasDerivAt L (∑ j ∈ Finset.range (2 * n + 1),
      (-1 : ℂ) ^ j * Complex.exp (Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1)) *
        deriv (fun s ↦ Complex.hurwitzLerchCont
          (-Complex.exp (2 * Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1))) s v) s₀)
      s₀ := HasDerivAt.fun_sum fun j _ ↦ (Complex.differentiable_hurwitzLerchCont
    (Or.inr ⟨norm_neg_exp_two_I_pi_div_le_one n j, neg_exp_two_I_pi_div_ne_one n j⟩)
    hv s₀).hasDerivAt.const_mul _
  have hd_pow : HasDerivAt (fun s : ℂ ↦ (-1 : ℂ) ^ n * (2 * (n : ℂ) + 1) ^ (1 - s))
      ((-1 : ℂ) ^ n * (-(2 * (n : ℂ) + 1) ^ (1 - s₀) * (Real.log (2 * (n : ℝ) + 1) : ℂ))) s₀ := by
    simpa [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_one,
      Complex.ofReal_ofNat] using
      (hasDerivAt_cpow_one_sub (by positivity : (0 : ℝ) < 2 * n + 1) s₀).const_mul ((-1 : ℂ) ^ n)
  have hd_lerch := (Complex.differentiable_hurwitzLerchCont (z := -1)
    (Or.inr ⟨by norm_num, by norm_num⟩) hv' s₀).hasDerivAt
  rw [heq] at hd_lhs; rw [hd_lhs.unique (hd_pow.fun_mul hd_lerch)]; ring

/-! ### Example 12 (`main.tex:415-425`) -/

private lemma hurwitzZetaOdd_quarter_eq_sinZeta (s : ℂ) :
    let q : UnitAddCircle := ((1 / 4 : ℝ) : UnitAddCircle)
    HurwitzZeta.hurwitzZetaOdd q s = (2 : ℂ) ^ (2 * s - 1) * HurwitzZeta.sinZeta q s := by
  intro q
  have hdiff_r : Differentiable ℂ (fun w : ℂ ↦ (2 : ℂ) ^ (2 * w - 1) * HurwitzZeta.sinZeta q w) :=
    (((differentiable_id.const_mul 2).sub_const 1).const_cpow (Or.inl two_ne_zero)).mul
      (HurwitzZeta.differentiableAt_sinZeta q)
  have hev : HurwitzZeta.hurwitzZetaOdd q =ᶠ[𝓝 (2 : ℂ)]
      fun w : ℂ ↦ (2 : ℂ) ^ (2 * w - 1) * HurwitzZeta.sinZeta q w := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with w (hw : 1 < w.re)
    have hodd := HurwitzZeta.hasSum_nat_hurwitzZetaOdd_of_mem_Icc (a := 1 / 4) (by norm_num) hw
    have hsin := HurwitzZeta.hasSum_nat_sinZeta (1 / 4 : ℝ) hw
    have heven : ∀ k : ℕ, k ∉ Set.range (fun m : ℕ ↦ 2 * m + 1) →
        (Real.sin (2 * Real.pi * (1 / 4 : ℝ) * (k : ℝ)) : ℂ) / (k : ℂ) ^ w = 0 := fun k hk ↦ by
      have hm : k = 2 * (k / 2) := by by_contra h; exact hk ⟨k / 2, by dsimp; omega⟩
      rw [hm, show 2 * Real.pi * (1 / 4 : ℝ) * ((2 * (k / 2) : ℕ) : ℝ) =
          ((k / 2 : ℕ) : ℝ) * Real.pi by push_cast; ring,
        Real.sin_nat_mul_pi, Complex.ofReal_zero, zero_div]
    have hsin_odd : HasSum (fun m : ℕ ↦ (-1 : ℂ) ^ m / (2 * (m : ℂ) + 1) ^ w)
        (HurwitzZeta.sinZeta q w) := by
      refine ((Function.Injective.hasSum_iff (fun _ _ h ↦ by omega) heven).mpr hsin).congr_fun
        fun m ↦ ?_
      dsimp only [Function.comp_def]
      rw [show 2 * Real.pi * (1 / 4 : ℝ) * ((2 * m + 1 : ℕ) : ℝ) =
          Real.pi / 2 + (m : ℝ) * Real.pi by push_cast; ring, Real.sin_add,
        Real.sin_pi_div_two, Real.cos_pi_div_two, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi,
        mul_zero, add_zero, one_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
      push_cast; rfl
    have hsin_pair : HasSum (fun n : ℕ ↦ 1 / (4 * (n : ℂ) + 1) ^ w - 1 / (4 * (n : ℂ) + 3) ^ w)
        (HurwitzZeta.sinZeta q w) := by
      have he := (hsin_odd.summable.comp_injective (i := (2 * ·))
        fun _ _ h ↦ by dsimp at h; omega).hasSum
      have ho := (hsin_odd.summable.comp_injective (i := (2 * · + 1))
        fun _ _ h ↦ by dsimp at h; omega).hasSum
      rw [hsin_odd.unique (HasSum.even_add_odd he ho)]
      refine (he.add ho).congr_fun fun n ↦ ?_
      dsimp only [Function.comp_def]
      simp only [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
      rw [show 2 * ((2 * n : ℕ) : ℂ) + 1 = 4 * (n : ℂ) + 1 by push_cast; ring,
        show 2 * ((2 * n + 1 : ℕ) : ℂ) + 1 = 4 * (n : ℂ) + 3 by push_cast; ring]; ring
    have h4_mul {r : ℝ} (hr : 0 < r) :
        (4 : ℂ) ^ w * (1 / (4 * (r : ℂ)) ^ w) = 1 / (r : ℂ) ^ w := by
      rw [show (4 * (r : ℂ)) ^ w = ((4 : ℝ) : ℂ) ^ w * (r : ℂ) ^ w by
          simpa using Complex.mul_cpow_ofReal_nonneg (by norm_num : (0 : ℝ) ≤ 4) hr.le w,
        Complex.ofReal_ofNat, mul_one_div, div_mul_eq_div_div,
        div_self (Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num))), one_div]
    have h2_eq : (2 : ℂ) ^ (2 * w - 1) = (4 : ℂ) ^ w / 2 := by
      rw [show (4 : ℂ) = ((2 : ℝ) : ℂ) * ((2 : ℝ) : ℂ) by norm_num,
        Complex.mul_cpow_ofReal_nonneg (by norm_num) (by norm_num) w, Complex.ofReal_ofNat,
        ← Complex.cpow_add _ _ two_ne_zero, ← two_mul, sub_eq_add_neg,
        Complex.cpow_add _ _ two_ne_zero, Complex.cpow_neg_one, div_eq_mul_inv]
    refine hodd.unique ((hsin_pair.mul_left ((2 : ℂ) ^ (2 * w - 1))).congr_fun fun n ↦ ?_)
    have h4w1 := h4_mul (r := (n : ℝ) + 1 / 4) (by positivity)
    have h4w3 := h4_mul (r := (n : ℝ) + 3 / 4) (by positivity)
    rw [h2_eq, mul_sub, div_mul_eq_mul_div, div_mul_eq_mul_div,
      show 4 * (n : ℂ) + 1 = 4 * (((n : ℝ) + 1 / 4 : ℝ) : ℂ) by push_cast; ring, h4w1,
      show 4 * (n : ℂ) + 3 = 4 * (((n : ℝ) + 3 / 4 : ℝ) : ℂ) by push_cast; ring, h4w3,
      show (n : ℂ) + 1 - ((1 / 4 : ℝ) : ℂ) = (((n : ℝ) + 3 / 4 : ℝ) : ℂ) by push_cast; ring,
      sub_div]; push_cast; rfl
  exact ((HurwitzZeta.differentiable_hurwitzZetaOdd q).differentiableOn.analyticOnNhd
    isOpen_univ).eqOn_of_preconnected_of_eventuallyEq
    (hdiff_r.differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ
    (mem_univ (2 : ℂ)) hev (mem_univ s)

private lemma unitAddCircle_three_quarters :
    ((3 / 4 : ℝ) : UnitAddCircle) = -((1 / 4 : ℝ) : UnitAddCircle) := by
  rw [← AddCircle.coe_neg, QuotientAddGroup.eq_iff_sub_mem]
  exact ⟨(1 : ℤ), by simp only [zsmul_eq_mul, Int.cast_one, mul_one]; norm_num⟩

private lemma sinZeta_quarter_eq (u : ℂ) :
    let q : UnitAddCircle := ((1 / 4 : ℝ) : UnitAddCircle)
    HurwitzZeta.sinZeta q u =
      (2 : ℂ) ^ (-2 * u) * (HurwitzZeta.hurwitzZeta q u - HurwitzZeta.hurwitzZeta (-q) u) := by
  intro q
  have h1 := congrArg (fun x : ℂ ↦ (2 : ℂ) ^ (1 - 2 * u) * x)
    (hurwitzZetaOdd_quarter_eq_sinZeta u)
  rw [← mul_assoc, ← Complex.cpow_add _ _ two_ne_zero, show 1 - 2 * u + (2 * u - 1) = 0 by ring,
    Complex.cpow_zero, one_mul, HurwitzZeta.hurwitzZetaOdd_eq q u] at h1
  rw [← h1, show (2 : ℂ) ^ (1 - 2 * u) = 2 * (2 : ℂ) ^ (-2 * u) by
    rw [show 1 - 2 * u = 1 + (-2 * u) by ring, Complex.cpow_add _ _ two_ne_zero,
      Complex.cpow_one]]; ring

private lemma sinZeta_quarter_zero_and_deriv :
    let q : UnitAddCircle := ((1 / 4 : ℝ) : UnitAddCircle)
    HurwitzZeta.sinZeta q 0 = 1 / 2 ∧ deriv (HurwitzZeta.sinZeta q) 0 =
      ((-3 / 2 * Real.log 2 - Real.log Real.pi + 2 * Real.log (Real.Gamma (1 / 4)) : ℝ) : ℂ) := by
  intro q
  have h34 : ((3 / 4 : ℝ) : UnitAddCircle) = -q := unitAddCircle_three_quarters
  have hz1 : HurwitzZeta.hurwitzZeta q 0 = (1 / 4 : ℂ) := by
    rw [← Complex.hurwitzZetaCont_eq_hurwitzZeta (x := 1 / 4) (by norm_num) (by norm_num)
      (by norm_num), Complex.hurwitzZetaCont_zero]; push_cast; norm_num
  have hz3 : HurwitzZeta.hurwitzZeta (-q) 0 = (-1 / 4 : ℂ) := by
    rw [← h34, ← Complex.hurwitzZetaCont_eq_hurwitzZeta (x := 3 / 4) (by norm_num) (by norm_num)
      (by norm_num), Complex.hurwitzZetaCont_zero]; push_cast; norm_num
  refine ⟨by rw [sinZeta_quarter_eq 0, mul_zero, Complex.cpow_zero, one_mul, hz1, hz3]; norm_num,
    ?_⟩
  have hd_pow : HasDerivAt (fun u : ℂ ↦ (2 : ℂ) ^ (-2 * u)) (-2 * (Real.log 2 : ℂ)) 0 := by
    refine (((hasDerivAt_id' (0 : ℂ)).const_mul (-2)).const_cpow
      (Or.inl two_ne_zero)).congr_deriv ?_
    rw [mul_zero, Complex.cpow_zero, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      clog_ofReal_pos (by norm_num)]; ring
  have hd_z1 : HasDerivAt (HurwitzZeta.hurwitzZeta q)
      ((Real.log (Real.Gamma (1 / 4)) - Real.log (2 * Real.pi) / 2 : ℝ) : ℂ) 0 := by
    have h := (HurwitzZeta.differentiableAt_hurwitzZeta q (by norm_num : (0 : ℂ) ≠ 1)).hasDerivAt
    rwa [HurwitzZeta.deriv_hurwitzZeta_eq_log_Gamma (x := 1 / 4) (by norm_num)] at h
  have hd_z3 : HasDerivAt (HurwitzZeta.hurwitzZeta (-q))
      ((Real.log (Real.Gamma (3 / 4)) - Real.log (2 * Real.pi) / 2 : ℝ) : ℂ) 0 := by
    have h :=
      (HurwitzZeta.differentiableAt_hurwitzZeta (-q) (by norm_num : (0 : ℂ) ≠ 1)).hasDerivAt
    have hder := HurwitzZeta.deriv_hurwitzZeta_eq_log_Gamma (x := 3 / 4) (by norm_num)
    rw [h34] at hder; rwa [hder] at h
  have hd_sin : HasDerivAt (HurwitzZeta.sinZeta q)
      (-2 * (Real.log 2 : ℂ) * (1 / 2 : ℂ) +
        1 * ((Real.log (Real.Gamma (1 / 4)) - Real.log (Real.Gamma (3 / 4)) : ℝ) : ℂ)) 0 := by
    rw [show HurwitzZeta.sinZeta q = _ from funext sinZeta_quarter_eq]
    refine (hd_pow.fun_mul (hd_z1.fun_sub hd_z3)).congr_deriv ?_
    rw [mul_zero, Complex.cpow_zero, hz1, hz3]; push_cast; ring
  have hrefl : Real.Gamma (1 / 4) * Real.Gamma (3 / 4) = Real.pi * Real.sqrt 2 := by
    have h := Real.Gamma_mul_Gamma_one_sub (1 / 4)
    rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num,
      show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 by ring, Real.sin_pi_div_four] at h
    rw [h, div_div_eq_mul_div]
    have hsq := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]; linarith
  have hlog_refl : Real.log (Real.Gamma (1 / 4)) + Real.log (Real.Gamma (3 / 4)) =
      Real.log Real.pi + Real.log 2 / 2 := by
    rw [← Real.log_mul (Real.Gamma_pos_of_pos (by norm_num)).ne'
        (Real.Gamma_pos_of_pos (by norm_num)).ne', hrefl, Real.log_mul Real.pi_ne_zero
        (Real.sqrt_ne_zero'.mpr (by norm_num)),
      Real.sqrt_eq_rpow, Real.log_rpow (by norm_num)]; ring
  rw [hd_sin.deriv, show Real.log (Real.Gamma (1 / 4)) - Real.log (Real.Gamma (3 / 4)) =
      2 * Real.log (Real.Gamma (1 / 4)) - Real.log Real.pi - Real.log 2 / 2 by linarith]
  push_cast; ring

private lemma hurwitzZetaOdd_quarter_one_and_deriv :
    let q : UnitAddCircle := ((1 / 4 : ℝ) : UnitAddCircle)
    HurwitzZeta.hurwitzZetaOdd q 1 = Real.pi / 2 ∧
      deriv (HurwitzZeta.hurwitzZetaOdd q) 1 =
        (Real.pi : ℂ) / 2 * ((Real.eulerMascheroniConstant + 4 * Real.log 2 +
          3 * Real.log Real.pi - 4 * Real.log (Real.Gamma (1 / 4)) : ℝ) : ℂ) := by
  intro q
  let f : ℂ → ℂ := fun t ↦ Complex.sin ((Real.pi : ℂ) * t / 2)
  let g : ℂ → ℂ := dslope f 0
  have hf_diff : Differentiable ℂ f :=
    Complex.differentiable_sin.comp ((differentiable_id.const_mul _).div_const 2)
  have hf_deriv0 : HasDerivAt f ((Real.pi : ℂ) / 2) 0 := by
    simpa [Complex.cos_zero] using
      (((hasDerivAt_id' (0 : ℂ)).const_mul (Real.pi : ℂ)).div_const 2).csin
  have hg0 : g 0 = (Real.pi : ℂ) / 2 := by dsimp [g]; rw [dslope_same, hf_deriv0.deriv]
  have hg_an : AnalyticAt ℂ g 0 :=
    (hf_diff.differentiableOn.analyticOnNhd isOpen_univ 0 (mem_univ 0)).dslope 0
  have hg_even (u : ℂ) : g (-u) = g u := by
    by_cases hu : u = 0
    · subst hu; simp
    · dsimp [g]; rw [dslope_of_ne f (neg_ne_zero.mpr hu), dslope_of_ne f hu,
        slope_def_field, slope_def_field]
      simp only [f, mul_neg, neg_div, Complex.sin_neg, mul_zero, zero_div, Complex.sin_zero,
        sub_zero]; field_simp [hu]
  have hg_deriv0 : deriv g 0 = 0 := by
    have hg0_neg : HasDerivAt g (deriv g 0) (-(0 : ℂ)) := by
      rw [neg_zero]; exact hg_an.differentiableAt.hasDerivAt
    have hcomp : HasDerivAt (fun u : ℂ ↦ g (-u)) (-deriv g 0) 0 :=
      (hg0_neg.comp (0 : ℂ) (hasDerivAt_id' (0 : ℂ)).neg).congr_deriv (by simp)
    rw [show (fun u : ℂ ↦ g (-u)) = g from funext hg_even] at hcomp
    linear_combination -(hcomp.unique hg_an.differentiableAt.hasDerivAt) / 2
  let R : ℂ → ℂ := fun u ↦
    2 * (2 * (Real.pi : ℂ)) ^ (-u) * Complex.Gamma (u + 1) * g u * HurwitzZeta.sinZeta q u
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hd_gamma : HasDerivAt (fun u : ℂ ↦ Complex.Gamma (u + 1))
      (-(Real.eulerMascheroniConstant : ℂ)) 0 := by
    have hG1 : HasDerivAt Complex.Gamma (-(Real.eulerMascheroniConstant : ℂ)) ((0 : ℂ) + 1) := by
      simpa using Complex.hasDerivAt_Gamma_one
    simpa [Function.comp_def] using hG1.comp (0 : ℂ) ((hasDerivAt_id' (0 : ℂ)).add_const (1 : ℂ))
  have hR_diff : DifferentiableAt ℂ R 0 :=
    (((((hasDerivAt_id' (0 : ℂ)).neg).const_cpow
      (Or.inl (mul_ne_zero two_ne_zero hpi_ne))).differentiableAt.const_mul 2).mul
      hd_gamma.differentiableAt |>.mul hg_an.differentiableAt).mul
      (HurwitzZeta.differentiableAt_sinZeta q 0)
  have hev_ne : (fun u : ℂ ↦ HurwitzZeta.hurwitzZetaOdd q (1 - u)) =ᶠ[𝓝[≠] (0 : ℂ)] R := by
    filter_upwards [sdiff_mem_nhdsWithin_compl
      (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)) {0}] with u hu
    have hnu : ∀ k : ℕ, u ≠ -(k : ℂ) := fun k hk ↦ by
      rcases eq_or_ne k 0 with rfl | hk0
      · exact hu.2 (by simpa using hk)
      · have hnorm : ‖u‖ < 1 / 2 := by simpa using hu.1
        have hkn : (1 : ℝ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero hk0
        rw [hk, norm_neg, Complex.norm_natCast] at hnorm; linarith
    have hsin_eq : Complex.sin ((Real.pi : ℂ) * u / 2) = u * g u := by
      simpa [f, g, smul_eq_mul, sub_zero, mul_zero, zero_div, Complex.sin_zero] using
        (sub_smul_dslope f 0 u).symm
    rw [HurwitzZeta.hurwitzZetaOdd_one_sub q hnu, hsin_eq]; dsimp [R]
    rw [Complex.Gamma_add_one u hu.2]; ring
  have hd_lhs : HasDerivAt (fun u : ℂ ↦ HurwitzZeta.hurwitzZetaOdd q (1 - u))
      (-deriv (HurwitzZeta.hurwitzZetaOdd q) 1) 0 := by
    simpa [Function.comp_def, sub_zero] using
      (HurwitzZeta.differentiable_hurwitzZetaOdd q (1 - (0 : ℂ))).hasDerivAt.comp (0 : ℂ)
        ((hasDerivAt_id' (0 : ℂ)).const_sub 1)
  have h0_eq : HurwitzZeta.hurwitzZetaOdd q 1 = R 0 := tendsto_nhds_unique
    (by simpa [sub_zero] using hd_lhs.continuousAt.continuousWithinAt.tendsto)
    (hR_diff.continuousAt.continuousWithinAt.tendsto.congr' hev_ne.symm)
  have hev : (fun u : ℂ ↦ HurwitzZeta.hurwitzZetaOdd q (1 - u)) =ᶠ[𝓝 (0 : ℂ)] R := by
    filter_upwards [eventually_nhdsWithin_iff.mp hev_ne] with u hu
    exact if h : u = 0 then by simpa [h] using h0_eq else hu h
  have hsin0 := sinZeta_quarter_zero_and_deriv
  refine ⟨h0_eq.trans (by
    dsimp [R]; rw [neg_zero, Complex.cpow_zero, zero_add, Complex.Gamma_one, hg0, hsin0.1]
    ring), ?_⟩
  have hd1 : HasDerivAt (fun u : ℂ ↦ 2 * (2 * (Real.pi : ℂ)) ^ (-u))
      (-2 * (Real.log (2 * Real.pi) : ℂ)) 0 := by
    refine (((((hasDerivAt_id' (0 : ℂ)).neg).const_cpow
      (Or.inl (mul_ne_zero two_ne_zero hpi_ne))).const_mul 2)).congr_deriv ?_
    simp only [Pi.neg_apply, neg_zero, Complex.cpow_zero,
      show 2 * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
      clog_ofReal_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]; ring
  have hd_sin0 := hsin0.2 ▸ (HurwitzZeta.differentiableAt_sinZeta q 0).hasDerivAt
  have heq_deriv := hd_lhs.unique ((((hd1.fun_mul hd_gamma).fun_mul
    (hg_an.differentiableAt.hasDerivAt.congr_deriv hg_deriv0)).fun_mul
    hd_sin0).congr_of_eventuallyEq hev)
  rw [neg_zero, Complex.cpow_zero, mul_one, zero_add, Complex.Gamma_one, hg0, hsin0.1,
    Real.log_mul two_ne_zero Real.pi_ne_zero] at heq_deriv
  push_cast at heq_deriv ⊢; linear_combination -heq_deriv

private lemma hurwitzLerchCont_neg_one_half_eq (s : ℂ) :
    let q : UnitAddCircle := ((1 / 4 : ℝ) : UnitAddCircle)
    Complex.hurwitzLerchCont (-1) s (1 / 2 : ℂ) =
      (2 : ℂ) ^ (1 - s) * HurwitzZeta.hurwitzZetaOdd q s := by
  intro q
  have hr : Complex.hurwitzLerchRoot 2 (-1) s (1 / 2) =
      Complex.hurwitzLerchCont (-1) s (1 / 2 : ℂ) := by
    simpa using Complex.hurwitzLerchRoot_eq_hurwitzLerchCont (M := 2) (z := -1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioc 0 1) s
  rw [← hr, Complex.hurwitzLerchRoot_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.cast_zero, zero_add, pow_zero, one_mul, Nat.cast_one, pow_one, neg_one_mul]
  norm_num; rw [unitAddCircle_three_quarters, ← sub_eq_add_neg, HurwitzZeta.hurwitzZetaOdd_eq q s,
    show 1 - s = 1 + (-s) by ring, Complex.cpow_add _ _ two_ne_zero, Complex.cpow_one]; ring

/-- **Example 12 (`main.tex:415-425`)**: Evaluation of the finite odd-modulus derivative sum at
`s = 1, a = 1 / 2` in terms of Euler's constant `γ`, `π`, and `Γ(1 / 4)`. -/
theorem sum_deriv_hurwitzLerchCont_one_half (n : ℕ) :
    ∑ j ∈ Finset.range (2 * n + 1),
      (-1 : ℂ) ^ j * Complex.exp (Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1)) *
        deriv (fun s ↦ Complex.hurwitzLerchCont
          (-Complex.exp (2 * Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1)))
          s (1 / 2 : ℂ)) 1 =
      (1 / 4 : ℂ) * Real.pi * (-1 : ℂ) ^ n *
        (-2 * Complex.log (Complex.I * (2 * (n : ℂ) + 1)) + Complex.I * Real.pi +
          2 * Real.eulerMascheroniConstant +
          Complex.log (64 * (Real.pi : ℂ) ^ 6 / (Complex.Gamma (1 / 4 : ℂ)) ^ 8)) := by
  let q : UnitAddCircle := ((1 / 4 : ℝ) : UnitAddCircle)
  have hms := deriv_hurwitzLerchCont_multisection_zero n (1 / 2 : ℂ) 1
    (natCast_add_ne_zero_of_re_pos' (by norm_num))
  have hv_eq : ((1 / 2 : ℂ) + (n : ℂ)) / (2 * (n : ℂ) + 1) = (1 / 2 : ℂ) := by
    field_simp [two_nat_add_one_ne_zero n]; ring
  rw [hv_eq, sub_self, Complex.cpow_zero, mul_one] at hms
  have hq := hurwitzZetaOdd_quarter_one_and_deriv
  have hval_half : Complex.hurwitzLerchCont (-1) 1 (1 / 2 : ℂ) = Real.pi / 2 := by
    rw [hurwitzLerchCont_neg_one_half_eq 1, sub_self, Complex.cpow_zero, one_mul, hq.1]
  have hd_half : deriv (fun s ↦ Complex.hurwitzLerchCont (-1) s (1 / 2 : ℂ)) 1 =
      (Real.pi : ℂ) / 2 * ((Real.eulerMascheroniConstant + 3 * Real.log 2 +
        3 * Real.log Real.pi - 4 * Real.log (Real.Gamma (1 / 4)) : ℝ) : ℂ) := by
    have hd_pow : HasDerivAt (fun s : ℂ ↦ (2 : ℂ) ^ (1 - s)) (-(Real.log 2 : ℂ)) 1 := by
      simpa using hasDerivAt_cpow_one_sub (by norm_num : (0 : ℝ) < 2) 1
    have hd := hd_pow.fun_mul (HurwitzZeta.differentiable_hurwitzZetaOdd q 1).hasDerivAt
    rw [sub_self, Complex.cpow_zero, one_mul, hq.1, hq.2] at hd
    rw [funext hurwitzLerchCont_neg_one_half_eq, hd.deriv]; push_cast; ring
  have hlog_I : Complex.log (Complex.I * (2 * (n : ℂ) + 1)) =
      (Real.log (2 * (n : ℝ) + 1) : ℂ) + (Real.pi : ℂ) / 2 * Complex.I := by
    rw [mul_comm Complex.I _,
      show 2 * (n : ℂ) + 1 = ((2 * (n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.log_ofReal_mul (by positivity) Complex.I_ne_zero, Complex.log_I]
  have hlog_const : Complex.log (64 * (Real.pi : ℂ) ^ 6 / (Complex.Gamma (1 / 4 : ℂ)) ^ 8) =
      ((6 * Real.log 2 + 6 * Real.log Real.pi - 8 * Real.log (Real.Gamma (1 / 4)) : ℝ) : ℂ) := by
    have hg_pos := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 4)
    rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal,
      show 64 * (Real.pi : ℂ) ^ 6 / ((Real.Gamma (1 / 4) : ℂ)) ^ 8 =
        ((64 * Real.pi ^ 6 / Real.Gamma (1 / 4) ^ 8 : ℝ) : ℂ) by push_cast; rfl,
      clog_ofReal_pos (by positivity), Real.log_div (by positivity) (by positivity),
      Real.log_mul (by norm_num) (pow_ne_zero 6 Real.pi_ne_zero),
      show (64 : ℝ) = (2 : ℝ) ^ 6 by norm_num, Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  rw [hms, hval_half, hd_half, hlog_I, hlog_const]; push_cast; ring

/-! ### Examples 13–15 (`main.tex:430-460`) -/

/-- **Example 13 (`main.tex:430-437`)**: Evaluation of the finite odd-modulus derivative sum at
`s = -1, a = 1 / 2` in terms of Catalan's constant `K` and `π`. -/
theorem sum_deriv_hurwitzLerchCont_neg_one_half (n : ℕ) :
    ∑ j ∈ Finset.range (2 * n + 1),
      (-1 : ℂ) ^ j * Complex.exp (Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1)) *
        deriv (fun s ↦ Complex.hurwitzLerchCont
          (-Complex.exp (2 * Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1)))
          s (1 / 2 : ℂ)) (-1) =
      ((catalanConstant : ℂ) / Real.pi) * (-1 : ℂ) ^ n * (2 * (n : ℂ) + 1) ^ 2 := by
  have hv := natCast_add_ne_zero_of_re_pos' (by norm_num : (0 : ℝ) < (1 / 2 : ℂ).re)
  have hms := deriv_hurwitzLerchCont_multisection_zero n (1 / 2 : ℂ) (-1) hv
  have hv_eq : ((1 / 2 : ℂ) + (n : ℂ)) / (2 * (n : ℂ) + 1) = (1 / 2 : ℂ) := by
    field_simp [two_nat_add_one_ne_zero n]; ring
  have hval : Complex.hurwitzLerchCont (-1) (-1) (1 / 2 : ℂ) = 0 := by
    rw [Complex.hurwitzLerchCont_neg_one_weight (Or.inr ⟨by norm_num, by norm_num⟩) hv]; norm_num
  rw [hv_eq, hval, mul_zero, zero_add, deriv_hurwitzLerchCont_neg_one_half,
    show (1 - (-1 : ℂ)) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast] at hms
  rw [hms]; ring

/-- **Example 14 (`main.tex:442-449`)**: Evaluation of the finite odd-modulus derivative sum at
`s = -1, a = n + 1` in terms of the Glaisher–Kinkelin constant `A`. -/
theorem sum_deriv_hurwitzLerchCont_neg_one_add_one (n : ℕ) :
    ∑ j ∈ Finset.range (2 * n + 1),
      (-1 : ℂ) ^ j * Complex.exp (Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1)) *
        deriv (fun s ↦ Complex.hurwitzLerchCont
          (-Complex.exp (2 * Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1)))
          s ((n : ℂ) + 1)) (-1) =
      (1 / 8 : ℂ) * (-1 : ℂ) ^ n * (2 * (n : ℂ) + 1) ^ 2 *
        Complex.log ((Real.glaisherKinkelinConstant : ℂ) ^ 24 /
          (4 * (2 : ℂ) ^ (2 / 3 : ℂ) * (Complex.exp 1) ^ 2 * (2 * (n : ℂ) + 1) ^ 2)) := by
  have hv := natCast_add_ne_zero_of_re_pos' (a := (n : ℂ) + 1)
    (by simp only [add_re, natCast_re, one_re]; positivity)
  have hms := deriv_hurwitzLerchCont_multisection_zero n ((n : ℂ) + 1) (-1) hv
  have hv_eq : (((n : ℂ) + 1) + (n : ℂ)) / (2 * (n : ℂ) + 1) = 1 :=
    (div_eq_one_iff_eq (two_nat_add_one_ne_zero n)).mpr (by ring)
  have hval : Complex.hurwitzLerchCont (-1) (-1) 1 = (1 / 4 : ℂ) := by
    rw [Complex.hurwitzLerchCont_neg_one_weight (Or.inr ⟨by norm_num, by norm_num⟩)
      (natCast_add_ne_zero_of_re_pos' zero_lt_one)]; norm_num
  have hlog : Complex.log ((Real.glaisherKinkelinConstant : ℂ) ^ 24 /
      (4 * (2 : ℂ) ^ (2 / 3 : ℂ) * (Complex.exp 1) ^ 2 * (2 * (n : ℂ) + 1) ^ 2)) =
      ((24 * Real.log Real.glaisherKinkelinConstant - 2 - (8 / 3 : ℝ) * Real.log 2 -
        2 * Real.log (2 * (n : ℝ) + 1) : ℝ) : ℂ) := by
    have hA := Real.glaisherKinkelinConstant_pos
    rw [show (2 : ℂ) ^ (2 / 3 : ℂ) = (((2 : ℝ) ^ (2 / 3 : ℝ) : ℝ) : ℂ) by
        rw [Complex.ofReal_cpow (by norm_num)]; push_cast; rfl,
      show Complex.exp 1 = (Real.exp 1 : ℂ) by rw [← Complex.ofReal_one, ← Complex.ofReal_exp],
      show ((Real.glaisherKinkelinConstant : ℂ) ^ 24 / (4 * (((2 : ℝ) ^ (2 / 3 : ℝ) : ℝ) : ℂ) *
          (Real.exp 1 : ℂ) ^ 2 * (2 * (n : ℂ) + 1) ^ 2)) =
        ((Real.glaisherKinkelinConstant ^ 24 /
          (4 * (2 : ℝ) ^ (2 / 3 : ℝ) * Real.exp 1 ^ 2 * (2 * (n : ℝ) + 1) ^ 2) : ℝ) : ℂ) by
        push_cast; rfl,
      clog_ofReal_pos (by positivity), Real.log_div (by positivity) (by positivity),
      Real.log_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Real.log_rpow (by norm_num),
      Real.log_pow, Real.log_exp, Real.log_pow]; push_cast; ring
  rw [hv_eq, hval, deriv_hurwitzLerchCont_neg_one_neg_one,
    show (1 - (-1 : ℂ)) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast] at hms
  rw [hms, hlog]; push_cast; ring

/-- **Example 15 (`main.tex:454-460`)**: Evaluation of the finite odd-modulus derivative sum at
`s = -2, a = n + 1` in terms of Apéry's constant `ζ(3)`. -/
theorem sum_deriv_hurwitzLerchCont_neg_two_add_one (n : ℕ) :
    ∑ j ∈ Finset.range (2 * n + 1),
      (-1 : ℂ) ^ j * Complex.exp (Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1)) *
        deriv (fun s ↦ Complex.hurwitzLerchCont
          (-Complex.exp (2 * Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1)))
          s ((n : ℂ) + 1)) (-2) =
      (7 * (-1 : ℂ) ^ n * (2 * (n : ℂ) + 1) ^ 3 / (4 * (Real.pi : ℂ) ^ 2)) * riemannZeta 3 := by
  have hv := natCast_add_ne_zero_of_re_pos' (a := (n : ℂ) + 1)
    (by simp only [add_re, natCast_re, one_re]; positivity)
  have hms := deriv_hurwitzLerchCont_multisection_zero n ((n : ℂ) + 1) (-2) hv
  have hv_eq : (((n : ℂ) + 1) + (n : ℂ)) / (2 * (n : ℂ) + 1) = 1 :=
    (div_eq_one_iff_eq (two_nat_add_one_ne_zero n)).mpr (by ring)
  have hval : Complex.hurwitzLerchCont (-1) (-2) 1 = 0 := by
    rw [hurwitzLerchCont_neg_one_one_eq_riemannZeta (by norm_num),
      show (-2 : ℂ) = -2 * ((0 : ℕ) + 1) by norm_num, riemannZeta_neg_two_mul_nat_add_one 0,
      mul_zero]
  rw [hv_eq, hval, mul_zero, zero_add, deriv_hurwitzLerchCont_neg_one_neg_two,
    show (1 - (-2 : ℂ)) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast] at hms
  rw [hms]; ring

/-! ### Polylogarithm Cube-Root Identity and Examples 17–19 (`main.tex:478-508`) -/

private lemma cube_root_neg_one_props :
    let η := (-1 : ℂ) ^ (1 / 3 : ℂ)
    η = Complex.exp (Real.pi * Complex.I / 3) ∧ η ^ 3 = -1 ∧ 1 - η + η ^ 2 = 0 ∧
      (-1 : ℂ) ^ (2 / 3 : ℂ) = η ^ 2 ∧ (‖η‖ ≤ 1 ∧ η ≠ 1) ∧
      (‖-η ^ 2‖ ≤ 1 ∧ -η ^ 2 ≠ 1) := by
  intro η
  have hη : η = Complex.exp (Real.pi * Complex.I / 3) := by
    dsimp [η]; rw [Complex.cpow_def_of_ne_zero (by norm_num), Complex.log_neg_one]; congr 1; ring
  have hη3 : η ^ 3 = -1 := by
    rw [hη, ← Complex.exp_nat_mul, show ((3 : ℕ) : ℂ) * (Real.pi * Complex.I / 3) =
      Real.pi * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]
  have hpi3 : Real.pi * Complex.I / 3 = ((Real.pi / 3 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hnorm_η : ‖η‖ = 1 := by rw [hη, hpi3, Complex.norm_exp_ofReal_mul_I]
  have hre_η : η.re = 1 / 2 := by
    rw [hη, hpi3, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_three]
  have h1η : 1 + η ≠ 0 := fun h ↦ by
    have hr := congrArg Complex.re h; rw [add_re, one_re, hre_η, zero_re] at hr; norm_num at hr
  have hcyc : 1 - η + η ^ 2 = 0 :=
    (mul_eq_zero.mp (by linear_combination hη3 : (1 + η) * (1 - η + η ^ 2) = 0)).resolve_left h1η
  have hη2 : (-1 : ℂ) ^ (2 / 3 : ℂ) = η ^ 2 := by
    rw [hη, ← Complex.exp_nat_mul, Complex.cpow_def_of_ne_zero (by norm_num), Complex.log_neg_one]
    congr 1; push_cast; ring
  refine ⟨hη, hη3, hcyc, hη2, ⟨hnorm_η.le, fun h ↦ by
      have hr := congrArg Complex.re h; rw [hre_η] at hr; norm_num at hr⟩,
    ⟨by rw [norm_neg, norm_pow, hnorm_η, one_pow], fun h ↦ by
      have hr := congrArg Complex.re h
      rw [show -η ^ 2 = 1 - η by linear_combination -hcyc, sub_re, one_re, hre_η] at hr
      norm_num at hr⟩⟩

/-- Cube-root polylogarithm relation derived from `sum_hurwitzLerchCont_eq_polylogCont` at
`n = 1, m = 0`. -/
theorem polylogCont_cube_root_sum (k : ℂ) :
    Complex.polylogCont k ((-1 : ℂ) ^ (1 / 3 : ℂ)) +
      Complex.polylogCont k (-(-1 : ℂ) ^ (2 / 3 : ℂ)) =
      ((3 : ℂ) ^ (1 - k) - 1) * Complex.polylogCont k (-1) := by
  let η : ℂ := (-1 : ℂ) ^ (1 / 3 : ℂ)
  obtain ⟨hη, hη3, hcyc, hη2, hη_bd, hη2_bd⟩ := cube_root_neg_one_props
  have hsum := sum_hurwitzLerchCont_eq_polylogCont 1 k 0 (by simp) (by simp)
  rw [show 2 * 1 + 1 = 3 by norm_num, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at hsum
  rw [show Complex.exp (Complex.I * Real.pi * ((0 : ℕ) : ℂ) / (2 * ((1 : ℕ) : ℂ) + 1)) = 1 by
      simp,
    show Complex.exp (Complex.I * Real.pi * ((1 : ℕ) : ℂ) / (2 * ((1 : ℕ) : ℂ) + 1)) = η by
      dsimp [η]; rw [hη]; congr 1; push_cast; ring,
    show Complex.exp (Complex.I * Real.pi * ((2 : ℕ) : ℂ) / (2 * ((1 : ℕ) : ℂ) + 1)) = η ^ 2 by
      dsimp [η]; rw [hη, ← Complex.exp_nat_mul]; congr 1; push_cast; ring,
    show -Complex.exp (2 * Complex.I * (Real.pi * ((0 : ℕ) : ℂ) /
      (2 * ((1 : ℕ) : ℂ) + 1) + 0)) = -1 by simp,
    show -Complex.exp (2 * Complex.I * (Real.pi * ((1 : ℕ) : ℂ) /
      (2 * ((1 : ℕ) : ℂ) + 1) + 0)) = -η ^ 2 by
      dsimp [η]; rw [hη, ← Complex.exp_nat_mul]; congr 2; push_cast; ring,
    show -Complex.exp (2 * Complex.I * (Real.pi * ((2 : ℕ) : ℂ) /
      (2 * ((1 : ℕ) : ℂ) + 1) + 0)) = η by
      rw [show Complex.exp (2 * Complex.I * (Real.pi * ((2 : ℕ) : ℂ) /
          (2 * ((1 : ℕ) : ℂ) + 1) + 0)) = η ^ 4 by
        dsimp [η]; rw [hη, ← Complex.exp_nat_mul]; congr 1; push_cast; ring,
        show η ^ 4 = η ^ 3 * η by ring, hη3]; ring] at hsum
  have hshift (z : ℂ) (hz : ‖z‖ ≤ 1 ∧ z ≠ 1) :
      Complex.hurwitzLerchCont z k 1 = 1 + z * Complex.hurwitzLerchCont z k (1 + 1) := by
    simpa [Complex.one_cpow, div_one] using Complex.hurwitzLerchCont_add_one_right
      (z := z) (s := k) (a := 1) (Or.inr hz) (natCast_add_ne_zero_of_re_pos' zero_lt_one)
  have ht0 : (-1 : ℂ) ^ 0 * 1 * Complex.hurwitzLerchCont (-1) k ((1 : ℂ) + 1) =
      1 + Complex.polylogCont k (-1) := by
    rw [Complex.polylogCont_def]; linear_combination hshift (-1) ⟨by norm_num, by norm_num⟩
  have ht1 : (-1 : ℂ) ^ 1 * η * Complex.hurwitzLerchCont (-η ^ 2) k ((1 : ℂ) + 1) =
      η ^ 2 + Complex.polylogCont k (-η ^ 2) := by
    rw [Complex.polylogCont_def]
    have hs := congrArg (fun x : ℂ ↦ (-η ^ 2) * x) (hshift (-η ^ 2) hη2_bd)
    rw [mul_add, mul_one, ← mul_assoc,
      show (-η ^ 2) * (-η ^ 2) = -η by linear_combination η * hη3] at hs; linear_combination -hs
  have ht2 : (-1 : ℂ) ^ 2 * η ^ 2 * Complex.hurwitzLerchCont η k ((1 : ℂ) + 1) =
      -η + Complex.polylogCont k η := by
    rw [Complex.polylogCont_def]
    have hs := congrArg (fun x : ℂ ↦ η * x) (hshift η hη_bd)
    rw [mul_add, mul_one, ← mul_assoc] at hs; linear_combination -hs
  simp only [Nat.cast_one] at hsum; rw [ht0, ht1, ht2] at hsum
  simp only [pow_one, mul_zero, zero_mul, Complex.exp_zero, mul_one, neg_neg] at hsum
  rw [show (2 : ℂ) + 1 = 3 by norm_num] at hsum; rw [hη2]; linear_combination hsum - hcyc

private lemma deriv_polylogCont_cube_root_sum (k₀ : ℂ) :
    deriv (fun k ↦ Complex.polylogCont k ((-1 : ℂ) ^ (1 / 3 : ℂ))) k₀ +
      deriv (fun k ↦ Complex.polylogCont k (-(-1 : ℂ) ^ (2 / 3 : ℂ))) k₀ =
      ((-(3 : ℂ) ^ (1 - k₀) * (Real.log 3 : ℂ)) * Complex.polylogCont k₀ (-1) +
        ((3 : ℂ) ^ (1 - k₀) - 1) * deriv (fun k ↦ Complex.polylogCont k (-1)) k₀) := by
  obtain ⟨_, _, _, hη2, hη_bd, hη2_bd⟩ := cube_root_neg_one_props
  have hd_lhs := (Complex.differentiable_polylogCont (Or.inr hη_bd) k₀).hasDerivAt.fun_add
    (Complex.differentiable_polylogCont (z := -(-1 : ℂ) ^ (2 / 3 : ℂ))
      (Or.inr (hη2 ▸ hη2_bd)) k₀).hasDerivAt
  have hd_pow : HasDerivAt (fun k : ℂ ↦ (3 : ℂ) ^ (1 - k) - 1)
      (-(3 : ℂ) ^ (1 - k₀) * (Real.log 3 : ℂ)) k₀ := by
    simpa using (hasDerivAt_cpow_one_sub (by norm_num : (0 : ℝ) < 3) k₀).sub_const 1
  rw [show (fun k : ℂ ↦ Complex.polylogCont k ((-1 : ℂ) ^ (1 / 3 : ℂ)) +
      Complex.polylogCont k (-(-1 : ℂ) ^ (2 / 3 : ℂ))) =
      fun k : ℂ ↦ ((3 : ℂ) ^ (1 - k) - 1) * Complex.polylogCont k (-1) from
    funext polylogCont_cube_root_sum] at hd_lhs
  exact hd_lhs.unique (hd_pow.fun_mul (Complex.differentiable_polylogCont (z := -1)
    (Or.inr ⟨by norm_num, by norm_num⟩) k₀).hasDerivAt)

/-- **Example 17 (`main.tex:478-484`)**: Evaluation of `Li₀'((-1)^(1/3)) + Li₀'(-(-1)^(2/3))` in
terms of `π`. -/
theorem sum_deriv_polylogCont_cube_root_zero :
    deriv (fun k ↦ Complex.polylogCont k ((-1 : ℂ) ^ (1 / 3 : ℂ))) 0 +
      deriv (fun k ↦ Complex.polylogCont k (-(-1 : ℂ) ^ (2 / 3 : ℂ))) 0 =
      Complex.log (6 * Real.sqrt 3 / Real.pi) := by
  have hd := deriv_polylogCont_cube_root_sum 0
  have hli0 : Complex.polylogCont 0 (-1) = (-1 / 2 : ℂ) := by
    rw [Complex.polylogCont_zero_weight (Or.inr ⟨by norm_num, by norm_num⟩)]; norm_num
  have hd_li0 : deriv (fun k ↦ Complex.polylogCont k (-1)) 0 =
      ((Real.log 2 / 2 - Real.log Real.pi / 2 : ℝ) : ℂ) := by
    have hev : (fun k : ℂ ↦ Complex.polylogCont k (-1)) =ᶠ[𝓝 (0 : ℂ)]
        fun k : ℂ ↦ ((2 : ℂ) ^ (1 - k) - 1) * riemannZeta k :=
      Filter.Eventually.mono (isOpen_compl_singleton.mem_nhds (by norm_num : (0 : ℂ) ≠ 1))
        fun s hs ↦ by
          dsimp only; rw [Complex.polylogCont_def, hurwitzLerchCont_neg_one_one_eq_riemannZeta hs]
          ring
    have hd_pow : HasDerivAt (fun s : ℂ ↦ (2 : ℂ) ^ (1 - s) - 1) (-2 * (Real.log 2 : ℂ)) 0 := by
      have h := (hasDerivAt_cpow_one_sub (by norm_num : (0 : ℝ) < 2) 0).sub_const 1
      rw [sub_zero, Complex.cpow_one] at h; exact h.congr_deriv (by push_cast; ring)
    have hd_z : HasDerivAt riemannZeta (-(Real.log (2 * Real.pi) : ℂ) / 2) 0 := by
      have h := (differentiableAt_riemannZeta (by norm_num : (0 : ℂ) ≠ 1)).hasDerivAt
      rwa [deriv_riemannZeta_zero, show 2 * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by
        push_cast; ring, clog_ofReal_pos (by positivity)] at h
    have hm := hd_pow.fun_mul hd_z; rw [sub_zero, Complex.cpow_one, riemannZeta_zero] at hm
    rw [hev.deriv_eq, hm.deriv, Real.log_mul two_ne_zero Real.pi_ne_zero]; push_cast; ring
  have hlog_rhs : Complex.log (6 * Real.sqrt 3 / Real.pi) =
      ((Real.log 2 + 3 / 2 * Real.log 3 - Real.log Real.pi : ℝ) : ℂ) := by
    rw [show (6 : ℂ) * (Real.sqrt 3 : ℂ) / (Real.pi : ℂ) =
        ((6 * Real.sqrt 3 / Real.pi : ℝ) : ℂ) by push_cast; rfl,
      clog_ofReal_pos (by positivity), Real.log_div (by positivity) Real.pi_ne_zero,
      Real.log_mul (by norm_num) (Real.sqrt_ne_zero'.mpr (by norm_num)),
      show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul two_ne_zero (by norm_num),
      Real.sqrt_eq_rpow, Real.log_rpow (by norm_num)]; ring_nf
  rw [sub_zero, Complex.cpow_one, hli0, hd_li0] at hd; rw [hd, hlog_rhs]; push_cast; ring

/-- **Example 18 (`main.tex:489-495`)**: Evaluation of
`Li_{-1}'((-1)^(1/3)) + Li_{-1}'(-(-1)^(2/3))` in terms of the Glaisher–Kinkelin constant `A`. -/
theorem sum_deriv_polylogCont_cube_root_neg_one :
    deriv (fun k ↦ Complex.polylogCont k ((-1 : ℂ) ^ (1 / 3 : ℂ))) (-1) +
      deriv (fun k ↦ Complex.polylogCont k (-(-1 : ℂ) ^ (2 / 3 : ℂ))) (-1) =
      Complex.log (36 * (2 : ℂ) ^ (2 / 3 : ℂ) * (3 : ℂ) ^ (1 / 4 : ℂ) * (Complex.exp 1) ^ 2 /
        (Real.glaisherKinkelinConstant : ℂ) ^ 24) := by
  have hd := deriv_polylogCont_cube_root_sum (-1)
  have hli1 : Complex.polylogCont (-1) (-1) = (-1 / 4 : ℂ) := by
    rw [Complex.polylogCont_neg_one (Or.inr ⟨by norm_num, by norm_num⟩)]; norm_num
  have hd_li1 : deriv (fun k ↦ Complex.polylogCont k (-1)) (-1) =
      ((-3 * Real.log Real.glaisherKinkelinConstant + 1 / 4 + Real.log 2 / 3 : ℝ) : ℂ) := by
    rw [show (fun k ↦ Complex.polylogCont k (-1)) = -(fun k ↦ Complex.hurwitzLerchCont (-1) k 1)
        by ext k; rw [Complex.polylogCont_def]; simp,
      deriv.neg, deriv_hurwitzLerchCont_neg_one_neg_one]; push_cast; ring
  have hlog_rhs : Complex.log (36 * (2 : ℂ) ^ (2 / 3 : ℂ) * (3 : ℂ) ^ (1 / 4 : ℂ) *
      (Complex.exp 1) ^ 2 / (Real.glaisherKinkelinConstant : ℂ) ^ 24) =
      ((8 / 3 * Real.log 2 + 9 / 4 * Real.log 3 + 2 -
        24 * Real.log Real.glaisherKinkelinConstant : ℝ) : ℂ) := by
    have hA := Real.glaisherKinkelinConstant_pos
    rw [show (2 : ℂ) ^ (2 / 3 : ℂ) = (((2 : ℝ) ^ (2 / 3 : ℝ) : ℝ) : ℂ) by
        rw [Complex.ofReal_cpow (by norm_num)]; push_cast; rfl,
      show (3 : ℂ) ^ (1 / 4 : ℂ) = (((3 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) by
        rw [Complex.ofReal_cpow (by norm_num)]; push_cast; rfl,
      show Complex.exp 1 = (Real.exp 1 : ℂ) by rw [← Complex.ofReal_one, ← Complex.ofReal_exp],
      show 36 * (((2 : ℝ) ^ (2 / 3 : ℝ) : ℝ) : ℂ) * (((3 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
          (Real.exp 1 : ℂ) ^ 2 / (Real.glaisherKinkelinConstant : ℂ) ^ 24 =
        ((36 * (2 : ℝ) ^ (2 / 3 : ℝ) * (3 : ℝ) ^ (1 / 4 : ℝ) * Real.exp 1 ^ 2 /
          Real.glaisherKinkelinConstant ^ 24 : ℝ) : ℂ) by push_cast; rfl,
      clog_ofReal_pos (by positivity), Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity), show (36 : ℝ) = 2 ^ 2 * 3 ^ 2 by norm_num,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_rpow (by norm_num), Real.log_rpow (by norm_num), Real.log_pow, Real.log_exp,
      Real.log_pow]; push_cast; ring
  rw [show (1 - (-1 : ℂ)) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast, hli1, hd_li1] at hd
  rw [hd, hlog_rhs]; push_cast; ring

/-- **Example 19 (`main.tex:500-505`)**: Evaluation of `Li₁'((-1)^(1/3)) + Li₁'(-(-1)^(2/3))`
equals `log 2 * log 3`. (Editorial note: `main.tex:503` writes a stray `1,` inside the second
term `Li₁'(1, -(-1)^{2/3})`.) -/
theorem sum_deriv_polylogCont_cube_root_one :
    deriv (fun k ↦ Complex.polylogCont k ((-1 : ℂ) ^ (1 / 3 : ℂ))) 1 +
      deriv (fun k ↦ Complex.polylogCont k (-(-1 : ℂ) ^ (2 / 3 : ℂ))) 1 =
      Real.log 2 * Real.log 3 := by
  have hd := deriv_polylogCont_cube_root_sum 1
  have hli1 : Complex.polylogCont 1 (-1) = -(Real.log 2 : ℂ) := by
    rw [Complex.polylogCont_def, hurwitzLerchCont_neg_one_one_one]; ring
  rw [sub_self, Complex.cpow_zero, sub_self, zero_mul, add_zero, hli1] at hd; rw [hd]; ring

/-! ### Examples 24 and 25: Generalized Stieltjes Constant Evaluations (`main.tex:586-618`) -/

private lemma alternate_fe_zero_eq_hurwitzZetaReg (n : ℕ) {a s : ℂ} (ha : 0 < a.re)
    (hs : -1 < s.re) :
    ∑ j ∈ Finset.range (2 * n + 1),
      (-1 : ℂ) ^ ((j : ℂ) * (1 / (2 * (n : ℂ) + 1) + 1)) *
        Complex.hurwitzLerchCont
          (-Complex.exp (2 * Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1))) s a =
      (1 / 2 : ℂ) * (-1 : ℂ) ^ n * ((4 * (n : ℂ) + 2) ^ (1 - s) *
        (Complex.hurwitzZetaReg s ((a + (n : ℂ)) / (4 * (n : ℂ) + 2)) -
          Complex.hurwitzZetaReg s ((a + 3 * (n : ℂ) + 1) / (4 * (n : ℂ) + 2)))) := by
  have hfe := hurwitzLerchCont_alternate_fe n (-s) a 0 (by simp) (by simp)
    (natCast_add_ne_zero_of_re_pos' ha)
  have hL (j : ℕ) : Complex.I * (2 * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1) + 0) =
      2 * Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1) := by ring
  simp only [neg_neg, hL, mul_zero, zero_mul, Complex.exp_zero, mul_one] at hfe
  let b : ℂ := (a + (n : ℂ)) / (2 * (n : ℂ) + 1)
  have hN_pos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  have h4n2_ne : (4 * (n : ℂ) + 2) ≠ 0 := by exact_mod_cast (show 4 * n + 2 ≠ 0 by omega)
  have hN2_ne : (2 * (n : ℂ) + 1) * 2 ≠ 0 := mul_ne_zero (two_nat_add_one_ne_zero n) two_ne_zero
  have hb_re : 0 < b.re := by
    rw [show b = (a + (n : ℂ)) / ((2 * (n : ℝ) + 1 : ℝ) : ℂ) by dsimp [b]; push_cast; ring,
      Complex.div_ofReal_re]
    refine div_pos ?_ hN_pos
    simp only [add_re, natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hb_div2 : b / 2 = (a + (n : ℂ)) / (4 * (n : ℂ) + 2) := by
    dsimp [b]; rw [div_div, div_eq_div_iff hN2_ne h4n2_ne]; ring
  have hb_add1_div2 : (b + 1) / 2 = (a + 3 * (n : ℂ) + 1) / (4 * (n : ℂ) + 2) := by
    dsimp [b]; rw [div_add_one (two_nat_add_one_ne_zero n), div_div,
      div_eq_div_iff hN2_ne h4n2_ne]; ring
  have hpow_eq : (2 * (n : ℂ) + 1) ^ (1 - s) * (2 : ℂ) ^ (-s) =
      (1 / 2 : ℂ) * (4 * (n : ℂ) + 2) ^ (1 - s) := by
    rw [show (4 * (n : ℂ) + 2) = ((2 : ℝ) : ℂ) * ((2 * (n : ℝ) + 1 : ℝ) : ℂ) by
        push_cast; ring, Complex.mul_cpow_ofReal_nonneg (by norm_num) hN_pos.le (1 - s),
      Complex.ofReal_ofNat, show ((2 * (n : ℝ) + 1 : ℝ) : ℂ) = 2 * (n : ℂ) + 1 by push_cast; ring,
      show (1 - s : ℂ) = 1 + (-s) by ring, Complex.cpow_add _ _ two_ne_zero, Complex.cpow_one]
    ring
  rw [hfe, show (-s + 1 : ℂ) = 1 - s by ring]
  change (-1 : ℂ) ^ n * (2 * (n : ℂ) + 1) ^ (1 - s) * Complex.hurwitzLerchCont (-1) s b = _
  rw [hurwitzLerchCont_neg_one_eq_hurwitzZetaReg hb_re hs, hb_div2, hb_add1_div2]
  linear_combination ((-1 : ℂ) ^ n *
    (Complex.hurwitzZetaReg s ((a + (n : ℂ)) / (4 * (n : ℂ) + 2)) -
      Complex.hurwitzZetaReg s ((a + 3 * (n : ℂ) + 1) / (4 * (n : ℂ) + 2)))) * hpow_eq

private lemma deriv_deriv_mul {f g : ℂ → ℂ} {x : ℂ}
    (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ f y) (hg : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ g y)
    (hf' : DifferentiableAt ℂ (deriv f) x) (hg' : DifferentiableAt ℂ (deriv g) x) :
    deriv (deriv (fun y ↦ f y * g y)) x =
      deriv (deriv f) x * g x + 2 * (deriv f x * deriv g x) + f x * deriv (deriv g) x := by
  have hev : deriv (fun y ↦ f y * g y) =ᶠ[𝓝 x] fun y ↦ deriv f y * g y + f y * deriv g y :=
    Filter.Eventually.mono (hf.and hg) fun y hy ↦ deriv_fun_mul hy.1 hy.2
  rw [hev.deriv_eq, deriv_fun_add (hf'.fun_mul hg.self_of_nhds) (hf.self_of_nhds.fun_mul hg'),
    deriv_fun_mul hf' hg.self_of_nhds, deriv_fun_mul hf.self_of_nhds hg']; ring

private lemma re_stieltjes_args (n : ℕ) {a : ℂ} (ha : 0 < a.re) :
    0 < ((a + (n : ℂ)) / (4 * (n : ℂ) + 2)).re ∧
      0 < ((a + 3 * (n : ℂ) + 1) / (4 * (n : ℂ) + 2)).re := by
  have h4n2_pos : (0 : ℝ) < 4 * (n : ℝ) + 2 := by positivity
  rw [show 4 * (n : ℂ) + 2 = ((4 * (n : ℝ) + 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.div_ofReal_re, Complex.div_ofReal_re]
  exact ⟨div_pos (by simp only [add_re, natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) n])
      h4n2_pos,
    div_pos (by simp only [add_re, mul_re, re_ofNat, im_ofNat, natCast_re, natCast_im, mul_zero,
      sub_zero, one_re]; linarith [Nat.cast_nonneg (α := ℝ) n]) h4n2_pos⟩

private lemma pow_sub_hurwitzZetaReg_derivs_at_one (n : ℕ) {c₁ c₂ : ℂ}
    (hc₁ : 0 < c₁.re) (hc₂ : 0 < c₂.re) :
    let F : ℂ → ℂ := fun s ↦ (4 * (n : ℂ) + 2) ^ (1 - s) *
      (Complex.hurwitzZetaReg s c₁ - Complex.hurwitzZetaReg s c₂)
    deriv F 1 =
      -Complex.generalizedStieltjesConstant 1 c₁ + Complex.generalizedStieltjesConstant 1 c₂ +
        Complex.log (4 * (n : ℂ) + 2) * (Complex.digamma c₁ - Complex.digamma c₂) ∧
      deriv (deriv F) 1 =
        Complex.generalizedStieltjesConstant 2 c₁ - Complex.generalizedStieltjesConstant 2 c₂ +
          2 * Complex.log (4 * (n : ℂ) + 2) *
            (Complex.generalizedStieltjesConstant 1 c₁ -
              Complex.generalizedStieltjesConstant 1 c₂) -
          Complex.log (4 * (n : ℂ) + 2) ^ 2 * (Complex.digamma c₁ - Complex.digamma c₂) := by
  intro F
  have h4n2_pos : (0 : ℝ) < 4 * (n : ℝ) + 2 := by positivity
  have h4n2_cast : ((4 * (n : ℝ) + 2 : ℝ) : ℂ) = 4 * (n : ℂ) + 2 := by push_cast; ring
  have hlog : Complex.log (4 * (n : ℂ) + 2) = (Real.log (4 * (n : ℝ) + 2) : ℂ) := by
    rw [← h4n2_cast, clog_ofReal_pos h4n2_pos]
  let E : ℂ → ℂ := fun s ↦ (4 * (n : ℂ) + 2) ^ (1 - s)
  let D : ℂ → ℂ := fun s ↦ Complex.hurwitzZetaReg s c₁ - Complex.hurwitzZetaReg s c₂
  have hE_hd (s : ℂ) : HasDerivAt E (-(Real.log (4 * (n : ℝ) + 2) : ℂ) * E s) s := by
    simpa [E, h4n2_cast, mul_comm] using hasDerivAt_cpow_one_sub h4n2_pos s
  have hE_deriv : deriv E = fun s ↦ -(Real.log (4 * (n : ℝ) + 2) : ℂ) * E s :=
    funext fun s ↦ (hE_hd s).deriv
  have hE1 : E 1 = 1 := by dsimp [E]; rw [sub_self, Complex.cpow_zero]
  have hU : {y : ℂ | (-1 : ℝ) < y.re} ∈ 𝓝 (1 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  have hD_an : AnalyticAt ℂ D 1 := (Complex.analyticAt_hurwitzZetaReg hc₁ (by norm_num)).sub
    (Complex.analyticAt_hurwitzZetaReg hc₂ (by norm_num))
  have hD_deriv_nh : deriv D =ᶠ[𝓝 (1 : ℂ)] fun s ↦
      deriv (fun w ↦ Complex.hurwitzZetaReg w c₁) s -
        deriv (fun w ↦ Complex.hurwitzZetaReg w c₂) s :=
    Filter.Eventually.mono hU fun y hy ↦ deriv_fun_sub
      (Complex.analyticAt_hurwitzZetaReg hc₁ hy).differentiableAt
      (Complex.analyticAt_hurwitzZetaReg hc₂ hy).differentiableAt
  have hD_d1 : deriv D 1 =
      -Complex.generalizedStieltjesConstant 1 c₁ + Complex.generalizedStieltjesConstant 1 c₂ := by
    rw [hD_deriv_nh.self_of_nhds, Complex.generalizedStieltjesConstant_one,
      Complex.generalizedStieltjesConstant_one]; ring
  have hD_dd : deriv (deriv D) 1 =
      Complex.generalizedStieltjesConstant 2 c₁ - Complex.generalizedStieltjesConstant 2 c₂ := by
    rw [hD_deriv_nh.deriv_eq, deriv_fun_sub
      (Complex.analyticAt_hurwitzZetaReg hc₁ (s := 1) (by norm_num)).deriv.differentiableAt
      (Complex.analyticAt_hurwitzZetaReg hc₂ (s := 1) (by norm_num)).deriv.differentiableAt,
      ← Complex.generalizedStieltjesConstant_two c₁,
      ← Complex.generalizedStieltjesConstant_two c₂]
  refine ⟨?_, ?_⟩
  · change deriv (fun s ↦ E s * D s) 1 = _
    rw [deriv_fun_mul (hE_hd 1).differentiableAt hD_an.differentiableAt, (hE_hd 1).deriv, hE1,
      hD_d1, hlog]; dsimp only [D]
    rw [Complex.hurwitzZetaReg_one_eq_neg_digamma hc₁,
      Complex.hurwitzZetaReg_one_eq_neg_digamma hc₂]; ring
  · change deriv (deriv (fun s ↦ E s * D s)) 1 = _
    rw [deriv_deriv_mul (Eventually.of_forall fun s ↦ (hE_hd s).differentiableAt)
      (Filter.Eventually.mono hU fun y hy ↦ (Complex.analyticAt_hurwitzZetaReg hc₁
        hy).differentiableAt.fun_sub (Complex.analyticAt_hurwitzZetaReg hc₂ hy).differentiableAt)
      (by rw [hE_deriv]; exact (hE_hd 1).differentiableAt.const_mul _)
      hD_an.deriv.differentiableAt, hE_deriv, deriv_const_mul _ (hE_hd 1).differentiableAt,
      (hE_hd 1).deriv, hD_dd, hD_d1, hlog, Complex.hurwitzZetaReg_one_eq_neg_digamma hc₁,
      Complex.hurwitzZetaReg_one_eq_neg_digamma hc₂]
    dsimp only; rw [hE1]; ring

private lemma alternate_fe_sum_derivs_at_one (n : ℕ) {a : ℂ} (ha : 0 < a.re) :
    let F : ℂ → ℂ := fun s ↦ (4 * (n : ℂ) + 2) ^ (1 - s) *
      (Complex.hurwitzZetaReg s ((a + (n : ℂ)) / (4 * (n : ℂ) + 2)) -
        Complex.hurwitzZetaReg s ((a + 3 * (n : ℂ) + 1) / (4 * (n : ℂ) + 2)))
    (∑ j ∈ Finset.range (2 * n + 1),
      (-1 : ℂ) ^ ((j : ℂ) * (1 / (2 * (n : ℂ) + 1) + 1)) *
        deriv (fun s ↦ Complex.hurwitzLerchCont
          (-Complex.exp (2 * Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1))) s a) 1 =
      (1 / 2 : ℂ) * (-1 : ℂ) ^ n * deriv F 1) ∧
    (∑ j ∈ Finset.range (2 * n + 1),
      (-1 : ℂ) ^ ((j : ℂ) * (1 / (2 * (n : ℂ) + 1) + 1)) *
        deriv (deriv (fun s ↦ Complex.hurwitzLerchCont
          (-Complex.exp (2 * Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1))) s a)) 1 =
      (1 / 2 : ℂ) * (-1 : ℂ) ^ n * deriv (deriv F) 1) := by
  intro F
  let L : ℂ → ℂ := fun s ↦ ∑ j ∈ Finset.range (2 * n + 1),
    (-1 : ℂ) ^ ((j : ℂ) * (1 / (2 * (n : ℂ) + 1) + 1)) * Complex.hurwitzLerchCont
      (-Complex.exp (2 * Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1))) s a
  have hdiff_j (j : ℕ) : Differentiable ℂ (fun s ↦ Complex.hurwitzLerchCont
      (-Complex.exp (2 * Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1))) s a) :=
    Complex.differentiable_hurwitzLerchCont
      (Or.inr ⟨norm_neg_exp_two_I_pi_div_le_one n j, neg_exp_two_I_pi_div_ne_one n j⟩)
      (natCast_add_ne_zero_of_re_pos' ha)
  have hderiv_L : deriv L = fun s ↦ ∑ j ∈ Finset.range (2 * n + 1),
      (-1 : ℂ) ^ ((j : ℂ) * (1 / (2 * (n : ℂ) + 1) + 1)) * deriv (fun w ↦ Complex.hurwitzLerchCont
        (-Complex.exp (2 * Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1))) w a) s :=
    funext fun s ↦ (HasDerivAt.fun_sum fun j _ ↦ (hdiff_j j s).hasDerivAt.const_mul _).deriv
  have hev_deriv : deriv L =ᶠ[𝓝 (1 : ℂ)] fun s ↦ (1 / 2 : ℂ) * (-1 : ℂ) ^ n * deriv F s := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (-1 : ℝ) < (1 : ℂ).re)] with s hs
    have hnh : L =ᶠ[𝓝 s] fun w ↦ (1 / 2 : ℂ) * (-1 : ℂ) ^ n * F w :=
      Filter.Eventually.mono ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs)
        fun w hw ↦ alternate_fe_zero_eq_hurwitzZetaReg n ha hw
    rw [hnh.deriv_eq, deriv_const_mul_field]
  refine ⟨by rw [← congrFun hderiv_L 1, hev_deriv.self_of_nhds], ?_⟩
  rw [← (HasDerivAt.fun_sum fun j _ ↦ ((hdiff_j j).differentiableOn.analyticOnNhd
      isOpen_univ 1 (mem_univ 1)).deriv.differentiableAt.hasDerivAt.const_mul _).deriv,
    ← hderiv_L, hev_deriv.deriv_eq, deriv_const_mul_field]

/-- **Example 24 (`main.tex:586-598`)**: Evaluation of the first-derivative finite sum at `s = 1`
in terms of the first generalized Stieltjes constant `γ₁` and digamma function `ψ`. -/
theorem sum_deriv_hurwitzLerchCont_one_stieltjes (n : ℕ) {a : ℂ} (ha : 0 < a.re) :
    ∑ j ∈ Finset.range (2 * n + 1),
      (-1 : ℂ) ^ ((j : ℂ) * (1 / (2 * (n : ℂ) + 1) + 1)) *
        deriv (fun s ↦ Complex.hurwitzLerchCont
          (-Complex.exp (2 * Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1))) s a) 1 =
      (1 / 2 : ℂ) * (-1 : ℂ) ^ n *
        (-Complex.generalizedStieltjesConstant 1 ((a + (n : ℂ)) / (4 * (n : ℂ) + 2)) +
          Complex.generalizedStieltjesConstant 1 ((a + 3 * (n : ℂ) + 1) / (4 * (n : ℂ) + 2)) +
          Complex.log (4 * (n : ℂ) + 2) *
            (Complex.digamma ((a + (n : ℂ)) / (4 * (n : ℂ) + 2)) -
              Complex.digamma ((a + 3 * (n : ℂ) + 1) / (4 * (n : ℂ) + 2)))) := by
  obtain ⟨hc₁, hc₂⟩ := re_stieltjes_args n ha
  rw [(alternate_fe_sum_derivs_at_one n ha).1, (pow_sub_hurwitzZetaReg_derivs_at_one n hc₁ hc₂).1]

/-- **Example 25 (`main.tex:603-618`)**: Evaluation of the second-derivative finite sum at `s = 1`
in terms of `γ₂`, `γ₁`, and `ψ`. -/
theorem sum_deriv_deriv_hurwitzLerchCont_one_stieltjes (n : ℕ) {a : ℂ} (ha : 0 < a.re) :
    ∑ j ∈ Finset.range (2 * n + 1),
      (-1 : ℂ) ^ ((j : ℂ) * (1 / (2 * (n : ℂ) + 1) + 1)) *
        deriv (deriv (fun s ↦ Complex.hurwitzLerchCont
          (-Complex.exp (2 * Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1))) s a)) 1 =
      (1 / 2 : ℂ) * (-1 : ℂ) ^ n *
        (Complex.generalizedStieltjesConstant 2 ((a + (n : ℂ)) / (4 * (n : ℂ) + 2)) -
          Complex.generalizedStieltjesConstant 2 ((a + 3 * (n : ℂ) + 1) / (4 * (n : ℂ) + 2)) +
          2 * Complex.log (4 * (n : ℂ) + 2) *
            (Complex.generalizedStieltjesConstant 1 ((a + (n : ℂ)) / (4 * (n : ℂ) + 2)) -
              Complex.generalizedStieltjesConstant 1
                ((a + 3 * (n : ℂ) + 1) / (4 * (n : ℂ) + 2))) -
          ((Complex.log (2 * (n : ℂ) + 1) * Complex.log (8 * (n : ℂ) + 4) +
            Complex.log 2 ^ 2) *
            (Complex.digamma ((a + (n : ℂ)) / (4 * (n : ℂ) + 2)) -
              Complex.digamma ((a + 3 * (n : ℂ) + 1) / (4 * (n : ℂ) + 2))))) := by
  obtain ⟨hc₁, hc₂⟩ := re_stieltjes_args n ha
  have hlog_sq : Complex.log (2 * (n : ℂ) + 1) * Complex.log (8 * (n : ℂ) + 4) +
      Complex.log 2 ^ 2 = Complex.log (4 * (n : ℂ) + 2) ^ 2 := by
    rw [show 2 * (n : ℂ) + 1 = ((2 * (n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
      show 8 * (n : ℂ) + 4 = ((8 * (n : ℝ) + 4 : ℝ) : ℂ) by push_cast; ring,
      show 4 * (n : ℂ) + 2 = ((4 * (n : ℝ) + 2 : ℝ) : ℂ) by push_cast; ring,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, clog_ofReal_pos (by positivity),
      clog_ofReal_pos (by positivity), clog_ofReal_pos (by norm_num),
      clog_ofReal_pos (by positivity), show 4 * (n : ℝ) + 2 = 2 * (2 * (n : ℝ) + 1) by ring,
      show 8 * (n : ℝ) + 4 = 2 ^ 2 * (2 * (n : ℝ) + 1) by ring,
      Real.log_mul two_ne_zero (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow]; push_cast; ring
  rw [(alternate_fe_sum_derivs_at_one n ha).2, (pow_sub_hurwitzZetaReg_derivs_at_one n hc₁ hc₂).2,
    hlog_sq]

end Papers.arxiv_2306_12565
