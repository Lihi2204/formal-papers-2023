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
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Complex Zeta–Gamma and Triplication Bridges (`arXiv:2306.12565`)

Complex analytic continuation bridges on the right half-plane `{a : ℂ | 0 < a.re}` supporting the
log-Gamma and digamma evaluations in `Papers/arxiv_2306_12565/LogGammaEvaluations.lean`.

## Main declarations

- `Papers.arxiv_2306_12565.deriv_hurwitzZetaCont_zero_eq_binet`: Binet/Euler–Maclaurin formula
  for `deriv (fun s ↦ Complex.hurwitzZetaCont s a) 0` on `0 < a.re`.
- `Papers.arxiv_2306_12565.differentiableOn_deriv_hurwitzZetaCont_zero`: holomorphy of
  `a ↦ deriv (fun s ↦ Complex.hurwitzZetaCont s a) 0` on `0 < a.re`.
- `Papers.arxiv_2306_12565.exp_deriv_hurwitzZetaCont_zero`: complex Lerch derivative formula
  `exp (deriv (fun s ↦ Complex.hurwitzZetaCont s a) 0) = Gamma a / √(2π)` on `0 < a.re`.
- `Papers.arxiv_2306_12565.deriv_hurwitzZetaCont_zero_conj`: complex conjugation symmetry of
  `deriv (fun s ↦ Complex.hurwitzZetaCont s a) 0` on `0 < a.re`.
- `Papers.arxiv_2306_12565.deriv_hurwitzLerchCont_neg_one_zero`: `s = 0` derivative of
  `hurwitzLerchCont (-1) s a` for `0 < a.re`.
- `Papers.arxiv_2306_12565.complex_gamma_triplication`: Gauss triplication for `Complex.Gamma`
  on `0 < a.re`.
-/

public section

open Complex Real Set Filter Topology MeasureTheory
open scoped BigOperators

namespace Papers.arxiv_2306_12565

/-! ### Shared Cube-Root and Half-Plane Helpers -/

lemma natCast_add_ne_zero_of_re_pos {a : ℂ} (ha : 0 < a.re) (n : ℕ) :
    (n : ℂ) + a ≠ 0 := fun h ↦ by
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) n]

lemma ofReal_pos_mul_cpow {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ≠ 0) (s : ℂ) :
    ((r : ℂ) * z) ^ s = (r : ℂ) ^ s * z ^ s := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hrC hz), Complex.cpow_def_of_ne_zero hrC,
    Complex.cpow_def_of_ne_zero hz, ← Complex.exp_add, Complex.log_ofReal_mul hr hz,
    ← Complex.ofReal_log hr.le, add_mul]

lemma isOpen_re_gt_neg_one_sdiff_one : IsOpen {s : ℂ | -1 < s.re ∧ s ≠ 1} :=
  (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_compl_singleton

lemma hasDerivAt_pos_cpow_neg_zero {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s : ℂ ↦ (r : ℂ) ^ (-s)) (-(Real.log r : ℂ)) 0 := by
  refine ((hasDerivAt_id' 0).neg.const_cpow
    (Or.inl (Complex.ofReal_ne_zero.mpr hr.ne'))).congr_deriv ?_
  simp [← Complex.ofReal_log hr.le]

lemma hasDerivAt_pos_cpow_one_sub {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s : ℂ ↦ (r : ℂ) ^ (1 - s)) (-(r : ℂ) * (Real.log r : ℂ)) 0 := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  refine ((hasDerivAt_pos_cpow_neg_zero hr).const_mul (r : ℂ)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ ?_) |>.congr_deriv (by ring)
  dsimp only
  conv_rhs => lhs; rw [← Complex.cpow_one (r : ℂ)]
  rw [← Complex.cpow_add _ _ hrC, ← sub_eq_add_neg]

lemma eta_cube_props :
    let η : ℂ := (-1 : ℂ) ^ (1 / 3 : ℂ)
    let ω : ℂ := (-1 : ℂ) ^ (2 / 3 : ℂ)
    η ^ 3 = -1 ∧ ω = η ^ 2 ∧ ω ^ 3 = 1 ∧ ω ≠ 1 ∧ (-η) ^ 3 = 1 ∧ -η ≠ 1 ∧
      1 - η + η ^ 2 = 0 ∧ η = (1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2 ∧
      ω = (-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2 ∧ ‖η‖ = 1 ∧ η ≠ 1 ∧
      ‖-ω‖ = 1 ∧ -ω ≠ 1 := by
  intro η ω
  have hη_exp : η = Complex.exp (Real.pi * Complex.I / 3) := by
    dsimp [η]; rw [Complex.cpow_def_of_ne_zero (by norm_num), Complex.log_neg_one]; congr 1; ring
  have hω_eq : ω = η ^ 2 := by
    dsimp [η, ω]
    rw [Complex.cpow_def_of_ne_zero (by norm_num), Complex.cpow_def_of_ne_zero (by norm_num),
      Complex.log_neg_one, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hη3 : η ^ 3 = -1 := by
    rw [hη_exp, ← Complex.exp_nat_mul, show ((3 : ℕ) : ℂ) * (Real.pi * Complex.I / 3) =
      Real.pi * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]
  have hη_rect : η = (1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2 := by
    rw [hη_exp, show Real.pi * Complex.I / 3 = ((Real.pi / 3 : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_three, Real.sin_pi_div_three]; push_cast; ring
  have hω_rect : ω = (-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2 := by
    have hs : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [hω_eq, hη_rect, div_pow, add_sq, one_pow, mul_pow, Complex.I_sq, hs]; ring
  have hη_ne : 1 + η ≠ 0 := fun h ↦ by
    have him := congrArg Complex.im h
    rw [Complex.add_im, Complex.one_im, Complex.zero_im, hη_rect] at him; simp at him
  have hcyc : 1 - η + η ^ 2 = 0 := (mul_eq_zero.mp
    (by linear_combination hη3 : (1 + η) * (1 - η + η ^ 2) = 0)).resolve_left hη_ne
  have hη_norm : ‖η‖ = 1 := by
    rw [hη_exp, show Real.pi * Complex.I / 3 = ((Real.pi / 3 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have him_ne : ∀ {x : ℂ}, x.im ≠ 0 → x ≠ 1 := fun hx h ↦ hx (by rw [h, Complex.one_im])
  refine ⟨hη3, hω_eq, by rw [hω_eq, ← pow_mul, mul_comm 2 3, pow_mul, hη3, neg_one_sq],
    him_ne (by rw [hω_rect]; simp),
    by rw [neg_pow, show (-1 : ℂ) ^ 3 = -1 by norm_num, hη3]; ring,
    him_ne (by rw [Complex.neg_im, hη_rect]; simp), hcyc, hη_rect, hω_rect, hη_norm,
    him_ne (by rw [hη_rect]; simp), by rw [norm_neg, hω_eq, norm_pow, hη_norm, one_pow],
    him_ne (by rw [Complex.neg_im, hω_rect]; simp)⟩

lemma hurwitzLerchCont_cube_root_eq {z : ℂ} (hz3 : z ^ 3 = 1) (hz1 : z ≠ 1)
    {a s : ℂ} (ha : 0 < a.re) (hs : -1 < s.re) :
    Complex.hurwitzLerchCont z s a =
      (3 : ℂ) ^ (-s) * ∑ r ∈ Finset.range 3, z ^ r * Complex.hurwitzZetaReg s ((a + r) / 3) := by
  have hz_norm : ‖z‖ = 1 := (pow_left_inj₀ (norm_nonneg z) zero_le_one (by norm_num : 3 ≠ 0)).mp
    (by rw [← norm_pow, hz3, norm_one, one_pow])
  have hz_cyc : 1 + z + z ^ 2 = 0 :=
    (mul_eq_zero.mp (by linear_combination hz3 : (z - 1) * (1 + z + z ^ 2) = 0)).resolve_left
      (sub_ne_zero.mpr hz1)
  have ha_ne := natCast_add_ne_zero_of_re_pos ha
  have har_pos : ∀ r : ℕ, 0 < ((a + (r : ℂ)) / 3).re := fun r ↦ by
    simp only [Complex.div_ofNat_re, Complex.add_re, Complex.natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) r]
  have hS_open : IsOpen {w : ℂ | -1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hfreq : (fun w : ℂ ↦ Complex.hurwitzLerchCont z w a) =ᶠ[𝓝 (2 : ℂ)] fun w : ℂ ↦
      (3 : ℂ) ^ (-w) * ∑ r ∈ Finset.range 3, z ^ r * Complex.hurwitzZetaReg w ((a + r) / 3) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with w (hw : 1 < w.re)
    have hw1 : w ≠ 1 := fun h ↦ by rw [h, Complex.one_re] at hw; exact lt_irrefl 1 hw
    have hsum_z : ∑ r ∈ Finset.range 3, z ^ r = 0 := by
      simp only [Finset.sum_range_succ, pow_zero, pow_one]; linear_combination hz_cyc
    have hreg_eq : ∑ r ∈ Finset.range 3, z ^ r * Complex.hurwitzZetaReg w ((a + r) / 3) =
        ∑ r ∈ Finset.range 3, z ^ r * Complex.hurwitzZetaCont w ((a + r) / 3) := by
      simp_rw [Complex.hurwitzZetaReg_eq_sub_inv hw1, mul_sub, Finset.sum_sub_distrib,
        ← Finset.sum_mul, hsum_z, zero_mul, sub_zero]
    rw [hreg_eq,
      Complex.hurwitzLerchCont_eq_hurwitzLerchZeta_of_one_lt_re hz_norm.le hz1 hw ha_ne]
    have hL := hasSum_hurwitzLerchZeta_of_norm_le_one_of_one_lt_re hz_norm.le hw ha_ne
    have hmod_sum (r : ℕ) (hr : r < 3) :
        HasSum (fun n : ℕ ↦ if n % 3 = r then z ^ n / ((n : ℂ) + a) ^ w else 0)
          ((3 : ℂ) ^ (-w) * z ^ r * Complex.hurwitzZetaCont w ((a + (r : ℂ)) / 3)) := by
      let g : ℕ → ℕ := fun q ↦ 3 * q + r
      have hg_inj : Function.Injective g := fun x y h ↦ by dsimp [g] at h; omega
      have hnot : ∀ n : ℕ, n ∉ Set.range g →
          (if n % 3 = r then z ^ n / ((n : ℂ) + a) ^ w else 0) = 0 := fun n hn ↦
        ite_eq_right_iff.mpr fun hmod ↦ False.elim (hn ⟨n / 3, by dsimp [g]; omega⟩)
      refine (Function.Injective.hasSum_iff hg_inj hnot).mp ?_
      have hzeta : HasSum (fun q : ℕ ↦ ((q : ℂ) + (a + (r : ℂ)) / 3) ^ (-w))
          (Complex.hurwitzZetaCont w ((a + (r : ℂ)) / 3)) := by
        rw [Complex.hurwitzZetaCont_eq_tsum (har_pos r) hw]
        refine ((summable_hurwitzLerchTerm_of_norm_le_one_of_one_lt_re (z := 1) (by norm_num)
          hw (natCast_add_ne_zero_of_re_pos (har_pos r))).congr fun q ↦ ?_).hasSum
        rw [one_pow, one_div, Complex.cpow_neg]
      refine (hzeta.mul_left ((3 : ℂ) ^ (-w) * z ^ r)).congr_fun fun q ↦ ?_
      dsimp only [Function.comp_apply]
      rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h (by dsimp [g]; omega)),
        show z ^ g q = z ^ r by dsimp [g]; rw [pow_add, pow_mul, hz3, one_pow, one_mul],
        show ((g q : ℕ) : ℂ) + a = ((3 : ℝ) : ℂ) * ((q : ℂ) + (a + (r : ℂ)) / 3) by
          dsimp [g]; push_cast; ring,
        ofReal_pos_mul_cpow (by norm_num : (0 : ℝ) < 3)
          (natCast_add_ne_zero_of_re_pos (har_pos r) q) w, Complex.ofReal_ofNat, div_eq_mul_inv,
        mul_inv, ← Complex.cpow_neg, ← Complex.cpow_neg]; ring
    have hcomb := ((hmod_sum 0 (by decide)).add (hmod_sum 1 (by decide))).add
      (hmod_sum 2 (by decide))
    have hsplit : (fun n : ℕ ↦ z ^ n / ((n : ℂ) + a) ^ w) = fun n : ℕ ↦
        (if n % 3 = 0 then z ^ n / ((n : ℂ) + a) ^ w else 0) +
        (if n % 3 = 1 then z ^ n / ((n : ℂ) + a) ^ w else 0) +
        (if n % 3 = 2 then z ^ n / ((n : ℂ) + a) ^ w else 0) := by
      ext n; rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h | h | h <;> simp [h]
    rw [← hsplit] at hcomb
    rw [hL.unique hcomb, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.cast_zero, add_zero, Nat.cast_one, Nat.cast_ofNat]; ring
  exact ((Complex.differentiable_hurwitzLerchCont (Or.inr ⟨hz_norm.le, hz1⟩)
      ha_ne).differentiableOn.analyticOnNhd hS_open).eqOn_of_preconnected_of_eventuallyEq
    ((((differentiable_id.neg.const_cpow (Or.inl (by norm_num))).differentiableOn).mul
      (DifferentiableOn.fun_sum fun r _ ↦ (differentiableOn_const _).mul
        (Complex.differentiableOn_hurwitzZetaReg (har_pos r)))).analyticOnNhd hS_open)
    (convex_halfSpace_re_gt (-1)).isPreconnected (by norm_num : (2 : ℂ) ∈ {w : ℂ | -1 < w.re})
    hfreq hs

private lemma real_gamma_triplication {x : ℝ} (hx : 0 < x) :
    Real.Gamma (x / 3) * Real.Gamma ((x + 1) / 3) * Real.Gamma ((x + 2) / 3) =
      2 * Real.pi * (3 : ℝ) ^ (1 / 2 - x) * Real.Gamma x := by
  let f : ℝ → ℝ := fun t ↦ Real.log (Real.Gamma (t / 3)) + Real.log (Real.Gamma ((t + 1) / 3)) +
    Real.log (Real.Gamma ((t + 2) / 3)) - Real.log (Real.Gamma t) + t * Real.log 3
  have hpos_ne : ∀ {u : ℝ}, 0 < u → ∀ m : ℕ, u ≠ -(m : ℝ) :=
    fun hu m h ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hd : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt f 0 t := fun t (ht : 0 < t) ↦ by
    have h0 := (Real.hasDerivAt_log_Gamma (hpos_ne (by positivity : 0 < t / 3))).comp t
      ((hasDerivAt_id' t).div_const 3)
    have h1 := (Real.hasDerivAt_log_Gamma (hpos_ne (by positivity : 0 < (t + 1) / 3))).comp t
      (((hasDerivAt_id' t).add_const 1).div_const 3)
    have h2 := (Real.hasDerivAt_log_Gamma (hpos_ne (by positivity : 0 < (t + 2) / 3))).comp t
      (((hasDerivAt_id' t).add_const 2).div_const 3)
    have hdig := Real.sum_range_digamma_add_div_of_pos (by decide : 0 < 3)
      (by positivity : 0 < t / 3)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hdig
    have hdig' : Real.digamma (t / 3) + Real.digamma ((t + 1) / 3) + Real.digamma ((t + 2) / 3) =
        3 * (Real.digamma t - Real.log 3) := by convert hdig using 1 <;> ring_nf
    refine ((((h0.add h1).add h2).sub (Real.hasDerivAt_log_Gamma (hpos_ne ht))).add
      ((hasDerivAt_id' t).mul_const (Real.log 3))).congr_deriv (by linarith)
  have hexp := congrArg Real.exp (isOpen_Ioi.is_const_of_deriv_eq_zero
    (convex_Ioi (0 : ℝ)).isPreconnected
    (fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hd t ht).deriv) hx (by norm_num : (1 : ℝ) ∈ Set.Ioi 0))
  have hexp_lhs : Real.exp (f x) = Real.Gamma (x / 3) * Real.Gamma ((x + 1) / 3) *
      Real.Gamma ((x + 2) / 3) / Real.Gamma x * (3 : ℝ) ^ x := by
    dsimp [f]
    rw [Real.exp_add, Real.exp_sub, Real.exp_add, Real.exp_add,
      Real.exp_log (Real.Gamma_pos_of_pos (by positivity)),
      Real.exp_log (Real.Gamma_pos_of_pos (by positivity)),
      Real.exp_log (Real.Gamma_pos_of_pos (by positivity)),
      Real.exp_log (Real.Gamma_pos_of_pos hx),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3), mul_comm (Real.log 3) x]
  have h13_val : Real.Gamma (1 / 3) * Real.Gamma (2 / 3) = 2 * Real.pi / Real.sqrt 3 := by
    rw [show (2 / 3 : ℝ) = 1 - 1 / 3 by norm_num, Real.Gamma_mul_Gamma_one_sub (1 / 3),
      show Real.pi * (1 / 3) = Real.pi / 3 by ring, Real.sin_pi_div_three]; ring
  have hexp_rhs : Real.exp (f 1) = 2 * Real.pi * Real.sqrt 3 := by
    dsimp [f]
    rw [show ((1 : ℝ) + 1) / 3 = 2 / 3 by norm_num, show ((1 : ℝ) + 2) / 3 = 1 by norm_num,
      Real.Gamma_one, Real.log_one, add_zero, sub_zero, one_mul,
      ← Real.log_mul (Real.Gamma_pos_of_pos (by norm_num)).ne'
        (Real.Gamma_pos_of_pos (by norm_num)).ne',
      h13_val, Real.exp_add, Real.exp_log (by positivity), Real.exp_log (by norm_num)]
    have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3)]; linarith
  rw [hexp_lhs, hexp_rhs, Real.sqrt_eq_rpow] at hexp
  have hmain := congrArg (· * Real.Gamma x * ((3 : ℝ) ^ x)⁻¹) hexp
  calc Real.Gamma (x / 3) * Real.Gamma ((x + 1) / 3) * Real.Gamma ((x + 2) / 3)
      = (Real.Gamma (x / 3) * Real.Gamma ((x + 1) / 3) * Real.Gamma ((x + 2) / 3) /
          Real.Gamma x * (3 : ℝ) ^ x) * Real.Gamma x * ((3 : ℝ) ^ x)⁻¹ := by
        field_simp [(Real.Gamma_pos_of_pos hx).ne',
          (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) x).ne']
    _ = 2 * Real.pi * (3 : ℝ) ^ (1 / 2 - x) * Real.Gamma x := by
        rw [hmain, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3),
          show 2 * Real.pi * (3 : ℝ) ^ (1 / 2 : ℝ) * Real.Gamma x * (3 : ℝ) ^ (-x) =
            2 * Real.pi * ((3 : ℝ) ^ (1 / 2 : ℝ) * (3 : ℝ) ^ (-x)) * Real.Gamma x by ring,
          ← Real.rpow_add (by norm_num), sub_eq_add_neg]

/-! ### Complex Euler–Maclaurin `s = 0` Derivative and Lerch Formula on `0 < a.re` -/

/-- The `n`-th Euler–Maclaurin / Binet remainder term for `log (Gamma a)` on `0 < a.re`. -/
noncomputable def emRemTerm (n : ℕ) (a : ℂ) : ℂ :=
  (2 * ((n : ℂ) + a) + 1) * (Complex.log ((n : ℂ) + a + 1) - Complex.log ((n : ℂ) + a)) - 2

lemma emRemTerm_def (n : ℕ) (a : ℂ) :
    emRemTerm n a = (2 * ((n : ℂ) + a) + 1) *
      (Complex.log ((n : ℂ) + a + 1) - Complex.log ((n : ℂ) + a)) - 2 := by
  rw [emRemTerm]

/-- Infinite Euler–Maclaurin / Binet remainder series `∑' n, emRemTerm n a`. -/
noncomputable def emRem (a : ℂ) : ℂ :=
  ∑' n : ℕ, emRemTerm n a

lemma emRem_def (a : ℂ) : emRem a = ∑' n : ℕ, emRemTerm n a := by
  rw [emRem]

lemma emRemTerm_eq_integral {a : ℂ} (ha : 0 < a.re) (n : ℕ) :
    emRemTerm n a =
      ∫ u in (0 : ℝ)..1, (u * (1 - u) : ℂ) * ((n : ℂ) + a + (u : ℂ)) ^ (-2 : ℂ) := by
  set A : ℂ := (n : ℂ) + a
  have hAu_re : ∀ u ∈ uIcc (0 : ℝ) 1, 0 < (A + (u : ℂ)).re := fun u hu ↦ by
    rw [uIcc_of_le zero_le_one] at hu
    simp only [Complex.add_re, Complex.ofReal_re, A, Complex.natCast_re]
    linarith [hu.1, Nat.cast_nonneg (α := ℝ) n]
  have hAu_slit : ∀ u ∈ uIcc (0 : ℝ) 1, A + (u : ℂ) ∈ Complex.slitPlane := fun u hu ↦
    Complex.mem_slitPlane_iff.mpr (Or.inl (hAu_re u hu))
  have hAu_ne : ∀ u ∈ uIcc (0 : ℝ) 1, A + (u : ℂ) ≠ 0 := fun u hu ↦
    Complex.slitPlane_ne_zero (hAu_slit u hu)
  let F : ℝ → ℂ := fun u ↦ -(u : ℂ) + (2 * A + 1) * Complex.log (A + (u : ℂ)) +
    A * (A + 1) / (A + (u : ℂ))
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) 1,
      HasDerivAt F ((u * (1 - u) : ℂ) * (A + (u : ℂ)) ^ (-2 : ℂ)) u := fun u hu ↦ by
    have hAu_d : HasDerivAt (fun t : ℝ ↦ A + (t : ℂ)) 1 u :=
      Complex.ofRealCLM.hasDerivAt.const_add A
    have h_neg : HasDerivAt (fun t : ℝ ↦ -(t : ℂ)) (-1) u :=
      Complex.ofRealCLM.hasDerivAt.fun_neg
    have hlog := hAu_d.clog_real (hAu_slit u hu)
    have hinv := (hasDerivAt_const u (A * (A + 1))).fun_div hAu_d (hAu_ne u hu)
    have hF := (h_neg.fun_add (hlog.const_mul (2 * A + 1))).fun_add hinv
    refine hF.congr_deriv ?_
    rw [show (-2 : ℂ) = -((2 : ℕ) : ℂ) by norm_num, Complex.cpow_neg, Complex.cpow_natCast]
    have hne := hAu_ne u hu
    field_simp [hne]; ring
  have hint : IntervalIntegrable
      (fun u : ℝ ↦ (u * (1 - u) : ℂ) * (A + (u : ℂ)) ^ (-2 : ℂ)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    refine ContinuousOn.mul
      (Complex.continuous_ofReal.mul (continuous_const.sub Complex.continuous_ofReal)).continuousOn
      (ContinuousOn.cpow (continuous_const.add Complex.continuous_ofReal).continuousOn
        continuousOn_const fun u hu ↦ ?_)
    rw [← uIcc_of_le zero_le_one] at hu; exact hAu_slit u hu
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F, emRemTerm]
  have hA0 : A ≠ 0 := by
    simpa using hAu_ne 0 (by rw [uIcc_of_le zero_le_one]; exact ⟨le_rfl, zero_le_one⟩)
  have hA1 : A + 1 ≠ 0 := by
    simpa using hAu_ne 1 (by rw [uIcc_of_le zero_le_one]; exact ⟨zero_le_one, le_rfl⟩)
  simp only [add_zero, neg_zero, zero_add]
  field_simp [hA0, hA1]; ring

lemma norm_emRemTerm_le {a : ℂ} (ha : 0 < a.re) (n : ℕ) :
    ‖emRemTerm n a‖ ≤ ((n : ℝ) + a.re) ^ (-2 : ℝ) := by
  rw [emRemTerm_eq_integral ha n]
  have hpos : 0 < (n : ℝ) + a.re := by linarith [Nat.cast_nonneg (α := ℝ) n]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ((n : ℝ) + a.re) ^ (-2 : ℝ))
    fun u hu ↦ ?_).trans (by simp [abs_of_nonneg zero_le_one])
  rw [uIoc_of_le zero_le_one] at hu
  have hre : (n : ℝ) + a.re ≤ ((n : ℂ) + a + (u : ℂ)).re := by
    simp only [Complex.add_re, Complex.natCast_re, Complex.ofReal_re]; linarith [hu.1.le]
  have hnorm_ge : (n : ℝ) + a.re ≤ ‖(n : ℂ) + a + (u : ℂ)‖ :=
    hre.trans (Complex.re_le_norm _)
  have hpow : ‖((n : ℂ) + a + (u : ℂ)) ^ (-2 : ℂ)‖ ≤ ((n : ℝ) + a.re) ^ (-2 : ℝ) := by
    rw [show (-2 : ℂ) = -((2 : ℕ) : ℂ) by norm_num, Complex.cpow_neg, Complex.cpow_natCast,
      norm_inv, norm_pow, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hpos.le, Real.rpow_natCast]
    exact inv_anti₀ (pow_pos hpos 2) (pow_le_pow_left₀ hpos.le hnorm_ge 2)
  have hu1 : ‖((u : ℝ) * (1 - u) : ℂ)‖ ≤ 1 := by
    rw [show ((u * (1 - u) : ℂ)) = ((u * (1 - u) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hu.1.le (sub_nonneg.mpr hu.2))]
    nlinarith [hu.1.le, hu.2]
  rw [norm_mul]
  exact (mul_le_mul hu1 hpow (norm_nonneg _) zero_le_one).trans (by rw [one_mul])

lemma norm_emRem_le {a : ℂ} (ha : 1 < a.re) :
    ‖emRem a‖ ≤ 1 / (a.re - 1) := by
  have ha0 : 0 < a.re := by linarith
  have hterm : ∀ n : ℕ, ‖emRemTerm n a‖ ≤ 1 / ((n : ℝ) + a.re - 1) - 1 / ((n : ℝ) + a.re) :=
    fun n ↦ (norm_emRemTerm_le ha0 n).trans (by
      have hp1 : 0 < (n : ℝ) + a.re - 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hp2 : 0 < (n : ℝ) + a.re := by linarith
      have hdiff : 1 / ((n : ℝ) + a.re - 1) - 1 / ((n : ℝ) + a.re) =
          (((n : ℝ) + a.re - 1) * ((n : ℝ) + a.re))⁻¹ := by
        field_simp [hp1.ne', hp2.ne']; ring
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hp2.le, Real.rpow_natCast,
        hdiff]
      refine inv_anti₀ (mul_pos hp1 hp2) ?_
      rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) hp2.le)
  have hsum_tel : HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + a.re - 1) - 1 / ((n : ℝ) + a.re))
      (1 / (a.re - 1)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ sub_nonneg.mpr
      (one_div_le_one_div_of_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith)))]
    have htel : ∀ N : ℕ, ∑ n ∈ Finset.range N,
        (1 / ((n : ℝ) + a.re - 1) - 1 / ((n : ℝ) + a.re)) =
        1 / (a.re - 1) - 1 / ((N : ℝ) + a.re - 1) := fun N ↦ by
      induction N with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih, show ((k + 1 : ℕ) : ℝ) + a.re - 1 = (k : ℝ) + a.re by
          push_cast; ring]
        ring
    simp_rw [htel]
    have h0 : Tendsto (fun N : ℕ ↦ 1 / ((N : ℝ) + a.re - 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.sub h0
  have hsum_norm : Summable (fun n : ℕ ↦ ‖emRemTerm n a‖) :=
    hsum_tel.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  exact (norm_tsum_le_tsum_norm hsum_norm).trans
    ((hsum_norm.tsum_le_tsum hterm hsum_tel.summable).trans_eq hsum_tel.tsum_eq)

private lemma continuousAt_em_rem_in_s {a : ℂ} (ha : 0 < a.re) :
    ContinuousAt (fun s : ℂ ↦ ∑' n : ℕ,
      ∫ u in (0 : ℝ)..1, (u * (1 - u) : ℂ) * ((n : ℂ) + a + (u : ℂ)) ^ (-s - 2)) 0 := by
  let S : Set ℂ := Metric.closedBall (0 : ℂ) (1 / 2)
  let I_n : ℕ → ℂ → ℂ := fun n s ↦
    ∫ u in (0 : ℝ)..1, (u * (1 - u) : ℂ) * ((n : ℂ) + a + (u : ℂ)) ^ (-s - 2)
  let δ : ℝ := min a.re 1
  have hδ_pos : 0 < δ := lt_min ha zero_lt_one
  have hδ_le1 : δ ≤ 1 := min_le_right a.re 1
  let u_bd : ℕ → ℝ := fun n ↦
    Real.exp (Real.pi / 4) * (max (n : ℝ) δ) ^ (-3 / 2 : ℝ) * (if n = 0 then δ ^ (-1 : ℝ) else 1)
  have hbound_pt : ∀ (n : ℕ) (s : ℂ) (u : ℝ), s ∈ S → u ∈ uIoc (0 : ℝ) 1 →
      ‖(u * (1 - u) : ℂ) * ((n : ℂ) + a + (u : ℂ)) ^ (-s - 2)‖ ≤ u_bd n := by
    intro n s u hs hu
    rw [uIoc_of_le zero_le_one] at hu
    have hs_norm : ‖s‖ ≤ 1 / 2 := dist_zero_right s ▸ Metric.mem_closedBall.mp hs
    have hs_re : (-s - 2).re ≤ -3 / 2 ∧ -5 / 2 ≤ (-s - 2).re := by
      have h1 : |s.re| ≤ 1 / 2 := (Complex.abs_re_le_norm s).trans hs_norm
      rw [abs_le] at h1
      simp only [Complex.sub_re, Complex.neg_re, Complex.re_ofNat]; constructor <;> linarith
    have hs_im : |(-s - 2).im| ≤ 1 / 2 := by
      simp only [Complex.sub_im, Complex.neg_im, Complex.im_ofNat, sub_zero, abs_neg]
      exact (Complex.abs_im_le_norm s).trans hs_norm
    set z : ℂ := (n : ℂ) + a + (u : ℂ)
    have hz_re : 0 < z.re := by
      simp only [z, Complex.add_re, Complex.natCast_re, Complex.ofReal_re]
      linarith [hu.1.le, Nat.cast_nonneg (α := ℝ) n]
    have hz_ne : z ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hz_re; exact lt_irrefl 0 hz_re
    have harg : |z.arg| ≤ Real.pi / 2 :=
      le_of_lt (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz_re))
    have hexp : (Real.exp (z.arg * (-s - 2).im))⁻¹ ≤ Real.exp (Real.pi / 4) := by
      rw [← Real.exp_neg, Real.exp_le_exp]
      have hmul := mul_le_mul harg hs_im (abs_nonneg _) (by positivity)
      rw [← abs_mul] at hmul
      exact (neg_le_abs _).trans (hmul.trans (by ring_nf; rfl))
    have hu1 : ‖((u : ℝ) * (1 - u) : ℂ)‖ ≤ 1 := by
      rw [show ((u * (1 - u) : ℂ)) = ((u * (1 - u) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hu.1.le (sub_nonneg.mpr hu.2))]
      nlinarith [hu.1.le, hu.2]
    have hz_norm : max (n : ℝ) δ ≤ ‖z‖ := by
      refine max_le ?_ ?_
      · exact (show (n : ℝ) ≤ z.re by
          simp only [z, Complex.add_re, Complex.natCast_re, Complex.ofReal_re]
          linarith [hu.1.le]).trans (Complex.re_le_norm z)
      · exact (show δ ≤ z.re by
          simp only [z, Complex.add_re, Complex.natCast_re, Complex.ofReal_re]
          linarith [min_le_left a.re 1, hu.1.le, Nat.cast_nonneg (α := ℝ) n]).trans
          (Complex.re_le_norm z)
    have hmax_pos : 0 < max (n : ℝ) δ := lt_of_lt_of_le hδ_pos (le_max_right _ _)
    have hpow_z : ‖z‖ ^ (-s - 2).re ≤ (max (n : ℝ) δ) ^ (-s - 2).re :=
      Real.rpow_le_rpow_of_nonpos hmax_pos hz_norm (by linarith [hs_re.1])
    have hpow_exp : (max (n : ℝ) δ) ^ (-s - 2).re ≤
        (max (n : ℝ) δ) ^ (-3 / 2 : ℝ) * (if n = 0 then δ ^ (-1 : ℝ) else 1) := by
      rcases eq_or_ne n 0 with rfl | hn0
      · simp only [Nat.cast_zero, max_eq_right hδ_pos.le, ↓reduceIte]
        rw [← Real.rpow_add hδ_pos, show (-3 / 2 : ℝ) + (-1 : ℝ) = -5 / 2 by norm_num]
        exact Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_le1 hs_re.2
      · have h1 : (1 : ℝ) ≤ max (n : ℝ) δ :=
          le_trans (by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn0)) (le_max_left _ _)
        simp only [hn0, ↓reduceIte, mul_one]
        exact Real.rpow_le_rpow_of_exponent_le h1 hs_re.1
    rw [norm_mul, Complex.norm_cpow_of_ne_zero hz_ne, div_eq_mul_inv]
    refine (mul_le_mul hu1
      (mul_le_mul (hpow_z.trans hpow_exp) hexp (by positivity) (by positivity))
      (by positivity) zero_le_one).trans_eq ?_
    dsimp [u_bd]; ring
  have hcont_n : ∀ n : ℕ, ContinuousOn (I_n n) S := fun n s hs ↦ by
    have h_meas : ∀ᶠ s' in 𝓝[S] s, AEStronglyMeasurable
        (fun u : ℝ ↦ (u * (1 - u) : ℂ) * ((n : ℂ) + a + (u : ℂ)) ^ (-s' - 2))
        (volume.restrict (uIoc (0 : ℝ) 1)) := by
      refine eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun s' _ ↦
        ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc)
      rw [uIoc_of_le zero_le_one]
      refine ContinuousOn.mul
        (Complex.continuous_ofReal.mul
          (continuous_const.sub Complex.continuous_ofReal)).continuousOn
        (ContinuousOn.cpow (continuous_const.add Complex.continuous_ofReal).continuousOn
          continuousOn_const fun u hu ↦ Complex.mem_slitPlane_iff.mpr (Or.inl (by
            simp only [Complex.add_re, Complex.natCast_re, Complex.ofReal_re]
            linarith [hu.1.le, Nat.cast_nonneg (α := ℝ) n])))
    have h_bd : ∀ᶠ s' in 𝓝[S] s, ∀ᵐ (u : ℝ) ∂volume, u ∈ uIoc (0 : ℝ) 1 →
        ‖(u * (1 - u) : ℂ) * ((n : ℂ) + a + (u : ℂ)) ^ (-s' - 2)‖ ≤ u_bd n :=
      eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun s' hs' ↦
        Eventually.of_forall fun u hu ↦ hbound_pt n s' u hs' hu)
    have h_tend : ∀ᵐ (u : ℝ) ∂volume, u ∈ uIoc (0 : ℝ) 1 → ContinuousWithinAt
        (fun s' ↦ (u * (1 - u) : ℂ) * ((n : ℂ) + a + (u : ℂ)) ^ (-s' - 2)) S s := by
      refine Eventually.of_forall fun u hu ↦ ?_
      rw [uIoc_of_le zero_le_one] at hu
      have hz_slit : (n : ℂ) + a + (u : ℂ) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr
        (Or.inl (by
          simp only [Complex.add_re, Complex.natCast_re, Complex.ofReal_re]
          linarith [hu.1.le, Nat.cast_nonneg (α := ℝ) n]))
      exact ContinuousAt.continuousWithinAt (ContinuousAt.mul continuousAt_const
        (continuousAt_const.cpow (continuousAt_id.neg.sub continuousAt_const) hz_slit))
    exact intervalIntegral.continuousWithinAt_of_dominated_interval h_meas h_bd
      intervalIntegrable_const h_tend
  have hu_sum : Summable u_bd := by
    rw [← summable_nat_add_iff 1]
    have hps : Summable
        (fun n : ℕ ↦ Real.exp (Real.pi / 4) * (((n + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
      ((summable_nat_add_iff 1).mpr
        ((Real.summable_nat_rpow_inv (p := 3 / 2)).mpr (by norm_num))).mul_left _
    refine hps.congr fun n ↦ ?_
    have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    dsimp [u_bd]
    rw [mul_one, max_eq_left (hδ_le1.trans h1),
      show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num, Real.rpow_neg (by positivity)]
  have hI_bd : ∀ (n : ℕ) (s : ℂ), s ∈ S → ‖I_n n s‖ ≤ u_bd n := fun n s hs ↦
    (intervalIntegral.norm_integral_le_of_norm_le_const (C := u_bd n)
      fun u hu ↦ hbound_pt n s u hs hu).trans (by simp [abs_of_nonneg zero_le_one])
  have hcont_tsum : ContinuousOn (fun s ↦ ∑' n : ℕ, I_n n s) S :=
    continuousOn_tsum hcont_n hu_sum hI_bd
  exact hcont_tsum.continuousAt (Metric.closedBall_mem_nhds 0 (by norm_num))

theorem deriv_hurwitzZetaCont_zero_eq_binet {a : ℂ} (ha : 0 < a.re) :
    deriv (fun s ↦ Complex.hurwitzZetaCont s a) 0 =
      (a - 1 / 2) * Complex.log a - a + (1 / 2) * emRem a := by
  have ha_ne : a ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at ha; exact lt_irrefl 0 ha
  have h1 : HasDerivAt (fun s : ℂ ↦ a ^ (1 - s) / (s - 1)) (a * Complex.log a - a) 0 := by
    have hnum : HasDerivAt (fun s : ℂ ↦ a ^ (1 - s)) (-a * Complex.log a) 0 := by
      have hsub : HasDerivAt (fun s : ℂ ↦ 1 - s) (-1) 0 :=
        ((hasDerivAt_const (0 : ℂ) (1 : ℂ)).fun_sub (hasDerivAt_id' 0)).congr_deriv (by ring)
      refine (hsub.const_cpow (Or.inl ha_ne)).congr_deriv ?_
      simp only [sub_zero, Complex.cpow_one]; ring
    have hden : HasDerivAt (fun s : ℂ ↦ s - 1) 1 0 :=
      (hasDerivAt_id' 0).sub_const (1 : ℂ)
    refine (hnum.fun_div hden (by norm_num)).congr_deriv ?_
    simp only [sub_zero, Complex.cpow_one, zero_sub]; ring
  have h2 : HasDerivAt (fun s : ℂ ↦ (1 / 2 : ℂ) * a ^ (-s)) (-(1 / 2 : ℂ) * Complex.log a) 0 := by
    have hd := ((hasDerivAt_id' (0 : ℂ)).fun_neg.const_cpow (Or.inl ha_ne)).const_mul (1 / 2 : ℂ)
    refine hd.congr_deriv ?_
    rw [neg_zero, Complex.cpow_zero]; ring
  let R : ℂ → ℂ := fun s ↦
    ∑' n : ℕ, ∫ u in (0 : ℝ)..1, (u * (1 - u) : ℂ) * ((n : ℂ) + a + (u : ℂ)) ^ (-s - 2)
  have hR_cont : ContinuousAt R 0 := continuousAt_em_rem_in_s ha
  let g : ℂ → ℂ := fun s ↦ ((s + 1) / 2) * R s
  have hg_cont : ContinuousAt g 0 :=
    (((continuousAt_id.add continuousAt_const).div_const 2).mul hR_cont)
  have h3 : HasDerivAt (fun s : ℂ ↦ (s * (s + 1) / 2) * R s) (g 0) 0 := by
    have hmul : HasDerivAt (fun s : ℂ ↦ s * g s) (g 0) 0 := by
      rw [hasDerivAt_iff_tendsto]
      have heq : (fun s : ℂ ↦ ‖s - 0‖⁻¹ * ‖s * g s - 0 * g 0 - (s - 0) • g 0‖) =
          fun s : ℂ ↦ if s = 0 then 0 else ‖g s - g 0‖ := by
        ext s; rcases eq_or_ne s 0 with rfl | hs0
        · simp
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs0, smul_eq_mul, sub_zero, zero_mul,
            sub_zero, show s * g s - s * g 0 = s * (g s - g 0) by ring, norm_mul,
            ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hs0), one_mul]
      rw [heq]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        ((hg_cont.sub (continuousAt_const (y := g 0))).norm.tendsto.trans_eq (by simp))
        (fun s ↦ by split_ifs <;> [exact le_rfl; exact norm_nonneg _])
        (fun s ↦ by split_ifs <;> [exact norm_nonneg _; exact le_rfl])
    refine hmul.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
    dsimp [g]; ring
  have htot := ((h1.fun_add h2).fun_add h3).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ Complex.hurwitzZetaCont_def s a)
  rw [htot.deriv]
  have hR0 : R 0 = emRem a := by
    dsimp [R, emRem]; refine tsum_congr fun n ↦ ?_
    rw [neg_zero, zero_sub, ← emRemTerm_eq_integral ha n]
  dsimp [g]; rw [zero_add, hR0]; ring

lemma differentiableOn_emRemTerm (n : ℕ) :
    DifferentiableOn ℂ (emRemTerm n) {a : ℂ | 0 < a.re} := fun a (ha : 0 < a.re) ↦ by
  have h1 : (n : ℂ) + a ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr
    (Or.inl (by
      simp only [Complex.add_re, Complex.natCast_re]
      linarith [Nat.cast_nonneg (α := ℝ) n]))
  have h2 : (n : ℂ) + a + 1 ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr
    (Or.inl (by
      simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]
      linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hd1 : DifferentiableAt ℂ (fun z : ℂ ↦ (n : ℂ) + z) a :=
    (differentiableAt_const _).add differentiableAt_id
  have hd2 : DifferentiableAt ℂ (fun z : ℂ ↦ (n : ℂ) + z + 1) a :=
    hd1.add (differentiableAt_const _)
  exact ((((hd1.const_mul 2).add (differentiableAt_const _)).mul
    ((hd2.clog h2).sub (hd1.clog h1))).sub (differentiableAt_const _)).differentiableWithinAt

lemma tendstoLocallyUniformlyOn_emRem_tail :
    TendstoLocallyUniformlyOn (fun N a ↦ ∑ n ∈ Finset.range N, emRemTerm (n + 1) a)
      (fun a ↦ ∑' n : ℕ, emRemTerm (n + 1) a) atTop {a : ℂ | 0 < a.re} := by
  have hsum : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
  refine (tendstoUniformlyOn_tsum_nat hsum fun n a (ha : 0 < a.re) ↦ ?_).tendstoLocallyUniformlyOn
  refine (norm_emRemTerm_le ha (n + 1)).trans ?_
  rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by push_cast; linarith),
    Real.rpow_natCast, one_div]
  push_cast
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 2)

lemma differentiableOn_emRem :
    DifferentiableOn ℂ emRem {a : ℂ | 0 < a.re} := by
  have hU : IsOpen {a : ℂ | 0 < a.re} := isOpen_lt continuous_const Complex.continuous_re
  have htail : DifferentiableOn ℂ (fun a ↦ ∑' n : ℕ, emRemTerm (n + 1) a) {a : ℂ | 0 < a.re} :=
    tendstoLocallyUniformlyOn_emRem_tail.differentiableOn (Eventually.of_forall fun N ↦
      DifferentiableOn.fun_sum fun n _ ↦ differentiableOn_emRemTerm (n + 1)) hU
  refine ((differentiableOn_emRemTerm 0).add htail).congr fun a (ha : 0 < a.re) ↦ ?_
  have hsum : Summable (fun n : ℕ ↦ emRemTerm n a) := by
    rw [← summable_nat_add_iff 1]
    have hnorm : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) :=
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
    refine hnorm.of_norm_bounded fun n ↦ (norm_emRemTerm_le ha (n + 1)).trans ?_
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by push_cast; linarith),
      Real.rpow_natCast, one_div]
    push_cast
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 2)
  exact hsum.tsum_eq_zero_add

theorem differentiableOn_deriv_hurwitzZetaCont_zero :
    DifferentiableOn ℂ (fun a ↦ deriv (fun s ↦ Complex.hurwitzZetaCont s a) 0)
      {a : ℂ | 0 < a.re} := by
  have hdiff : DifferentiableOn ℂ
      (fun a : ℂ ↦ (a - 1 / 2) * Complex.log a - a + (1 / 2) * emRem a)
      {a : ℂ | 0 < a.re} :=
    ((((differentiableOn_id.sub (differentiableOn_const _)).mul
      (differentiableOn_id.clog fun a ha ↦ Complex.mem_slitPlane_iff.mpr (Or.inl ha))).sub
      differentiableOn_id).add ((differentiableOn_const _).mul differentiableOn_emRem))
  exact hdiff.congr fun a ha ↦ deriv_hurwitzZetaCont_zero_eq_binet ha

theorem exp_deriv_hurwitzZetaCont_zero {a : ℂ} (ha : 0 < a.re) :
    Complex.exp (deriv (fun s ↦ Complex.hurwitzZetaCont s a) 0) =
      Complex.Gamma a / (Real.sqrt (2 * Real.pi) : ℂ) := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_pre : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have hlhs_an : AnalyticOnNhd ℂ
      (fun z ↦ Complex.exp (deriv (fun s ↦ Complex.hurwitzZetaCont s z) 0)) U :=
    (differentiableOn_deriv_hurwitzZetaCont_zero.cexp).analyticOnNhd hU_open
  have hrhs_an : AnalyticOnNhd ℂ
      (fun z ↦ Complex.Gamma z / (Real.sqrt (2 * Real.pi) : ℂ)) U :=
    DifferentiableOn.analyticOnNhd (fun z (hz : 0 < z.re) ↦
      ((Complex.differentiableAt_Gamma z fun m h ↦ by
        have hr := congrArg Complex.re h
        simp only [Complex.neg_re, Complex.natCast_re] at hr
        linarith [Nat.cast_nonneg (α := ℝ) m]).div_const _).differentiableWithinAt) hU_open
  let seq : ℕ → ℂ := fun k ↦ ((1 + 1 / ((k : ℝ) + 2) : ℝ) : ℂ)
  have hseq_tend : Tendsto seq atTop (𝓝[≠] (1 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]; refine ⟨?_, Eventually.of_forall fun k h ↦ ?_⟩
    · have ht0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) + 1 / ((k : ℝ) + 2)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp ht0
    · have hr := congrArg Complex.re h; simp only [seq, Complex.ofReal_re, Complex.one_re] at hr
      linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity]
  have hseq_eq : ∀ k : ℕ,
      Complex.exp (deriv (fun s ↦ Complex.hurwitzZetaCont s (seq k)) 0) =
        Complex.Gamma (seq k) / (Real.sqrt (2 * Real.pi) : ℂ) := fun k ↦ by
    set x : ℝ := 1 + 1 / ((k : ℝ) + 2)
    have hx : 0 < x := by dsimp [x]; positivity
    rw [show seq k = (x : ℂ) by rfl, Complex.deriv_hurwitzZetaCont_zero hx,
      ← Complex.ofReal_exp, Real.exp_sub, Real.exp_log (Real.Gamma_pos_of_pos hx),
      show Real.log (2 * Real.pi) / 2 = Real.log (Real.sqrt (2 * Real.pi)) by
        rw [Real.sqrt_eq_rpow, Real.log_rpow (by positivity)]; ring,
      Real.exp_log (Real.sqrt_pos.mpr (by positivity)), Complex.ofReal_div, Complex.Gamma_ofReal]
  exact hlhs_an.eqOn_of_preconnected_of_frequently_eq hrhs_an hU_pre
    (show (1 : ℂ) ∈ U by dsimp [U]; norm_num) (hseq_tend.frequently (Frequently.of_forall hseq_eq))
    ha

theorem deriv_hurwitzZetaCont_zero_conj {a : ℂ} (ha : 0 < a.re) :
    deriv (fun s ↦ Complex.hurwitzZetaCont s (starRingEnd ℂ a)) 0 =
      starRingEnd ℂ (deriv (fun s ↦ Complex.hurwitzZetaCont s a) 0) := by
  have hca : 0 < (starRingEnd ℂ a).re := by simpa using ha
  rw [deriv_hurwitzZetaCont_zero_eq_binet hca, deriv_hurwitzZetaCont_zero_eq_binet ha]
  have hlog : Complex.log (starRingEnd ℂ a) = starRingEnd ℂ (Complex.log a) :=
    Complex.log_conj a (Complex.slitPlane_arg_ne_pi (Complex.mem_slitPlane_iff.mpr (Or.inl ha)))
  have hrem : emRem (starRingEnd ℂ a) = starRingEnd ℂ (emRem a) := by
    dsimp [emRem]; rw [Complex.conj_tsum]; refine tsum_congr fun n ↦ ?_
    dsimp [emRemTerm]
    have hn_a : (n : ℂ) + a ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr
      (Or.inl (by
        simp only [Complex.add_re, Complex.natCast_re]
        linarith [Nat.cast_nonneg (α := ℝ) n]))
    have hn_a1 : (n : ℂ) + a + 1 ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr
      (Or.inl (by
        simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]
        linarith [Nat.cast_nonneg (α := ℝ) n]))
    have hl1 : Complex.log ((n : ℂ) + starRingEnd ℂ a) =
        starRingEnd ℂ (Complex.log ((n : ℂ) + a)) := by
      have h := Complex.log_conj ((n : ℂ) + a) (Complex.slitPlane_arg_ne_pi hn_a)
      simpa only [map_add, map_natCast] using h
    have hl2 : Complex.log ((n : ℂ) + starRingEnd ℂ a + 1) =
        starRingEnd ℂ (Complex.log ((n : ℂ) + a + 1)) := by
      have h := Complex.log_conj ((n : ℂ) + a + 1) (Complex.slitPlane_arg_ne_pi hn_a1)
      simpa only [map_add, map_natCast, map_one] using h
    rw [hl1, hl2]
    simp only [map_sub, map_mul, map_add, map_ofNat, map_one, map_natCast]
  simp only [map_add, map_sub, map_mul, map_div₀, map_one, map_ofNat, hlog, hrem]

theorem deriv_hurwitzLerchCont_neg_one_zero {a : ℂ} (ha : 0 < a.re) :
    deriv (fun s ↦ Complex.hurwitzLerchCont (-1) s a) 0 =
      deriv (fun s ↦ Complex.hurwitzZetaCont s (a / 2)) 0 -
        deriv (fun s ↦ Complex.hurwitzZetaCont s ((a + 1) / 2)) 0 - (Real.log 2 : ℂ) / 2 := by
  have h1 : 0 < (a / 2).re := by simp; linarith
  have h2 : 0 < ((a + 1) / 2).re := by simp; linarith
  have hev : (fun s : ℂ ↦ Complex.hurwitzLerchCont (-1) s a) =ᶠ[𝓝 (0 : ℂ)]
      fun s : ℂ ↦ (2 : ℂ) ^ (-s) * (Complex.hurwitzZetaCont s (a / 2) -
        Complex.hurwitzZetaCont s ((a + 1) / 2)) := by
    filter_upwards [isOpen_re_gt_neg_one_sdiff_one.mem_nhds
      (by norm_num : (0 : ℂ) ∈ {s : ℂ | -1 < s.re ∧ s ≠ 1})] with s hs
    rw [hurwitzLerchCont_neg_one_eq_hurwitzZetaReg ha hs.1,
      Complex.hurwitzZetaReg_eq_sub_inv hs.2, Complex.hurwitzZetaReg_eq_sub_inv hs.2,
      sub_sub_sub_cancel_right]
  have hd2 : HasDerivAt (fun s : ℂ ↦ (2 : ℂ) ^ (-s)) (-(Real.log 2 : ℂ)) 0 := by
    simpa only [Complex.ofReal_ofNat] using hasDerivAt_pos_cpow_neg_zero (by norm_num : (0 : ℝ) < 2)
  have hmem := isOpen_re_gt_neg_one_sdiff_one.mem_nhds
    (by norm_num : (0 : ℂ) ∈ {s : ℂ | -1 < s.re ∧ s ≠ 1})
  rw [hev.deriv_eq, (hd2.fun_mul
    (((Complex.differentiableOn_hurwitzZetaCont h1).differentiableAt hmem).hasDerivAt.fun_sub
      ((Complex.differentiableOn_hurwitzZetaCont h2).differentiableAt hmem).hasDerivAt)).deriv]
  simp only [neg_zero, Complex.cpow_zero, one_mul, Complex.hurwitzZetaCont_zero]; ring

theorem complex_gamma_triplication {a : ℂ} (ha : 0 < a.re) :
    Complex.Gamma (a / 3) * Complex.Gamma ((a + 1) / 3) * Complex.Gamma ((a + 2) / 3) =
      2 * (Real.pi : ℂ) * (3 : ℂ) ^ (1 / 2 - a) * Complex.Gamma a := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_pre : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have hne : ∀ {z : ℂ}, 0 < z.re → ∀ m : ℕ, z ≠ -(m : ℂ) := fun hz m h ↦ by
    have hr := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.natCast_re] at hr
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hlhs_an : AnalyticOnNhd ℂ (fun z : ℂ ↦
      Complex.Gamma (z / 3) * Complex.Gamma ((z + 1) / 3) * Complex.Gamma ((z + 2) / 3)) U :=
    DifferentiableOn.analyticOnNhd (fun z (hz : 0 < z.re) ↦ by
      have h0 := (Complex.differentiableAt_Gamma (z / 3) (hne (by simp; linarith))).comp z
        ((differentiableAt_id (𝕜 := ℂ)).div_const (3 : ℂ))
      have h1 := (Complex.differentiableAt_Gamma ((z + 1) / 3) (hne (by simp; linarith))).comp z
        (((differentiableAt_id (𝕜 := ℂ)).add
          (differentiableAt_const (1 : ℂ))).div_const (3 : ℂ))
      have h2 := (Complex.differentiableAt_Gamma ((z + 2) / 3) (hne (by simp; linarith))).comp z
        (((differentiableAt_id (𝕜 := ℂ)).add
          (differentiableAt_const (2 : ℂ))).div_const (3 : ℂ))
      exact ((h0.mul h1).mul h2).differentiableWithinAt) hU_open
  have hrhs_an : AnalyticOnNhd ℂ (fun z : ℂ ↦
      2 * (Real.pi : ℂ) * (3 : ℂ) ^ (1 / 2 - z) * Complex.Gamma z) U :=
    DifferentiableOn.analyticOnNhd (fun z (hz : 0 < z.re) ↦ by
      have hp : DifferentiableAt ℂ (fun w : ℂ ↦ (3 : ℂ) ^ (1 / 2 - w)) z :=
        ((differentiableAt_const _).sub differentiableAt_id).const_cpow (Or.inl (by norm_num))
      have hg := Complex.differentiableAt_Gamma z (hne hz)
      exact (((differentiableAt_const _).mul hp).mul hg).differentiableWithinAt) hU_open
  let seq : ℕ → ℂ := fun k ↦ ((1 + 1 / ((k : ℝ) + 2) : ℝ) : ℂ)
  have hseq_tend : Tendsto seq atTop (𝓝[≠] (1 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]; refine ⟨?_, Eventually.of_forall fun k h ↦ ?_⟩
    · have ht0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) + 1 / ((k : ℝ) + 2)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp ht0
    · have hr := congrArg Complex.re h; simp only [seq, Complex.ofReal_re, Complex.one_re] at hr
      linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity]
  have hseq_eq : ∀ k : ℕ, Complex.Gamma (seq k / 3) *
        Complex.Gamma ((seq k + 1) / 3) * Complex.Gamma ((seq k + 2) / 3) =
      2 * (Real.pi : ℂ) * (3 : ℂ) ^ (1 / 2 - seq k) * Complex.Gamma (seq k) := fun k ↦ by
    set x : ℝ := 1 + 1 / ((k : ℝ) + 2)
    have hx : 0 < x := by dsimp [x]; positivity
    have htri := congrArg (fun r : ℝ ↦ (r : ℂ)) (real_gamma_triplication hx)
    simp only [seq]
    rw [show ((x : ℂ) / 3) = ((x / 3 : ℝ) : ℂ) by push_cast; rfl,
      show (((x : ℂ) + 1) / 3) = (((x + 1) / 3 : ℝ) : ℂ) by push_cast; rfl,
      show (((x : ℂ) + 2) / 3) = (((x + 2) / 3 : ℝ) : ℂ) by push_cast; rfl,
      Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
      show (3 : ℂ) ^ (1 / 2 - (x : ℂ)) = (((3 : ℝ) ^ (1 / 2 - x) : ℝ) : ℂ) by
        rw [Complex.ofReal_cpow (by norm_num)]; push_cast; rfl]
    simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using htri
  exact hlhs_an.eqOn_of_preconnected_of_frequently_eq hrhs_an hU_pre
    (show (1 : ℂ) ∈ U by dsimp [U]; norm_num) (hseq_tend.frequently (Frequently.of_forall hseq_eq))
    ha

end Papers.arxiv_2306_12565
