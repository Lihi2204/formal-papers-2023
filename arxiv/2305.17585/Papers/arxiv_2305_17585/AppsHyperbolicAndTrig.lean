module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Vignat, M. Milgram, "Curious
   multisection identities by index factorization", arXiv:2305.17585,
   https://arxiv.org/abs/2305.17585. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.GammaFactorization.Basic
public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import Papers.arxiv_2305_17585.IndexFactorization
public import Papers.arxiv_2305_17585.MultisectionCore
public import Papers.arxiv_2305_17585.MultisectionConvergence
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.Analysis.SpecialFunctions.Trigonometric.TanhSeries

/-!
# Sections 8.1 and 8.3: Hyperbolic Differentiation Identities and Trigonometric Products

Formalization of Sections 8.1 (`main.tex:1216–1280`) and 8.3 (`main.tex:1370–1395`) of
C. Vignat and M. Milgram, *A curious multisection identity by index factorization*
(`arXiv:2305.17585`), built on `IndexFactorization`, `MultisectionCore`, `MultisectionConvergence`,
`PaperLib.Analysis.SpecialFunctions.GammaFactorization.Basic`,
`PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent`, and
`TauCeti.Analysis.SpecialFunctions.Trigonometric.TanhSeries`.

## Main declarations and source correspondence

- Section 8.1 (`main.tex:1216–1280`):
  - `hasSum_log_one_add_sq_div_eq_log_sinh_div`, `hasSum_one_div_sq_add_eq_coth`:
    logarithm and term-by-term derivative of Euler's hyperbolic sine product.
  - `\eqref{Start}` (`main.tex:1238`), `\eqref{Ls}` (`main.tex:1230`):
    `hasSum_log_sinh_qMultisection`, `hasProd_sinh_qMultisection` (sharp domain `|q| < 4`).
  - `\eqref{St1a}` (`main.tex:1248`): `hasSum_double_inv_quad_eq_coth`.
  - `\eqref{St1b}` (`main.tex:1256`): `hasSum_inv_quad_eq_tanh`.
  - `\eqref{H43}` (`main.tex:1264`, Hansen Eq. (43.6.4)): `hasSum_tanh_div_two_pow`.
  - `\eqref{St3}` (`main.tex:1271`): `summable_mul_log_odd_two_pow`, `summable_log_even_two_pow`,
    `tsum_mul_log_odd_two_pow_eq`.
  - `\eqref{St4a}` (`main.tex:1278`): `summable_mul_tanh_div_two_pow`,
    `summable_mul_coth_sub_one`, `tsum_mul_tanh_div_two_pow_eq_coth`.
- Section 8.3 (`main.tex:1370–1395`):
  - `\eqref{Ls1Rs1}` (`main.tex:1377–1380`): `hasProd_inv_one_add_div_pow_multisection`.
  - `\eqref{Ls2}` (`main.tex:1383–1386`): `tprod_ratio_one_add_div_pow_eq_gamma`,
    `hasProd_gamma_ratio_multisection`, `hasProd_gamma_ratio_multisection_even`.
  - `n = 2` specialization recovering `\eqref{eq:tan}` (`main.tex:1388`):
    `gamma_ratio_factor_two_eq_tan_div`, `hasProd_tan_div_two_pow_of_Ls2`.
  - `n = 4` specialization `\eqref{Ls5d}` (`main.tex:1388–1394`):
    `two_mul_sin_one_add_I_mul_sin_one_sub_I`, `gamma_ratio_factor_four_eq_tan_mul_tan`,
    `hasProd_tan_one_add_I_mul_tan_one_sub_I`.

## Formalization Notes

None in Sections 8.1 and 8.3 (the convergence condition `|q| < 4` in `\eqref{Ls}`/`\eqref{Start}`
and the pole-avoidance condition `1 + (-2 ^ j / x) ^ n ≠ 0` for odd `n` in `\eqref{Ls2}` are
standard domain hypotheses).
-/

public section

namespace Papers.arxiv_2305_17585

open Filter Finset PaperLib
open scoped Real Topology

/-! ### Section 8.1: Applications by Differentiation (`main.tex:1216–1280`) -/

section DifferentiationApps

private lemma sinh_div_pos {x : ℝ} (hx : x ≠ 0) : 0 < Real.sinh (π * x) / (π * x) := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · have hpx : π * x < 0 := mul_neg_of_pos_of_neg Real.pi_pos hlt
    exact div_pos_of_neg_of_neg (Real.sinh_neg_iff.mpr hpx) hpx
  · exact div_pos (Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos hgt)) (mul_pos Real.pi_pos hgt)

private lemma summable_one_div_succ_sq :
    Summable (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1) ^ 2) := by
  simpa only [Nat.cast_add, Nat.cast_one] using
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)

private lemma summable_geom_mul_succ_sq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun p : ℕ × ℕ ↦ r ^ p.1 * ((1 : ℝ) / ((p.2 : ℝ) + 1) ^ 2)) :=
  (summable_geometric_of_lt_one hr0 hr1).mul_of_nonneg summable_one_div_succ_sq
    (fun _ ↦ pow_nonneg hr0 _) (fun _ ↦ by positivity)

private lemma summable_nat_div_four_pow : Summable (fun j : ℕ ↦ (j : ℝ) / (4 : ℝ) ^ j) := by
  refine (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).of_nonneg_of_le (fun _ ↦ by positivity) fun j ↦ ?_
  have hj : (j : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast Nat.lt_two_pow_self.le
  rw [show (4 : ℝ) ^ j = (2 : ℝ) ^ j * (2 : ℝ) ^ j by rw [← mul_pow]; norm_num, one_div, inv_pow,
    div_le_iff₀ (by positivity)]
  calc (j : ℝ) ≤ (2 : ℝ) ^ j := hj
    _ = ((2 : ℝ) ^ j)⁻¹ * ((2 : ℝ) ^ j * (2 : ℝ) ^ j) := by
        rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero j two_ne_zero), one_mul]

private def baseTwoOddEquiv : ℕ × {r : ℕ // 1 ≤ r ∧ r < 2} × ℕ ≃ ℕ × ℕ where
  toFun p := (p.1, p.2.2)
  invFun q := (q.1, ⟨1, by omega⟩, q.2)
  left_inv := fun ⟨_, ⟨_, hr1, hr2⟩, _⟩ ↦
    Prod.ext rfl (Prod.ext (Subtype.ext (by dsimp; omega)) rfl)
  right_inv _ := rfl

private lemma odd_two_pow_sq_cast (j n : ℕ) :
    ((((2 * n + 1) * 2 ^ j : ℕ) : ℝ)) ^ 2 = (2 * (n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (2 * j) := by
  push_cast; rw [mul_pow, ← pow_mul, mul_comm j 2]

private lemma even_two_pow_sq_cast (j n : ℕ) :
    ((((2 * n + 2) * 2 ^ j : ℕ) : ℝ)) ^ 2 = (2 : ℝ) ^ (2 * j + 2) * ((n : ℝ) + 1) ^ 2 := by
  push_cast
  rw [show (2 * (n : ℝ) + 2) * (2 : ℝ) ^ j = (2 : ℝ) ^ (j + 1) * ((n : ℝ) + 1) by
    rw [pow_succ]; ring, mul_pow, ← pow_mul, show (j + 1) * 2 = 2 * j + 2 by omega]

private lemma quad_denom_eq (j n : ℕ) (x : ℝ) :
    (((n : ℝ) + 1) * (n : ℝ)) * (2 : ℝ) ^ (2 + 2 * j) + x ^ 2 + (4 : ℝ) ^ j =
      (2 * (n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (2 * j) + x ^ 2 := by
  rw [pow_add, show (4 : ℝ) ^ j = (2 : ℝ) ^ (2 * j) by rw [pow_mul]; norm_num]; ring

private lemma four_pow_eq_two_pow_mul (j : ℕ) : (4 : ℝ) ^ j = (2 : ℝ) ^ (2 * j) := by
  rw [pow_mul]; norm_num

private lemma hasDerivAt_log_one_add_sq_div {c : ℝ} (hc : 0 < c) (y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.log (1 + t ^ 2 / c)) (2 * y / (c + y ^ 2)) y := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2 / c) (2 * y / c) y := by
    simpa [pow_one] using ((hasDerivAt_pow 2 y).div_const c).const_add 1
  convert h1.log (by positivity : 1 + y ^ 2 / c ≠ 0) using 1
  field_simp [hc.ne', (by positivity : c + y ^ 2 ≠ 0)]

private lemma hasDerivAt_log_sinh_div {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ Real.log (Real.sinh (π * y) / (π * y)))
      ((π * x * Real.coth (π * x) - 1) / x) x := by
  have hpx : π * x ≠ 0 := mul_ne_zero Real.pi_ne_zero hx
  have hlin : HasDerivAt (fun y : ℝ ↦ π * y) π x := by simpa using (hasDerivAt_id x).const_mul π
  have h := (((Real.hasDerivAt_sinh (π * x)).comp x hlin).div hlin hpx).log (sinh_div_pos hx).ne'
  refine h.congr_deriv ?_
  simp only [Function.comp_apply, Pi.div_apply, Real.coth_def]
  field_simp [Real.pi_ne_zero, hx, Real.sinh_ne_zero.mpr hpx]

/-- Logarithmic form of Euler's hyperbolic sine product: for `x ≠ 0`,
`∑_{m ≥ 1} log (1 + x² / m²) = log (sinh (π x) / (π x))`. -/
theorem hasSum_log_one_add_sq_div_eq_log_sinh_div {x : ℝ} (hx : x ≠ 0) :
    HasSum (fun m : ℕ ↦ Real.log (1 + x ^ 2 / ((m : ℝ) + 1) ^ 2))
      (Real.log (Real.sinh (π * x) / (π * x))) :=
  ((Real.continuousAt_log (sinh_div_pos hx).ne').tendsto.comp
    (Real.hasProd_one_add_sq_div_eq_sinh_div hx)).congr fun _ ↦
      Real.log_prod fun _ _ ↦ by positivity

/-- Partial-fraction expansion of `Real.coth` obtained by term-by-term differentiation of
`hasSum_log_one_add_sq_div_eq_log_sinh_div`: for `x ≠ 0`,
`∑_{m ≥ 1} 1 / (m² + x²) = (π x coth (π x) - 1) / (2 x²)`. -/
theorem hasSum_one_div_sq_add_eq_coth {x : ℝ} (hx : x ≠ 0) :
    HasSum (fun m : ℕ ↦ 1 / (((m : ℝ) + 1) ^ 2 + x ^ 2))
      ((π * x * Real.coth (π * x) - 1) / (2 * x ^ 2)) := by
  let R : ℝ := |x| + 1
  have hderiv_tsum : HasDerivAt
      (fun y : ℝ ↦ ∑' m : ℕ, Real.log (1 + y ^ 2 / ((m : ℝ) + 1) ^ 2))
      (∑' m : ℕ, 2 * x / (((m : ℝ) + 1) ^ 2 + x ^ 2)) x := by
    refine hasDerivAt_tsum_of_isPreconnected (summable_one_div_succ_sq.mul_left (2 * R))
      isOpen_Ioo isPreconnected_Ioo
      (fun m y _ ↦ hasDerivAt_log_one_add_sq_div (by positivity) y) (fun m y hy ↦ ?_)
      (⟨by dsimp only [R]; linarith [abs_nonneg x], by positivity⟩ : (0 : ℝ) ∈ Set.Ioo (-R) R)
      (by simp) ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
    have hy_abs : |y| ≤ R := abs_le.mpr ⟨hy.1.le, hy.2.le⟩
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos two_pos,
      abs_of_pos (by positivity : (0 : ℝ) < ((m : ℝ) + 1) ^ 2 + y ^ 2), mul_one_div]
    gcongr; linarith [sq_nonneg y]
  have hev : (fun y : ℝ ↦ Real.log (Real.sinh (π * y) / (π * y))) =ᶠ[𝓝 x]
      fun y : ℝ ↦ ∑' m : ℕ, Real.log (1 + y ^ 2 / ((m : ℝ) + 1) ^ 2) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact (hasSum_log_one_add_sq_div_eq_log_sinh_div hy).tsum_eq.symm
  have htsum_eq := (hderiv_tsum.congr_of_eventuallyEq hev).unique (hasDerivAt_log_sinh_div hx)
  have hsumm : Summable (fun m : ℕ ↦ 1 / (((m : ℝ) + 1) ^ 2 + x ^ 2)) :=
    summable_one_div_succ_sq.of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ by
      gcongr; linarith [sq_nonneg x]
  have hmul : HasSum (fun m : ℕ ↦ 2 * x / (((m : ℝ) + 1) ^ 2 + x ^ 2))
      (2 * x * ∑' m : ℕ, 1 / (((m : ℝ) + 1) ^ 2 + x ^ 2)) :=
    (hsumm.hasSum.mul_left (2 * x)).congr_fun fun m ↦ by ring
  have hsum_eq : ∑' m : ℕ, 1 / (((m : ℝ) + 1) ^ 2 + x ^ 2) =
      (π * x * Real.coth (π * x) - 1) / (2 * x ^ 2) := by
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hx)
    rw [← hmul.tsum_eq, htsum_eq]; field_simp [hx]
  exact hsum_eq ▸ hsumm.hasSum

/-- Section 8.1, `\eqref{Start}` (`main.tex:1238`): logarithmic $q$-multisection series for
$\ln(\sinh(\pi x)/(\pi x))$ on the sharp absolute-convergence domain `|q| < 4`. -/
theorem hasSum_log_sinh_qMultisection {x q : ℝ} (hx : x ≠ 0) (hq : |q| < 4) :
    HasSum
      (fun p : ℕ × ℕ ↦ q ^ p.1 *
        (Real.log (1 + x ^ 2 / ((2 * (p.2 : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (2 * p.1))) -
          (q - 1) *
            Real.log (1 + x ^ 2 / ((2 : ℝ) ^ (2 * p.1 + 2) * ((p.2 : ℝ) + 1) ^ 2))))
      (Real.log (Real.sinh (π * x) / (π * x))) := by
  let a : ℕ → ℝ := fun m ↦ Real.log (1 + x ^ 2 / (m : ℝ) ^ 2)
  have hS : HasSum (fun m : ℕ ↦ a (m + 1)) (Real.log (Real.sinh (π * x) / (π * x))) := by
    simpa only [a, Nat.cast_add, Nat.cast_one] using hasSum_log_one_add_sq_div_eq_log_sinh_div hx
  have hsumm : Summable (fun p : ℕ × ℕ ↦ q ^ p.1 *
      (a ((2 * p.2 + 1) * 2 ^ p.1) - (q - 1) * a ((2 * p.2 + 2) * 2 ^ p.1))) := by
    refine ((summable_geom_mul_succ_sq (by positivity : 0 ≤ |q| / 4) (by linarith)).mul_left
      ((1 + |q - 1|) * x ^ 2)).of_norm_bounded fun p ↦ ?_
    have hlog_le : ∀ {d : ℝ}, 0 < d → |Real.log (1 + x ^ 2 / d)| ≤ x ^ 2 / d := fun {d} hd ↦ by
      rw [abs_of_nonneg (Real.log_nonneg (by linarith [div_nonneg (sq_nonneg x) hd.le]))]
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + x ^ 2 / d)]
    have hbd : ∀ {m : ℕ}, (p.2 + 1) * 2 ^ p.1 ≤ m →
        |a m| ≤ x ^ 2 / ((4 : ℝ) ^ p.1 * ((p.2 : ℝ) + 1) ^ 2) := fun {m} hm ↦ by
      have hm' : ((p.2 : ℝ) + 1) * (2 : ℝ) ^ p.1 ≤ (m : ℝ) := by exact_mod_cast hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by positivity) hm'
      refine (hlog_le (sq_pos_of_pos hm_pos)).trans (div_le_div_of_nonneg_left (sq_nonneg x)
        (by positivity) ?_)
      calc (4 : ℝ) ^ p.1 * ((p.2 : ℝ) + 1) ^ 2 = (((p.2 : ℝ) + 1) * (2 : ℝ) ^ p.1) ^ 2 := by
            rw [mul_pow, four_pow_eq_two_pow_mul, pow_mul']; ring
        _ ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hm' 2
    have h1 := hbd (m := (2 * p.2 + 1) * 2 ^ p.1) (Nat.mul_le_mul_right _ (by omega))
    have h2 := hbd (m := (2 * p.2 + 2) * 2 ^ p.1) (Nat.mul_le_mul_right _ (by omega))
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    calc |q| ^ p.1 * |a ((2 * p.2 + 1) * 2 ^ p.1) - (q - 1) * a ((2 * p.2 + 2) * 2 ^ p.1)|
        ≤ |q| ^ p.1 * (|a ((2 * p.2 + 1) * 2 ^ p.1)| +
            |q - 1| * |a ((2 * p.2 + 2) * 2 ^ p.1)|) := by
          gcongr; exact (abs_sub _ _).trans (by rw [abs_mul])
      _ ≤ |q| ^ p.1 * (x ^ 2 / ((4 : ℝ) ^ p.1 * ((p.2 : ℝ) + 1) ^ 2) +
            |q - 1| * (x ^ 2 / ((4 : ℝ) ^ p.1 * ((p.2 : ℝ) + 1) ^ 2))) := by gcongr
      _ = ((1 + |q - 1|) * x ^ 2) * ((|q| / 4) ^ p.1 * (1 / ((p.2 : ℝ) + 1) ^ 2)) := by
          rw [div_pow, div_mul_eq_div_div]; ring
  have heq := hasSum_qMultisection_baseTwo q a hS hsumm.hasSum
  exact (heq ▸ hsumm.hasSum).congr_fun fun p ↦ by
    simp only [a, odd_two_pow_sq_cast, even_two_pow_sq_cast]

/-- Section 8.1, `\eqref{Ls}` (`main.tex:1230`): product $q$-multisection for
$\sinh(\pi x)/(\pi x)$ on the sharp domain `|q| < 4`. -/
theorem hasProd_sinh_qMultisection {x q : ℝ} (hx : x ≠ 0) (hq : |q| < 4) :
    HasProd
      (fun p : ℕ × ℕ ↦
        ((1 + x ^ 2 / (((2 * (p.2 : ℝ) + 1) * (2 : ℝ) ^ p.1) ^ 2)) /
          (1 + x ^ 2 / (((2 * (p.2 : ℝ) + 2) * (2 : ℝ) ^ p.1) ^ 2)) ^ (q - 1)) ^ (q ^ p.1))
      (Real.sinh (π * x) / (π * x)) := by
  have hexp := (hasSum_log_sinh_qMultisection hx hq).rexp
  rw [Real.exp_log (sinh_div_pos hx)] at hexp
  refine hexp.congr_fun fun p ↦ ?_
  dsimp only [Function.comp_def]
  rw [← odd_two_pow_sq_cast, ← even_two_pow_sq_cast]
  push_cast
  have ha1 : 0 < 1 + x ^ 2 / ((2 * (p.2 : ℝ) + 1) * (2 : ℝ) ^ p.1) ^ 2 := by positivity
  have ha2 : 0 < 1 + x ^ 2 / ((2 * (p.2 : ℝ) + 2) * (2 : ℝ) ^ p.1) ^ 2 := by positivity
  rw [Real.rpow_def_of_pos (div_pos ha1 (Real.rpow_pos_of_pos ha2 _)),
    Real.log_div ha1.ne' (Real.rpow_pos_of_pos ha2 _).ne', Real.log_rpow ha2, mul_comm]

/-- Section 8.1, `\eqref{St1a}` (`main.tex:1248`): differentiating `\eqref{Start}` at `q = 1`
yields `∑_{j ≥ 0, n ≥ 1} 1 / (n(n-1) 2^(2+2j) + x² + 4^j) = (π x coth(π x) - 1) / (2 x²)`. -/
theorem hasSum_double_inv_quad_eq_coth {x : ℝ} (hx : x ≠ 0) :
    HasSum
      (fun p : ℕ × ℕ ↦
        1 / ((((p.2 : ℝ) + 1) * (p.2 : ℝ)) * (2 : ℝ) ^ (2 + 2 * p.1) + x ^ 2 + (4 : ℝ) ^ p.1))
      ((π * x * Real.coth (π * x) - 1) / (2 * x ^ 2)) := by
  let succEquiv : {m : ℕ // 1 ≤ m} ≃ ℕ :=
    { toFun := fun m ↦ m.1 - 1, invFun := fun m ↦ ⟨m + 1, Nat.succ_pos m⟩
      left_inv := fun m ↦ Subtype.ext (Nat.sub_add_cancel m.2)
      right_inv := fun m ↦ Nat.add_sub_cancel m 1 }
  let e : ℕ × ℕ ≃ ℕ :=
    baseTwoOddEquiv.symm.trans ((baseFactorEquiv 2 (by omega)).trans succEquiv)
  refine (e.hasSum_iff.mpr (hasSum_one_div_sq_add_eq_coth hx)).congr_fun fun p ↦ ?_
  have he : ((e p : ℕ) : ℝ) + 1 = ((((2 * p.2 + 1) * 2 ^ p.1 : ℕ) : ℝ)) := by
    have hnat : e p + 1 = (2 * p.2 + 1) * 2 ^ p.1 := by
      change (2 * (p.2 + 1) - 1) * 2 ^ p.1 - 1 + 1 = (2 * p.2 + 1) * 2 ^ p.1
      rw [Nat.sub_add_cancel (Nat.mul_pos (by omega) (Nat.pow_pos two_pos)),
        show 2 * (p.2 + 1) - 1 = 2 * p.2 + 1 by omega]
    exact_mod_cast hnat
  dsimp only [Function.comp_def]; rw [he, odd_two_pow_sq_cast, quad_denom_eq]

/-- Section 8.1, `\eqref{St1b}` (`main.tex:1256`): inner sum over `n ≥ 1` evaluated via
`TauCeti.hasSum_pi_div_two_mul_tanh`. -/
theorem hasSum_inv_quad_eq_tanh {x : ℝ} (hx : x ≠ 0) (j : ℕ) :
    HasSum
      (fun n : ℕ ↦
        1 / ((((n : ℝ) + 1) * (n : ℝ)) * (2 : ℝ) ^ (2 + 2 * j) + x ^ 2 + (4 : ℝ) ^ j))
      (π * Real.tanh (π * x / (2 : ℝ) ^ (1 + j)) / ((2 : ℝ) ^ (j + 2) * x)) := by
  have h2j : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero j two_ne_zero
  have h := (TauCeti.hasSum_pi_div_two_mul_tanh (x / (2 : ℝ) ^ j)).div_const (2 * x * (2 : ℝ) ^ j)
  rw [show π / 2 * Real.tanh (π * (x / (2 : ℝ) ^ j) / 2) / (2 * x * (2 : ℝ) ^ j) =
      π * Real.tanh (π * x / (2 : ℝ) ^ (1 + j)) / ((2 : ℝ) ^ (j + 2) * x) by
    rw [show π * (x / (2 : ℝ) ^ j) / 2 = π * x / (2 : ℝ) ^ (1 + j) by
      rw [pow_add, pow_one]; field_simp [h2j],
      show (2 : ℝ) ^ (j + 2) = 4 * (2 : ℝ) ^ j by rw [pow_add]; ring]
    field_simp [hx, h2j]; ring] at h
  refine h.congr_fun fun n ↦ ?_
  rw [quad_denom_eq, show (2 : ℝ) ^ (2 * j) = ((2 : ℝ) ^ j) ^ 2 by rw [pow_mul']]
  field_simp [hx, h2j,
    (by positivity : (2 * (n : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ j) ^ 2 + x ^ 2 ≠ 0),
    (by positivity : (x / (2 : ℝ) ^ j) ^ 2 + (2 * (n : ℝ) + 1) ^ 2 ≠ 0)]; ring

/-- Section 8.1, `\eqref{H43}` (`main.tex:1264`, Hansen Eq. (43.6.4)): combining `\eqref{St1a}` and
`\eqref{St1b}` gives `∑_{j ≥ 0} tanh (x / 2^(1+j)) / 2^j = 2 (x coth x - 1) / x`. -/
theorem hasSum_tanh_div_two_pow {x : ℝ} (hx : x ≠ 0) :
    HasSum (fun j : ℕ ↦ Real.tanh (x / (2 : ℝ) ^ (1 + j)) / (2 : ℝ) ^ j)
      (2 * (x * Real.coth x - 1) / x) := by
  have hy : x / π ≠ 0 := div_ne_zero hx Real.pi_ne_zero
  have hscaled := ((hasSum_double_inv_quad_eq_coth hy).prod_fiberwise fun j ↦
    hasSum_inv_quad_eq_tanh hy j).mul_left (4 * x / π ^ 2)
  rw [mul_div_cancel₀ x Real.pi_ne_zero,
    show 4 * x / π ^ 2 * ((x * Real.coth x - 1) / (2 * (x / π) ^ 2)) =
      2 * (x * Real.coth x - 1) / x by field_simp [hx, Real.pi_ne_zero]; ring] at hscaled
  refine hscaled.congr_fun fun j ↦ ?_
  rw [show (2 : ℝ) ^ (j + 2) = 4 * (2 : ℝ) ^ j by rw [pow_add]; ring]
  field_simp [hx, Real.pi_ne_zero, pow_ne_zero j two_ne_zero]

private lemma abs_log_one_add_div_le {x d : ℝ} (hx : -1 < x) (hd : 1 ≤ d) :
    |Real.log (1 + x / d)| ≤ (|x| / (1 + min 0 x)) / d := by
  set δ : ℝ := 1 + min 0 x
  have hδ : 0 < δ := by linarith [lt_min (by norm_num : (-1 : ℝ) < 0) hx]
  have hd0 : (0 : ℝ) < d := by linarith
  have harg : δ ≤ 1 + x / d := by
    rcases le_or_gt 0 x with h | h
    · linarith [min_le_left (0 : ℝ) x, div_nonneg h hd0.le]
    · have : x ≤ x / d := by rw [le_div_iff₀ hd0]; nlinarith
      linarith [min_le_right (0 : ℝ) x]
  have hpos : 0 < 1 + x / d := lt_of_lt_of_le hδ harg
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have hlower : -Real.log (1 + x / d) ≤ (|x| / δ) / d := calc
      -Real.log (1 + x / d) = Real.log (1 + x / d)⁻¹ := (Real.log_inv _).symm
      _ ≤ (1 + x / d)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
      _ = (-x / d) / (1 + x / d) := by
          have hdx : d + x ≠ 0 := by
            have : (d + x) / d = 1 + x / d := by field_simp [hd0.ne']
            exact fun h ↦ hpos.ne' (by rw [← this, h, zero_div])
          field_simp [hpos.ne', hd0.ne', hdx]; ring
      _ ≤ (|x| / d) / (1 + x / d) := by gcongr; exact neg_le_abs x
      _ ≤ (|x| / d) / δ := div_le_div_of_nonneg_left (by positivity) hδ harg
      _ = (|x| / δ) / d := div_right_comm _ _ _
    linarith
  · calc Real.log (1 + x / d) ≤ x / d := by linarith [Real.log_le_sub_one_of_pos hpos]
      _ ≤ |x| / d := by gcongr; exact le_abs_self x
      _ ≤ (|x| / δ) / d := by
          gcongr; exact le_div_self (abs_nonneg x) hδ (by linarith [min_le_left (0 : ℝ) x])

/-- Summability of the left-hand side of `\eqref{St3}` (`main.tex:1271`) for `-1 < x`. -/
theorem summable_mul_log_odd_two_pow {x : ℝ} (hx : -1 < x) :
    Summable (fun p : ℕ × ℕ ↦
      (p.1 : ℝ) * Real.log (1 + x / ((2 : ℝ) ^ (2 * p.1) * (2 * (p.2 : ℝ) + 1) ^ 2))) := by
  set C : ℝ := |x| / (1 + min 0 x)
  have hC : 0 ≤ C :=
    div_nonneg (abs_nonneg x) (by linarith [lt_min (by norm_num : (-1 : ℝ) < 0) hx])
  refine ((summable_nat_div_four_pow.mul_of_nonneg summable_one_div_succ_sq
    (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left C).of_norm_bounded fun p ↦ ?_
  have hd : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * p.1) * (2 * (p.2 : ℝ) + 1) ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (by nlinarith [Nat.cast_nonneg (α := ℝ) p.2])
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg p.1)]
  calc (p.1 : ℝ) * |Real.log (1 + x / ((2 : ℝ) ^ (2 * p.1) * (2 * (p.2 : ℝ) + 1) ^ 2))|
      ≤ (p.1 : ℝ) * (C / ((2 : ℝ) ^ (2 * p.1) * (2 * (p.2 : ℝ) + 1) ^ 2)) := by
        gcongr; exact abs_log_one_add_div_le hx hd
    _ ≤ (p.1 : ℝ) * (C / ((4 : ℝ) ^ p.1 * ((p.2 : ℝ) + 1) ^ 2)) := by
        rw [four_pow_eq_two_pow_mul]; gcongr; linarith
    _ = C * (((p.1 : ℝ) / (4 : ℝ) ^ p.1) * (1 / ((p.2 : ℝ) + 1) ^ 2)) := by
        rw [div_mul_eq_div_div]; ring

/-- Summability of the right-hand side of `\eqref{St3}` (`main.tex:1271`) for `-1 < x`. -/
theorem summable_log_even_two_pow {x : ℝ} (hx : -1 < x) :
    Summable (fun p : ℕ × ℕ ↦
      Real.log (1 + x / (((p.2 : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (2 * p.1 + 2)))) := by
  set C : ℝ := |x| / (1 + min 0 x)
  have hC : 0 ≤ C :=
    div_nonneg (abs_nonneg x) (by linarith [lt_min (by norm_num : (-1 : ℝ) < 0) hx])
  refine ((summable_geom_mul_succ_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num : (1 / 4 : ℝ) < 1)).mul_left C).of_norm_bounded fun p ↦ ?_
  have hd : (1 : ℝ) ≤ ((p.2 : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (2 * p.1 + 2) :=
    one_le_mul_of_one_le_of_one_le (by nlinarith [Nat.cast_nonneg (α := ℝ) p.2])
      (one_le_pow₀ (by norm_num))
  rw [Real.norm_eq_abs]
  calc |Real.log (1 + x / (((p.2 : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (2 * p.1 + 2)))|
      ≤ C / (((p.2 : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (2 * p.1 + 2)) := abs_log_one_add_div_le hx hd
    _ ≤ C / (((p.2 : ℝ) + 1) ^ 2 * (4 : ℝ) ^ p.1) := by
        rw [four_pow_eq_two_pow_mul, pow_add]; gcongr
        nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) (2 * p.1)]
    _ = C * ((1 / 4 : ℝ) ^ p.1 * (1 / ((p.2 : ℝ) + 1) ^ 2)) := by
        rw [one_div_pow, div_mul_eq_div_div]; ring

/-- Section 8.1, `\eqref{St3}` (`main.tex:1271`): differentiating `\eqref{Start}` with respect to
`q` at `q = 1` (equivalently `hasSum_multisection_add` with `φ(j) = j`,
`χ(j) = -1`) gives
`∑_{j ≥ 0, n ≥ 1} j log (1 + x / (2^(2j) (2n-1)²)) = ∑_{j ≥ 0, n ≥ 1} log (1 + x / (n² 2^(2j+2)))`
for every `-1 < x`. -/
theorem tsum_mul_log_odd_two_pow_eq {x : ℝ} (hx : -1 < x) :
    ∑' p : ℕ × ℕ, (p.1 : ℝ) * Real.log (1 + x / ((2 : ℝ) ^ (2 * p.1) * (2 * (p.2 : ℝ) + 1) ^ 2)) =
      ∑' p : ℕ × ℕ, Real.log (1 + x / (((p.2 : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (2 * p.1 + 2))) := by
  let u : ℕ → ℝ := fun m ↦ Real.log (1 + x / (m : ℝ) ^ 2)
  have hC : HasSum (fun p : ℕ × {r : ℕ // 1 ≤ r ∧ r < 2} × ℕ ↦
      (p.1 : ℝ) • u ((2 * (p.2.2 + 1) - p.2.1.1) * 2 ^ p.1))
      (∑' p : ℕ × ℕ,
        (p.1 : ℝ) * Real.log (1 + x / ((2 : ℝ) ^ (2 * p.1) * (2 * (p.2 : ℝ) + 1) ^ 2))) := by
    refine (baseTwoOddEquiv.hasSum_iff.mpr (summable_mul_log_odd_two_pow hx).hasSum).congr_fun ?_
    rintro ⟨j, ⟨r, hr1, hr2⟩, n⟩
    obtain rfl : r = 1 := by omega
    change (j : ℝ) • Real.log (1 + x / ((((2 * (n + 1) - 1) * 2 ^ j : ℕ) : ℝ)) ^ 2) =
      (j : ℝ) * Real.log (1 + x / ((2 : ℝ) ^ (2 * j) * (2 * (n : ℝ) + 1) ^ 2))
    rw [smul_eq_mul, show 2 * (n + 1) - 1 = 2 * n + 1 by omega, odd_two_pow_sq_cast,
      mul_comm ((2 * (n : ℝ) + 1) ^ 2)]
  have hD : HasSum (fun p : ℕ × ℕ ↦ (-1 : ℝ) • u (2 * (p.2 + 1) * 2 ^ p.1))
      (-(∑' p : ℕ × ℕ,
        Real.log (1 + x / (((p.2 : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (2 * p.1 + 2))))) := by
    refine (summable_log_even_two_pow hx).hasSum.neg.congr_fun fun p ↦ ?_
    dsimp only [u]
    rw [show 2 * (p.2 + 1) = 2 * p.2 + 2 by omega, even_two_pow_sq_cast,
      mul_comm ((2 : ℝ) ^ (2 * p.1 + 2))]; simp
  have hzero := hasSum_multisection_add (b := 2) (by omega)
    (fun j : ℕ ↦ (j : ℝ)) (fun _ : ℕ ↦ (-1 : ℝ)) u hC hD
  have h0 : HasSum (fun m : ℕ ↦
      ((multiplicity 2 (m + 1) : ℝ) + ∑ _k ∈ Finset.range (multiplicity 2 (m + 1)), (-1 : ℝ)) •
        u (m + 1)) 0 := by simp [Finset.sum_const, Finset.card_range]
  linarith [hzero.unique h0]

private lemma abs_tanh_le_abs (u : ℝ) : |Real.tanh u| ≤ |u| := by
  have habs : |Real.tanh u| = Real.tanh |u| := by
    rcases le_or_gt 0 u with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.tanh_nonneg h)]
    · rw [abs_of_nonpos (Real.tanh_neg_iff.mpr h).le, abs_of_neg h, Real.tanh_neg]
  rw [habs]; exact Real.tanh_le_self (abs_nonneg u)

private lemma summable_tanh_double (x : ℝ) :
    Summable (fun p : ℕ × ℕ ↦
      Real.tanh (x / (2 : ℝ) ^ (p.1 + p.2 + 2)) / (2 : ℝ) ^ (p.1 + p.2 + 1)) := by
  have hg := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num : (1 / 4 : ℝ) < 1)
  refine ((hg.mul_of_nonneg hg (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left
    (|x| / 8)).of_norm_bounded fun p ↦ ?_
  rw [Real.norm_eq_abs, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (p.1 + p.2 + 1))]
  calc |Real.tanh (x / (2 : ℝ) ^ (p.1 + p.2 + 2))| / (2 : ℝ) ^ (p.1 + p.2 + 1)
      ≤ |x / (2 : ℝ) ^ (p.1 + p.2 + 2)| / (2 : ℝ) ^ (p.1 + p.2 + 1) :=
        div_le_div_of_nonneg_right (abs_tanh_le_abs _) (by positivity)
    _ = |x| / 8 * ((1 / 4 : ℝ) ^ p.1 * (1 / 4 : ℝ) ^ p.2) := by
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (p.1 + p.2 + 2)), div_div,
          ← pow_add, show p.1 + p.2 + 2 + (p.1 + p.2 + 1) = 3 + 2 * p.1 + 2 * p.2 by omega,
          pow_add, pow_add, ← four_pow_eq_two_pow_mul, ← four_pow_eq_two_pow_mul,
          one_div_pow, one_div_pow]
        field_simp; ring

private lemma hasSum_tanh_antidiag (x : ℝ) :
    HasSum
      (fun j : ℕ ↦ (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (j + 1)) * Real.tanh (x / (2 : ℝ) ^ (2 + j)))
      (∑' p : ℕ × ℕ, Real.tanh (x / (2 : ℝ) ^ (p.1 + p.2 + 2)) / (2 : ℝ) ^ (p.1 + p.2 + 1)) := by
  let e : (Σ j : ℕ, Fin (j + 1)) ≃ ℕ × ℕ :=
    { toFun := fun s ↦ (s.2.1, s.1 - s.2.1)
      invFun := fun p ↦ ⟨p.1 + p.2, ⟨p.1, by omega⟩⟩
      left_inv := fun ⟨j, ⟨k, hk⟩⟩ ↦ Sigma.ext (by dsimp; omega)
        ((Fin.heq_ext_iff (by dsimp; omega)).mpr rfl)
      right_inv := fun ⟨k, m⟩ ↦ Prod.ext rfl (by dsimp; omega) }
  refine (e.hasSum_iff.mpr (summable_tanh_double x).hasSum).sigma fun j ↦ ?_
  have hfin := hasSum_fintype (fun _ : Fin (j + 1) ↦
    Real.tanh (x / (2 : ℝ) ^ (2 + j)) / (2 : ℝ) ^ (j + 1))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    show ((j + 1 : ℕ) : ℝ) * (Real.tanh (x / (2 : ℝ) ^ (2 + j)) / (2 : ℝ) ^ (j + 1)) =
      (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (j + 1)) * Real.tanh (x / (2 : ℝ) ^ (2 + j)) by ring]
    at hfin
  refine hfin.congr_fun fun k ↦ ?_
  change Real.tanh (x / (2 : ℝ) ^ (k.1 + (j - k.1) + 2)) / (2 : ℝ) ^ (k.1 + (j - k.1) + 1) =
    Real.tanh (x / (2 : ℝ) ^ (2 + j)) / (2 : ℝ) ^ (j + 1)
  rw [show k.1 + (j - k.1) + 2 = 2 + j by omega, show k.1 + (j - k.1) + 1 = j + 1 by omega]

private lemma hasSum_coth_of_double {x : ℝ} (hx : x ≠ 0) :
    HasSum
      (fun j : ℕ ↦ (2 / x) * ((x / (2 : ℝ) ^ (1 + j)) * Real.coth (x / (2 : ℝ) ^ (1 + j)) - 1))
      (∑' p : ℕ × ℕ, Real.tanh (x / (2 : ℝ) ^ (p.1 + p.2 + 2)) / (2 : ℝ) ^ (p.1 + p.2 + 1)) := by
  refine (summable_tanh_double x).hasSum.prod_fiberwise fun k ↦ ?_
  have h2k1 : (2 : ℝ) ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) two_ne_zero
  have hrow := (hasSum_tanh_div_two_pow (div_ne_zero hx h2k1)).div_const ((2 : ℝ) ^ (k + 1))
  rw [show 2 * (x / (2 : ℝ) ^ (k + 1) * Real.coth (x / (2 : ℝ) ^ (k + 1)) - 1) /
        (x / (2 : ℝ) ^ (k + 1)) / (2 : ℝ) ^ (k + 1) =
      (2 / x) * ((x / (2 : ℝ) ^ (1 + k)) * Real.coth (x / (2 : ℝ) ^ (1 + k)) - 1) by
    rw [show 1 + k = k + 1 by omega]; field_simp [hx, h2k1]] at hrow
  refine hrow.congr_fun fun m ↦ ?_
  rw [div_div, div_div, ← pow_add, ← pow_add,
    show k + 1 + (1 + m) = k + m + 2 by omega, show m + (k + 1) = k + m + 1 by omega]

/-- Summability of the left-hand side of `\eqref{St4a}` (`main.tex:1278`) for all `x : ℝ`. -/
theorem summable_mul_tanh_div_two_pow (x : ℝ) :
    Summable (fun j : ℕ ↦ (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (j + 1)) *
      Real.tanh (x / (2 : ℝ) ^ (2 + j))) :=
  (hasSum_tanh_antidiag x).summable

/-- Summability of the right-hand side of `\eqref{St4a}` (`main.tex:1278`) for `x ≠ 0`. -/
theorem summable_mul_coth_sub_one {x : ℝ} (hx : x ≠ 0) :
    Summable (fun j : ℕ ↦ (x / (2 : ℝ) ^ (1 + j)) * Real.coth (x / (2 : ℝ) ^ (1 + j)) - 1) :=
  ((hasSum_coth_of_double hx).summable.mul_left (x / 2)).congr fun _ ↦ by field_simp [hx]

/-- Section 8.1, `\eqref{St4a}` (`main.tex:1278`):
`∑_{j ≥ 1} (j / 2^j) tanh (x / 2^(1+j))` equals
`(2 / x) ∑_{j ≥ 0} ((x / 2^(1+j)) coth (x / 2^(1+j)) - 1)`. -/
theorem tsum_mul_tanh_div_two_pow_eq_coth {x : ℝ} (hx : x ≠ 0) :
    ∑' j : ℕ, (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (j + 1)) * Real.tanh (x / (2 : ℝ) ^ (2 + j)) =
      (2 / x) * ∑' j : ℕ, ((x / (2 : ℝ) ^ (1 + j)) * Real.coth (x / (2 : ℝ) ^ (1 + j)) - 1) := by
  rw [(hasSum_tanh_antidiag x).tsum_eq, ← (hasSum_coth_of_double hx).tsum_eq, tsum_mul_left]

end DifferentiationApps

/-! ### Section 8.3: Rational-Power Products, Gamma Formula, and Tangent Specializations
(`main.tex:1370–1395`) -/

section RationalPowerProducts

private lemma summable_div_pow_nat {s : ℕ} (hs : 2 ≤ s) (x : ℂ) :
    Summable (fun m : ℕ ↦ x ^ s / ((m : ℂ) + 1) ^ s) := by
  refine (summable_one_div_succ_sq.mul_left (‖x‖ ^ s)).of_norm_bounded fun m ↦ ?_
  rw [norm_div, norm_pow, norm_pow,
    show (m : ℂ) + 1 = (((m : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_one_div]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) hs)

private lemma summable_two_pow_mul_log_one_add {s : ℕ} (hs : 2 ≤ s) (x : ℂ)
    (c : ℕ × ℕ → ℕ) (hc : ∀ p : ℕ × ℕ, (p.2 + 1) * 2 ^ p.1 ≤ c p) :
    Summable (fun p : ℕ × ℕ ↦ (2 : ℂ) ^ p.1 * Complex.log (1 + x ^ s / (c p : ℂ) ^ s)) := by
  let w : ℕ × ℕ → ℂ := fun p ↦ x ^ s / (c p : ℂ) ^ s
  have hw_le : ∀ p : ℕ × ℕ,
      ‖w p‖ ≤ ‖x‖ ^ s * ((1 / 4 : ℝ) ^ p.1 * ((1 : ℝ) / ((p.2 : ℝ) + 1) ^ 2)) := fun p ↦ by
    have hge : ((p.2 : ℝ) + 1) * (2 : ℝ) ^ p.1 ≤ (c p : ℝ) := by exact_mod_cast hc p
    have hpow_ge : ((p.2 : ℝ) + 1) ^ 2 * (4 : ℝ) ^ p.1 ≤ (c p : ℝ) ^ s :=
      calc ((p.2 : ℝ) + 1) ^ 2 * (4 : ℝ) ^ p.1
          = (((p.2 : ℝ) + 1) * (2 : ℝ) ^ p.1) ^ 2 := by
            rw [mul_pow, four_pow_eq_two_pow_mul, pow_mul']
        _ ≤ (((p.2 : ℝ) + 1) * (2 : ℝ) ^ p.1) ^ s :=
            pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le
              (by linarith [Nat.cast_nonneg (α := ℝ) p.2]) (one_le_pow₀ (by norm_num))) hs
        _ ≤ (c p : ℝ) ^ s := pow_le_pow_left₀ (by positivity) hge s
    rw [show ‖w p‖ = ‖x‖ ^ s / (c p : ℝ) ^ s by
      simp only [w, norm_div, norm_pow, Complex.norm_natCast]]
    calc ‖x‖ ^ s / (c p : ℝ) ^ s
        ≤ ‖x‖ ^ s / (((p.2 : ℝ) + 1) ^ 2 * (4 : ℝ) ^ p.1) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_ge
      _ = ‖x‖ ^ s * ((1 / 4 : ℝ) ^ p.1 * (1 / ((p.2 : ℝ) + 1) ^ 2)) := by
          rw [one_div_pow, div_mul_eq_div_div]; ring
  have hw_summ : Summable (fun p : ℕ × ℕ ↦ ‖w p‖) :=
    ((summable_geom_mul_succ_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1)).mul_left (‖x‖ ^ s)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) hw_le
  refine ((summable_geom_mul_succ_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).mul_left ((3 / 2 : ℝ) * ‖x‖ ^ s)).of_norm_bounded_eventually ?_
  filter_upwards [hw_summ.tendsto_cofinite_zero.eventually_le_const one_half_pos] with p hp
  rw [norm_mul, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num]
  calc (2 : ℝ) ^ p.1 * ‖Complex.log (1 + w p)‖
      ≤ (2 : ℝ) ^ p.1 * ((3 / 2 : ℝ) * ‖w p‖) := by
        gcongr; exact Complex.norm_log_one_add_half_le_self hp
    _ ≤ (2 : ℝ) ^ p.1 * ((3 / 2 : ℝ) *
          (‖x‖ ^ s * ((1 / 4 : ℝ) ^ p.1 * (1 / ((p.2 : ℝ) + 1) ^ 2)))) := by gcongr; exact hw_le p
    _ = ((3 / 2 : ℝ) * ‖x‖ ^ s) * ((1 / 2 : ℝ) ^ p.1 * (1 / ((p.2 : ℝ) + 1) ^ 2)) := by
        have h24 : (2 : ℝ) ^ p.1 * (1 / 4 : ℝ) ^ p.1 = (1 / 2 : ℝ) ^ p.1 := by
          rw [← mul_pow]; norm_num
        linear_combination ((3 / 2 : ℝ) * ‖x‖ ^ s * (1 / ((p.2 : ℝ) + 1) ^ 2)) * h24

/-- Section 8.3, `\eqref{Ls1Rs1}` (`main.tex:1377–1380`): applying `\eqref{eq:general}` to
`a(m) = (1 + x^s / m^s)⁻¹` for `s ≥ 2` yields the iterated infinite-product identity. -/
theorem hasProd_inv_one_add_div_pow_multisection {s : ℕ} (hs : 2 ≤ s) {x : ℂ}
    (hx : ∀ m : ℕ, 1 + x ^ s / ((m : ℂ) + 1) ^ s ≠ 0) :
    HasProd
      (fun j : ℕ ↦
        (∏' n : ℕ,
          (1 + x ^ s / (((2 : ℂ) ^ (j + 1)) ^ s * ((n : ℂ) + 1) ^ s)) /
            (1 + x ^ s / (((2 : ℂ) ^ (j + 1)) ^ s * (((n : ℂ) + 1) - 1 / 2) ^ s))) ^ (2 ^ j))
      (∏' m : ℕ, (1 + x ^ s / ((m : ℂ) + 1) ^ s)⁻¹) := by
  let b : ℕ → ℂ := fun m ↦ 1 + x ^ s / (m : ℂ) ^ s
  have hb_ne : ∀ m : ℕ, 1 ≤ m → b m ≠ 0 := fun m hm ↦ by
    have h := hx (m - 1)
    rwa [show ((m - 1 : ℕ) : ℂ) + 1 = (m : ℂ) by exact_mod_cast Nat.sub_add_cancel hm] at h
  have hS_summ : Summable (fun m : ℕ ↦ Complex.log (b (m + 1))) := by
    simpa only [b, Nat.cast_add, Nat.cast_one] using
      Complex.summable_log_one_add_of_summable (summable_div_pow_nat hs x)
  set S : ℂ := ∑' m : ℕ, Complex.log (b (m + 1))
  have hT_summ : Summable (fun p : ℕ × ℕ ↦
      (2 : ℂ) ^ p.1 * (Complex.log (b ((2 * p.2 + 1) * 2 ^ p.1)) -
        ((2 : ℂ) - 1) * Complex.log (b ((2 * p.2 + 2) * 2 ^ p.1)))) := by
    have h1 := summable_two_pow_mul_log_one_add hs x (fun p ↦ (2 * p.2 + 1) * 2 ^ p.1)
      fun p ↦ Nat.mul_le_mul_right _ (by omega)
    have h2 := summable_two_pow_mul_log_one_add hs x (fun p ↦ (2 * p.2 + 2) * 2 ^ p.1)
      fun p ↦ Nat.mul_le_mul_right _ (by omega)
    simpa only [show (2 : ℂ) - 1 = 1 by norm_num, one_mul, mul_sub] using h1.sub h2
  have heq := hasSum_qMultisection_baseTwo (2 : ℂ)
    (fun m ↦ Complex.log (b m)) hS_summ.hasSum hT_summ.hasSum
  have hneg : HasSum (fun p : ℕ × ℕ ↦ (2 : ℂ) ^ p.1 *
      (Complex.log (b ((2 * p.2 + 2) * 2 ^ p.1)) - Complex.log (b ((2 * p.2 + 1) * 2 ^ p.1))))
      (-S) := (heq ▸ hT_summ.hasSum).neg.congr_fun fun _ ↦ by ring
  have hslice : ∀ j : ℕ, Summable (fun n : ℕ ↦
      Complex.log (b ((2 * n + 2) * 2 ^ j)) - Complex.log (b ((2 * n + 1) * 2 ^ j))) := fun j ↦ by
    simpa only [inv_mul_cancel_left₀ (pow_ne_zero j (two_ne_zero : (2 : ℂ) ≠ 0))] using
      (hneg.summable.prod_factor j).mul_left ((2 : ℂ) ^ j)⁻¹
  let σ : ℕ → ℂ := fun j ↦
    ∑' n : ℕ, (Complex.log (b ((2 * n + 2) * 2 ^ j)) - Complex.log (b ((2 * n + 1) * 2 ^ j)))
  have hprod_outer := (hneg.prod_fiberwise fun j ↦ (hslice j).hasSum.mul_left ((2 : ℂ) ^ j)).cexp
  have hprod_rhs : HasProd (fun m : ℕ ↦ (b (m + 1))⁻¹) (Complex.exp (-S)) :=
    hS_summ.hasSum.neg.cexp.congr_fun fun m ↦ by
      dsimp only [Function.comp_def]
      rw [Complex.exp_neg, Complex.exp_log (hb_ne (m + 1) (Nat.succ_pos m))]
  rw [show Complex.exp (-S) = ∏' m : ℕ, (1 + x ^ s / ((m : ℂ) + 1) ^ s)⁻¹ by
    simpa only [b, Nat.cast_add, Nat.cast_one] using hprod_rhs.tprod_eq.symm] at hprod_outer
  refine hprod_outer.congr_fun fun j ↦ ?_
  dsimp only [Function.comp_def]
  have hinner : HasProd (fun n : ℕ ↦ b ((2 * n + 2) * 2 ^ j) / b ((2 * n + 1) * 2 ^ j))
      (Complex.exp (σ j)) := (hslice j).hasSum.cexp.congr_fun fun n ↦ by
    dsimp only [Function.comp_def]
    rw [Complex.exp_sub,
      Complex.exp_log (hb_ne _ (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos two_pos))),
      Complex.exp_log (hb_ne _ (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos two_pos)))]
  rw [show Complex.exp ((2 : ℂ) ^ j * σ j) = (Complex.exp (σ j)) ^ (2 ^ j) by
    rw [← Complex.exp_nat_mul]; push_cast; rfl, ← hinner.tprod_eq]
  congr 1; refine tprod_congr fun n ↦ ?_
  simp only [b, show (((2 * n + 2) * 2 ^ j : ℕ) : ℂ) ^ s =
        ((2 : ℂ) ^ (j + 1)) ^ s * ((n : ℂ) + 1) ^ s by
      rw [← mul_pow]; congr 1; push_cast; rw [pow_succ]; ring,
    show (((2 * n + 1) * 2 ^ j : ℕ) : ℂ) ^ s =
        ((2 : ℂ) ^ (j + 1)) ^ s * (((n : ℂ) + 1) - 1 / 2) ^ s by
      rw [← mul_pow]; congr 1; push_cast; rw [pow_succ]; ring]

private lemma complex_gamma_one_half_pow (n : ℕ) :
    Complex.Gamma (1 / 2 : ℂ) ^ n = (π : ℂ) ^ ((n : ℂ) / 2) := by
  rw [Complex.Gamma_one_half_eq]
  have hpi : (0 : ℝ) ≤ π := Real.pi_pos.le
  rw [show (1 / 2 : ℂ) = (((1 / 2 : ℝ) : ℂ)) by norm_num, ← Complex.ofReal_cpow hpi,
    ← Complex.ofReal_pow, show (n : ℂ) / 2 = (((n : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cpow hpi]
  congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul hpi]; congr 1; ring

private lemma complex_hasProd_inv_of_ne_zero {ι : Type*} {f : ι → ℂ} {P : ℂ}
    (hP : P ≠ 0) (hf : HasProd f P) : HasProd (fun i ↦ (f i)⁻¹) P⁻¹ :=
  ((continuousAt_inv₀ hP).tendsto.comp hf).congr fun _ ↦ by
    dsimp only [Function.comp_def]; rw [Finset.prod_inv_distrib]

/-- Pointwise inner-product evaluation in `\eqref{Ls2}` (`main.tex:1383–1386`) via Dieckmann's
formula `Complex.hasProd_one_add_div_pow_eq_gamma_Icc` at `b = 0` and `b = -1/2`. -/
theorem tprod_ratio_one_add_div_pow_eq_gamma {n : ℕ} (hn : 2 ≤ n) {x : ℂ} (hx0 : x ≠ 0)
    (hx : ∀ m : ℕ, 1 + x ^ n / ((m : ℂ) + 1) ^ n ≠ 0)
    (hreg : ∀ j : ℕ, 1 + (-((2 : ℂ) ^ j) / x) ^ n ≠ 0) (j : ℕ) :
    ∏' m : ℕ,
      (1 + x ^ n / (((2 : ℂ) ^ (j + 1)) ^ n * ((m : ℂ) + 1) ^ n)) /
        (1 + x ^ n / (((2 : ℂ) ^ (j + 1)) ^ n * (((m : ℂ) + 1) - 1 / 2) ^ n)) =
    ((1 + (-((2 : ℂ) ^ j) / x) ^ n) / ((π : ℂ) ^ ((n : ℂ) / 2))) *
      ∏ k ∈ Finset.Icc 1 n,
        Complex.Gamma (-(1 / 2 : ℂ) - (x / (2 : ℂ) ^ (j + 1)) *
          Complex.exp (Complex.I * (π : ℂ) * (2 * (k : ℂ) + 1) / (n : ℂ))) /
        Complex.Gamma (-(x / (2 : ℂ) ^ (j + 1)) *
          Complex.exp (Complex.I * (π : ℂ) * (2 * (k : ℂ) + 1) / (n : ℂ))) := by
  let y : ℂ := x / (2 : ℂ) ^ (j + 1)
  have h2j1 : (2 : ℂ) ^ (j + 1) ≠ 0 := pow_ne_zero (j + 1) two_ne_zero
  have hy0 : y ≠ 0 := div_ne_zero hx0 h2j1
  have hratio : (-(1 / 2 : ℂ)) ^ n + y ^ n = y ^ n * (1 + (-((2 : ℂ) ^ j) / x) ^ n) := by
    dsimp only [y]; rw [mul_add, mul_one, ← mul_pow, add_comm]
    congr 2; rw [pow_succ]; field_simp [hx0, h2j1]
  have hN := Complex.hasProd_one_add_div_pow_eq_gamma_Icc (b := 0) (x := y) hn
    (fun m ↦ by rw [add_zero]; exact Nat.cast_add_one_ne_zero m)
    (by rw [zero_pow (by omega : n ≠ 0), zero_add]; exact pow_ne_zero n hy0)
  have hD := Complex.hasProd_one_add_div_pow_eq_gamma_Icc (b := -(1 / 2 : ℂ)) (x := y) hn
    (fun m ↦ by
      rw [show (m : ℂ) + 1 + (-(1 / 2 : ℂ)) = (((m : ℝ) + 1 / 2 : ℝ) : ℂ) by push_cast; ring]
      exact Complex.ofReal_ne_zero.mpr (by positivity))
    (hratio.symm ▸ mul_ne_zero (pow_ne_zero n hy0) (hreg j))
  have hD_term_ne : ∀ m : ℕ, 1 + (y / ((m : ℂ) + 1 + (-(1 / 2 : ℂ)))) ^ n ≠ 0 := fun m ↦ by
    have h := hx ((2 * m + 1) * 2 ^ j - 1)
    rw [show (((2 * m + 1) * 2 ^ j - 1 : ℕ) : ℂ) + 1 =
        (2 : ℂ) ^ (j + 1) * ((m : ℂ) + 1 + (-(1 / 2 : ℂ))) by
      rw [show (((2 * m + 1) * 2 ^ j - 1 : ℕ) : ℂ) + 1 = (((2 * m + 1) * 2 ^ j : ℕ) : ℂ) by
        exact_mod_cast Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos two_pos))]
      push_cast; rw [pow_succ]; ring] at h
    convert h using 2; dsimp only [y]; rw [div_pow, div_pow, div_div, mul_pow]
  have hD_summ : Summable (fun m : ℕ ↦ ‖(y / ((m : ℂ) + 1 + (-(1 / 2 : ℂ)))) ^ n‖) := by
    refine (summable_one_div_succ_sq.mul_left ((2 * ‖y‖) ^ n)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun m ↦ ?_
    have hnorm : ((m : ℝ) + 1) / 2 ≤ ‖(m : ℂ) + 1 + (-(1 / 2 : ℂ))‖ := by
      rw [show (m : ℂ) + 1 + (-(1 / 2 : ℂ)) = (((m : ℝ) + 1 / 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith
    rw [norm_pow, norm_div]
    calc (‖y‖ / ‖(m : ℂ) + 1 + (-(1 / 2 : ℂ))‖) ^ n
        ≤ (‖y‖ / (((m : ℝ) + 1) / 2)) ^ n := by gcongr
      _ = (2 * ‖y‖) ^ n / ((m : ℝ) + 1) ^ n := by rw [div_div_eq_mul_div, mul_comm ‖y‖, div_pow]
      _ ≤ (2 * ‖y‖) ^ n * (1 / ((m : ℝ) + 1) ^ 2) := by
          rw [mul_one_div]; exact div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) hn)
  have hD_ne := hD.tprod_eq ▸ tprod_one_add_ne_zero_of_summable hD_term_ne hD_summ
  have hpi_ne : (π : ℂ) ^ ((n : ℂ) / 2) ≠ 0 := by
    rw [← complex_gamma_one_half_pow, Complex.Gamma_one_half_eq,
      show (1 / 2 : ℂ) = (((1 / 2 : ℝ) : ℂ)) by norm_num, ← Complex.ofReal_cpow Real.pi_pos.le]
    exact pow_ne_zero n (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos Real.pi_pos _).ne')
  rw [show (∏' m : ℕ,
        (1 + x ^ n / (((2 : ℂ) ^ (j + 1)) ^ n * ((m : ℂ) + 1) ^ n)) /
          (1 + x ^ n / (((2 : ℂ) ^ (j + 1)) ^ n * (((m : ℂ) + 1) - 1 / 2) ^ n))) =
      ∏' m : ℕ, (1 + (y / ((m : ℂ) + 1 + 0)) ^ n) *
        (1 + (y / ((m : ℂ) + 1 + (-(1 / 2 : ℂ)))) ^ n)⁻¹ from
    tprod_congr fun m ↦ by
      dsimp only [y]
      rw [add_zero, show (m : ℂ) + 1 + (-(1 / 2 : ℂ)) = (m : ℂ) + 1 - 1 / 2 by ring,
        div_div, div_div, div_pow, div_pow, mul_pow, mul_pow, div_eq_mul_inv],
    (hN.mul (complex_hasProd_inv_of_ne_zero hD_ne hD)).tprod_eq,
    ← div_eq_mul_inv, add_zero, Complex.Gamma_one, one_pow, zero_pow (by omega : n ≠ 0),
    zero_add, show (1 : ℂ) + (-(1 / 2 : ℂ)) = 1 / 2 by norm_num, complex_gamma_one_half_pow,
    mul_div_mul_comm, ← Finset.prod_div_distrib]
  refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun k _ ↦ by
    rw [zero_sub, ← neg_mul, div_inv_eq_mul, inv_mul_eq_div])
  rw [hratio]; field_simp [pow_ne_zero n hy0, hreg j, hpi_ne]

/-- Section 8.3, `\eqref{Ls2}` (`main.tex:1383–1386`): substituting Dieckmann's Gamma product
formula into `\eqref{Ls1Rs1}` for integer `n ≥ 2`. -/
theorem hasProd_gamma_ratio_multisection {n : ℕ} (hn : 2 ≤ n) {x : ℂ} (hx0 : x ≠ 0)
    (hx : ∀ m : ℕ, 1 + x ^ n / ((m : ℂ) + 1) ^ n ≠ 0)
    (hreg : ∀ j : ℕ, 1 + (-((2 : ℂ) ^ j) / x) ^ n ≠ 0) :
    HasProd
      (fun j : ℕ ↦
        (((1 + (-((2 : ℂ) ^ j) / x) ^ n) / ((π : ℂ) ^ ((n : ℂ) / 2))) *
          ∏ k ∈ Finset.Icc 1 n,
            Complex.Gamma (-(1 / 2 : ℂ) - (x / (2 : ℂ) ^ (j + 1)) *
              Complex.exp (Complex.I * (π : ℂ) * (2 * (k : ℂ) + 1) / (n : ℂ))) /
            Complex.Gamma (-(x / (2 : ℂ) ^ (j + 1)) *
              Complex.exp (Complex.I * (π : ℂ) * (2 * (k : ℂ) + 1) / (n : ℂ)))) ^ (2 ^ j))
      (∏' m : ℕ, (1 + x ^ n / ((m : ℂ) + 1) ^ n)⁻¹) :=
  (hasProd_inv_one_add_div_pow_multisection hn hx).congr_fun fun j ↦ by
    rw [tprod_ratio_one_add_div_pow_eq_gamma hn hx0 hx hreg j]

/-- Even-`n` specialization of `\eqref{Ls2}` (`main.tex:1383–1386`), where the pole-avoidance
condition `1 + (-2^j / x)^n ≠ 0` is discharged automatically from `1 + x^n / (m+1)^n ≠ 0`. -/
theorem hasProd_gamma_ratio_multisection_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n)
    {x : ℂ} (hx0 : x ≠ 0) (hx : ∀ m : ℕ, 1 + x ^ n / ((m : ℂ) + 1) ^ n ≠ 0) :
    HasProd
      (fun j : ℕ ↦
        (((1 + (-((2 : ℂ) ^ j) / x) ^ n) / ((π : ℂ) ^ ((n : ℂ) / 2))) *
          ∏ k ∈ Finset.Icc 1 n,
            Complex.Gamma (-(1 / 2 : ℂ) - (x / (2 : ℂ) ^ (j + 1)) *
              Complex.exp (Complex.I * (π : ℂ) * (2 * (k : ℂ) + 1) / (n : ℂ))) /
            Complex.Gamma (-(x / (2 : ℂ) ^ (j + 1)) *
              Complex.exp (Complex.I * (π : ℂ) * (2 * (k : ℂ) + 1) / (n : ℂ)))) ^ (2 ^ j))
      (∏' m : ℕ, (1 + x ^ n / ((m : ℂ) + 1) ^ n)⁻¹) := by
  refine hasProd_gamma_ratio_multisection hn hx0 hx fun j ↦ ?_
  have h2j : (2 : ℂ) ^ j ≠ 0 := pow_ne_zero j two_ne_zero
  have hm := hx (2 ^ j - 1)
  rw [show ((2 ^ j - 1 : ℕ) : ℂ) + 1 = (2 : ℂ) ^ j by
    exact_mod_cast Nat.sub_add_cancel (Nat.pow_pos two_pos)] at hm
  rw [neg_div, heven.neg_pow, div_pow,
    show 1 + ((2 : ℂ) ^ j) ^ n / x ^ n =
      (((2 : ℂ) ^ j) ^ n / x ^ n) * (1 + x ^ n / ((2 : ℂ) ^ j) ^ n) by
      field_simp [pow_ne_zero n hx0, pow_ne_zero n h2j]; ring]
  exact mul_ne_zero (div_ne_zero (pow_ne_zero n h2j) (pow_ne_zero n hx0)) hm

private lemma gamma_neg_half_pair_div_gamma_pair {z : ℂ} (hz : z ≠ 0) (hz2 : z ^ 2 - 1 / 4 ≠ 0)
    (hcos : Complex.cos ((π : ℂ) * z) ≠ 0) (hsin : Complex.sin ((π : ℂ) * z) ≠ 0) :
    (Complex.Gamma (-(1 / 2 : ℂ) - z) * Complex.Gamma (-(1 / 2 : ℂ) + z)) /
      (Complex.Gamma (-z) * Complex.Gamma z) =
      z * Complex.tan ((π : ℂ) * z) / (z ^ 2 - 1 / 4) := by
  have hne : (1 / 4 : ℂ) - z ^ 2 ≠ 0 := fun h ↦ hz2 (by linear_combination -h)
  have hnum : (1 / 4 - z ^ 2) *
      (Complex.Gamma (-(1 / 2 : ℂ) - z) * Complex.Gamma (-(1 / 2 : ℂ) + z)) =
      (π : ℂ) / Complex.cos ((π : ℂ) * z) := by
    have h1 := Complex.Gamma_add_one (-(1 / 2 : ℂ) + z)
      (fun h ↦ hz2 (by linear_combination (1 / 2 + z) * h))
    have h2 := Complex.Gamma_add_one (-(1 / 2 : ℂ) - z)
      (fun h ↦ hz2 (by linear_combination (1 / 2 - z) * h))
    rw [show -(1 / 2 : ℂ) + z + 1 = 1 / 2 + z by ring] at h1
    rw [show -(1 / 2 : ℂ) - z + 1 = 1 / 2 - z by ring] at h2
    have hmul := congrArg₂ (· * ·) h1 h2
    rw [Complex.gamma_one_half_add_mul_gamma_one_half_sub z] at hmul; linear_combination -hmul
  have hden : -(z ^ 2) * (Complex.Gamma (-z) * Complex.Gamma z) =
      (π : ℂ) * z / Complex.sin ((π : ℂ) * z) := by
    have h1 := Complex.Gamma_add_one z hz
    have h2 := Complex.Gamma_add_one (-z) (neg_ne_zero.mpr hz)
    rw [add_comm z 1] at h1; rw [show -z + 1 = 1 - z by ring] at h2
    have hmul := congrArg₂ (· * ·) h1 h2
    rw [Complex.gamma_one_add_mul_gamma_one_sub hz] at hmul; linear_combination -hmul
  have hGnum : Complex.Gamma (-(1 / 2 : ℂ) - z) * Complex.Gamma (-(1 / 2 : ℂ) + z) =
      (π : ℂ) / ((1 / 4 - z ^ 2) * Complex.cos ((π : ℂ) * z)) := by
    rw [eq_div_iff (mul_ne_zero hne hcos)]
    have h := congrArg (· * Complex.cos ((π : ℂ) * z)) hnum
    rw [div_mul_cancel₀ _ hcos] at h; linear_combination h
  have hGden : Complex.Gamma (-z) * Complex.Gamma z =
      -(π : ℂ) / (z * Complex.sin ((π : ℂ) * z)) := by
    rw [eq_div_iff (mul_ne_zero hz hsin)]
    have h := congrArg (· * Complex.sin ((π : ℂ) * z)) hden
    rw [div_mul_cancel₀ _ hsin] at h; apply mul_left_cancel₀ hz; linear_combination -h
  rw [hGnum, hGden, Complex.tan_eq_sin_div_cos]
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, hz, hz2, hne, hcos, hsin]
  rw [← div_neg]; congr 1; ring

private lemma sin_div_two_pow_ne_zero {a : ℂ} (ha : Complex.sin a ≠ 0) :
    ∀ j : ℕ, Complex.sin (a / (2 : ℂ) ^ j) ≠ 0
  | 0 => by simpa using ha
  | j + 1 => fun h0 ↦ sin_div_two_pow_ne_zero ha j <| by
      rw [show a / (2 : ℂ) ^ j = 2 * (a / (2 : ℂ) ^ (j + 1)) by rw [pow_succ]; ring,
        Complex.sin_two_mul, h0, mul_zero, zero_mul]

private lemma cos_div_two_pow_succ_ne_zero {a : ℂ} (ha : Complex.sin a ≠ 0) (j : ℕ) :
    Complex.cos (a / (2 : ℂ) ^ (j + 1)) ≠ 0 := fun h0 ↦
  sin_div_two_pow_ne_zero ha j <| by
    rw [show a / (2 : ℂ) ^ j = 2 * (a / (2 : ℂ) ^ (j + 1)) by rw [pow_succ]; ring,
      Complex.sin_two_mul, h0, mul_zero]

private lemma one_add_I_mul_div_pi_sq_ne_zero {a : ℂ} (ha : Complex.sin a ≠ 0) (m : ℕ) :
    1 + (Complex.I * a / (π : ℂ)) ^ 2 / ((m : ℂ) + 1) ^ 2 ≠ 0 := by
  intro h0
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hm : (m : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero m
  have hsq : a ^ 2 = (((m + 1 : ℕ) : ℂ) * (π : ℂ)) ^ 2 := by
    have hmul := congrArg (· * (((m : ℂ) + 1) ^ 2 * (π : ℂ) ^ 2)) h0
    rw [zero_mul, show (1 + (Complex.I * a / (π : ℂ)) ^ 2 / ((m : ℂ) + 1) ^ 2) *
        (((m : ℂ) + 1) ^ 2 * (π : ℂ) ^ 2) = ((m : ℂ) + 1) ^ 2 * (π : ℂ) ^ 2 - a ^ 2 by
      rw [div_pow, mul_pow, Complex.I_sq]; field_simp [hpi, hm]; ring] at hmul
    push_cast; linear_combination -hmul
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl
  · exact ha (Complex.sin_nat_mul_pi (m + 1))
  · exact ha (by rw [Complex.sin_neg, Complex.sin_nat_mul_pi, neg_zero])

private lemma div_pi_two_pow_sq_sub_quarter_ne_zero {a : ℂ} (ha : Complex.sin a ≠ 0) (j : ℕ) :
    (a / ((π : ℂ) * (2 : ℂ) ^ (j + 1))) ^ 2 - 1 / 4 ≠ 0 := by
  intro h0
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2j : (2 : ℂ) ^ j ≠ 0 := pow_ne_zero j two_ne_zero
  have h1 := one_add_I_mul_div_pi_sq_ne_zero ha (2 ^ j - 1)
  rw [show ((2 ^ j - 1 : ℕ) : ℂ) + 1 = (2 : ℂ) ^ j by
    exact_mod_cast Nat.sub_add_cancel (Nat.pow_pos two_pos)] at h1
  apply h1
  have ha_sq : a ^ 2 = (1 / 4 : ℂ) * ((π : ℂ) * (2 : ℂ) ^ (j + 1)) ^ 2 := by
    have hmul := congrArg (· * ((π : ℂ) * (2 : ℂ) ^ (j + 1)) ^ 2) h0
    rw [zero_mul, sub_mul, div_pow,
      div_mul_cancel₀ _ (pow_ne_zero 2 (mul_ne_zero hpi (pow_ne_zero (j + 1) two_ne_zero)))] at hmul
    linear_combination hmul
  rw [div_pow, mul_pow, Complex.I_sq, ha_sq, pow_succ]; field_simp [hpi, h2j]; ring

private lemma gamma_symm_factor_eq_tan_div {a : ℂ} (ha : Complex.sin a ≠ 0) (j : ℕ) :
    let z : ℂ := a / ((π : ℂ) * (2 : ℂ) ^ (j + 1))
    ((z ^ 2 - 1 / 4) / ((π : ℂ) * z ^ 2)) *
      ((Complex.Gamma (-(1 / 2 : ℂ) - z) * Complex.Gamma (-(1 / 2 : ℂ) + z)) /
        (Complex.Gamma (-z) * Complex.Gamma z)) =
      Complex.tan (a / (2 : ℂ) ^ (j + 1)) / (a / (2 : ℂ) ^ (j + 1)) := by
  intro z
  have ha0 : a ≠ 0 := fun h ↦ ha (by simp [h])
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2j1 : (2 : ℂ) ^ (j + 1) ≠ 0 := pow_ne_zero (j + 1) two_ne_zero
  have hz : z ≠ 0 := div_ne_zero ha0 (mul_ne_zero hpi h2j1)
  have hpiz : (π : ℂ) * z = a / (2 : ℂ) ^ (j + 1) := by dsimp only [z]; field_simp [hpi, h2j1]
  have hz2 := div_pi_two_pow_sq_sub_quarter_ne_zero ha j
  rw [gamma_neg_half_pair_div_gamma_pair hz hz2
      (hpiz ▸ cos_div_two_pow_succ_ne_zero ha j) (hpiz ▸ sin_div_two_pow_ne_zero ha (j + 1)),
    ← hpiz, div_mul_div_comm, mul_comm (z ^ 2 - 1 / 4), mul_div_mul_right _ _ hz2, sq,
    mul_left_comm (π : ℂ), mul_div_mul_left _ _ hz]

private lemma tan_div_mul_tan_div_eq {x : ℂ} (hx0 : x ≠ 0) (j : ℕ) :
    (Complex.tan ((1 + Complex.I) * x / (2 : ℂ) ^ (j + 1)) /
        ((1 + Complex.I) * x / (2 : ℂ) ^ (j + 1))) *
      (Complex.tan ((1 - Complex.I) * x / (2 : ℂ) ^ (j + 1)) /
        ((1 - Complex.I) * x / (2 : ℂ) ^ (j + 1))) =
      ((2 : ℂ) ^ (2 * (j + 1)) / (2 * x ^ 2)) *
        Complex.tan ((1 + Complex.I) * x / (2 : ℂ) ^ (j + 1)) *
        Complex.tan ((1 - Complex.I) * x / (2 : ℂ) ^ (j + 1)) := by
  have h12 : (1 + Complex.I) * x * ((1 - Complex.I) * x) = 2 * x ^ 2 := by
    linear_combination -x ^ 2 * Complex.I_sq
  rw [div_mul_div_comm, div_mul_div_comm, h12,
    show (2 : ℂ) ^ (2 * (j + 1)) = (2 : ℂ) ^ (j + 1) * (2 : ℂ) ^ (j + 1) by
      rw [two_mul, pow_add]]
  field_simp [hx0, pow_ne_zero (j + 1) two_ne_zero]

/-- Section 8.3 (`main.tex:1388`): simplification of the `n = 2` Gamma factor in `\eqref{Ls2}` at
`x = i a / π` to `tan (a / 2^(j+1)) / (a / 2^(j+1))`. -/
theorem gamma_ratio_factor_two_eq_tan_div {a : ℂ} (ha : Complex.sin a ≠ 0) (j : ℕ) :
    let x : ℂ := Complex.I * a / (π : ℂ)
    ((1 + (-((2 : ℂ) ^ j) / x) ^ 2) / ((π : ℂ) ^ (((2 : ℕ) : ℂ) / 2))) *
        ∏ k ∈ Finset.Icc (1 : ℕ) 2,
          Complex.Gamma (-(1 / 2 : ℂ) - (x / (2 : ℂ) ^ (j + 1)) *
            Complex.exp (Complex.I * (π : ℂ) * (2 * (k : ℂ) + 1) / ((2 : ℕ) : ℂ))) /
          Complex.Gamma (-(x / (2 : ℂ) ^ (j + 1)) *
            Complex.exp (Complex.I * (π : ℂ) * (2 * (k : ℂ) + 1) / ((2 : ℕ) : ℂ))) =
      Complex.tan (a / (2 : ℂ) ^ (j + 1)) / (a / (2 : ℂ) ^ (j + 1)) := by
  intro x
  have ha0 : a ≠ 0 := fun h ↦ ha (by simp [h])
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  let z : ℂ := a / ((π : ℂ) * (2 : ℂ) ^ (j + 1))
  have he1 : Complex.exp (Complex.I * (π : ℂ) * (2 * (1 : ℂ) + 1) / (2 : ℂ)) = -Complex.I := by
    rw [show Complex.I * (π : ℂ) * (2 * (1 : ℂ) + 1) / (2 : ℂ) =
        (π : ℂ) * Complex.I + (π : ℂ) / 2 * Complex.I by ring,
      Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]; ring
  have he2 : Complex.exp (Complex.I * (π : ℂ) * (2 * (2 : ℂ) + 1) / (2 : ℂ)) = Complex.I := by
    rw [show Complex.I * (π : ℂ) * (2 * (2 : ℂ) + 1) / (2 : ℂ) =
        2 * (π : ℂ) * Complex.I + (π : ℂ) / 2 * Complex.I by ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, Complex.exp_pi_div_two_mul_I, one_mul]
  have hx1 : (x / (2 : ℂ) ^ (j + 1)) * (-Complex.I) = z := by
    dsimp only [x, z]
    have hI : Complex.I * (-Complex.I) = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
    calc (Complex.I * a / (π : ℂ) / (2 : ℂ) ^ (j + 1)) * (-Complex.I)
        = (Complex.I * (-Complex.I)) * a / ((π : ℂ) * (2 : ℂ) ^ (j + 1)) := by ring
      _ = z := by rw [hI, one_mul]
  have hx2 : (x / (2 : ℂ) ^ (j + 1)) * Complex.I = -z := by
    rw [show (x / (2 : ℂ) ^ (j + 1)) * Complex.I = -((x / (2 : ℂ) ^ (j + 1)) * (-Complex.I)) by
      ring, hx1]
  have hpre : (1 + (-((2 : ℂ) ^ j) / x) ^ 2) / (π : ℂ) ^ (((2 : ℕ) : ℂ) / 2) =
      (z ^ 2 - 1 / 4) / ((π : ℂ) * z ^ 2) := by
    rw [show (((2 : ℕ) : ℂ) / 2) = 1 by norm_num, Complex.cpow_one]
    dsimp only [x, z]
    rw [neg_div, neg_sq, div_pow, div_pow, mul_pow, Complex.I_sq, pow_succ]
    field_simp [ha0, hpi, pow_ne_zero j two_ne_zero]; ring
  rw [hpre, show Finset.Icc (1 : ℕ) 2 = {1, 2} by decide, Finset.prod_pair (by decide)]
  simp only [Nat.cast_one, Nat.cast_ofNat, he1, he2, neg_mul, hx1, hx2, sub_neg_eq_add, neg_neg]
  rw [div_mul_div_comm]
  exact gamma_symm_factor_eq_tan_div ha j

/-- Section 8.3 (`main.tex:1388`): recovering `\eqref{eq:tan}` (`main.tex:75`) directly as the
`n = 2` specialization of `\eqref{Ls2}` at `x = i a / π`. -/
theorem hasProd_tan_div_two_pow_of_Ls2 {a : ℂ} (ha : Complex.sin a ≠ 0) :
    HasProd
      (fun j : ℕ ↦ (Complex.tan (a / (2 : ℂ) ^ (j + 1)) / (a / (2 : ℂ) ^ (j + 1))) ^ (2 ^ j))
      (a / Complex.sin a) := by
  let x : ℂ := Complex.I * a / (π : ℂ)
  have ha0 : a ≠ 0 := fun h ↦ ha (by simp [h])
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hx0 : x ≠ 0 := div_ne_zero (mul_ne_zero Complex.I_ne_zero ha0) hpi
  have hLs2 := hasProd_gamma_ratio_multisection_even (n := 2) le_rfl (by decide) hx0
    (one_add_I_mul_div_pi_sq_ne_zero ha)
  have hsinh : HasProd (fun m : ℕ ↦ 1 + x ^ 2 / ((m : ℂ) + 1) ^ 2) (Complex.sin a / a) := by
    have hs := Complex.hasProd_one_add_sq_div_eq_sinh_div hx0
    rw [show (π : ℂ) * x = a * Complex.I by dsimp only [x]; field_simp [hpi],
      Complex.sinh_mul_I, mul_div_mul_right _ _ Complex.I_ne_zero] at hs
    exact hs
  have hrhs : (∏' m : ℕ, (1 + x ^ 2 / ((m : ℂ) + 1) ^ 2)⁻¹) = a / Complex.sin a := by
    have hinv := complex_hasProd_inv_of_ne_zero (div_ne_zero ha ha0) hsinh
    rw [inv_div] at hinv; exact hinv.tprod_eq
  rw [hrhs] at hLs2
  exact hLs2.congr_fun fun j ↦ by rw [gamma_ratio_factor_two_eq_tan_div ha j]

/-- Trigonometric-hyperbolic factorization identity used in Section 8.3 `\eqref{Ls5d}`
(`main.tex:1392`): `2 sin((1+i) x) sin((1-i) x) = 2 cosh²(x) - 1 - cos(2 x)`. -/
theorem two_mul_sin_one_add_I_mul_sin_one_sub_I (x : ℂ) :
    2 * Complex.sin ((1 + Complex.I) * x) * Complex.sin ((1 - Complex.I) * x) =
      2 * Complex.cosh x ^ 2 - 1 - Complex.cos (2 * x) := by
  have hprod : 2 * Complex.sin ((1 + Complex.I) * x) * Complex.sin ((1 - Complex.I) * x) =
      Complex.cos (((1 + Complex.I) * x) - ((1 - Complex.I) * x)) -
        Complex.cos (((1 + Complex.I) * x) + ((1 - Complex.I) * x)) := by
    rw [Complex.cos_sub, Complex.cos_add]; ring
  rw [hprod, show (1 + Complex.I) * x - (1 - Complex.I) * x = (2 * x) * Complex.I by ring,
    show (1 + Complex.I) * x + (1 - Complex.I) * x = 2 * x by ring,
    Complex.cos_mul_I, Complex.cosh_two_mul]
  linear_combination -Complex.cosh_sq_sub_sinh_sq x

private lemma exp_pi_div_four_I :
    Complex.exp ((π : ℂ) / 4 * Complex.I) = (1 + Complex.I) / (Real.sqrt 2 : ℂ) := by
  rw [Complex.exp_mul_I, show (π : ℂ) / 4 = (((π / 4 : ℝ) : ℂ)) by push_cast; rfl,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hsq : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr two_pos)
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt two_pos.le]; norm_num
  push_cast; field_simp [hsq]; linear_combination (1 + Complex.I) * hsq2

/-- Section 8.3 (`main.tex:1388–1394`): simplification of the `n = 4` Gamma factor in `\eqref{Ls2}`
at `X = √2 x / π` to `(2^(2(j+1)) / (2 x²)) tan((1+i)x / 2^(j+1)) tan((1-i)x / 2^(j+1))`. -/
theorem gamma_ratio_factor_four_eq_tan_mul_tan {x : ℂ}
    (hx : 2 * Complex.cosh x ^ 2 - 1 - Complex.cos (2 * x) ≠ 0) (j : ℕ) :
    let X : ℂ := (Real.sqrt 2 : ℂ) * x / (π : ℂ)
    ((1 + (-((2 : ℂ) ^ j) / X) ^ 4) / ((π : ℂ) ^ (((4 : ℕ) : ℂ) / 2))) *
        ∏ k ∈ Finset.Icc (1 : ℕ) 4,
          Complex.Gamma (-(1 / 2 : ℂ) - (X / (2 : ℂ) ^ (j + 1)) *
            Complex.exp (Complex.I * (π : ℂ) * (2 * (k : ℂ) + 1) / ((4 : ℕ) : ℂ))) /
          Complex.Gamma (-(X / (2 : ℂ) ^ (j + 1)) *
            Complex.exp (Complex.I * (π : ℂ) * (2 * (k : ℂ) + 1) / ((4 : ℕ) : ℂ))) =
      ((2 : ℂ) ^ (2 * (j + 1)) / (2 * x ^ 2)) *
        Complex.tan ((1 + Complex.I) * x / (2 : ℂ) ^ (j + 1)) *
        Complex.tan ((1 - Complex.I) * x / (2 : ℂ) ^ (j + 1)) := by
  intro X
  rw [← two_mul_sin_one_add_I_mul_sin_one_sub_I x] at hx
  have hsin1 : Complex.sin ((1 + Complex.I) * x) ≠ 0 := fun h ↦ hx (by simp [h])
  have hsin2 : Complex.sin ((1 - Complex.I) * x) ≠ 0 := fun h ↦ hx (by simp [h])
  have hx0 : x ≠ 0 := fun h ↦ hsin1 (by simp [h])
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2j : (2 : ℂ) ^ j ≠ 0 := pow_ne_zero j two_ne_zero
  have h2j1 : (2 : ℂ) ^ (j + 1) ≠ 0 := pow_ne_zero (j + 1) two_ne_zero
  have hsq : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr two_pos)
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt two_pos.le]; norm_num
  let z₁ : ℂ := (1 + Complex.I) * x / ((π : ℂ) * (2 : ℂ) ^ (j + 1))
  let z₂ : ℂ := (1 - Complex.I) * x / ((π : ℂ) * (2 : ℂ) ^ (j + 1))
  have he4 : Complex.exp (Complex.I * (π : ℂ) * (2 * (4 : ℂ) + 1) / (4 : ℂ)) =
      (1 + Complex.I) / (Real.sqrt 2 : ℂ) := by
    rw [show Complex.I * (π : ℂ) * (2 * (4 : ℂ) + 1) / (4 : ℂ) =
        2 * (π : ℂ) * Complex.I + (π : ℂ) / 4 * Complex.I by ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul, exp_pi_div_four_I]
  have he2 : Complex.exp (Complex.I * (π : ℂ) * (2 * (2 : ℂ) + 1) / (4 : ℂ)) =
      -((1 + Complex.I) / (Real.sqrt 2 : ℂ)) := by
    rw [show Complex.I * (π : ℂ) * (2 * (2 : ℂ) + 1) / (4 : ℂ) =
        (π : ℂ) * Complex.I + (π : ℂ) / 4 * Complex.I by ring,
      Complex.exp_add, Complex.exp_pi_mul_I, exp_pi_div_four_I, neg_one_mul]
  have he1 : Complex.exp (Complex.I * (π : ℂ) * (2 * (1 : ℂ) + 1) / (4 : ℂ)) =
      -((1 - Complex.I) / (Real.sqrt 2 : ℂ)) := by
    rw [show Complex.I * (π : ℂ) * (2 * (1 : ℂ) + 1) / (4 : ℂ) =
        (π : ℂ) / 2 * Complex.I + (π : ℂ) / 4 * Complex.I by ring,
      Complex.exp_add, Complex.exp_pi_div_two_mul_I, exp_pi_div_four_I]
    field_simp [hsq]; linear_combination Complex.I_sq
  have he3 : Complex.exp (Complex.I * (π : ℂ) * (2 * (3 : ℂ) + 1) / (4 : ℂ)) =
      (1 - Complex.I) / (Real.sqrt 2 : ℂ) := by
    rw [show Complex.I * (π : ℂ) * (2 * (3 : ℂ) + 1) / (4 : ℂ) =
        (π : ℂ) * Complex.I + (Complex.I * (π : ℂ) * (2 * (1 : ℂ) + 1) / (4 : ℂ)) by ring,
      Complex.exp_add, Complex.exp_pi_mul_I, he1]; ring
  have hX4 : (X / (2 : ℂ) ^ (j + 1)) * ((1 + Complex.I) / (Real.sqrt 2 : ℂ)) = z₁ := by
    dsimp only [X, z₁]; field_simp [hsq, hpi, h2j1]
  have hX3 : (X / (2 : ℂ) ^ (j + 1)) * ((1 - Complex.I) / (Real.sqrt 2 : ℂ)) = z₂ := by
    dsimp only [X, z₂]; field_simp [hsq, hpi, h2j1]
  have hpre : (1 + (-((2 : ℂ) ^ j) / X) ^ 4) / (π : ℂ) ^ (((4 : ℕ) : ℂ) / 2) =
      ((z₁ ^ 2 - 1 / 4) / ((π : ℂ) * z₁ ^ 2)) * ((z₂ ^ 2 - 1 / 4) / ((π : ℂ) * z₂ ^ 2)) := by
    have hX0 : X ≠ 0 := div_ne_zero (mul_ne_zero hsq hx0) hpi
    have hz1_sq : z₁ ^ 2 = 2 * Complex.I * x ^ 2 / ((π : ℂ) * (2 : ℂ) ^ (j + 1)) ^ 2 := by
      dsimp only [z₁]; rw [div_pow, mul_pow,
        show (1 + Complex.I) ^ 2 = 2 * Complex.I by linear_combination Complex.I_sq]
    have hz2_sq : z₂ ^ 2 = -z₁ ^ 2 := by
      rw [hz1_sq]; dsimp only [z₂]; rw [div_pow, mul_pow,
        show (1 - Complex.I) ^ 2 = -2 * Complex.I by linear_combination Complex.I_sq]; ring
    have hz1_four : (z₁ ^ 2) ^ 2 = -(X / (2 : ℂ) ^ (j + 1)) ^ 4 := by
      rw [hz1_sq]; dsimp only [X]
      rw [div_div, div_pow, div_pow, mul_pow, mul_pow, mul_pow, mul_pow,
        show (Real.sqrt 2 : ℂ) * x = (Real.sqrt 2 : ℂ) * x from rfl, mul_pow,
        show (Real.sqrt 2 : ℂ) ^ 4 = ((Real.sqrt 2 : ℂ) ^ 2) ^ 2 by ring, hsq2, Complex.I_sq]
      ring
    rw [show (((4 : ℕ) : ℂ) / 2) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast,
      div_mul_div_comm, hz2_sq,
      show (z₁ ^ 2 - 1 / 4) * (-z₁ ^ 2 - 1 / 4) = 1 / 16 - (z₁ ^ 2) ^ 2 by ring,
      show (π : ℂ) * z₁ ^ 2 * ((π : ℂ) * -z₁ ^ 2) = (π : ℂ) ^ 2 * -(z₁ ^ 2) ^ 2 by ring,
      hz1_four, sub_neg_eq_add, neg_neg, pow_succ]
    field_simp [hpi, hX0, h2j]; ring
  rw [hpre, show Finset.Icc (1 : ℕ) 4 = {1, 2, 3, 4} by decide, Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  simp only [Nat.cast_one, Nat.cast_ofNat, he1, he2, he3, he4, neg_mul, mul_neg, hX4, hX3,
    sub_neg_eq_add, neg_neg]
  calc (((z₁ ^ 2 - 1 / 4) / ((π : ℂ) * z₁ ^ 2)) * ((z₂ ^ 2 - 1 / 4) / ((π : ℂ) * z₂ ^ 2))) *
        ((Complex.Gamma (-(1 / 2 : ℂ) + z₂) / Complex.Gamma z₂) *
          ((Complex.Gamma (-(1 / 2 : ℂ) + z₁) / Complex.Gamma z₁) *
            ((Complex.Gamma (-(1 / 2 : ℂ) - z₂) / Complex.Gamma (-z₂)) *
              (Complex.Gamma (-(1 / 2 : ℂ) - z₁) / Complex.Gamma (-z₁)))))
      = (((z₁ ^ 2 - 1 / 4) / ((π : ℂ) * z₁ ^ 2)) *
          ((Complex.Gamma (-(1 / 2 : ℂ) - z₁) * Complex.Gamma (-(1 / 2 : ℂ) + z₁)) /
            (Complex.Gamma (-z₁) * Complex.Gamma z₁))) *
        (((z₂ ^ 2 - 1 / 4) / ((π : ℂ) * z₂ ^ 2)) *
          ((Complex.Gamma (-(1 / 2 : ℂ) - z₂) * Complex.Gamma (-(1 / 2 : ℂ) + z₂)) /
            (Complex.Gamma (-z₂) * Complex.Gamma z₂))) := by ring
    _ = (Complex.tan ((1 + Complex.I) * x / (2 : ℂ) ^ (j + 1)) /
            ((1 + Complex.I) * x / (2 : ℂ) ^ (j + 1))) *
          (Complex.tan ((1 - Complex.I) * x / (2 : ℂ) ^ (j + 1)) /
            ((1 - Complex.I) * x / (2 : ℂ) ^ (j + 1))) := by
        rw [gamma_symm_factor_eq_tan_div hsin1 j, gamma_symm_factor_eq_tan_div hsin2 j]
    _ = _ := tan_div_mul_tan_div_eq hx0 j

/-- Section 8.3, `\eqref{Ls5d}` (`main.tex:1390–1394`): the `n = 4` specialization of `\eqref{Ls2}`,
yielding
`∏_{j ≥ 1} ((2^(2j) / (2 x²)) tan((1+i)x / 2^j) tan((1-i)x / 2^j))^(2^j) =
  16 x⁴ / (2 cosh²(x) - 1 - cos(2 x))²`. -/
theorem hasProd_tan_one_add_I_mul_tan_one_sub_I {x : ℂ}
    (hx : 2 * Complex.cosh x ^ 2 - 1 - Complex.cos (2 * x) ≠ 0) :
    HasProd
      (fun j : ℕ ↦
        (((2 : ℂ) ^ (2 * (j + 1)) / (2 * x ^ 2)) *
          Complex.tan ((1 + Complex.I) * x / (2 : ℂ) ^ (j + 1)) *
          Complex.tan ((1 - Complex.I) * x / (2 : ℂ) ^ (j + 1))) ^ (2 ^ (j + 1)))
      (16 * x ^ 4 / (2 * Complex.cosh x ^ 2 - 1 - Complex.cos (2 * x)) ^ 2) := by
  have hfac := two_mul_sin_one_add_I_mul_sin_one_sub_I x
  have hx' : 2 * Complex.sin ((1 + Complex.I) * x) * Complex.sin ((1 - Complex.I) * x) ≠ 0 :=
    hfac.symm ▸ hx
  have hsin1 : Complex.sin ((1 + Complex.I) * x) ≠ 0 := fun h ↦ hx' (by simp [h])
  have hsin2 : Complex.sin ((1 - Complex.I) * x) ≠ 0 := fun h ↦ hx' (by simp [h])
  have hx0 : x ≠ 0 := fun h ↦ hsin1 (by simp [h])
  have hmul := (hasProd_tan_div_two_pow_of_Ls2 hsin1).mul (hasProd_tan_div_two_pow_of_Ls2 hsin2)
  rw [show (((1 + Complex.I) * x / Complex.sin ((1 + Complex.I) * x)) *
      ((1 - Complex.I) * x / Complex.sin ((1 - Complex.I) * x))) =
      4 * x ^ 2 / (2 * Complex.cosh x ^ 2 - 1 - Complex.cos (2 * x)) by
    rw [div_mul_div_comm, show (1 + Complex.I) * x * ((1 - Complex.I) * x) = 2 * x ^ 2 by
      linear_combination -x ^ 2 * Complex.I_sq, ← hfac]; field_simp [hsin1, hsin2]; ring] at hmul
  have hunsquared := hmul.congr_fun fun j ↦ by rw [← mul_pow, tan_div_mul_tan_div_eq hx0 j]
  have hsq := hunsquared.mul hunsquared
  rw [show (4 * x ^ 2 / (2 * Complex.cosh x ^ 2 - 1 - Complex.cos (2 * x))) *
      (4 * x ^ 2 / (2 * Complex.cosh x ^ 2 - 1 - Complex.cos (2 * x))) =
      16 * x ^ 4 / (2 * Complex.cosh x ^ 2 - 1 - Complex.cos (2 * x)) ^ 2 by
    rw [div_mul_div_comm, ← sq, ← sq]; congr 1; ring] at hsq
  exact hsq.congr_fun fun j ↦ by
    rw [← pow_add, show 2 ^ j + 2 ^ j = 2 ^ (j + 1) by rw [pow_succ]; ring]

end RationalPowerProducts

end Papers.arxiv_2305_17585
