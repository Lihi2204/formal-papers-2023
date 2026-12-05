module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Reynolds, "A note on a generalized
   double series", arXiv:2309.03342 (v1), https://arxiv.org/abs/2309.03342. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.SlitLerchTranscendent
public import Mathlib.MeasureTheory.Integral.CircleIntegral

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Generalized Secant Sum and Hurwitz–Lerch Contour Integrals

Formalizes Hobson's generalized finite secant telescoping sum, Cauchy's contour integral
representation of $y^k / \Gamma(k + 1)$, the Hurwitz–Lerch secant and cosine-secant contour
integral identities on `circleIntegral`, the four constituent contour integrals of the double
series identity, and the contour-integral proof of the main Hurwitz–Lerch double finite sum for
natural exponent $k \in \mathbb{N}$ and $\mathrm{Im}(m) > 0$.

## Main declarations

* Hobson's generalized finite secant sum:
  `Papers.arxiv_2309_03342.hobson_secant_step`,
  `Papers.arxiv_2309_03342.hobson_secant_sum`.
* Section 1 contour identities:
  `Papers.arxiv_2309_03342.contour_secant_sum`,
  `Papers.arxiv_2309_03342.contour_secant_sum_cpow`,
  `Papers.arxiv_2309_03342.cauchy_gamma_contour`.
* Section 3 Hurwitz–Lerch contour integral representations:
  `Papers.arxiv_2309_03342.contour_lerch_sec`,
  `Papers.arxiv_2309_03342.contour_cos_pair`,
  `Papers.arxiv_2309_03342.contour_lerch_cos_sec`,
  `Papers.arxiv_2309_03342.contour_lhs_first`,
  `Papers.arxiv_2309_03342.contour_lhs_second`,
  `Papers.arxiv_2309_03342.contour_rhs_first`,
  `Papers.arxiv_2309_03342.contour_rhs_second`.
* Contour-assembly derivation of the Hurwitz–Lerch double sum:
  `Papers.arxiv_2309_03342.lerchZeta_double_sum_of_contour`.

## Source correspondence

`amsproc-template.tex` (`arXiv:2309.03342v1`):
* Section 1: Hobson finite secant telescoping sum (`amsproc-template.tex:110-120`),
  `\label{eq:contour}` (`amsproc-template.tex:112-120`),
  `\label{intro:cauchy}` (`amsproc-template.tex:139-141`).
* Section 3: `\label{gen_sec}` (`amsproc-template.tex:170-178`), unlabelled cosine contour pair
  (`amsproc-template.tex:186-190`), `\label{gen_cos_sec}` (`amsproc-template.tex:194-203`),
  `\label{lsfc}` (`amsproc-template.tex:216-223`), `\label{lssc}` (`amsproc-template.tex:229-241`),
  `\label{rsfc}` (`amsproc-template.tex:247-253`), `\label{rssc}` (`amsproc-template.tex:259-265`).
* Section 4 contour proof (`\label{eq:theorem}`, `amsproc-template.tex:275-292`).

## Formalization Notes

In `amsproc-template.tex:173-175` (`\label{gen_sec}`, `arXiv:2309.03342v1`), the two intermediate
series expressions omit the prefactor $-2 i$ explicitly specified in the derivation prose on
line 167 and retained in the first and fourth expressions of `\label{gen_sec}`; `contour_lerch_sec`
includes $-2 i$ on the two middle expressions so all four members of the equality chain agree. In
`amsproc-template.tex:230-232`, the printed display places $\sum_{j=1}^z$ after
the $j$-dependent factors $(-1)^{j+z+1}$ and $\exp(i m ((2 z + 1)^p - 2 j (2 z + 1)^{p-1}))$,
leaving $j$ unbound outside the inner sum; following the derivation prose on line 227 and
`\label{eq:theorem}` on line 280, `contour_lhs_second` places $\sum_{j=1}^z$ before those
$j$-dependent factors.
-/

public section

namespace Papers.arxiv_2309_03342

open Complex Filter MeasureTheory Set
open scoped Nat Real Topology

/-! ### 1. Hobson's Generalized Finite Secant Sum -/

private lemma two_mul_cos_mul_cos (a b : ℂ) :
    2 * Complex.cos a * Complex.cos b = Complex.cos (a + b) + Complex.cos (a - b) := by
  rw [Complex.cos_add, Complex.cos_sub]; ring

private lemma hobson_secant_num (z : ℕ) (u : ℂ) :
    ((1 : ℂ) + (-1 : ℂ) ^ (1 + z)) * Complex.cos u +
      (∑ j ∈ Finset.Icc 1 z,
        2 * (-1 : ℂ) ^ (1 + j + z) * Complex.cos (2 * (j : ℂ) * u) * Complex.cos u) =
      Complex.cos u - Complex.cos ((2 * (z : ℂ) + 1) * u) := by
  induction z with
  | zero => simp
  | succ z ih =>
    have hsplit : Finset.Icc 1 (z + 1) = insert (z + 1) (Finset.Icc 1 z) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hsum :
        (∑ j ∈ Finset.Icc 1 z,
            2 * (-1 : ℂ) ^ (1 + j + (z + 1)) * Complex.cos (2 * (j : ℂ) * u) * Complex.cos u) =
          -(∑ j ∈ Finset.Icc 1 z,
            2 * (-1 : ℂ) ^ (1 + j + z) * Complex.cos (2 * (j : ℂ) * u) * Complex.cos u) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show 1 + j + (z + 1) = (1 + j + z) + 1 by omega, pow_succ]; ring
    have htop : (-1 : ℂ) ^ (1 + (z + 1) + (z + 1)) = -1 := by
      rw [show 1 + (z + 1) + (z + 1) = 2 * (z + 1) + 1 by omega, pow_succ, pow_mul, neg_one_sq,
        one_pow, one_mul]
    have hpar : ((1 : ℂ) + (-1 : ℂ) ^ (1 + (z + 1))) = 2 - ((1 : ℂ) + (-1 : ℂ) ^ (1 + z)) := by
      rw [show 1 + (z + 1) = (1 + z) + 1 by omega, pow_succ]; ring
    have hprod := two_mul_cos_mul_cos (2 * ((z + 1 : ℕ) : ℂ) * u) u
    rw [show 2 * ((z + 1 : ℕ) : ℂ) * u + u = (2 * ((z + 1 : ℕ) : ℂ) + 1) * u by push_cast; ring,
      show 2 * ((z + 1 : ℕ) : ℂ) * u - u = (2 * (z : ℂ) + 1) * u by push_cast; ring] at hprod
    rw [hsum, htop, hpar]
    linear_combination -ih - hprod

/-- Single-step algebraic identity underlying Hobson's generalized finite secant sum: for every
$z \in \mathbb{N}$ and $u \in \mathbb{C}$ with $\cos u \ne 0$ and $\cos((2 z + 1) u) \ne 0$,
$$\bigl(1 + (-1)^{1+z}\bigr)\sec((2 z + 1) u)
  + \sum_{j=1}^z 2 (-1)^{1+j+z} \cos(2 j u)\sec((2 z + 1) u)
  = \sec((2 z + 1) u) - \sec u.$$ -/
theorem hobson_secant_step (z : ℕ) {u : ℂ} (hu : Complex.cos u ≠ 0)
    (hzu : Complex.cos ((2 * (z : ℂ) + 1) * u) ≠ 0) :
    ((1 : ℂ) + (-1 : ℂ) ^ (1 + z)) * (Complex.cos ((2 * (z : ℂ) + 1) * u))⁻¹ +
      (∑ j ∈ Finset.Icc 1 z, 2 * (-1 : ℂ) ^ (1 + j + z) * Complex.cos (2 * (j : ℂ) * u) *
        (Complex.cos ((2 * (z : ℂ) + 1) * u))⁻¹) =
      (Complex.cos ((2 * (z : ℂ) + 1) * u))⁻¹ - (Complex.cos u)⁻¹ := by
  have hnum := hobson_secant_num z u
  rw [← Finset.sum_mul, ← add_mul] at hnum ⊢
  rw [eq_sub_iff_add_eq]
  refine mul_right_cancel₀ hu ?_
  rw [add_mul, inv_mul_cancel₀ hu, mul_right_comm, hnum]
  field_simp [hzu]; ring

private lemma odd_nat_ne_zero (z : ℕ) : (2 * (z : ℂ) + 1) ≠ 0 := by
  exact_mod_cast (by positivity : (2 * (z : ℝ) + 1) ≠ 0)

/-- Hobson's generalized finite secant telescoping sum: for $\theta \in \mathbb{C}$ and
$n, z \in \mathbb{N}$ with $\cos(\theta / (2 z + 1)) \ne 0$ and
$\cos(\theta (2 z + 1)^p) \ne 0$ for all $p \le n$, summing the single-step secant identity
over $0 \le p \le n$ telescopes to $\sec(\theta (2 z + 1)^n) - \sec(\theta / (2 z + 1))$. -/
theorem hobson_secant_sum {θ : ℂ} (n z : ℕ)
    (h0 : Complex.cos (θ / (2 * z + 1)) ≠ 0)
    (hp : ∀ p ≤ n, Complex.cos (θ * (2 * z + 1) ^ p) ≠ 0) :
    (∑ p ∈ Finset.range (n + 1),
      (((1 : ℂ) + (-1 : ℂ) ^ (1 + z)) * (Complex.cos (θ * (2 * z + 1) ^ p))⁻¹ +
        ∑ j ∈ Finset.Icc 1 z, 2 * (-1 : ℂ) ^ (1 + j + z) *
          Complex.cos (2 * (j : ℂ) * θ * ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1))) *
          (Complex.cos (θ * (2 * z + 1) ^ p))⁻¹)) =
      (Complex.cos (θ * (2 * z + 1) ^ n))⁻¹ - (Complex.cos (θ / (2 * z + 1)))⁻¹ := by
  have hq : (2 * (z : ℂ) + 1) ≠ 0 := odd_nat_ne_zero z
  let f : ℕ → ℂ := fun p ↦ (Complex.cos (θ * ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1))))⁻¹
  have hterm : ∀ p ∈ Finset.range (n + 1),
      ((1 : ℂ) + (-1 : ℂ) ^ (1 + z)) * (Complex.cos (θ * (2 * z + 1) ^ p))⁻¹ +
        (∑ j ∈ Finset.Icc 1 z, 2 * (-1 : ℂ) ^ (1 + j + z) *
          Complex.cos (2 * (j : ℂ) * θ * ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1))) *
          (Complex.cos (θ * (2 * z + 1) ^ p))⁻¹) = f (p + 1) - f p := by
    intro p hp_mem
    have hple : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp_mem)
    have hmul : (2 * (z : ℂ) + 1) * (θ * ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1))) =
        θ * (2 * z + 1) ^ p := by
      rw [mul_left_comm, ← zpow_one_add₀ hq, show (1 : ℤ) + ((p : ℤ) - 1) = (p : ℤ) by ring,
        zpow_natCast]
    have hcos_prev : Complex.cos (θ * ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1))) ≠ 0 := by
      cases p with
      | zero => simpa [zpow_neg_one, div_eq_mul_inv] using h0
      | succ q => simpa [zpow_natCast] using hp q (by omega)
    have hstep := hobson_secant_step z hcos_prev (hmul ▸ hp p hple)
    rw [hmul] at hstep
    simpa only [f, mul_assoc, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, zpow_natCast]
      using hstep
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub f (n + 1)]
  simp only [f, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, zpow_natCast, Nat.cast_zero,
    zero_sub, zpow_neg_one, div_eq_mul_inv]

/-! ### 2. Sphere Geometric Series Bounds and Secant Expansion -/

private lemma im_add_pos_of_mem_sphere {c m w : ℂ} {r : ℝ} (hw : w ∈ Metric.sphere c r)
    (hrm : r < (m + c).im) : 0 < (m + w).im := by
  have hnorm : ‖w - c‖ = r := by simpa [dist_eq_norm] using hw
  have h1 : -r ≤ w.im - c.im := (abs_le.mp (hnorm ▸ abs_im_le_norm (w - c))).1
  linarith [add_im m c, add_im m w]

private lemma cos_ne_zero_of_im_pos {θ : ℂ} (hθ : 0 < θ.im) : Complex.cos θ ≠ 0 := by
  intro hcos
  have hexp : Complex.exp (2 * I * θ) + 1 = 2 * Complex.cos θ * Complex.exp (I * θ) := by
    rw [Complex.cos, mul_div_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0), add_mul, ← Complex.exp_add,
      ← Complex.exp_add, show θ * I + I * θ = 2 * I * θ by ring,
      show -θ * I + I * θ = 0 by ring, Complex.exp_zero]
  rw [hcos, mul_zero, zero_mul] at hexp
  have hn : ‖Complex.exp (2 * I * θ)‖ = 1 := by
    rw [eq_neg_of_add_eq_zero_left hexp, norm_neg, norm_one]
  rw [Complex.norm_exp, show (2 * I * θ).re = -2 * θ.im by simp [mul_assoc, mul_re]] at hn
  linarith [Real.exp_lt_one_iff.mpr (by linarith : -2 * θ.im < 0)]

private lemma hasSum_alternating_exp_eq_inv_two_cos {θ : ℂ} (hθ : 0 < θ.im) :
    HasSum (fun y : ℕ ↦ (-1 : ℂ) ^ y * Complex.exp (I * (2 * (y : ℂ) + 1) * θ))
      ((2 * Complex.cos θ)⁻¹) := by
  let q : ℂ := -Complex.exp (2 * I * θ)
  have hq_norm : ‖q‖ < 1 := by
    dsimp [q]
    rw [norm_neg, Complex.norm_exp, show (2 * I * θ).re = -2 * θ.im by simp [mul_assoc, mul_re]]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom := (hasSum_geometric_of_norm_lt_one hq_norm).mul_left (Complex.exp (I * θ))
  have hterm : (fun y : ℕ ↦ Complex.exp (I * θ) * q ^ y) =
      fun y : ℕ ↦ (-1 : ℂ) ^ y * Complex.exp (I * (2 * (y : ℂ) + 1) * θ) := by
    ext y; dsimp [q]
    rw [neg_eq_neg_one_mul, mul_pow, ← Complex.exp_nat_mul, mul_left_comm (Complex.exp (I * θ)),
      ← Complex.exp_add]
    congr 2; ring
  have hval : Complex.exp (I * θ) * (1 - q)⁻¹ = (2 * Complex.cos θ)⁻¹ := by
    have h1q : 1 - q = 2 * Complex.cos θ * Complex.exp (I * θ) := by
      dsimp [q]
      rw [sub_neg_eq_add, Complex.cos, mul_div_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0), add_mul,
        ← Complex.exp_add, ← Complex.exp_add, show θ * I + I * θ = 2 * I * θ by ring,
        show -θ * I + I * θ = 0 by ring, Complex.exp_zero, add_comm]
    rw [h1q, mul_inv, mul_left_comm, mul_inv_cancel₀ (Complex.exp_ne_zero _), mul_one]
  rwa [hterm, hval] at hgeom

private lemma circleIntegral_tsum_of_norm_bounded {F : ℕ → ℂ → ℂ} {u : ℕ → ℝ} {c : ℂ} {r : ℝ}
    (hr : 0 ≤ r) (hu : Summable u) (hcont : ∀ y, ContinuousOn (F y) (Metric.sphere c r))
    (hbound : ∀ y, ∀ w ∈ Metric.sphere c r, ‖F y w‖ ≤ u y) :
    (∑' y : ℕ, ∮ w in C(c, r), F y w) = ∮ w in C(c, r), ∑' y : ℕ, F y w := by
  have hsum_int : Summable (fun y : ℕ ↦ ∮ w in C(c, r), F y w) :=
    Summable.of_norm_bounded (hu.mul_left (2 * Real.pi * r)) fun y ↦
      circleIntegral.norm_integral_le_of_norm_le_const hr (hbound y)
  have hunif : TendstoUniformlyOn (fun N w ↦ ∑ y ∈ Finset.range N, F y w)
      (fun w ↦ ∑' y : ℕ, F y w) atTop (Metric.sphere c r) :=
    tendstoUniformlyOn_tsum_nat hu fun y w hw ↦ hbound y w hw
  have hcont_sum : ∀ N, ContinuousOn (fun w ↦ ∑ y ∈ Finset.range N, F y w) (Metric.sphere c r) := by
    intro N; induction N with
    | zero => simpa using continuousOn_const
    | succ N ih =>
      exact (ContinuousOn.add ih (hcont N)).congr fun _ _ ↦ by simp [Finset.sum_range_succ]
  have htend_rhs := hunif.tendsto_circleIntegral_of_continuousOn hr
    (Filter.Eventually.of_forall hcont_sum)
  have hfin (N : ℕ) : (∮ w in C(c, r), ∑ y ∈ Finset.range N, F y w) =
      ∑ y ∈ Finset.range N, ∮ w in C(c, r), F y w :=
    circleIntegral.integral_fun_sum fun y _ ↦ (hcont y).circleIntegrable hr
  simp_rw [hfin] at htend_rhs
  exact tendsto_nhds_unique hsum_int.hasSum.tendsto_sum_nat htend_rhs

private lemma circleIntegral_mul_alternating_exp {g : ℂ → ℂ} {m : ℂ} {b r : ℝ}
    (hb : 0 < b) (hr : 0 < r) (hrm : r < m.im) (hg : ContinuousOn g (Metric.sphere 0 r)) :
    ((∑' y : ℕ, ∮ w in C(0, r),
        g w * ((-1 : ℂ) ^ y * Complex.exp (I * (b : ℂ) * (2 * (y : ℂ) + 1) * (m + w)))) =
      ∮ w in C(0, r),
        ∑' y : ℕ, g w * ((-1 : ℂ) ^ y * Complex.exp (I * (b : ℂ) * (2 * (y : ℂ) + 1) * (m + w)))) ∧
    ((∮ w in C(0, r),
        ∑' y : ℕ, g w * ((-1 : ℂ) ^ y * Complex.exp (I * (b : ℂ) * (2 * (y : ℂ) + 1) * (m + w)))) =
      ∮ w in C(0, r), g w * (2 * Complex.cos ((b : ℂ) * (m + w)))⁻¹) := by
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ℂ) r).exists_bound_of_continuousOn hg
  let C₀ : ℝ := max M 0 * Real.exp (-b * (m.im - r))
  let q : ℝ := Real.exp (-2 * b * (m.im - r))
  have hq_lt : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hu : Summable (fun y : ℕ ↦ C₀ * q ^ y) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le hq_lt).mul_left C₀
  have hbound : ∀ y : ℕ, ∀ w ∈ Metric.sphere (0 : ℂ) r,
      ‖g w * ((-1 : ℂ) ^ y * Complex.exp (I * (b : ℂ) * (2 * (y : ℂ) + 1) * (m + w)))‖ ≤
        C₀ * q ^ y := by
    intro y w hw
    have him : m.im - r ≤ m.im + w.im := by
      have hw_norm : ‖w‖ = r := by simpa using hw
      linarith [(abs_le.mp (hw_norm ▸ abs_im_le_norm w)).1]
    have hexp_re : (I * (b : ℂ) * (2 * (y : ℂ) + 1) * (m + w)).re =
        -b * (2 * (y : ℝ) + 1) * (m + w).im := by
      rw [show I * (b : ℂ) * (2 * (y : ℂ) + 1) * (m + w) =
        I * (((b * (2 * (y : ℝ) + 1) : ℝ) : ℂ) * (m + w)) by push_cast; ring,
        I_mul_re, im_ofReal_mul]; ring
    have hexp_le : Real.exp (-b * (2 * (y : ℝ) + 1) * (m + w).im) ≤
        Real.exp (-b * (m.im - r)) * q ^ y := by
      dsimp [q]
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hmul_im : b * (2 * (y : ℝ) + 1) * (m.im - r) ≤
          b * (2 * (y : ℝ) + 1) * (m.im + w.im) :=
        mul_le_mul_of_nonneg_left him (by positivity)
      linarith
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_exp,
      hexp_re]
    exact (mul_le_mul (le_trans (hM w hw) (le_max_left M 0)) hexp_le (Real.exp_pos _).le
      (le_max_right M 0)).trans_eq (mul_assoc _ _ _).symm
  have hcont : ∀ y : ℕ, ContinuousOn
      (fun w ↦ g w * ((-1 : ℂ) ^ y * Complex.exp (I * (b : ℂ) * (2 * (y : ℂ) + 1) * (m + w))))
      (Metric.sphere 0 r) := fun y ↦
    ContinuousOn.mul hg (Continuous.continuousOn (by fun_prop))
  refine ⟨circleIntegral_tsum_of_norm_bounded hr.le hu hcont hbound,
    circleIntegral.integral_congr hr.le fun w hw ↦ ?_⟩
  have him : 0 < ((b : ℂ) * (m + w)).im := by
    rw [im_ofReal_mul]
    exact mul_pos hb (im_add_pos_of_mem_sphere hw (by simpa using hrm))
  have hser := (hasSum_alternating_exp_eq_inv_two_cos him).tsum_eq
  rw [tsum_mul_left, ← hser]
  congr 1
  exact tsum_congr fun y ↦ by congr 2; ring

/-! ### 3. Section 1 Contour Integrals -/

/-- Contour-integral secant telescoping identity on $C(0, r)$ for natural exponent
$k \in \mathbb{N}$ and $0 < r < \mathrm{Im}(m)$. -/
theorem contour_secant_sum (a : ℂ) {m : ℂ} {r : ℝ} (hr : 0 < r) (hrm : r < m.im) (k n z : ℕ) :
    (2 * Real.pi * I)⁻¹ *
      (∮ w in C(0, r), ∑ p ∈ Finset.range (n + 1), a ^ w * w ^ (-1 - (k : ℤ)) *
        (((1 : ℂ) + (-1 : ℂ) ^ (1 + z)) * (Complex.cos ((m + w) * (1 + 2 * z) ^ p))⁻¹ +
          ∑ j ∈ Finset.Icc 1 z, 2 * (-1 : ℂ) ^ (1 + j + z) *
            Complex.cos (2 * (j : ℂ) * (m + w) * ((1 + 2 * (z : ℂ)) ^ (-1 + (p : ℤ)))) *
            (Complex.cos ((m + w) * (1 + 2 * z) ^ p))⁻¹)) =
    (2 * Real.pi * I)⁻¹ *
      ∮ w in C(0, r), a ^ w * w ^ (-(k : ℤ) - 1) *
        ((Complex.cos ((m + w) * (2 * z + 1) ^ n))⁻¹ -
          (Complex.cos ((m + w) / (2 * z + 1)))⁻¹) := by
  congr 1
  refine circleIntegral.integral_congr hr.le fun w hw ↦ ?_
  have him : 0 < (m + w).im := im_add_pos_of_mem_sphere hw (by simpa using hrm)
  have h0 : Complex.cos ((m + w) / (2 * z + 1)) ≠ 0 := by
    refine cos_ne_zero_of_im_pos ?_
    rw [show (m + w) / (2 * (z : ℂ) + 1) = (((2 * (z : ℝ) + 1)⁻¹ : ℝ) : ℂ) * (m + w) by
      rw [div_eq_mul_inv, mul_comm]; push_cast; rfl, im_ofReal_mul]
    exact mul_pos (inv_pos.mpr (by positivity)) him
  have hp : ∀ p ≤ n, Complex.cos ((m + w) * (2 * z + 1) ^ p) ≠ 0 := fun p _ ↦ by
    refine cos_ne_zero_of_im_pos ?_
    rw [show (m + w) * (2 * (z : ℂ) + 1) ^ p = (((2 * (z : ℝ) + 1) ^ p : ℝ) : ℂ) * (m + w) by
      rw [mul_comm]; push_cast; rfl, im_ofReal_mul]
    exact mul_pos (by positivity) him
  rw [← Finset.mul_sum, show (-1 - (k : ℤ)) = (-(k : ℤ) - 1) by ring]
  congr 1
  refine (Finset.sum_congr rfl fun p _ ↦ ?_).trans (hobson_secant_sum n z h0 hp)
  rw [show (1 : ℂ) + 2 * z = 2 * z + 1 by ring, show (-1 : ℤ) + (p : ℤ) = (p : ℤ) - 1 by ring]

/-- Complex-exponent contour-integral secant telescoping identity on a slit-free circle
$C(i \eta, r)$ ($0 < r < \eta$, $\mathrm{Im}(m) \ge 0$) for arbitrary $a, k \in \mathbb{C}$. -/
theorem contour_secant_sum_cpow (a k : ℂ) {m : ℂ} {r η : ℝ} (hr : 0 < r) (hrη : r < η)
    (hm : 0 ≤ m.im) (n z : ℕ) :
    (2 * Real.pi * I)⁻¹ *
      (∮ w in C(I * η, r), ∑ p ∈ Finset.range (n + 1), a ^ w * w ^ (-1 - k) *
        (((1 : ℂ) + (-1 : ℂ) ^ (1 + z)) * (Complex.cos ((m + w) * (1 + 2 * z) ^ p))⁻¹ +
          ∑ j ∈ Finset.Icc 1 z, 2 * (-1 : ℂ) ^ (1 + j + z) *
            Complex.cos (2 * (j : ℂ) * (m + w) * ((1 + 2 * (z : ℂ)) ^ (-1 + (p : ℤ)))) *
            (Complex.cos ((m + w) * (1 + 2 * z) ^ p))⁻¹)) =
    (2 * Real.pi * I)⁻¹ *
      ∮ w in C(I * η, r), a ^ w * w ^ (-k - 1) *
        ((Complex.cos ((m + w) * (2 * z + 1) ^ n))⁻¹ -
          (Complex.cos ((m + w) / (2 * z + 1)))⁻¹) := by
  congr 1
  refine circleIntegral.integral_congr hr.le fun w hw ↦ ?_
  have him : 0 < (m + w).im := im_add_pos_of_mem_sphere hw
    (by simp only [add_im, mul_im, I_re, I_im, ofReal_re, ofReal_im]; linarith)
  have h0 : Complex.cos ((m + w) / (2 * z + 1)) ≠ 0 := by
    refine cos_ne_zero_of_im_pos ?_
    rw [show (m + w) / (2 * (z : ℂ) + 1) = (((2 * (z : ℝ) + 1)⁻¹ : ℝ) : ℂ) * (m + w) by
      rw [div_eq_mul_inv, mul_comm]; push_cast; rfl, im_ofReal_mul]
    exact mul_pos (inv_pos.mpr (by positivity)) him
  have hp : ∀ p ≤ n, Complex.cos ((m + w) * (2 * z + 1) ^ p) ≠ 0 := fun p _ ↦ by
    refine cos_ne_zero_of_im_pos ?_
    rw [show (m + w) * (2 * (z : ℂ) + 1) ^ p = (((2 * (z : ℝ) + 1) ^ p : ℝ) : ℂ) * (m + w) by
      rw [mul_comm]; push_cast; rfl, im_ofReal_mul]
    exact mul_pos (by positivity) him
  rw [← Finset.mul_sum, show -1 - k = -k - 1 by ring]
  congr 1
  refine (Finset.sum_congr rfl fun p _ ↦ ?_).trans (hobson_secant_sum n z h0 hp)
  rw [show (1 : ℂ) + 2 * z = 2 * z + 1 by ring, show (-1 : ℤ) + (p : ℤ) = (p : ℤ) - 1 by ring]

/-- Cauchy contour integral representation of $y^k / \Gamma(k + 1)$ on $C(0, r)$ for $r > 0$,
$y \in \mathbb{C}$, and $k \in \mathbb{N}$:
$$\frac{y^k}{\Gamma(k + 1)} = \frac{1}{2 \pi i} \oint_{C(0, r)} \frac{e^{w y}}{w^{k + 1}}\,dw.$$ -/
theorem cauchy_gamma_contour {r : ℝ} (hr : 0 < r) (y : ℂ) (k : ℕ) :
    y ^ k / Complex.Gamma ((k : ℂ) + 1) =
      (2 * Real.pi * I)⁻¹ * ∮ w in C(0, r), Complex.exp (w * y) / w ^ (k + 1) := by
  have hd : DifferentiableOn ℂ (fun w : ℂ ↦ Complex.exp (y * w)) (Metric.closedBall 0 r) :=
    (Differentiable.cexp (differentiable_id.const_mul y)).differentiableOn
  have hcauchy := hd.circleIntegral_one_div_sub_pow_smul k (Metric.mem_ball_self hr)
  rw [iteratedDeriv_cexp_const_mul k y] at hcauchy
  dsimp only at hcauchy
  rw [mul_zero, Complex.exp_zero, mul_one, smul_eq_mul] at hcauchy
  have hcongr : (∮ w in C(0, r), Complex.exp (w * y) / w ^ (k + 1)) =
      ∮ w in C(0, r), (1 / (w - 0) ^ (k + 1)) • Complex.exp (y * w) :=
    circleIntegral.integral_congr hr.le fun w _ ↦ by
      simp [sub_zero, smul_eq_mul, div_eq_mul_inv, mul_comm]
  have hpi : (2 * (Real.pi : ℂ) * I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  rw [hcongr, hcauchy, Complex.Gamma_nat_eq_factorial]
  field_simp [hpi, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]

/-! ### 4. Section 3 Hurwitz–Lerch Secant and Cosine-Secant Contour Integrals -/

private lemma continuousOn_cpow_mul_zpow_sphere {a : ℂ} {r : ℝ} (ha : a ≠ 0) (hr : 0 < r) (k : ℕ) :
    ContinuousOn (fun w : ℂ ↦ a ^ w * w ^ (-(k : ℤ) - 1)) (Metric.sphere 0 r) := by
  refine ContinuousOn.congr
    (ContinuousOn.mul
      ((by fun_prop : Continuous fun w : ℂ ↦ Complex.exp (Complex.log a * w)).continuousOn)
      ((continuousOn_pow (k + 1)).inv₀ fun w hw ↦ pow_ne_zero _ (by
        rintro rfl; exact hr.ne (by simpa using hw))))
    fun w _ ↦ ?_
  dsimp only [Pi.mul_apply, Pi.inv_apply]
  rw [Complex.cpow_def_of_ne_zero ha,
    show (-(k : ℤ) - 1) = -((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]

private lemma continuousOn_inv_cos_mul_sphere {m : ℂ} {b r : ℝ} (hb : 0 < b) (hrm : r < m.im) :
    ContinuousOn (fun w : ℂ ↦ (Complex.cos ((m + w) * (b : ℂ)))⁻¹) (Metric.sphere 0 r) := by
  refine (Continuous.continuousOn (by fun_prop)).inv₀ fun w hw ↦ cos_ne_zero_of_im_pos ?_
  rw [mul_comm, im_ofReal_mul]
  exact mul_pos hb (im_add_pos_of_mem_sphere hw (by simpa using hrm))

private lemma circleIntegrable_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ}
    {c : ℂ} {r : ℝ} (hf : ∀ i ∈ s, CircleIntegrable (f i) c r) :
    CircleIntegrable (fun w ↦ ∑ i ∈ s, f i w) c r :=
  (circleIntegrable_congr (f₁ := ∑ i ∈ s, f i) fun _ _ ↦ by simp).mp (CircleIntegrable.sum s hf)

/-- Four-part contour integral representation of the Hurwitz–Lerch transcendent in terms of the
secant kernel on $C(0, r)$ for $a \ne 0$, $b > 0$, $0 < r < \mathrm{Im}(m)$, and $k \in \mathbb{N}$
when $((b - i \log a) / (2 b)) \notin -\mathbb{N}$, retaining the $-2 i$ prefactor on both
intermediate series expressions so all four members of the equality chain agree. -/
theorem contour_lerch_sec {a m : ℂ} {b r : ℝ} (ha : a ≠ 0) (hb : 0 < b) (hr : 0 < r)
    (hrm : r < m.im) (k : ℕ)
    (hv : ∀ y : ℕ, ((b : ℂ) - I * Complex.log a) / (2 * b) + y ≠ 0) :
    let e1 := -(I * 2 ^ (k + 1) * (I * (b : ℂ)) ^ k * Complex.exp (I * (b : ℂ) * m) *
      Complex.lerchZeta (-Complex.exp (2 * I * (b : ℂ) * m)) (-(k : ℂ))
        (((b : ℂ) - I * Complex.log a) / (2 * b))) / Complex.Gamma ((k : ℂ) + 1)
    let e2 := (2 * Real.pi * I)⁻¹ * ∑' y : ℕ,
      ∮ w in C(0, r), (-2 * I) * (-1 : ℂ) ^ y * a ^ w * w ^ (-(k : ℤ) - 1) *
        Complex.exp (I * (b : ℂ) * (2 * (y : ℂ) + 1) * (m + w))
    let e3 := (2 * Real.pi * I)⁻¹ *
      ∮ w in C(0, r), ∑' y : ℕ, (-2 * I) * (-1 : ℂ) ^ y * a ^ w * w ^ (-(k : ℤ) - 1) *
        Complex.exp (I * (b : ℂ) * (2 * (y : ℂ) + 1) * (m + w))
    let e4 := -(2 * Real.pi * I)⁻¹ *
      ∮ w in C(0, r), I * a ^ w * w ^ (-(k : ℤ) - 1) * (Complex.cos ((b : ℂ) * (m + w)))⁻¹
    e1 = e2 ∧ e2 = e3 ∧ e3 = e4 := by
  dsimp only
  have hm_im : 0 < m.im := lt_trans hr hrm
  have hb_ne : (b : ℂ) ≠ 0 := ofReal_ne_zero.mpr hb.ne'
  have hz_lt : ‖-Complex.exp (2 * I * (b : ℂ) * m)‖ < 1 := by
    rw [norm_neg, Complex.norm_exp,
      show (2 * I * (b : ℂ) * m).re = -2 * b * m.im by
        rw [show 2 * I * (b : ℂ) * m = I * (((2 * b : ℝ) : ℂ) * m) by push_cast; ring,
          I_mul_re, im_ofReal_mul]; ring]
    exact Real.exp_lt_one_iff.mpr (by nlinarith)
  let g : ℂ → ℂ := fun w ↦ (-2 * I) * (a ^ w * w ^ (-(k : ℤ) - 1))
  have hg : ContinuousOn g (Metric.sphere 0 r) :=
    ContinuousOn.mul continuousOn_const (continuousOn_cpow_mul_zpow_sphere ha hr k)
  have halt := circleIntegral_mul_alternating_exp hb hr hrm hg
  have hterm_eq (y : ℕ) (w : ℂ) :
      (-2 * I) * (-1 : ℂ) ^ y * a ^ w * w ^ (-(k : ℤ) - 1) *
        Complex.exp (I * (b : ℂ) * (2 * (y : ℂ) + 1) * (m + w)) =
      g w * ((-1 : ℂ) ^ y * Complex.exp (I * (b : ℂ) * (2 * (y : ℂ) + 1) * (m + w))) := by
    dsimp [g]; ring
  have he23 : (2 * Real.pi * I)⁻¹ * (∑' y : ℕ, ∮ w in C(0, r),
        (-2 * I) * (-1 : ℂ) ^ y * a ^ w * w ^ (-(k : ℤ) - 1) *
          Complex.exp (I * (b : ℂ) * (2 * (y : ℂ) + 1) * (m + w))) =
      (2 * Real.pi * I)⁻¹ * ∮ w in C(0, r), ∑' y : ℕ,
        (-2 * I) * (-1 : ℂ) ^ y * a ^ w * w ^ (-(k : ℤ) - 1) *
          Complex.exp (I * (b : ℂ) * (2 * (y : ℂ) + 1) * (m + w)) := by
    simp_rw [hterm_eq, halt.1]
  have he34 : (2 * Real.pi * I)⁻¹ * (∮ w in C(0, r), ∑' y : ℕ,
        (-2 * I) * (-1 : ℂ) ^ y * a ^ w * w ^ (-(k : ℤ) - 1) *
          Complex.exp (I * (b : ℂ) * (2 * (y : ℂ) + 1) * (m + w))) =
      -(2 * Real.pi * I)⁻¹ *
        ∮ w in C(0, r), I * a ^ w * w ^ (-(k : ℤ) - 1) * (Complex.cos ((b : ℂ) * (m + w)))⁻¹ := by
    simp_rw [hterm_eq]
    rw [halt.2, show (∮ w in C(0, r), g w * (2 * Complex.cos ((b : ℂ) * (m + w)))⁻¹) =
        (-1 : ℂ) * ∮ w in C(0, r), I * a ^ w * w ^ (-(k : ℤ) - 1) *
          (Complex.cos ((b : ℂ) * (m + w)))⁻¹ by
      rw [← circleIntegral.integral_const_mul]
      refine circleIntegral.integral_congr hr.le fun w hw ↦ ?_
      have him : 0 < ((b : ℂ) * (m + w)).im := by
        rw [im_ofReal_mul]; exact mul_pos hb (im_add_pos_of_mem_sphere hw (by simpa using hrm))
      have hcos_ne := cos_ne_zero_of_im_pos him
      dsimp [g]; field_simp [hcos_ne]]
    ring
  have he12 : -(I * 2 ^ (k + 1) * (I * (b : ℂ)) ^ k * Complex.exp (I * (b : ℂ) * m) *
        Complex.lerchZeta (-Complex.exp (2 * I * (b : ℂ) * m)) (-(k : ℂ))
          (((b : ℂ) - I * Complex.log a) / (2 * b))) / Complex.Gamma ((k : ℂ) + 1) =
      (2 * Real.pi * I)⁻¹ * ∑' y : ℕ, ∮ w in C(0, r),
        (-2 * I) * (-1 : ℂ) ^ y * a ^ w * w ^ (-(k : ℤ) - 1) *
          Complex.exp (I * (b : ℂ) * (2 * (y : ℂ) + 1) * (m + w)) := by
    rw [← tsum_mul_left, Complex.lerchZeta_eq_tsum hz_lt hv]
    have hcoeff : ∀ y : ℕ,
        (2 * Real.pi * I)⁻¹ * (∮ w in C(0, r),
          (-2 * I) * (-1 : ℂ) ^ y * a ^ w * w ^ (-(k : ℤ) - 1) *
            Complex.exp (I * (b : ℂ) * (2 * (y : ℂ) + 1) * (m + w))) =
        (-(I * 2 ^ (k + 1) * (I * (b : ℂ)) ^ k * Complex.exp (I * (b : ℂ) * m)) /
          Complex.Gamma ((k : ℂ) + 1)) *
          ((((b : ℂ) - I * Complex.log a) / (2 * b) + y) ^ (-(-(k : ℂ))) *
            (-Complex.exp (2 * I * (b : ℂ) * m)) ^ y) := by
      intro y
      let Y : ℂ := Complex.log a + I * (b : ℂ) * (2 * (y : ℂ) + 1)
      have hint : (∮ w in C(0, r), (-2 * I) * (-1 : ℂ) ^ y * a ^ w * w ^ (-(k : ℤ) - 1) *
            Complex.exp (I * (b : ℂ) * (2 * (y : ℂ) + 1) * (m + w))) =
          ((-2 * I) * (-1 : ℂ) ^ y * Complex.exp (I * (b : ℂ) * (2 * (y : ℂ) + 1) * m)) *
            ∮ w in C(0, r), Complex.exp (w * Y) / w ^ (k + 1) := by
        rw [← circleIntegral.integral_const_mul]
        refine circleIntegral.integral_congr hr.le fun w _ ↦ ?_
        dsimp [Y]
        rw [Complex.cpow_def_of_ne_zero ha,
          show (-(k : ℤ) - 1) = -((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
          div_eq_mul_inv, show w * (Complex.log a + I * (b : ℂ) * (2 * (y : ℂ) + 1)) =
            Complex.log a * w + I * (b : ℂ) * (2 * (y : ℂ) + 1) * w by ring,
          show I * (b : ℂ) * (2 * (y : ℂ) + 1) * (m + w) =
            I * (b : ℂ) * (2 * (y : ℂ) + 1) * m + I * (b : ℂ) * (2 * (y : ℂ) + 1) * w by ring,
          Complex.exp_add, Complex.exp_add]
        ring
      have hc := (cauchy_gamma_contour hr Y k).symm
      have hY : Y = (2 * (I * (b : ℂ))) * (((b : ℂ) - I * Complex.log a) / (2 * b) + y) := by
        dsimp [Y]; field_simp [hb_ne]; ring_nf; rw [I_sq]; ring
      have hexp_m : (-1 : ℂ) ^ y * Complex.exp (I * (b : ℂ) * (2 * (y : ℂ) + 1) * m) =
          Complex.exp (I * (b : ℂ) * m) * (-Complex.exp (2 * I * (b : ℂ) * m)) ^ y := by
        rw [neg_eq_neg_one_mul (Complex.exp _), mul_pow, ← Complex.exp_nat_mul,
          mul_left_comm (Complex.exp _), ← Complex.exp_add]
        congr 2; ring
      rw [hint, mul_left_comm (2 * Real.pi * I)⁻¹, hc, hY, mul_pow, mul_pow, neg_neg,
        Complex.cpow_natCast, pow_succ 2 k]
      linear_combination
        ((-2 * I) * ((2 * (I * (b : ℂ))) ^ k *
          (((b : ℂ) - I * Complex.log a) / (2 * b) + y) ^ k /
          Complex.Gamma ((k : ℂ) + 1))) * hexp_m
    simp_rw [hcoeff, tsum_mul_left]; ring
  exact ⟨he12, he23, he34⟩

/-- Paired Cauchy contour integral for the cosine kernel on $C(0, r)$ ($r > 0$, $k \in \mathbb{N}$):
$$\frac{e^{-i m x}\bigl(e^{2 i m x}(\log a + i x + y)^k + (\log a - i x + y)^k\bigr)}{\Gamma(k + 1)}
  = \frac{1}{2 \pi i} \oint_{C(0, r)} 2 w^{-k-1} e^{w(\log a + y)} \cos(x(m + w))\,dw.$$ -/
theorem contour_cos_pair {r : ℝ} (hr : 0 < r) (a m x y : ℂ) (k : ℕ) :
    Complex.exp (-I * m * x) *
        (Complex.exp (2 * I * m * x) * (Complex.log a + I * x + y) ^ k +
          (Complex.log a - I * x + y) ^ k) /
        Complex.Gamma ((k : ℂ) + 1) =
      (2 * Real.pi * I)⁻¹ *
        ∮ w in C(0, r), 2 * w ^ (-(k : ℤ) - 1) * Complex.exp (w * (Complex.log a + y)) *
          Complex.cos (x * (m + w)) := by
  have h1 := congrArg (Complex.exp (I * m * x) * ·)
    (cauchy_gamma_contour hr (Complex.log a + I * x + y) k)
  have h2 := congrArg (Complex.exp (-I * m * x) * ·)
    (cauchy_gamma_contour hr (Complex.log a - I * x + y) k)
  have hlhs : Complex.exp (-I * m * x) *
        (Complex.exp (2 * I * m * x) * (Complex.log a + I * x + y) ^ k +
          (Complex.log a - I * x + y) ^ k) / Complex.Gamma ((k : ℂ) + 1) =
      Complex.exp (I * m * x) * ((Complex.log a + I * x + y) ^ k / Complex.Gamma ((k : ℂ) + 1)) +
        Complex.exp (-I * m * x) *
          ((Complex.log a - I * x + y) ^ k / Complex.Gamma ((k : ℂ) + 1)) := by
    rw [mul_add, ← mul_assoc (Complex.exp (-I * m * x)), ← Complex.exp_add,
      show -I * m * x + 2 * I * m * x = I * m * x by ring]; ring
  rw [hlhs, h1, h2, mul_left_comm (Complex.exp (I * m * x)),
    mul_left_comm (Complex.exp (-I * m * x)), ← mul_add, ← circleIntegral.integral_const_mul,
    ← circleIntegral.integral_const_mul]
  have hint (s : ℂ) : CircleIntegrable
      (fun w : ℂ ↦ Complex.exp (s * m * x) *
        (Complex.exp (w * (Complex.log a + s * x + y)) / w ^ (k + 1))) 0 r :=
    ContinuousOn.circleIntegrable hr.le
      (ContinuousOn.mul continuousOn_const
        ((Continuous.continuousOn (by fun_prop)).div (continuousOn_pow (k + 1)) fun w hw ↦
          pow_ne_zero _ (by rintro rfl; exact hr.ne (by simpa using hw))))
  have hint2 : CircleIntegrable
      (fun w : ℂ ↦ Complex.exp (-I * m * x) *
        (Complex.exp (w * (Complex.log a - I * x + y)) / w ^ (k + 1))) 0 r := by
    simpa [sub_eq_add_neg, neg_mul] using hint (-I)
  rw [← circleIntegral.integral_add (hint I) hint2]
  congr 1
  refine circleIntegral.integral_congr hr.le fun w _ ↦ ?_
  have hexp1 : Complex.exp (I * m * x) *
        (Complex.exp (w * (Complex.log a + I * x + y)) * (w ^ (k + 1))⁻¹) =
      (w ^ (k + 1))⁻¹ * Complex.exp (w * (Complex.log a + y)) * Complex.exp (x * (m + w) * I) := by
    have h : Complex.exp (I * m * x) * Complex.exp (w * (Complex.log a + I * x + y)) =
        Complex.exp (w * (Complex.log a + y)) * Complex.exp (x * (m + w) * I) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    linear_combination (w ^ (k + 1))⁻¹ * h
  have hexp2 : Complex.exp (-I * m * x) *
        (Complex.exp (w * (Complex.log a - I * x + y)) * (w ^ (k + 1))⁻¹) =
      (w ^ (k + 1))⁻¹ * Complex.exp (w * (Complex.log a + y)) *
        Complex.exp (-(x * (m + w)) * I) := by
    have h : Complex.exp (-I * m * x) * Complex.exp (w * (Complex.log a - I * x + y)) =
        Complex.exp (w * (Complex.log a + y)) * Complex.exp (-(x * (m + w)) * I) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    linear_combination (w ^ (k + 1))⁻¹ * h
  rw [show (-(k : ℤ) - 1) = -((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
    div_eq_mul_inv, div_eq_mul_inv, Complex.cos, hexp1, hexp2]
  ring

/-- Four-part contour integral representation of the Hurwitz–Lerch transcendent in terms of the
product cosine-secant kernel on $C(0, r)$ for $a \ne 0$, $b > 0$, $0 < r < \mathrm{Im}(m)$,
$x \in \mathbb{C}$, and $k \in \mathbb{N}$ when
$((b \mp x - i \log a) / (2 b)) \notin -\mathbb{N}$. -/
theorem contour_lerch_cos_sec {a m x : ℂ} {b r : ℝ} (ha : a ≠ 0) (hb : 0 < b) (hr : 0 < r)
    (hrm : r < m.im) (k : ℕ)
    (hv₁ : ∀ y : ℕ, ((b : ℂ) - x - I * Complex.log a) / (2 * b) + y ≠ 0)
    (hv₂ : ∀ y : ℕ, ((b : ℂ) + x - I * Complex.log a) / (2 * b) + y ≠ 0) :
    let e1 := 2 ^ k * (I * (b : ℂ)) ^ k * Complex.exp (I * m * ((b : ℂ) - x)) *
      (Complex.lerchZeta (-Complex.exp (2 * I * (b : ℂ) * m)) (-(k : ℂ))
          (((b : ℂ) - x - I * Complex.log a) / (2 * b)) +
        Complex.exp (2 * I * m * x) *
          Complex.lerchZeta (-Complex.exp (2 * I * (b : ℂ) * m)) (-(k : ℂ))
            (((b : ℂ) + x - I * Complex.log a) / (2 * b))) /
      Complex.Gamma ((k : ℂ) + 1)
    let e2 := (2 * Real.pi * I)⁻¹ * ∑' y : ℕ,
      ∮ w in C(0, r), 2 * (-1 : ℂ) ^ y * a ^ w * w ^ (-(k : ℤ) - 1) *
        Complex.exp (I * (b : ℂ) * (2 * (y : ℂ) + 1) * (m + w)) * Complex.cos (x * (m + w))
    let e3 := (2 * Real.pi * I)⁻¹ *
      ∮ w in C(0, r), ∑' y : ℕ, 2 * (-1 : ℂ) ^ y * a ^ w * w ^ (-(k : ℤ) - 1) *
        Complex.exp (I * (b : ℂ) * (2 * (y : ℂ) + 1) * (m + w)) * Complex.cos (x * (m + w))
    let e4 := (2 * Real.pi * I)⁻¹ *
      ∮ w in C(0, r), a ^ w * w ^ (-(k : ℤ) - 1) * (Complex.cos ((b : ℂ) * (m + w)))⁻¹ *
        Complex.cos (x * (m + w))
    e1 = e2 ∧ e2 = e3 ∧ e3 = e4 := by
  dsimp only
  have hm_im : 0 < m.im := lt_trans hr hrm
  have hb_ne : (b : ℂ) ≠ 0 := ofReal_ne_zero.mpr hb.ne'
  have hz_lt : ‖-Complex.exp (2 * I * (b : ℂ) * m)‖ < 1 := by
    rw [norm_neg, Complex.norm_exp,
      show (2 * I * (b : ℂ) * m).re = -2 * b * m.im by
        rw [show 2 * I * (b : ℂ) * m = I * (((2 * b : ℝ) : ℂ) * m) by push_cast; ring,
          I_mul_re, im_ofReal_mul]; ring]
    exact Real.exp_lt_one_iff.mpr (by nlinarith)
  let g : ℂ → ℂ := fun w ↦ 2 * (a ^ w * w ^ (-(k : ℤ) - 1)) * Complex.cos (x * (m + w))
  have hg : ContinuousOn g (Metric.sphere 0 r) :=
    ContinuousOn.mul
      (ContinuousOn.mul continuousOn_const (continuousOn_cpow_mul_zpow_sphere ha hr k))
      ((by fun_prop : Continuous fun w : ℂ ↦ Complex.cos (x * (m + w))).continuousOn)
  have halt := circleIntegral_mul_alternating_exp hb hr hrm hg
  have hterm_eq (y : ℕ) (w : ℂ) :
      2 * (-1 : ℂ) ^ y * a ^ w * w ^ (-(k : ℤ) - 1) *
        Complex.exp (I * (b : ℂ) * (2 * (y : ℂ) + 1) * (m + w)) * Complex.cos (x * (m + w)) =
      g w * ((-1 : ℂ) ^ y * Complex.exp (I * (b : ℂ) * (2 * (y : ℂ) + 1) * (m + w))) := by
    dsimp [g]; ring
  have he23 : (2 * Real.pi * I)⁻¹ * (∑' y : ℕ, ∮ w in C(0, r),
        2 * (-1 : ℂ) ^ y * a ^ w * w ^ (-(k : ℤ) - 1) *
          Complex.exp (I * (b : ℂ) * (2 * (y : ℂ) + 1) * (m + w)) * Complex.cos (x * (m + w))) =
      (2 * Real.pi * I)⁻¹ * ∮ w in C(0, r), ∑' y : ℕ,
        2 * (-1 : ℂ) ^ y * a ^ w * w ^ (-(k : ℤ) - 1) *
          Complex.exp (I * (b : ℂ) * (2 * (y : ℂ) + 1) * (m + w)) * Complex.cos (x * (m + w)) := by
    simp_rw [hterm_eq, halt.1]
  have he34 : (2 * Real.pi * I)⁻¹ * (∮ w in C(0, r), ∑' y : ℕ,
        2 * (-1 : ℂ) ^ y * a ^ w * w ^ (-(k : ℤ) - 1) *
          Complex.exp (I * (b : ℂ) * (2 * (y : ℂ) + 1) * (m + w)) * Complex.cos (x * (m + w))) =
      (2 * Real.pi * I)⁻¹ * ∮ w in C(0, r),
        a ^ w * w ^ (-(k : ℤ) - 1) * (Complex.cos ((b : ℂ) * (m + w)))⁻¹ *
          Complex.cos (x * (m + w)) := by
    simp_rw [hterm_eq]
    rw [halt.2]
    congr 1
    refine circleIntegral.integral_congr hr.le fun w hw ↦ ?_
    have him : 0 < ((b : ℂ) * (m + w)).im := by
      rw [im_ofReal_mul]; exact mul_pos hb (im_add_pos_of_mem_sphere hw (by simpa using hrm))
    have hcos_ne := cos_ne_zero_of_im_pos him
    dsimp [g]; field_simp [hcos_ne]
  have he12 : 2 ^ k * (I * (b : ℂ)) ^ k * Complex.exp (I * m * ((b : ℂ) - x)) *
        (Complex.lerchZeta (-Complex.exp (2 * I * (b : ℂ) * m)) (-(k : ℂ))
            (((b : ℂ) - x - I * Complex.log a) / (2 * b)) +
          Complex.exp (2 * I * m * x) *
            Complex.lerchZeta (-Complex.exp (2 * I * (b : ℂ) * m)) (-(k : ℂ))
              (((b : ℂ) + x - I * Complex.log a) / (2 * b))) /
        Complex.Gamma ((k : ℂ) + 1) =
      (2 * Real.pi * I)⁻¹ * ∑' y : ℕ, ∮ w in C(0, r),
        2 * (-1 : ℂ) ^ y * a ^ w * w ^ (-(k : ℤ) - 1) *
          Complex.exp (I * (b : ℂ) * (2 * (y : ℂ) + 1) * (m + w)) * Complex.cos (x * (m + w)) := by
    have hs1 := Complex.hasSum_lerchZeta (s := -(k : ℂ)) hz_lt hv₁
    have hs2 := (Complex.hasSum_lerchZeta (s := -(k : ℂ)) hz_lt hv₂).mul_left
      (Complex.exp (2 * I * m * x))
    have hsum := ((hs1.add hs2).mul_left
      (2 ^ k * (I * (b : ℂ)) ^ k * Complex.exp (I * m * ((b : ℂ) - x)) /
        Complex.Gamma ((k : ℂ) + 1))).tsum_eq
    rw [← tsum_mul_left, mul_div_right_comm, ← hsum]
    exact tsum_congr fun y ↦ by
      have hpair := congrArg
        (((-1 : ℂ) ^ y * Complex.exp (I * (b : ℂ) * m * (2 * (y : ℂ) + 1))) * ·)
        (contour_cos_pair hr a m x (I * (b : ℂ) * (2 * (y : ℂ) + 1)) k)
      have hrhs : ((-1 : ℂ) ^ y * Complex.exp (I * (b : ℂ) * m * (2 * (y : ℂ) + 1))) *
            ((2 * Real.pi * I)⁻¹ * ∮ w in C(0, r),
              2 * w ^ (-(k : ℤ) - 1) *
                Complex.exp (w * (Complex.log a + I * (b : ℂ) * (2 * (y : ℂ) + 1))) *
                Complex.cos (x * (m + w))) =
          (2 * Real.pi * I)⁻¹ * ∮ w in C(0, r),
            2 * (-1 : ℂ) ^ y * a ^ w * w ^ (-(k : ℤ) - 1) *
              Complex.exp (I * (b : ℂ) * (2 * (y : ℂ) + 1) * (m + w)) *
              Complex.cos (x * (m + w)) := by
        rw [mul_left_comm _ (2 * Real.pi * I)⁻¹, ← circleIntegral.integral_const_mul]
        congr 1
        refine circleIntegral.integral_congr hr.le fun w _ ↦ ?_
        rw [Complex.cpow_def_of_ne_zero ha,
          show w * (Complex.log a + I * (b : ℂ) * (2 * (y : ℂ) + 1)) =
            Complex.log a * w + I * (b : ℂ) * (2 * (y : ℂ) + 1) * w by ring,
          show I * (b : ℂ) * (2 * (y : ℂ) + 1) * (m + w) =
            I * (b : ℂ) * m * (2 * (y : ℂ) + 1) + I * (b : ℂ) * (2 * (y : ℂ) + 1) * w by ring,
          Complex.exp_add, Complex.exp_add]
        ring
      rw [← hrhs, ← hpair]
      have hY₁ : (Complex.log a - I * x + I * (b : ℂ) * (2 * (y : ℂ) + 1)) ^ k =
          2 ^ k * (I * (b : ℂ)) ^ k * (((b : ℂ) - x - I * Complex.log a) / (2 * b) + y) ^ k := by
        rw [show Complex.log a - I * x + I * (b : ℂ) * (2 * (y : ℂ) + 1) =
          2 * (I * (b : ℂ)) * (((b : ℂ) - x - I * Complex.log a) / (2 * b) + y) by
            field_simp [hb_ne]; ring_nf; rw [I_sq]; ring,
          mul_pow (2 * (I * (b : ℂ))), mul_pow 2 (I * (b : ℂ))]
      have hY₂ : (Complex.log a + I * x + I * (b : ℂ) * (2 * (y : ℂ) + 1)) ^ k =
          2 ^ k * (I * (b : ℂ)) ^ k * (((b : ℂ) + x - I * Complex.log a) / (2 * b) + y) ^ k := by
        rw [show Complex.log a + I * x + I * (b : ℂ) * (2 * (y : ℂ) + 1) =
          2 * (I * (b : ℂ)) * (((b : ℂ) + x - I * Complex.log a) / (2 * b) + y) by
            field_simp [hb_ne]; ring_nf; rw [I_sq]; ring,
          mul_pow (2 * (I * (b : ℂ))), mul_pow 2 (I * (b : ℂ))]
      have hexp : (-1 : ℂ) ^ y * Complex.exp (I * (b : ℂ) * m * (2 * (y : ℂ) + 1)) *
            Complex.exp (-I * m * x) =
          Complex.exp (I * m * ((b : ℂ) - x)) * (-Complex.exp (2 * I * (b : ℂ) * m)) ^ y := by
        rw [neg_eq_neg_one_mul (Complex.exp _), mul_pow, ← Complex.exp_nat_mul]
        have h : Complex.exp (I * (b : ℂ) * m * (2 * (y : ℂ) + 1)) * Complex.exp (-I * m * x) =
            Complex.exp (I * m * ((b : ℂ) - x)) *
              Complex.exp ((y : ℂ) * (2 * I * (b : ℂ) * m)) := by
          rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
        linear_combination (-1 : ℂ) ^ y * h
      rw [hY₁, hY₂, neg_neg, Complex.cpow_natCast, Complex.cpow_natCast]
      linear_combination
        ((2 ^ k * (I * (b : ℂ)) ^ k *
          ((((b : ℂ) - x - I * Complex.log a) / (2 * (b : ℂ)) + (y : ℂ)) ^ k +
            Complex.exp (2 * I * m * x) *
              (((b : ℂ) + x - I * Complex.log a) / (2 * (b : ℂ)) + (y : ℂ)) ^ k)) /
          Complex.Gamma ((k : ℂ) + 1)) * hexp.symm
  exact ⟨he12, he23, he34⟩

/-! ### 5. Section 3.3 Constituent Contour Integrals -/

private lemma contour_lerch_sec_clean {a m : ℂ} {b r : ℝ} (ha : a ≠ 0) (hb : 0 < b) (hr : 0 < r)
    (hrm : r < m.im) (k : ℕ)
    (hv : ∀ y : ℕ, ((b : ℂ) - I * Complex.log a) / (2 * b) + y ≠ 0) :
    (k ! : ℂ)⁻¹ * 2 ^ (k + 1) * (I * (b : ℂ)) ^ k * Complex.exp (I * (b : ℂ) * m) *
        Complex.lerchZeta (-Complex.exp (2 * I * (b : ℂ) * m)) (-(k : ℂ))
          (((b : ℂ) - I * Complex.log a) / (2 * b)) =
      (2 * Real.pi * I)⁻¹ *
        ∮ w in C(0, r), a ^ w * w ^ (-(k : ℤ) - 1) * (Complex.cos ((b : ℂ) * (m + w)))⁻¹ := by
  have hc := contour_lerch_sec ha hb hr hrm k hv
  have h14 := (hc.1.trans hc.2.1).trans hc.2.2
  rw [Complex.Gamma_nat_eq_factorial,
    show (∮ w in C(0, r), I * a ^ w * w ^ (-(k : ℤ) - 1) * (Complex.cos ((b : ℂ) * (m + w)))⁻¹) =
      I * ∮ w in C(0, r), a ^ w * w ^ (-(k : ℤ) - 1) * (Complex.cos ((b : ℂ) * (m + w)))⁻¹ by
    rw [← circleIntegral.integral_const_mul]
    exact circleIntegral.integral_congr hr.le fun _ _ ↦ by ring] at h14
  refine mul_left_cancel₀ (neg_ne_zero.mpr I_ne_zero) ?_
  linear_combination h14

private lemma circleIntegrable_sec_term {a m : ℂ} {b r : ℝ} (ha : a ≠ 0) (hb : 0 < b)
    (hr : 0 < r) (hrm : r < m.im) (k : ℕ) (c : ℂ) :
    CircleIntegrable
      (fun w : ℂ ↦ c * (a ^ w * w ^ (-(k : ℤ) - 1)) * (Complex.cos ((m + w) * (b : ℂ)))⁻¹) 0 r :=
  ContinuousOn.circleIntegrable hr.le
    (ContinuousOn.mul
      (ContinuousOn.mul continuousOn_const (continuousOn_cpow_mul_zpow_sphere ha hr k))
      (continuousOn_inv_cos_mul_sphere hb hrm))

private lemma circleIntegrable_lhs_first_term {a m : ℂ} {r : ℝ} (ha : a ≠ 0) (hr : 0 < r)
    (hrm : r < m.im) (k z p : ℕ) :
    CircleIntegrable
      (fun w : ℂ ↦ ((-1 : ℂ) ^ (z + 1) + 1) * a ^ w * w ^ (-(k : ℤ) - 1) *
        (Complex.cos ((m + w) * (2 * z + 1) ^ p))⁻¹) 0 r :=
  (circleIntegrable_congr fun _ _ ↦ by
    simp only [ofReal_pow, ofReal_add, ofReal_mul, ofReal_ofNat, ofReal_natCast, ofReal_one]
    ring).mp
    (circleIntegrable_sec_term ha (b := (2 * (z : ℝ) + 1) ^ p) (by positivity) hr hrm k
      ((-1 : ℂ) ^ (z + 1) + 1))

/-- Left-hand side first contour integral: finite sum over $0 \le p \le n$ of the Hurwitz–Lerch
secant contour identity at scale $b = (2 z + 1)^p$. -/
theorem contour_lhs_first {a m : ℂ} {r : ℝ} (ha : a ≠ 0) (hr : 0 < r) (hrm : r < m.im)
    (k n z : ℕ)
    (hv : ∀ p ≤ n, ∀ y : ℕ,
      (1 / 2 : ℂ) * ((2 * (z : ℂ) + 1) ^ p)⁻¹ * ((2 * (z : ℂ) + 1) ^ p - I * Complex.log a) +
        y ≠ 0) :
    (∑ p ∈ Finset.range (n + 1),
      (k ! : ℂ)⁻¹ * 2 ^ (k + 1) * ((-1 : ℂ) ^ (z + 1) + 1) * (I * (2 * (z : ℂ) + 1) ^ p) ^ k *
        Complex.exp (I * m * (2 * z + 1) ^ p) *
        Complex.lerchZeta (-Complex.exp (2 * I * m * (2 * z + 1) ^ p)) (-(k : ℂ))
          ((1 / 2 : ℂ) * ((2 * (z : ℂ) + 1) ^ p)⁻¹ *
            ((2 * (z : ℂ) + 1) ^ p - I * Complex.log a))) =
    (2 * Real.pi * I)⁻¹ *
      ∮ w in C(0, r), ∑ p ∈ Finset.range (n + 1),
        ((-1 : ℂ) ^ (z + 1) + 1) * a ^ w * w ^ (-(k : ℤ) - 1) *
          (Complex.cos ((m + w) * (2 * z + 1) ^ p))⁻¹ := by
  rw [circleIntegral.integral_fun_sum fun p _ ↦ circleIntegrable_lhs_first_term ha hr hrm k z p,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hple : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
  let bp : ℝ := (2 * (z : ℝ) + 1) ^ p
  have hbp_pos : 0 < bp := by dsimp [bp]; positivity
  have hbp_cast : (bp : ℂ) = (2 * (z : ℂ) + 1) ^ p := by dsimp [bp]; push_cast; rfl
  have hbp_ne : (2 * (z : ℂ) + 1) ^ p ≠ 0 := pow_ne_zero p (odd_nat_ne_zero z)
  have harg : ((bp : ℂ) - I * Complex.log a) / (2 * bp) =
      (1 / 2 : ℂ) * ((2 * (z : ℂ) + 1) ^ p)⁻¹ * ((2 * (z : ℂ) + 1) ^ p - I * Complex.log a) := by
    rw [hbp_cast]; field_simp [hbp_ne]
  have hc := contour_lerch_sec_clean ha hbp_pos hr hrm k (harg.symm ▸ hv p hple)
  rw [harg, hbp_cast, show I * ((2 * (z : ℂ) + 1) ^ p) * m = I * m * (2 * z + 1) ^ p by ring,
    show 2 * I * ((2 * (z : ℂ) + 1) ^ p) * m = 2 * I * m * (2 * z + 1) ^ p by ring] at hc
  have hmul := congrArg (((-1 : ℂ) ^ (z + 1) + 1) * ·) hc
  rw [show (∮ w in C(0, r),
        ((-1 : ℂ) ^ (z + 1) + 1) * a ^ w * w ^ (-(k : ℤ) - 1) *
          (Complex.cos ((m + w) * (2 * z + 1) ^ p))⁻¹) =
      ((-1 : ℂ) ^ (z + 1) + 1) *
        ∮ w in C(0, r), a ^ w * w ^ (-(k : ℤ) - 1) *
          (Complex.cos (((2 * (z : ℂ) + 1) ^ p) * (m + w)))⁻¹ by
    rw [← circleIntegral.integral_const_mul]
    exact circleIntegral.integral_congr hr.le fun _ _ ↦ by rw [mul_comm (m + _)]; ring]
  linear_combination hmul

private lemma circleIntegrable_lhs_second_term {a m : ℂ} {r : ℝ} (ha : a ≠ 0) (hr : 0 < r)
    (hrm : r < m.im) (k z p j : ℕ) :
    CircleIntegrable
      (fun w : ℂ ↦ 2 * a ^ w * (-1 : ℂ) ^ (j + z + 1) * w ^ (-(k : ℤ) - 1) *
        (Complex.cos ((m + w) * (2 * z + 1) ^ p))⁻¹ *
        Complex.cos (2 * (j : ℂ) * (m + w) * ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1)))) 0 r :=
  (circleIntegrable_congr fun _ _ ↦ by
    simp only [Pi.mul_apply, ofReal_pow, ofReal_add, ofReal_mul, ofReal_ofNat, ofReal_natCast,
      ofReal_one]
    ring).mp
    ((circleIntegrable_sec_term ha (b := (2 * (z : ℝ) + 1) ^ p) (by positivity) hr hrm k
      (2 * (-1 : ℂ) ^ (j + z + 1))).mul_continuousOn
      ((by fun_prop : Continuous fun w : ℂ ↦
        Complex.cos (2 * (j : ℂ) * (m + w) * ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1)))).continuousOn))

/-- Left-hand side second contour integral: double finite sum over $0 \le p \le n$ and
$1 \le j \le z$ of the Hurwitz–Lerch cosine-secant contour identity at $b = (2 z + 1)^p$ and
$x = 2 j (2 z + 1)^{p - 1}$. -/
theorem contour_lhs_second {a m : ℂ} {r : ℝ} (ha : a ≠ 0) (hr : 0 < r) (hrm : r < m.im)
    (k n z : ℕ)
    (hv : ∀ p ≤ n, ∀ j ∈ Finset.Icc 1 z,
      (∀ y : ℕ, (1 / 2 : ℂ) * ((2 * (z : ℂ) + 1) ^ p)⁻¹ *
          (-2 * (j : ℂ) * ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1)) +
            (2 * (z : ℂ) + 1) ^ p - I * Complex.log a) + y ≠ 0) ∧
      (∀ y : ℕ, (1 / 2 : ℂ) * ((2 * (z : ℂ) + 1) ^ p)⁻¹ *
          (2 * (j : ℂ) * ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1)) +
            (2 * (z : ℂ) + 1) ^ p - I * Complex.log a) + y ≠ 0)) :
    (∑ p ∈ Finset.range (n + 1), ∑ j ∈ Finset.Icc 1 z,
      (k ! : ℂ)⁻¹ * 2 ^ (k + 1) * (-1 : ℂ) ^ (j + z + 1) * (I * (2 * (z : ℂ) + 1) ^ p) ^ k *
        Complex.exp (I * m *
          ((2 * (z : ℂ) + 1) ^ p - 2 * (j : ℂ) * ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1)))) *
        (Complex.lerchZeta (-Complex.exp (2 * I * m * (2 * z + 1) ^ p)) (-(k : ℂ))
            ((1 / 2 : ℂ) * ((2 * (z : ℂ) + 1) ^ p)⁻¹ *
              (-2 * (j : ℂ) * ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1)) +
                (2 * (z : ℂ) + 1) ^ p - I * Complex.log a)) +
          Complex.exp (4 * I * (j : ℂ) * m * ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1))) *
            Complex.lerchZeta (-Complex.exp (2 * I * m * (2 * z + 1) ^ p)) (-(k : ℂ))
              ((1 / 2 : ℂ) * ((2 * (z : ℂ) + 1) ^ p)⁻¹ *
                (2 * (j : ℂ) * ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1)) +
                  (2 * (z : ℂ) + 1) ^ p - I * Complex.log a)))) =
    (2 * Real.pi * I)⁻¹ *
      ∮ w in C(0, r), ∑ p ∈ Finset.range (n + 1), ∑ j ∈ Finset.Icc 1 z,
        2 * a ^ w * (-1 : ℂ) ^ (j + z + 1) * w ^ (-(k : ℤ) - 1) *
          (Complex.cos ((m + w) * (2 * z + 1) ^ p))⁻¹ *
          Complex.cos (2 * (j : ℂ) * (m + w) * ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1))) := by
  rw [circleIntegral.integral_fun_sum (f := fun (p : ℕ) w ↦ ∑ j ∈ Finset.Icc 1 z,
      2 * a ^ w * (-1 : ℂ) ^ (j + z + 1) * w ^ (-(k : ℤ) - 1) *
        (Complex.cos ((m + w) * (2 * z + 1) ^ p))⁻¹ *
        Complex.cos (2 * (j : ℂ) * (m + w) * ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1))))
      fun p _ ↦ circleIntegrable_finset_sum _ fun j _ ↦
        circleIntegrable_lhs_second_term ha hr hrm k z p j,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [circleIntegral.integral_fun_sum fun j _ ↦
      circleIntegrable_lhs_second_term ha hr hrm k z p j,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hple : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
  let bp : ℝ := (2 * (z : ℝ) + 1) ^ p
  let xpj : ℂ := 2 * (j : ℂ) * ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1))
  have hbp_pos : 0 < bp := by dsimp [bp]; positivity
  have hbp_cast : (bp : ℂ) = (2 * (z : ℂ) + 1) ^ p := by dsimp [bp]; push_cast; rfl
  have hbp_ne : (2 * (z : ℂ) + 1) ^ p ≠ 0 := pow_ne_zero p (odd_nat_ne_zero z)
  have harg1 : ((bp : ℂ) - xpj - I * Complex.log a) / (2 * bp) =
      (1 / 2 : ℂ) * ((2 * (z : ℂ) + 1) ^ p)⁻¹ *
        (-2 * (j : ℂ) * ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1)) +
          (2 * (z : ℂ) + 1) ^ p - I * Complex.log a) := by
    dsimp [xpj]; rw [hbp_cast]; field_simp [hbp_ne]; ring
  have harg2 : ((bp : ℂ) + xpj - I * Complex.log a) / (2 * bp) =
      (1 / 2 : ℂ) * ((2 * (z : ℂ) + 1) ^ p)⁻¹ *
        (2 * (j : ℂ) * ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1)) +
          (2 * (z : ℂ) + 1) ^ p - I * Complex.log a) := by
    dsimp [xpj]; rw [hbp_cast]; field_simp [hbp_ne]; ring
  have hc := contour_lerch_cos_sec (x := xpj) ha hbp_pos hr hrm k
    (harg1.symm ▸ (hv p hple j hj).1) (harg2.symm ▸ (hv p hple j hj).2)
  have h14 := (hc.1.trans hc.2.1).trans hc.2.2
  rw [Complex.Gamma_nat_eq_factorial, harg1, harg2, hbp_cast] at h14
  dsimp only [xpj] at h14
  rw [show 2 * I * ((2 * (z : ℂ) + 1) ^ p) * m = 2 * I * m * (2 * z + 1) ^ p by ring,
    show 2 * I * m * (2 * (j : ℂ) * ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1))) =
      4 * I * (j : ℂ) * m * ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1)) by ring] at h14
  have hmul := congrArg ((2 * (-1 : ℂ) ^ (j + z + 1)) * ·) h14
  rw [div_eq_mul_inv] at hmul
  rw [show (∮ w in C(0, r),
        2 * a ^ w * (-1 : ℂ) ^ (j + z + 1) * w ^ (-(k : ℤ) - 1) *
          (Complex.cos ((m + w) * (2 * z + 1) ^ p))⁻¹ *
          Complex.cos (2 * (j : ℂ) * (m + w) * ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1)))) =
      (2 * (-1 : ℂ) ^ (j + z + 1)) *
        ∮ w in C(0, r), a ^ w * w ^ (-(k : ℤ) - 1) *
          (Complex.cos (((2 * (z : ℂ) + 1) ^ p) * (m + w)))⁻¹ *
          Complex.cos ((2 * (j : ℂ) * ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1))) * (m + w)) by
    rw [← circleIntegral.integral_const_mul]
    exact circleIntegral.integral_congr hr.le fun w _ ↦ by
      rw [mul_comm (m + w) ((2 * (z : ℂ) + 1) ^ p),
        show 2 * (j : ℂ) * (m + w) * ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1)) =
          (2 * (j : ℂ) * ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1))) * (m + w) by ring]; ring,
    pow_succ 2 k]
  linear_combination hmul

/-- Right-hand side first contour integral: negated Hurwitz–Lerch secant contour identity at
scale $b = (2 z + 1)^{-1}$. -/
theorem contour_rhs_first {a m : ℂ} {r : ℝ} (ha : a ≠ 0) (hr : 0 < r) (hrm : r < m.im)
    (k z : ℕ)
    (hv : ∀ y : ℕ,
      (1 / 2 : ℂ) * (2 * (z : ℂ) + 1) * ((2 * (z : ℂ) + 1)⁻¹ - I * Complex.log a) + y ≠ 0) :
    -(k ! : ℂ)⁻¹ * 2 ^ (k + 1) * (I / (2 * (z : ℂ) + 1)) ^ k *
        Complex.exp (I * m / (2 * z + 1)) *
        Complex.lerchZeta (-Complex.exp (2 * I * m / (2 * z + 1))) (-(k : ℂ))
          ((1 / 2 : ℂ) * (2 * (z : ℂ) + 1) * ((2 * (z : ℂ) + 1)⁻¹ - I * Complex.log a)) =
      -(2 * Real.pi * I)⁻¹ *
        ∮ w in C(0, r), a ^ w * w ^ (-(k : ℤ) - 1) * (Complex.cos ((m + w) / (2 * z + 1)))⁻¹ := by
  let b : ℝ := (2 * (z : ℝ) + 1)⁻¹
  have hb_pos : 0 < b := inv_pos.mpr (by positivity)
  have hb_cast : (b : ℂ) = (2 * (z : ℂ) + 1)⁻¹ := by dsimp [b]; push_cast; rfl
  have hq : (2 * (z : ℂ) + 1) ≠ 0 := odd_nat_ne_zero z
  have harg : ((b : ℂ) - I * Complex.log a) / (2 * b) =
      (1 / 2 : ℂ) * (2 * (z : ℂ) + 1) * ((2 * (z : ℂ) + 1)⁻¹ - I * Complex.log a) := by
    rw [hb_cast]; field_simp [hq]
  have hc := contour_lerch_sec_clean ha hb_pos hr hrm k (harg.symm ▸ hv)
  rw [harg, hb_cast, show I * (2 * (z : ℂ) + 1)⁻¹ = I / (2 * z + 1) by rw [div_eq_mul_inv],
    show I / (2 * (z : ℂ) + 1) * m = I * m / (2 * z + 1) by ring,
    show 2 * I * (2 * (z : ℂ) + 1)⁻¹ * m = 2 * I * m / (2 * z + 1) by ring,
    show (∮ w in C(0, r), a ^ w * w ^ (-(k : ℤ) - 1) *
        (Complex.cos ((2 * (z : ℂ) + 1)⁻¹ * (m + w)))⁻¹) =
      ∮ w in C(0, r), a ^ w * w ^ (-(k : ℤ) - 1) *
        (Complex.cos ((m + w) / (2 * z + 1)))⁻¹ from
      circleIntegral.integral_congr hr.le fun w _ ↦ by rw [div_eq_mul_inv, mul_comm (m + w)]] at hc
  linear_combination -hc

/-- Right-hand side second contour integral: Hurwitz–Lerch secant contour identity at scale
$b = (2 z + 1)^n$. -/
theorem contour_rhs_second {a m : ℂ} {r : ℝ} (ha : a ≠ 0) (hr : 0 < r) (hrm : r < m.im)
    (k n z : ℕ)
    (hv : ∀ y : ℕ,
      (1 / 2 : ℂ) * ((2 * (z : ℂ) + 1) ^ n)⁻¹ * ((2 * (z : ℂ) + 1) ^ n - I * Complex.log a) +
        y ≠ 0) :
    (k ! : ℂ)⁻¹ * 2 ^ (k + 1) * (I * (2 * (z : ℂ) + 1) ^ n) ^ k *
        Complex.exp (I * m * (2 * z + 1) ^ n) *
        Complex.lerchZeta (-Complex.exp (2 * I * m * (2 * z + 1) ^ n)) (-(k : ℂ))
          ((1 / 2 : ℂ) * ((2 * (z : ℂ) + 1) ^ n)⁻¹ *
            ((2 * (z : ℂ) + 1) ^ n - I * Complex.log a)) =
      (2 * Real.pi * I)⁻¹ *
        ∮ w in C(0, r), a ^ w * w ^ (-(k : ℤ) - 1) *
          (Complex.cos ((m + w) * (2 * z + 1) ^ n))⁻¹ := by
  let b : ℝ := (2 * (z : ℝ) + 1) ^ n
  have hb_pos : 0 < b := by dsimp [b]; positivity
  have hb_cast : (b : ℂ) = (2 * (z : ℂ) + 1) ^ n := by dsimp [b]; push_cast; rfl
  have hbp_ne : (2 * (z : ℂ) + 1) ^ n ≠ 0 := pow_ne_zero n (odd_nat_ne_zero z)
  have harg : ((b : ℂ) - I * Complex.log a) / (2 * b) =
      (1 / 2 : ℂ) * ((2 * (z : ℂ) + 1) ^ n)⁻¹ * ((2 * (z : ℂ) + 1) ^ n - I * Complex.log a) := by
    rw [hb_cast]; field_simp [hbp_ne]
  have hc := contour_lerch_sec_clean ha hb_pos hr hrm k (harg.symm ▸ hv)
  rw [harg, hb_cast, show I * ((2 * (z : ℂ) + 1) ^ n) * m = I * m * (2 * z + 1) ^ n by ring,
    show 2 * I * ((2 * (z : ℂ) + 1) ^ n) * m = 2 * I * m * (2 * z + 1) ^ n by ring,
    show (∮ w in C(0, r), a ^ w * w ^ (-(k : ℤ) - 1) *
        (Complex.cos (((2 * (z : ℂ) + 1) ^ n) * (m + w)))⁻¹) =
      ∮ w in C(0, r), a ^ w * w ^ (-(k : ℤ) - 1) *
        (Complex.cos ((m + w) * (2 * z + 1) ^ n))⁻¹ from
      circleIntegral.integral_congr hr.le fun _ _ ↦ by rw [mul_comm (m + _)]] at hc
  exact hc

/-! ### 6. Contour Assembly of the Hurwitz–Lerch Double Finite Sum -/

private lemma odd_pow_mul_odd (z p m : ℕ) :
    ∃ L : ℕ, (2 * (z : ℂ) + 1) ^ p * (2 * (m : ℂ) + 1) = 2 * (L : ℂ) + 1 := by
  obtain ⟨L, hL⟩ : Odd ((2 * z + 1) ^ p * (2 * m + 1)) := Odd.mul (Odd.pow ⟨z, rfl⟩) ⟨m, rfl⟩
  refine ⟨L, ?_⟩
  have hcast : (((2 * z + 1) ^ p * (2 * m + 1) : ℕ) : ℂ) = ((2 * L + 1 : ℕ) : ℂ) :=
    congrArg Nat.cast hL
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using hcast

private lemma contour_nonpole_all {a : ℂ} {z : ℕ}
    (ha : ∀ l : ℕ, (2 * (z : ℂ) + 1) * a + (2 * (l : ℂ) + 1) ≠ 0) :
    (∀ p : ℕ, ∀ l : ℕ, (a * ((2 * (z : ℂ) + 1) ^ p)⁻¹ + 1) / 2 + l ≠ 0) ∧
    (∀ p : ℕ, ∀ j ∈ Finset.Icc 1 z, ∀ l : ℕ,
      (a * ((2 * (z : ℂ) + 1) ^ p)⁻¹ + 1 - 2 * (j : ℂ) / (2 * z + 1)) / 2 + l ≠ 0) ∧
    (∀ p : ℕ, ∀ j ∈ Finset.Icc 1 z, ∀ l : ℕ,
      (j : ℂ) / (2 * z + 1) + (a * ((2 * (z : ℂ) + 1) ^ p)⁻¹ + 1) / 2 + l ≠ 0) ∧
    (∀ l : ℕ, (2 * (z : ℂ) * a + a + 1) / 2 + l ≠ 0) := by
  have hq : (2 * (z : ℂ) + 1) ≠ 0 := odd_nat_ne_zero z
  refine ⟨fun p l h0 ↦ ?_, fun p j hj l h0 ↦ ?_, fun p j _ l h0 ↦ ?_, fun l h0 ↦ ?_⟩
  · obtain ⟨L, hL⟩ := odd_pow_mul_odd z (p + 1) l
    have hm : ((a * ((2 * (z : ℂ) + 1) ^ p)⁻¹ + 1) / 2 + l) * (2 * (2 * (z : ℂ) + 1) ^ (p + 1)) =
        (2 * (z : ℂ) + 1) * a + (2 * (L : ℂ) + 1) := by
      rw [← hL, pow_succ]; field_simp [pow_ne_zero p hq]; ring
    rw [h0, zero_mul] at hm; exact ha L hm.symm
  · have hjz : j ≤ z := (Finset.mem_Icc.mp hj).2
    let m : ℕ := z + l + 2 * z * l - j
    have hm_eq : (2 * (m : ℂ) + 1) = (2 * (z : ℂ) + 1) * (2 * (l : ℂ) + 1) - 2 * (j : ℂ) := by
      have hle : j ≤ z + l + 2 * z * l := le_trans hjz (by omega)
      dsimp [m]; rw [Nat.cast_sub hle]; push_cast; ring
    obtain ⟨L, hL⟩ := odd_pow_mul_odd z p m
    have hm_mul : ((a * ((2 * (z : ℂ) + 1) ^ p)⁻¹ + 1 - 2 * (j : ℂ) / (2 * z + 1)) / 2 + l) *
          (2 * (2 * (z : ℂ) + 1) ^ (p + 1)) =
        (2 * (z : ℂ) + 1) * a + (2 * (L : ℂ) + 1) := by
      rw [← hL, hm_eq, pow_succ]; field_simp [hq, pow_ne_zero p hq]; ring
    rw [h0, zero_mul] at hm_mul; exact ha L hm_mul.symm
  · let m : ℕ := z + l + 2 * z * l + j
    have hm_eq : (2 * (m : ℂ) + 1) = (2 * (z : ℂ) + 1) * (2 * (l : ℂ) + 1) + 2 * (j : ℂ) := by
      dsimp [m]; push_cast; ring
    obtain ⟨L, hL⟩ := odd_pow_mul_odd z p m
    have hm_mul : ((j : ℂ) / (2 * z + 1) + (a * ((2 * (z : ℂ) + 1) ^ p)⁻¹ + 1) / 2 + l) *
          (2 * (2 * (z : ℂ) + 1) ^ (p + 1)) =
        (2 * (z : ℂ) + 1) * a + (2 * (L : ℂ) + 1) := by
      rw [← hL, hm_eq, pow_succ]; field_simp [hq, pow_ne_zero p hq]; ring
    rw [h0, zero_mul] at hm_mul; exact ha L hm_mul.symm
  · have hm_mul : ((2 * (z : ℂ) * a + a + 1) / 2 + l) * 2 =
        (2 * (z : ℂ) + 1) * a + (2 * (l : ℂ) + 1) := by ring
    rw [h0, zero_mul] at hm_mul; exact ha l hm_mul.symm

private lemma lerchZeta_double_sum_log_of_contour {a₀ m : ℂ} (ha₀ : a₀ ≠ 0) (hm : 0 < m.im)
    (k n z : ℕ)
    (hlog : ∀ l : ℕ, (2 * (z : ℂ) + 1) * (-I * Complex.log a₀) + (2 * (l : ℂ) + 1) ≠ 0) :
    let a := -I * Complex.log a₀
    (∑ p ∈ Finset.range (n + 1),
        ((-1 : ℂ) ^ (z + 1) + 1) * (((2 * (z : ℂ) + 1) ^ p) ^ (k : ℂ)) *
          Complex.exp (I * m * (2 * z + 1) ^ p) *
          Complex.lerchZeta (-Complex.exp (2 * I * m * (2 * z + 1) ^ p)) (-(k : ℂ))
            ((a * ((2 * (z : ℂ) + 1) ^ p)⁻¹ + 1) / 2)) +
      (∑ p ∈ Finset.range (n + 1), ∑ j ∈ Finset.Icc 1 z,
        (-1 : ℂ) ^ (j + z + 1) * (((2 * (z : ℂ) + 1) ^ p) ^ (k : ℂ)) *
          Complex.exp (I * m * (-2 * (j : ℂ) + 2 * z + 1) *
            ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1))) *
          (Complex.lerchZeta (-Complex.exp (2 * I * m * (2 * z + 1) ^ p)) (-(k : ℂ))
              ((a * ((2 * (z : ℂ) + 1) ^ p)⁻¹ + 1 - 2 * (j : ℂ) / (2 * z + 1)) / 2) +
            Complex.exp (4 * I * (j : ℂ) * m * ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1))) *
              Complex.lerchZeta (-Complex.exp (2 * I * m * (2 * z + 1) ^ p)) (-(k : ℂ))
                ((j : ℂ) / (2 * z + 1) + (a * ((2 * (z : ℂ) + 1) ^ p)⁻¹ + 1) / 2))) =
      (((2 * (z : ℂ) + 1) ^ n) ^ (k : ℂ)) * Complex.exp (I * m * (2 * z + 1) ^ n) *
        Complex.lerchZeta (-Complex.exp (2 * I * m * (2 * z + 1) ^ n)) (-(k : ℂ))
          ((a * ((2 * (z : ℂ) + 1) ^ n)⁻¹ + 1) / 2) -
      ((1 / (2 * (z : ℂ) + 1)) ^ (k : ℂ)) * Complex.exp (I * m / (2 * z + 1)) *
        Complex.lerchZeta (-Complex.exp (2 * I * m / (2 * z + 1))) (-(k : ℂ))
          ((2 * (z : ℂ) * a + a + 1) / 2) := by
  intro a
  let r : ℝ := m.im / 2
  have hr : 0 < r := half_pos hm
  have hrm : r < m.im := half_lt_self hm
  have hq : (2 * (z : ℂ) + 1) ≠ 0 := odd_nat_ne_zero z
  obtain ⟨hnp1, hnp2, hnp3, hnp4⟩ := contour_nonpole_all hlog
  have hv_arg1 (p : ℕ) : (1 / 2 : ℂ) * ((2 * (z : ℂ) + 1) ^ p)⁻¹ *
      ((2 * (z : ℂ) + 1) ^ p - I * Complex.log a₀) =
      (a * ((2 * (z : ℂ) + 1) ^ p)⁻¹ + 1) / 2 := by
    dsimp [a]; field_simp [pow_ne_zero p hq]; ring
  have hv_arg2 (p j : ℕ) : (1 / 2 : ℂ) * ((2 * (z : ℂ) + 1) ^ p)⁻¹ *
      (-2 * (j : ℂ) * ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1)) +
        (2 * (z : ℂ) + 1) ^ p - I * Complex.log a₀) =
      (a * ((2 * (z : ℂ) + 1) ^ p)⁻¹ + 1 - 2 * (j : ℂ) / (2 * z + 1)) / 2 := by
    dsimp [a]
    have hpow : ((2 * (z : ℂ) + 1) ^ p)⁻¹ * ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1)) =
        (2 * (z : ℂ) + 1)⁻¹ := by
      rw [← zpow_natCast, ← zpow_neg, ← zpow_add₀ hq, show -(p : ℤ) + ((p : ℤ) - 1) = -1 by ring,
        zpow_neg_one]
    linear_combination -(j : ℂ) * hpow +
      (by field_simp [pow_ne_zero p hq, hq]; ring :
        (1 / 2 : ℂ) * ((2 * (z : ℂ) + 1) ^ p)⁻¹ *
          ((2 * (z : ℂ) + 1) ^ p - I * Complex.log a₀) - (j : ℂ) * (2 * (z : ℂ) + 1)⁻¹ =
        ((-I * Complex.log a₀) * ((2 * (z : ℂ) + 1) ^ p)⁻¹ + 1 -
          2 * (j : ℂ) / (2 * z + 1)) / 2)
  have hv_arg3 (p j : ℕ) : (1 / 2 : ℂ) * ((2 * (z : ℂ) + 1) ^ p)⁻¹ *
      (2 * (j : ℂ) * ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1)) +
        (2 * (z : ℂ) + 1) ^ p - I * Complex.log a₀) =
      (j : ℂ) / (2 * z + 1) + (a * ((2 * (z : ℂ) + 1) ^ p)⁻¹ + 1) / 2 := by
    dsimp [a]
    have hpow : ((2 * (z : ℂ) + 1) ^ p)⁻¹ * ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1)) =
        (2 * (z : ℂ) + 1)⁻¹ := by
      rw [← zpow_natCast, ← zpow_neg, ← zpow_add₀ hq, show -(p : ℤ) + ((p : ℤ) - 1) = -1 by ring,
        zpow_neg_one]
    linear_combination (j : ℂ) * hpow +
      (by field_simp [pow_ne_zero p hq, hq]; ring :
        (1 / 2 : ℂ) * ((2 * (z : ℂ) + 1) ^ p)⁻¹ *
          ((2 * (z : ℂ) + 1) ^ p - I * Complex.log a₀) + (j : ℂ) * (2 * (z : ℂ) + 1)⁻¹ =
        (j : ℂ) / (2 * z + 1) + ((-I * Complex.log a₀) * ((2 * (z : ℂ) + 1) ^ p)⁻¹ + 1) / 2)
  have hv_arg4 : (1 / 2 : ℂ) * (2 * (z : ℂ) + 1) * ((2 * (z : ℂ) + 1)⁻¹ - I * Complex.log a₀) =
      (2 * (z : ℂ) * a + a + 1) / 2 := by
    dsimp [a]; field_simp [hq]; ring
  have hls1 := contour_lhs_first ha₀ hr hrm k n z fun p _ y ↦ hv_arg1 p ▸ hnp1 p y
  have hls2 := contour_lhs_second ha₀ hr hrm k n z fun p _ j hj ↦
    ⟨fun y ↦ hv_arg2 p j ▸ hnp2 p j hj y, fun y ↦ hv_arg3 p j ▸ hnp3 p j hj y⟩
  have hrs1 := contour_rhs_first ha₀ hr hrm k z fun y ↦ hv_arg4 ▸ hnp4 y
  have hrs2 := contour_rhs_second ha₀ hr hrm k n z fun y ↦ hv_arg1 n ▸ hnp1 n y
  have hsec := contour_secant_sum a₀ hr hrm k n z
  have hint_ls1 : CircleIntegrable (fun w : ℂ ↦ ∑ p ∈ Finset.range (n + 1),
      ((-1 : ℂ) ^ (z + 1) + 1) * a₀ ^ w * w ^ (-(k : ℤ) - 1) *
        (Complex.cos ((m + w) * (2 * z + 1) ^ p))⁻¹) 0 r :=
    circleIntegrable_finset_sum _ fun p _ ↦ circleIntegrable_lhs_first_term ha₀ hr hrm k z p
  have hint_ls2 : CircleIntegrable (fun w : ℂ ↦ ∑ p ∈ Finset.range (n + 1),
      ∑ j ∈ Finset.Icc 1 z, 2 * a₀ ^ w * (-1 : ℂ) ^ (j + z + 1) * w ^ (-(k : ℤ) - 1) *
        (Complex.cos ((m + w) * (2 * z + 1) ^ p))⁻¹ *
        Complex.cos (2 * (j : ℂ) * (m + w) * ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1)))) 0 r :=
    circleIntegrable_finset_sum _ fun p _ ↦ circleIntegrable_finset_sum _ fun j _ ↦
      circleIntegrable_lhs_second_term ha₀ hr hrm k z p j
  have hint_rs1 : CircleIntegrable (fun w : ℂ ↦ a₀ ^ w * w ^ (-(k : ℤ) - 1) *
      (Complex.cos ((m + w) / (2 * z + 1)))⁻¹) 0 r :=
    (circleIntegrable_congr fun _ _ ↦ by
      simp only [ofReal_inv, ofReal_add, ofReal_mul, ofReal_ofNat, ofReal_natCast, ofReal_one,
        div_eq_mul_inv]; ring).mp
      (circleIntegrable_sec_term ha₀ (b := (2 * (z : ℝ) + 1)⁻¹) (inv_pos.mpr (by positivity))
        hr hrm k 1)
  have hint_rs2 : CircleIntegrable (fun w : ℂ ↦ a₀ ^ w * w ^ (-(k : ℤ) - 1) *
      (Complex.cos ((m + w) * (2 * z + 1) ^ n))⁻¹) 0 r :=
    (circleIntegrable_congr fun _ _ ↦ by
      simp only [ofReal_pow, ofReal_add, ofReal_mul, ofReal_ofNat, ofReal_natCast, ofReal_one]
      ring).mp
      (circleIntegrable_sec_term ha₀ (b := (2 * (z : ℝ) + 1) ^ n) (by positivity) hr hrm k 1)
  have hcomb_lhs :
      (2 * Real.pi * I)⁻¹ * (∮ w in C(0, r), ∑ p ∈ Finset.range (n + 1),
          ((-1 : ℂ) ^ (z + 1) + 1) * a₀ ^ w * w ^ (-(k : ℤ) - 1) *
            (Complex.cos ((m + w) * (2 * z + 1) ^ p))⁻¹) +
        (2 * Real.pi * I)⁻¹ * (∮ w in C(0, r), ∑ p ∈ Finset.range (n + 1),
          ∑ j ∈ Finset.Icc 1 z, 2 * a₀ ^ w * (-1 : ℂ) ^ (j + z + 1) * w ^ (-(k : ℤ) - 1) *
            (Complex.cos ((m + w) * (2 * z + 1) ^ p))⁻¹ *
            Complex.cos (2 * (j : ℂ) * (m + w) * ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1)))) =
      (2 * Real.pi * I)⁻¹ *
        (∮ w in C(0, r), ∑ p ∈ Finset.range (n + 1), a₀ ^ w * w ^ (-1 - (k : ℤ)) *
          (((1 : ℂ) + (-1 : ℂ) ^ (1 + z)) * (Complex.cos ((m + w) * (1 + 2 * z) ^ p))⁻¹ +
            ∑ j ∈ Finset.Icc 1 z, 2 * (-1 : ℂ) ^ (1 + j + z) *
              Complex.cos (2 * (j : ℂ) * (m + w) * ((1 + 2 * (z : ℂ)) ^ (-1 + (p : ℤ)))) *
              (Complex.cos ((m + w) * (1 + 2 * z) ^ p))⁻¹)) := by
    rw [← mul_add, ← circleIntegral.integral_add hint_ls1 hint_ls2]
    congr 1
    refine circleIntegral.integral_congr hr.le fun w _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [mul_add, Finset.mul_sum, show (-1 - (k : ℤ)) = (-(k : ℤ) - 1) by ring,
      add_comm (z : ℕ) 1, show (1 : ℂ) + 2 * z = 2 * z + 1 by ring,
      show (-1 : ℤ) + (p : ℤ) = (p : ℤ) - 1 by ring]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show 1 + j + z = j + z + 1 by omega]; ring
  have hcomb_rhs :
      (2 * Real.pi * I)⁻¹ *
        (∮ w in C(0, r), a₀ ^ w * w ^ (-(k : ℤ) - 1) *
          ((Complex.cos ((m + w) * (2 * z + 1) ^ n))⁻¹ -
            (Complex.cos ((m + w) / (2 * z + 1)))⁻¹)) =
      (2 * Real.pi * I)⁻¹ *
        (∮ w in C(0, r), a₀ ^ w * w ^ (-(k : ℤ) - 1) *
          (Complex.cos ((m + w) * (2 * z + 1) ^ n))⁻¹) +
      (-(2 * Real.pi * I)⁻¹ *
        ∮ w in C(0, r), a₀ ^ w * w ^ (-(k : ℤ) - 1) *
          (Complex.cos ((m + w) / (2 * z + 1)))⁻¹) := by
    rw [show (∮ w in C(0, r), a₀ ^ w * w ^ (-(k : ℤ) - 1) *
          ((Complex.cos ((m + w) * (2 * z + 1) ^ n))⁻¹ -
            (Complex.cos ((m + w) / (2 * z + 1)))⁻¹)) =
        ∮ w in C(0, r), (a₀ ^ w * w ^ (-(k : ℤ) - 1) *
            (Complex.cos ((m + w) * (2 * z + 1) ^ n))⁻¹ -
          a₀ ^ w * w ^ (-(k : ℤ) - 1) * (Complex.cos ((m + w) / (2 * z + 1)))⁻¹) from
        circleIntegral.integral_congr hr.le fun _ _ ↦ mul_sub _ _ _,
      circleIntegral.integral_sub hint_rs2 hint_rs1]
    ring
  have hmaster :=
    ((congrArg₂ (· + ·) hls1 hls2).trans (hcomb_lhs.trans (hsec.trans hcomb_rhs))).trans
      (congrArg₂ (· + ·) hrs2.symm hrs1.symm)
  let Ck : ℂ := (k ! : ℂ)⁻¹ * 2 ^ (k + 1) * I ^ k
  have hCk_ne : Ck ≠ 0 := mul_ne_zero (mul_ne_zero
    (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)))
    (pow_ne_zero _ two_ne_zero)) (pow_ne_zero _ I_ne_zero)
  refine mul_left_cancel₀ hCk_ne ?_
  simp_rw [hv_arg1, hv_arg2, hv_arg3, hv_arg4] at hmaster
  have hexp_diff (p j : ℕ) : (2 * (z : ℂ) + 1) ^ p -
      2 * (j : ℂ) * ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1)) =
      (-2 * (j : ℂ) + 2 * z + 1) * ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1)) := by
    have h1 : (2 * (z : ℂ) + 1) * ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1)) = (2 * (z : ℂ) + 1) ^ p := by
      rw [← zpow_one_add₀ hq, show (1 : ℤ) + ((p : ℤ) - 1) = (p : ℤ) by ring, zpow_natCast]
    linear_combination -h1
  simp only [Complex.cpow_natCast, mul_add Ck, mul_sub Ck, Finset.mul_sum]
  refine Eq.trans ?_ (Eq.trans hmaster ?_)
  · congr 1
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      dsimp [Ck]; rw [mul_pow]; ring
    · refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [Ck]; rw [mul_pow, hexp_diff p j, ← mul_assoc (I * m)]; ring
  · rw [div_eq_mul_inv I, mul_pow, mul_pow, one_div]
    dsimp [Ck]; ring

private noncomputable def lerchAffineEntire (Z : ℂ) (k : ℕ) (α β a : ℂ) : ℂ :=
  ∑ d ∈ Finset.range (k + 1),
    ((k.choose d : ℂ) * ∑' l : ℕ, (l : ℂ) ^ (k - d) * Z ^ l) * (α * a + β) ^ d

private lemma differentiable_lerchAffineEntire (Z : ℂ) (k : ℕ) (α β : ℂ) :
    Differentiable ℂ (lerchAffineEntire Z k α β) := by
  unfold lerchAffineEntire
  fun_prop

private lemma lerchZeta_neg_natCast_eq_entire {Z : ℂ} (hZ : ‖Z‖ < 1) (k : ℕ) (α β a : ℂ)
    (hv : ∀ l : ℕ, (α * a + β) + l ≠ 0) :
    Complex.lerchZeta Z (-(k : ℂ)) (α * a + β) = lerchAffineEntire Z k α β a := by
  rw [Complex.lerchZeta_eq_tsum hZ hv]
  have hterm (l : ℕ) : ((α * a + β) + (l : ℂ)) ^ (-(-(k : ℂ))) * Z ^ l =
      ∑ d ∈ Finset.range (k + 1),
        ((k.choose d : ℂ) * (α * a + β) ^ d) * ((l : ℂ) ^ (k - d) * Z ^ l) := by
    rw [neg_neg, Complex.cpow_natCast, add_pow, Finset.sum_mul]
    exact Finset.sum_congr rfl fun d _ ↦ by ring
  have hsum_d : ∀ d ∈ Finset.range (k + 1),
      Summable (fun l : ℕ ↦
        ((k.choose d : ℂ) * (α * a + β) ^ d) * ((l : ℂ) ^ (k - d) * Z ^ l)) :=
    fun d _ ↦ (summable_pow_mul_geometric_of_norm_lt_one (k - d) hZ).mul_left _
  simp_rw [hterm]
  rw [Summable.tsum_finsetSum hsum_d]
  dsimp [lerchAffineEntire]
  exact Finset.sum_congr rfl fun d _ ↦ by rw [tsum_mul_left]; ring

private lemma lerchZeta_eq_entire_of_eq {Z : ℂ} (hZ : ‖Z‖ < 1) (k : ℕ) (α β b v : ℂ)
    (hv_eq : v = α * b + β) (hv : ∀ l : ℕ, v + l ≠ 0) :
    Complex.lerchZeta Z (-(k : ℂ)) v = lerchAffineEntire Z k α β b :=
  hv_eq ▸ lerchZeta_neg_natCast_eq_entire hZ k α β b (hv_eq ▸ hv)

private lemma eq_of_entire_of_eq_on_im_axis {F G : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hG : Differentiable ℂ G) (h : ∀ y : ℝ, F (I * (y : ℂ)) = G (I * (y : ℂ))) (a : ℂ) :
    F a = G a := by
  have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), F w = G w := by
    let u : ℕ → ℂ := fun m ↦ I * (((1 / ((m : ℝ) + 1) : ℝ) : ℂ))
    have hu_tend : Tendsto u atTop (𝓝[≠] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.Eventually.of_forall fun m ↦ ?_⟩
      · have h0 : I * ((0 : ℝ) : ℂ) = 0 := by simp
        rw [← h0]
        exact (((continuous_ofReal.tendsto 0).comp
          tendsto_one_div_add_atTop_nhds_zero_nat).const_mul I)
      · exact mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr (by positivity))
    have hev : ∀ᶠ m : ℕ in atTop, F (u m) = G (u m) :=
      Filter.Eventually.of_forall fun m ↦ h (1 / ((m : ℝ) + 1))
    exact hu_tend.frequently hev.frequently
  exact (analyticOnNhd_univ_iff_differentiable.mpr hF).eqOn_of_preconnected_of_frequently_eq
    (analyticOnNhd_univ_iff_differentiable.mpr hG) isPreconnected_univ (Set.mem_univ 0) hfreq
    (Set.mem_univ a)

/-- Contour-integral derivation of the double finite summation formula for the Hurwitz–Lerch
transcendent for natural exponent $k \in \mathbb{N}$, $\mathrm{Im}(m) > 0$, $n, z \in \mathbb{N}$,
and all $a \in \mathbb{C}$ avoiding the nonpositive-integer Lerch poles
$(2 z + 1) a + (2 l + 1) \ne 0$. -/
theorem lerchZeta_double_sum_of_contour (k : ℕ) (a m : ℂ) (n z : ℕ) (hm : 0 < m.im)
    (ha : ∀ l : ℕ, (2 * (z : ℂ) + 1) * a + (2 * (l : ℂ) + 1) ≠ 0) :
    (∑ p ∈ Finset.range (n + 1),
        ((-1 : ℂ) ^ (z + 1) + 1) * (((2 * (z : ℂ) + 1) ^ p) ^ (k : ℂ)) *
          Complex.exp (I * m * (2 * z + 1) ^ p) *
          Complex.lerchZeta (-Complex.exp (2 * I * m * (2 * z + 1) ^ p)) (-(k : ℂ))
            ((a * ((2 * (z : ℂ) + 1) ^ p)⁻¹ + 1) / 2)) +
      (∑ p ∈ Finset.range (n + 1), ∑ j ∈ Finset.Icc 1 z,
        (-1 : ℂ) ^ (j + z + 1) * (((2 * (z : ℂ) + 1) ^ p) ^ (k : ℂ)) *
          Complex.exp (I * m * (-2 * (j : ℂ) + 2 * z + 1) *
            ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1))) *
          (Complex.lerchZeta (-Complex.exp (2 * I * m * (2 * z + 1) ^ p)) (-(k : ℂ))
              ((a * ((2 * (z : ℂ) + 1) ^ p)⁻¹ + 1 - 2 * (j : ℂ) / (2 * z + 1)) / 2) +
            Complex.exp (4 * I * (j : ℂ) * m * ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1))) *
              Complex.lerchZeta (-Complex.exp (2 * I * m * (2 * z + 1) ^ p)) (-(k : ℂ))
                ((j : ℂ) / (2 * z + 1) + (a * ((2 * (z : ℂ) + 1) ^ p)⁻¹ + 1) / 2))) =
      (((2 * (z : ℂ) + 1) ^ n) ^ (k : ℂ)) * Complex.exp (I * m * (2 * z + 1) ^ n) *
        Complex.lerchZeta (-Complex.exp (2 * I * m * (2 * z + 1) ^ n)) (-(k : ℂ))
          ((a * ((2 * (z : ℂ) + 1) ^ n)⁻¹ + 1) / 2) -
      ((1 / (2 * (z : ℂ) + 1)) ^ (k : ℂ)) * Complex.exp (I * m / (2 * z + 1)) *
        Complex.lerchZeta (-Complex.exp (2 * I * m / (2 * z + 1))) (-(k : ℂ))
          ((2 * (z : ℂ) * a + a + 1) / 2) := by
  have hz_pow (p : ℕ) : ‖-Complex.exp (2 * I * m * (2 * z + 1) ^ p)‖ < 1 := by
    have hre : (2 * I * m * (2 * (z : ℂ) + 1) ^ p).re = -2 * (2 * (z : ℝ) + 1) ^ p * m.im := by
      rw [show 2 * I * m * (2 * (z : ℂ) + 1) ^ p =
        I * (((2 * (2 * (z : ℝ) + 1) ^ p : ℝ) : ℂ) * m) by push_cast; ring,
        I_mul_re, im_ofReal_mul]; ring
    rw [norm_neg, Complex.norm_exp, hre]
    exact Real.exp_lt_one_iff.mpr
      (by nlinarith [show (0 : ℝ) < (2 * (z : ℝ) + 1) ^ p by positivity])
  have hz_bot : ‖-Complex.exp (2 * I * m / (2 * z + 1))‖ < 1 := by
    have hre : (2 * I * m / (2 * (z : ℂ) + 1)).re = -2 * (2 * (z : ℝ) + 1)⁻¹ * m.im := by
      rw [div_eq_mul_inv, show 2 * I * m * (2 * (z : ℂ) + 1)⁻¹ =
        I * (((2 * (2 * (z : ℝ) + 1)⁻¹ : ℝ) : ℂ) * m) by push_cast; ring,
        I_mul_re, im_ofReal_mul]; ring
    rw [norm_neg, Complex.norm_exp, hre]
    exact Real.exp_lt_one_iff.mpr
      (by nlinarith [show (0 : ℝ) < (2 * (z : ℝ) + 1)⁻¹ from inv_pos.mpr (by positivity)])
  let q : ℂ := 2 * (z : ℂ) + 1
  let Zp (p : ℕ) : ℂ := -Complex.exp (2 * I * m * q ^ p)
  let Zb : ℂ := -Complex.exp (2 * I * m / q)
  let F (b : ℂ) : ℂ :=
    (∑ p ∈ Finset.range (n + 1),
      ((-1 : ℂ) ^ (z + 1) + 1) * ((q ^ p) ^ (k : ℂ)) * Complex.exp (I * m * q ^ p) *
        lerchAffineEntire (Zp p) k ((q ^ p)⁻¹ / 2) (1 / 2) b) +
    (∑ p ∈ Finset.range (n + 1), ∑ j ∈ Finset.Icc 1 z,
      (-1 : ℂ) ^ (j + z + 1) * ((q ^ p) ^ (k : ℂ)) *
        Complex.exp (I * m * (-2 * (j : ℂ) + 2 * z + 1) * (q ^ ((p : ℤ) - 1))) *
        (lerchAffineEntire (Zp p) k ((q ^ p)⁻¹ / 2) ((1 - 2 * (j : ℂ) / q) / 2) b +
          Complex.exp (4 * I * (j : ℂ) * m * (q ^ ((p : ℤ) - 1))) *
            lerchAffineEntire (Zp p) k ((q ^ p)⁻¹ / 2) ((j : ℂ) / q + 1 / 2) b))
  let G (b : ℂ) : ℂ :=
    ((q ^ n) ^ (k : ℂ)) * Complex.exp (I * m * q ^ n) *
      lerchAffineEntire (Zp n) k ((q ^ n)⁻¹ / 2) (1 / 2) b -
    ((1 / q) ^ (k : ℂ)) * Complex.exp (I * m / q) *
      lerchAffineEntire Zb k (q / 2) (1 / 2) b
  have hF_diff : Differentiable ℂ F := by
    dsimp [F]
    have hd := differentiable_lerchAffineEntire
    fun_prop
  have hG_diff : Differentiable ℂ G := by
    dsimp [G]
    have hd := differentiable_lerchAffineEntire
    fun_prop
  have heval_eq : ∀ b : ℂ, (∀ l : ℕ, (2 * (z : ℂ) + 1) * b + (2 * (l : ℂ) + 1) ≠ 0) →
      ((∑ p ∈ Finset.range (n + 1),
          ((-1 : ℂ) ^ (z + 1) + 1) * ((q ^ p) ^ (k : ℂ)) * Complex.exp (I * m * q ^ p) *
            Complex.lerchZeta (Zp p) (-(k : ℂ)) ((b * (q ^ p)⁻¹ + 1) / 2)) +
        (∑ p ∈ Finset.range (n + 1), ∑ j ∈ Finset.Icc 1 z,
          (-1 : ℂ) ^ (j + z + 1) * ((q ^ p) ^ (k : ℂ)) *
            Complex.exp (I * m * (-2 * (j : ℂ) + 2 * z + 1) * (q ^ ((p : ℤ) - 1))) *
            (Complex.lerchZeta (Zp p) (-(k : ℂ))
                ((b * (q ^ p)⁻¹ + 1 - 2 * (j : ℂ) / q) / 2) +
              Complex.exp (4 * I * (j : ℂ) * m * (q ^ ((p : ℤ) - 1))) *
                Complex.lerchZeta (Zp p) (-(k : ℂ))
                  ((j : ℂ) / q + (b * (q ^ p)⁻¹ + 1) / 2))) = F b) ∧
      (((q ^ n) ^ (k : ℂ)) * Complex.exp (I * m * q ^ n) *
          Complex.lerchZeta (Zp n) (-(k : ℂ)) ((b * (q ^ n)⁻¹ + 1) / 2) -
        ((1 / q) ^ (k : ℂ)) * Complex.exp (I * m / q) *
          Complex.lerchZeta Zb (-(k : ℂ)) ((2 * (z : ℂ) * b + b + 1) / 2) = G b) := by
    intro b hb
    obtain ⟨hb1, hb2, hb3, hb4⟩ := contour_nonpole_all hb
    dsimp [F, G, Zp, Zb, q]
    refine ⟨congrArg₂ (· + ·) (Finset.sum_congr rfl fun p _ ↦ ?_)
        (Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_),
      congrArg₂ (· - ·) ?_ ?_⟩
    · rw [lerchZeta_eq_entire_of_eq (hz_pow p) k (((2 * (z : ℂ) + 1) ^ p)⁻¹ / 2) (1 / 2) b _
        (by ring) (hb1 p)]
    · rw [lerchZeta_eq_entire_of_eq (hz_pow p) k (((2 * (z : ℂ) + 1) ^ p)⁻¹ / 2)
          ((1 - 2 * (j : ℂ) / (2 * z + 1)) / 2) b _ (by ring) (hb2 p j hj),
        lerchZeta_eq_entire_of_eq (hz_pow p) k (((2 * (z : ℂ) + 1) ^ p)⁻¹ / 2)
          ((j : ℂ) / (2 * z + 1) + 1 / 2) b _ (by ring) (hb3 p j hj)]
    · rw [lerchZeta_eq_entire_of_eq (hz_pow n) k (((2 * (z : ℂ) + 1) ^ n)⁻¹ / 2) (1 / 2) b _
        (by ring) (hb1 n)]
    · rw [lerchZeta_eq_entire_of_eq hz_bot k ((2 * (z : ℂ) + 1) / 2) (1 / 2) b _
        (by ring) hb4]
  have hFG : F a = G a := by
    refine eq_of_entire_of_eq_on_im_axis hF_diff hG_diff (fun y ↦ ?_) a
    let a₀ : ℂ := ((Real.exp (-y) : ℝ) : ℂ)
    have ha₀_ne : a₀ ≠ 0 := ofReal_ne_zero.mpr (Real.exp_pos (-y)).ne'
    have hlog_eq : -I * Complex.log a₀ = I * (y : ℂ) := by
      dsimp [a₀]
      rw [← Complex.ofReal_log (Real.exp_pos (-y)).le, Real.log_exp, ofReal_neg]
      ring
    have hy_np : ∀ l : ℕ, (2 * (z : ℂ) + 1) * (I * (y : ℂ)) + (2 * (l : ℂ) + 1) ≠ 0 := by
      intro l h0
      have hre : 2 * (l : ℝ) + 1 = 0 := by simpa using congrArg Complex.re h0
      linarith [Nat.cast_nonneg (α := ℝ) l]
    have hcont := lerchZeta_double_sum_log_of_contour ha₀_ne hm k n z (hlog_eq ▸ hy_np)
    dsimp only at hcont
    rw [hlog_eq] at hcont
    obtain ⟨hl, hr⟩ := heval_eq (I * (y : ℂ)) hy_np
    exact hl.symm.trans (hcont.trans hr)
  obtain ⟨hl, hr⟩ := heval_eq a ha
  exact hl.trans (hFG.trans hr.symm)

end Papers.arxiv_2309_03342

end
