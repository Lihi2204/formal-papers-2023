module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Heim, Markus Neuhauser, Robert
   Troeger, "Zeros Transfer For Recursively defined Polynomials", arXiv:2304.02694,
   https://arxiv.org/abs/2304.02694v1, DOI: https://doi.org/10.1007/s40993-023-00480-8. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.DiscreteOrthogonality
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2304_02694.GeneratingSeries

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Papers.arxiv_2304_02694.ZeroTransfer

/-!
# Bounds on the Zeros of Physicists' Hermite Polynomials via Zero Transfer

Explicit factorial sum representations of physicists' Hermite polynomials $H_n(X)$, the truncated
arithmetic function $g(1) = g(2) = 1$, $g(n) = 0$ ($n \ge 3$), formal generating-series and
polynomial evaluation bridges connecting $Q_n^g(-x^2)$ to Chebyshev polynomials of the second kind
$U_n(x / 2)$ and $P_n^g(-2x^2)$ to $H_n(x)$, the zero-transfer upper bound
$|x| \le \cos(\pi / (n + 1)) \sqrt{2n - 2}$ ($n \ge 2$) for all zeros of $H_n$ (with sharpness at
$n = 2$), and its Landau $O(n^{-3/2})$ asymptotic expansion from B. Heim, M. Neuhauser, and
R. Tröger, *Zeros Transfer For Recursively defined Polynomials* (`arXiv:2304.02694v1`,
`HNT_2023_Transfer_04042023.tex`).

## Main declarations
- Szegő factorial sum, low-degree forms, and real-root reduction:
  `aeval_physicistsHermite_eq_factorial_mul_sum`, `map_physicistsHermite_eq_factorial_mul_sum`,
  `physicistsHermite_low_degree`, `aeval_physicistsHermite_low_degree`,
  `im_eq_zero_of_aeval_physicistsHermite_eq_zero`, `aeval_re_physicistsHermite_eq_zero`.
- Truncated arithmetic function $g$ and three-term recurrences: `hermiteTruncArith`,
  `isNormalizedArith_hermiteTruncArith`, `isNonnegArith_hermiteTruncArith`,
  `not_isPosArith_hermiteTruncArith`, `volterraPoly_hermiteTruncArith_add_two`,
  `eval_volterraPoly_hermiteTruncArith_add_two`, `C_mul_hereditaryPoly_hermiteTruncArith_add_two`,
  `mul_eval_hereditaryPoly_hermiteTruncArith_add_two`.
- Generating-series and evaluation bridges: `arithSeries_hermiteTruncArith`,
  `one_add_X_mul_volterraSeries_hermiteTruncArith_neg_sq`,
  `chebyshevKernel_mul_volterraSeries_hermiteTruncArith_neg_sq`,
  `eval_volterraPoly_hermiteTruncArith_neg_sq`, `volterraSeries_hermiteTruncArith_neg_sq_eq`,
  `hereditarySeries_hermiteTruncArith_neg_two_mul_sq_eq_subst_exp`,
  `eval_hereditaryPoly_hermiteTruncArith_neg_two_mul_sq`,
  `hereditarySeries_hermiteTruncArith_neg_two_mul_sq_eq`, `subst_exp_eq_hermite_powerSeries`.
- Zero-transfer bound, degree-$2$ sharpness, and $O(n^{-3/2})$ asymptotics:
  `eval_chebyshevU_pos_of_cos_lt`, `abs_le_two_mul_cos_of_eval_chebyshevU_half_eq_zero`,
  `sq_le_four_mul_cos_sq_of_eval_chebyshevU_half_eq_zero`,
  `alternating_eval_volterraPoly_hermiteTruncArith_pos`,
  `alternating_eval_hereditaryPoly_hermiteTruncArith_pos`,
  `two_mul_sq_le_of_aeval_physicistsHermite_eq_zero`,
  `abs_le_cos_mul_sqrt_of_aeval_physicistsHermite_eq_zero`, `abs_hermiteZero_le_cos_mul_sqrt`,
  `norm_le_cos_mul_sqrt_of_aeval_physicistsHermite_eq_zero`,
  `physicistsHermite_two_root_bound_sharp`, `abs_cos_mul_sqrt_sub_le`,
  `cos_mul_sqrt_sub_isBigO`, `cos_mul_sqrt_sub_rpow_isBigO`.

## Source correspondence
Source file: `HNT_2023_Transfer_04042023.tex` (`arXiv:2304.02694v1`):
- Section 3.4, Szegő (5.5.4) expansion, $H_0, \dots, H_3$, and reality of zeros (lines 1024–1031):
  `aeval_physicistsHermite_eq_factorial_mul_sum`, `map_physicistsHermite_eq_factorial_mul_sum`,
  `physicistsHermite_low_degree`, `aeval_physicistsHermite_low_degree`,
  `im_eq_zero_of_aeval_physicistsHermite_eq_zero`.
- Section 3.4, Corollary 3.1 and transfer-lemma proof (lines 1037–1093): `hermiteTruncArith`,
  `chebyshevKernel_mul_volterraSeries_hermiteTruncArith_neg_sq`,
  `eval_volterraPoly_hermiteTruncArith_neg_sq`,
  `abs_le_two_mul_cos_of_eval_chebyshevU_half_eq_zero`,
  `sq_le_four_mul_cos_sq_of_eval_chebyshevU_half_eq_zero`,
  `hereditarySeries_hermiteTruncArith_neg_two_mul_sq_eq_subst_exp`,
  `eval_hereditaryPoly_hermiteTruncArith_neg_two_mul_sq`,
  `two_mul_sq_le_of_aeval_physicistsHermite_eq_zero`,
  `abs_le_cos_mul_sqrt_of_aeval_physicistsHermite_eq_zero`, `abs_hermiteZero_le_cos_mul_sqrt`,
  `norm_le_cos_mul_sqrt_of_aeval_physicistsHermite_eq_zero`,
  `physicistsHermite_two_root_bound_sharp`.
- Section 3.4, Remark asymptotic expansion (lines 1095–1114):
  `abs_cos_mul_sqrt_sub_le`, `cos_mul_sqrt_sub_isBigO`, `cos_mul_sqrt_sub_rpow_isBigO`.

## Formalization Notes
None.
-/

public section

open Asymptotics Filter PaperLib.Polynomial Polynomial
open scoped Nat Polynomial PowerSeries

namespace Papers.arxiv_2304_02694

/-! ### Factorial sum representation, low-degree forms, and real-root reduction for $H_n$ -/

/-- Pointwise factorial sum expansion of the $n$-th physicists' Hermite polynomial over any
characteristic-zero field $K$:
$H_n(x) = n! \sum_{k=0}^{\lfloor n / 2 \rfloor} \frac{(-1)^k}{k!\, (n - 2k)!}\, (2x)^{n - 2k}$. -/
theorem aeval_physicistsHermite_eq_factorial_mul_sum {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (x : K) :
    aeval x (physicistsHermite n) =
      (n ! : K) * ∑ k ∈ Finset.range (n / 2 + 1),
        ((-1 : K) ^ k / ((k ! : K) * ((n - 2 * k)! : K))) * (2 * x) ^ (n - 2 * k) := by
  rw [aeval_physicistsHermite_eq_sum_range_div, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Polynomial factorial sum expansion of `physicistsHermite n` mapped into $K[X]$ over any
characteristic-zero field $K$:
$H_n(X) = n! \sum_{k=0}^{\lfloor n / 2 \rfloor} \frac{(-1)^k}{k!\, (n - 2k)!}\, (2X)^{n - 2k}$. -/
theorem map_physicistsHermite_eq_factorial_mul_sum {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    (physicistsHermite n).map (Int.castRingHom K) =
      C (n ! : K) * ∑ k ∈ Finset.range (n / 2 + 1),
        C ((-1 : K) ^ k / ((k ! : K) * ((n - 2 * k)! : K))) * (2 * X) ^ (n - 2 * k) := by
  refine Polynomial.funext fun x ↦ ?_
  rw [eval_map]; change aeval x (physicistsHermite n) = _
  rw [aeval_physicistsHermite_eq_factorial_mul_sum, eval_mul, eval_C, eval_finsetSum]; congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [eval_mul, eval_C, eval_pow, eval_mul, eval_ofNat, eval_X]

/-- Explicit low-degree physicists' Hermite polynomials in $\mathbb{Z}[X]$:
$H_0 = 1$, $H_1 = 2X$, $H_2 = 4X^2 - 2$, and $H_3 = 8X^3 - 12X$. -/
theorem physicistsHermite_low_degree :
    physicistsHermite 0 = 1 ∧ physicistsHermite 1 = 2 * X ∧
      physicistsHermite 2 = 4 * X ^ 2 - 2 ∧ physicistsHermite 3 = 8 * X ^ 3 - 12 * X :=
  ⟨physicistsHermite_zero, physicistsHermite_one, physicistsHermite_two, physicistsHermite_three⟩

/-- Pointwise low-degree evaluations of `physicistsHermite` over any ring $R$:
$H_0(x) = 1$, $H_1(x) = 2x$, $H_2(x) = 4x^2 - 2$, and $H_3(x) = 8x^3 - 12x$. -/
theorem aeval_physicistsHermite_low_degree {R : Type*} [Ring R] (x : R) :
    aeval x (physicistsHermite 0) = 1 ∧ aeval x (physicistsHermite 1) = 2 * x ∧
      aeval x (physicistsHermite 2) = 4 * x ^ 2 - 2 ∧
      aeval x (physicistsHermite 3) = 8 * x ^ 3 - 12 * x :=
  ⟨aeval_physicistsHermite_zero x, aeval_physicistsHermite_one x,
    aeval_physicistsHermite_two x, aeval_physicistsHermite_three x⟩

private lemma eval_map_ofReal_physicistsHermiteR (n : ℕ) (z : ℂ) :
    ((physicistsHermiteR n).map Complex.ofRealHom).eval z = aeval z (physicistsHermite n) := by
  rw [physicistsHermiteR_def, Polynomial.map_map,
    show Complex.ofRealHom.comp (Int.castRingHom ℝ) = Int.castRingHom ℂ by ext; simp,
    ← eval₂_eq_eval_map]; rfl

/-- Every complex zero $z \in \mathbb{C}$ of `physicistsHermite n` has vanishing imaginary part. -/
theorem im_eq_zero_of_aeval_physicistsHermite_eq_zero (n : ℕ) {z : ℂ}
    (hz : aeval z (physicistsHermite n) = 0) : z.im = 0 := by
  have hmap := (eval_map_ofReal_physicistsHermiteR n z).trans hz
  have hfac := congrArg (eval z ∘ Polynomial.map Complex.ofRealHom)
    (splits_physicistsHermiteR n).eq_prod_roots
  simp only [Function.comp_apply, hmap, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_multiset_prod, Multiset.map_map, eval_mul, eval_C, eval_multiset_prod] at hfac
  have hlc : (Complex.ofRealHom (physicistsHermiteR n).leadingCoeff : ℂ) ≠ 0 := by simp
  obtain ⟨r, -, hr⟩ := Multiset.mem_map.mp
    (Multiset.prod_eq_zero_iff.mp ((mul_eq_zero.mp hfac.symm).resolve_left hlc))
  simp only [Polynomial.map_sub, map_X, Polynomial.map_C, eval_sub, eval_X, eval_C,
    Complex.ofRealHom_eq_coe] at hr
  rw [sub_eq_zero.mp hr, Complex.ofReal_im]

/-- If $z \in \mathbb{C}$ is a zero of `physicistsHermite n`, then its real part $z.\mathrm{re}$ is
a real zero of `physicistsHermite n`. -/
theorem aeval_re_physicistsHermite_eq_zero (n : ℕ) {z : ℂ}
    (hz : aeval z (physicistsHermite n) = 0) : aeval z.re (physicistsHermite n) = 0 := by
  have hz_eq : (z.re : ℂ) = z :=
    Complex.ext rfl (by simp [im_eq_zero_of_aeval_physicistsHermite_eq_zero n hz])
  have hcast : Complex.ofRealHom ((physicistsHermiteR n).eval z.re) = 0 := by
    rw [← eval_map_apply Complex.ofRealHom z.re, Complex.ofRealHom_eq_coe, hz_eq,
      eval_map_ofReal_physicistsHermiteR, hz]
  rw [← eval_physicistsHermiteR]; exact (map_eq_zero Complex.ofRealHom).mp hcast

/-! ### Truncated arithmetic function $g(1) = g(2) = 1$, $g(n) = 0$ ($n \ge 3$) -/

/-- The truncated arithmetic function $g \colon \mathbb{N} \to K$ defined by $g(1) = g(2) = 1$ and
$g(n) = 0$ for $n = 0$ and $n \ge 3$. -/
def hermiteTruncArith (K : Type*) [Zero K] [One K] (n : ℕ) : K :=
  if n = 1 ∨ n = 2 then 1 else 0

theorem hermiteTruncArith_def (K : Type*) [Zero K] [One K] (n : ℕ) :
    hermiteTruncArith K n = if n = 1 ∨ n = 2 then 1 else 0 := by rfl

@[simp, grind =] theorem hermiteTruncArith_zero (K : Type*) [Zero K] [One K] :
    hermiteTruncArith K 0 = 0 := by simp [hermiteTruncArith]

@[simp, grind =] theorem hermiteTruncArith_one (K : Type*) [Zero K] [One K] :
    hermiteTruncArith K 1 = 1 := by simp [hermiteTruncArith]

@[simp, grind =] theorem hermiteTruncArith_two (K : Type*) [Zero K] [One K] :
    hermiteTruncArith K 2 = 1 := by simp [hermiteTruncArith]

/-- For every $n \ge 3$, `hermiteTruncArith K n = 0`. -/
theorem hermiteTruncArith_of_three_le (K : Type*) [Zero K] [One K] {n : ℕ} (hn : 3 ≤ n) :
    hermiteTruncArith K n = 0 := by rw [hermiteTruncArith_def, ite_eq_right (by omega)]

@[simp, grind =] theorem hermiteTruncArith_add_three (K : Type*) [Zero K] [One K] (n : ℕ) :
    hermiteTruncArith K (n + 3) = 0 := hermiteTruncArith_of_three_le K (by omega)

/-- The truncated arithmetic function `hermiteTruncArith K` is normalized (`g 1 = 1`). -/
theorem isNormalizedArith_hermiteTruncArith (K : Type*) [Zero K] [One K] :
    IsNormalizedArith (hermiteTruncArith K) := by simp

/-- The truncated arithmetic function `hermiteTruncArith R` is non-negative over any ordered
semiring $R$. -/
theorem isNonnegArith_hermiteTruncArith (R : Type*) [Semiring R] [PartialOrder R]
    [IsOrderedRing R] : IsNonnegArith (hermiteTruncArith R) := by
  rw [isNonnegArith_iff]; intro n _; rw [hermiteTruncArith_def]
  split_ifs <;> [exact zero_le_one; exact le_rfl]

/-- Unlike $\sigma_d$ or $n \mapsto n^s$, `hermiteTruncArith ℝ` is not positive-valued on all
positive integers because $g(3) = 0$. -/
theorem not_isPosArith_hermiteTruncArith : ¬ IsPosArith (hermiteTruncArith ℝ) := by
  rw [isPosArith_iff]; intro h
  have h3 := h 3 (by omega)
  rw [hermiteTruncArith_of_three_le ℝ le_rfl] at h3; exact lt_irrefl 0 h3

private lemma sum_Icc_hermiteTruncArith_mul {R : Type*} [Semiring R] (n : ℕ) (f : ℕ → R) :
    ∑ k ∈ Finset.Icc 1 (n + 2), hermiteTruncArith R k * f (n + 2 - k) = f (n + 1) + f n := by
  have hsub : ({1, 2} : Finset ℕ) ⊆ Finset.Icc 1 (n + 2) := fun k hk ↦ by
    rcases Finset.mem_insert.mp hk with rfl | hk2
    · exact Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    · rw [Finset.mem_singleton.mp hk2]; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_pair (by decide), hermiteTruncArith_one, hermiteTruncArith_two, one_mul,
      one_mul, show n + 2 - 1 = n + 1 by omega, Nat.add_sub_cancel]
  · intro k hk hnot
    obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk
    have hne1 : k ≠ 1 := fun h ↦ hnot (by simp [h])
    have hne2 : k ≠ 2 := fun h ↦ hnot (by simp [h])
    rw [hermiteTruncArith_of_three_le R (by omega), zero_mul]

private lemma C_hermiteTruncArith {R : Type*} [Semiring R] (k : ℕ) :
    C (hermiteTruncArith R k) = hermiteTruncArith R[X] k := by
  rw [hermiteTruncArith_def, hermiteTruncArith_def]; split_ifs <;> simp

/-- Three-term polynomial recurrence for $Q_n^g(X)$ with $g = \mathrm{hermiteTruncArith}\, K$:
$Q_{n+2}^g(X) = X (Q_{n+1}^g(X) + Q_n^g(X))$. -/
theorem volterraPoly_hermiteTruncArith_add_two {K : Type*} [Field K] (n : ℕ) :
    volterraPoly (hermiteTruncArith K) (n + 2) =
      X * (volterraPoly (hermiteTruncArith K) (n + 1) + volterraPoly (hermiteTruncArith K) n) := by
  rw [volterraPoly_succ]; congr 1; simp_rw [C_hermiteTruncArith]
  exact sum_Icc_hermiteTruncArith_mul n (volterraPoly (hermiteTruncArith K))

/-- Pointwise three-term evaluation recurrence for $Q_n^g(z)$ with
$g = \mathrm{hermiteTruncArith}\, K$: $Q_{n+2}^g(z) = z (Q_{n+1}^g(z) + Q_n^g(z))$. -/
theorem eval_volterraPoly_hermiteTruncArith_add_two {K : Type*} [Field K] (n : ℕ) (z : K) :
    (volterraPoly (hermiteTruncArith K) (n + 2)).eval z =
      z * ((volterraPoly (hermiteTruncArith K) (n + 1)).eval z +
        (volterraPoly (hermiteTruncArith K) n).eval z) := by
  rw [volterraPoly_hermiteTruncArith_add_two, eval_mul, eval_X, eval_add]

/-- Cleared-denominator three-term polynomial recurrence for $P_n^g(X)$ with
$g = \mathrm{hermiteTruncArith}\, K$ over any characteristic-zero field:
$(n + 2)\, P_{n+2}^g(X) = X (P_{n+1}^g(X) + P_n^g(X))$. -/
theorem C_mul_hereditaryPoly_hermiteTruncArith_add_two {K : Type*} [Field K] [CharZero K]
    (n : ℕ) :
    C ((n + 2 : ℕ) : K) * hereditaryPoly (hermiteTruncArith K) (n + 2) =
      X * (hereditaryPoly (hermiteTruncArith K) (n + 1) +
        hereditaryPoly (hermiteTruncArith K) n) := by
  rw [C_natCast_mul_hereditaryPoly (hermiteTruncArith K) (by omega : 1 ≤ n + 2)]; congr 1
  simp_rw [C_hermiteTruncArith]
  exact sum_Icc_hermiteTruncArith_mul n (hereditaryPoly (hermiteTruncArith K))

/-- Cleared-denominator three-term evaluation recurrence for $P_n^g(z)$ with
$g = \mathrm{hermiteTruncArith}\, K$ over any characteristic-zero field:
$(n + 2)\, P_{n+2}^g(z) = z (P_{n+1}^g(z) + P_n^g(z))$. -/
theorem mul_eval_hereditaryPoly_hermiteTruncArith_add_two {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (z : K) :
    ((n + 2 : ℕ) : K) * (hereditaryPoly (hermiteTruncArith K) (n + 2)).eval z =
      z * ((hereditaryPoly (hermiteTruncArith K) (n + 1)).eval z +
        (hereditaryPoly (hermiteTruncArith K) n).eval z) := by
  rw [mul_eval_hereditaryPoly_eq_mul_sum (hermiteTruncArith K) (by omega : 1 ≤ n + 2) z]; congr 1
  exact sum_Icc_hermiteTruncArith_mul n fun m ↦ (hereditaryPoly (hermiteTruncArith K) m).eval z

/-! ### Formal generating-series and evaluation bridges to Chebyshev $U_n$ and Hermite $H_n$ -/

/-- The arithmetic generating series of `hermiteTruncArith R` is
$X + X^2 \in R\llbracket X \rrbracket$. -/
theorem arithSeries_hermiteTruncArith {R : Type*} [CommSemiring R] :
    arithSeries (hermiteTruncArith R) = PowerSeries.X + PowerSeries.X ^ 2 := by
  ext n; rw [coeff_arithSeries, map_add, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
  rcases n with _ | _ | _ | m <;> simp

/-- Formal quadratic inverse identity for `volterraSeries (hermiteTruncArith K) (-(x ^ 2))`:
$(1 + x^2 X + x^2 X^2) \sum_{n=0}^\infty Q_n^g(-x^2)\, X^n = 1$. -/
theorem one_add_X_mul_volterraSeries_hermiteTruncArith_neg_sq {K : Type*} [Field K] (x : K) :
    (1 + PowerSeries.C (x ^ 2) * PowerSeries.X + PowerSeries.C (x ^ 2) * PowerSeries.X ^ 2) *
        volterraSeries (hermiteTruncArith K) (-(x ^ 2)) = 1 := by
  have h := one_sub_C_mul_arithSeries_mul_volterraSeries (hermiteTruncArith K) (-(x ^ 2))
  rw [arithSeries_hermiteTruncArith] at h
  convert h using 2; rw [map_neg]; ring

/-- Chebyshev-kernel form of the Volterra formal inverse identity over a field with $2 \ne 0$:
$(1 - 2 (x / 2) (-x X) + (-x X)^2) \sum_{n=0}^\infty Q_n^g(-x^2)\, X^n = 1$. -/
theorem chebyshevKernel_mul_volterraSeries_hermiteTruncArith_neg_sq {K : Type*} [Field K]
    [NeZero (2 : K)] (x : K) :
    (1 - PowerSeries.C (2 * (x / 2)) * (-PowerSeries.C x * PowerSeries.X) +
        (-PowerSeries.C x * PowerSeries.X) ^ 2) *
        volterraSeries (hermiteTruncArith K) (-(x ^ 2)) = 1 := by
  rw [mul_div_cancel₀ x (NeZero.ne (2 : K))]
  convert one_add_X_mul_volterraSeries_hermiteTruncArith_neg_sq x using 2; rw [map_pow]; ring

/-- Exact evaluation bridge between `volterraPoly (hermiteTruncArith K) n` at $-x^2$ and the
Chebyshev polynomial of the second kind $U_n(x / 2)$ over any field $K$ with $2 \ne 0$:
$Q_n^g(-x^2) = (-x)^n U_n(x / 2)$. -/
theorem eval_volterraPoly_hermiteTruncArith_neg_sq {K : Type*} [Field K] [NeZero (2 : K)]
    (n : ℕ) (x : K) :
    (volterraPoly (hermiteTruncArith K) n).eval (-(x ^ 2)) =
      (-x) ^ n * (Polynomial.Chebyshev.U K (n : ℤ)).eval (x / 2) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [Polynomial.Chebyshev.U_zero]
  | one =>
    rw [volterraPoly_one_of_isNormalizedArith (isNormalizedArith_hermiteTruncArith K), eval_X,
      pow_one, Nat.cast_one, Polynomial.Chebyshev.U_one, eval_mul, eval_ofNat, eval_X,
      mul_div_cancel₀ x (NeZero.ne (2 : K))]; ring
  | more m ih1 ih2 =>
    rw [eval_volterraPoly_hermiteTruncArith_add_two, ih1, ih2,
      show ((m + 2 : ℕ) : ℤ) = (m : ℤ) + 2 by omega,
      show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 by omega,
      Polynomial.Chebyshev.U_add_two, eval_sub, eval_mul, eval_mul, eval_ofNat, eval_X,
      mul_div_cancel₀ x (NeZero.ne (2 : K))]; ring

/-- Formal generating-series identity equating `volterraSeries (hermiteTruncArith K) (-(x ^ 2))`
with $\sum_{n=0}^\infty (-x)^n U_n(x / 2)\, X^n \in K\llbracket X \rrbracket$. -/
theorem volterraSeries_hermiteTruncArith_neg_sq_eq {K : Type*} [Field K] [NeZero (2 : K)]
    (x : K) :
    volterraSeries (hermiteTruncArith K) (-(x ^ 2)) =
      PowerSeries.mk fun n ↦ (-x) ^ n * (Polynomial.Chebyshev.U K (n : ℤ)).eval (x / 2) := by
  ext n; rw [coeff_volterraSeries, PowerSeries.coeff_mk, eval_volterraPoly_hermiteTruncArith_neg_sq]

/-- Exponential formal power series representation of
`hereditarySeries (hermiteTruncArith K) (-(2 * x ^ 2))` over any characteristic-zero field $K$:
$\sum_{n=0}^\infty P_n^g(-2x^2)\, X^n = \exp(-2x^2 X - x^2 X^2)$. -/
theorem hereditarySeries_hermiteTruncArith_neg_two_mul_sq_eq_subst_exp {K : Type*} [Field K]
    [CharZero K] (x : K) :
    hereditarySeries (hermiteTruncArith K) (-(2 * x ^ 2)) =
      (PowerSeries.exp K).subst
        (PowerSeries.C (-2 * x ^ 2) * PowerSeries.X +
          PowerSeries.C (-x ^ 2) * PowerSeries.X ^ 2) := by
  rw [hereditarySeries_eq_subst_exp]; congr 1; ext k
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
  rcases k with _ | _ | _ | m
  · simp
  · simp
  · simp; have h2 : (2 : K) ≠ 0 := two_ne_zero; field_simp
  · simp

/-- Exact evaluation bridge between `hereditaryPoly (hermiteTruncArith K) n` at $-2x^2$ and the
physicists' Hermite polynomial $H_n(x)$ over any characteristic-zero field $K$:
$P_n^g(-2x^2) = (-x)^n H_n(x) / n!$. -/
theorem eval_hereditaryPoly_hermiteTruncArith_neg_two_mul_sq {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (x : K) :
    (hereditaryPoly (hermiteTruncArith K) n).eval (-(2 * x ^ 2)) =
      (-x) ^ n * aeval x (physicistsHermite n) / (n ! : K) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [hereditaryPoly_one_of_isNormalizedArith (isNormalizedArith_hermiteTruncArith K), eval_X,
      pow_one, aeval_physicistsHermite_one, Nat.factorial_one, Nat.cast_one, div_one]; ring
  | more m ih1 ih2 =>
    have hm2_ne : ((m + 2 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    apply mul_left_cancel₀ hm2_ne
    rw [mul_eval_hereditaryPoly_hermiteTruncArith_add_two, ih1, ih2,
      aeval_physicistsHermite_add_two]
    have hfac1 : ((m + 1)! : K) = ((m + 1 : ℕ) : K) * (m ! : K) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hfac2 : ((m + 2)! : K) = ((m + 2 : ℕ) : K) * ((m + 1)! : K) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hm_ne : (m ! : K) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hm1_ne : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hfac2, hfac1]; push_cast at hm1_ne hm2_ne ⊢; field_simp; ring

/-- Formal generating-series identity equating
`hereditarySeries (hermiteTruncArith K) (-(2 * x ^ 2))` with
$\sum_{n=0}^\infty \frac{(-x)^n H_n(x)}{n!}\, X^n \in K\llbracket X \rrbracket$. -/
theorem hereditarySeries_hermiteTruncArith_neg_two_mul_sq_eq {K : Type*} [Field K] [CharZero K]
    (x : K) :
    hereditarySeries (hermiteTruncArith K) (-(2 * x ^ 2)) =
      PowerSeries.mk fun n ↦ (-x) ^ n * aeval x (physicistsHermite n) / (n ! : K) := by
  ext n; rw [coeff_hereditarySeries, PowerSeries.coeff_mk,
    eval_hereditaryPoly_hermiteTruncArith_neg_two_mul_sq]

/-- Exponential generating-function identity for rescaled physicists' Hermite polynomials in
$K\llbracket X \rrbracket$ over any characteristic-zero field $K$:
$\exp(-2x^2 X - x^2 X^2) = \sum_{n=0}^\infty \frac{(-x)^n H_n(x)}{n!}\, X^n$. -/
theorem subst_exp_eq_hermite_powerSeries {K : Type*} [Field K] [CharZero K] (x : K) :
    (PowerSeries.exp K).subst
        (PowerSeries.C (-2 * x ^ 2) * PowerSeries.X +
          PowerSeries.C (-x ^ 2) * PowerSeries.X ^ 2) =
      PowerSeries.mk fun n ↦ (-x) ^ n * aeval x (physicistsHermite n) / (n ! : K) := by
  rw [← hereditarySeries_hermiteTruncArith_neg_two_mul_sq_eq_subst_exp,
    hereditarySeries_hermiteTruncArith_neg_two_mul_sq_eq]

/-! ### Chebyshev $U_m$ root bounds, zero transfer, and Hermite root upper bound -/

private lemma splits_chebyshevU_real (m : ℕ) : (Polynomial.Chebyshev.U ℝ (m : ℤ)).Splits := by
  rw [Polynomial.splits_iff_card_roots, Polynomial.Chebyshev.roots_U_real,
    Polynomial.Chebyshev.natDegree_U_natCast]
  exact (Finset.card_image_of_injOn
    ((Finset.range m).nodup_map_iff_injOn.mp (Polynomial.Chebyshev.roots_U_real_nodup m))).trans
    (Finset.card_range m)

private lemma mem_roots_chebyshevU_real_bounds {m : ℕ} {r : ℝ}
    (hr : r ∈ (Polynomial.Chebyshev.U ℝ (m : ℤ)).roots) :
    -Real.cos (Real.pi / ((m + 1 : ℕ) : ℝ)) ≤ r ∧
      r ≤ Real.cos (Real.pi / ((m + 1 : ℕ) : ℝ)) := by
  rw [Polynomial.Chebyshev.roots_U_real, Finset.mem_val, Finset.mem_image] at hr
  obtain ⟨k, hk, rfl⟩ := hr; rw [Finset.mem_range] at hk; rw [Nat.cast_add, Nat.cast_one]
  set d : ℝ := (m : ℝ) + 1
  have hd_pos : 0 < d := by positivity
  have hangle_lo : Real.pi / d ≤ ((k : ℝ) + 1) * Real.pi / d := by
    refine div_le_div_of_nonneg_right ?_ hd_pos.le
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; nlinarith [Real.pi_pos]
  have hangle_hi : ((k : ℝ) + 1) * Real.pi / d ≤ Real.pi - Real.pi / d := by
    have hkm : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
    rw [show Real.pi - Real.pi / d = (m : ℝ) * Real.pi / d by
      dsimp only [d]; field_simp [hd_pos.ne']; ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hkm Real.pi_pos.le) hd_pos.le
  have h0_lo : 0 ≤ Real.pi / d := by positivity
  have hpi_hi : Real.pi - Real.pi / d ≤ Real.pi := by linarith
  refine ⟨?_, Real.cos_le_cos_of_nonneg_of_le_pi h0_lo (hangle_hi.trans hpi_hi) hangle_lo⟩
  rw [← Real.cos_pi_sub]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (h0_lo.trans hangle_lo) hpi_hi hangle_hi

/-- Every Chebyshev polynomial $U_m$ ($m \in \mathbb{N}$) is strictly positive to the right of
$\cos(\pi / (m + 1))$: if $\cos(\pi / (m + 1)) < t$, then $0 < U_m(t)$. -/
theorem eval_chebyshevU_pos_of_cos_lt (m : ℕ) {t : ℝ}
    (ht : Real.cos (Real.pi / ((m + 1 : ℕ) : ℝ)) < t) :
    0 < (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval t := by
  have hfac := congrArg (eval t) (splits_chebyshevU_real m).eq_prod_roots
  rw [eval_mul, eval_C, Polynomial.Chebyshev.leadingCoeff_U_natCast, eval_multiset_prod,
    Multiset.map_map] at hfac
  rw [hfac]; refine mul_pos (by positivity) (Multiset.prod_pos fun x hx ↦ ?_)
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
  simp only [Function.comp_apply, eval_sub, eval_X, eval_C, sub_pos]
  exact (mem_roots_chebyshevU_real_bounds hr).2.trans_lt ht

private lemma cos_pi_div_succ_mono {m n : ℕ} (hmn : m ≤ n) :
    Real.cos (Real.pi / ((m + 1 : ℕ) : ℝ)) ≤ Real.cos (Real.pi / ((n + 1 : ℕ) : ℝ)) := by
  have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hle : ((m + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hmn 1
  have hm_le_pi : Real.pi / ((m + 1 : ℕ) : ℝ) ≤ Real.pi :=
    div_le_self Real.pi_pos.le (by exact_mod_cast Nat.succ_pos m)
  exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hm_le_pi
    (div_le_div_of_nonneg_left Real.pi_pos.le hm_pos hle)

/-- If $U_m(x / 2) = 0$ with $m \le n$, then $|x| \le 2 \cos(\pi / (n + 1))$. -/
theorem abs_le_two_mul_cos_of_eval_chebyshevU_half_eq_zero {m n : ℕ} (hmn : m ≤ n) {x : ℝ}
    (hx : (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval (x / 2) = 0) :
    |x| ≤ 2 * Real.cos (Real.pi / ((n + 1 : ℕ) : ℝ)) := by
  have hne := Polynomial.Chebyshev.U_ne_zero ℝ (m : ℤ) (by omega)
  obtain ⟨hlo, hhi⟩ := mem_roots_chebyshevU_real_bounds ((mem_roots hne).mpr hx)
  have habs_half : |x / 2| ≤ Real.cos (Real.pi / ((n + 1 : ℕ) : ℝ)) :=
    abs_le.mpr ⟨by linarith [cos_pi_div_succ_mono hmn], hhi.trans (cos_pi_div_succ_mono hmn)⟩
  rwa [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_iff₀ (by norm_num : (0 : ℝ) < 2),
    mul_comm] at habs_half

/-- If $U_m(x / 2) = 0$ with $m \le n$, then $x^2 \le 4 \cos^2(\pi / (n + 1))$. -/
theorem sq_le_four_mul_cos_sq_of_eval_chebyshevU_half_eq_zero {m n : ℕ} (hmn : m ≤ n) {x : ℝ}
    (hx : (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval (x / 2) = 0) :
    x ^ 2 ≤ 4 * Real.cos (Real.pi / ((n + 1 : ℕ) : ℝ)) ^ 2 := by
  have habs := abs_le_two_mul_cos_of_eval_chebyshevU_half_eq_zero hmn hx
  calc x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    _ ≤ (2 * Real.cos (Real.pi / ((n + 1 : ℕ) : ℝ))) ^ 2 := pow_le_pow_left₀ (abs_nonneg x) habs 2
    _ = 4 * Real.cos (Real.pi / ((n + 1 : ℕ) : ℝ)) ^ 2 := by ring

private lemma cos_pi_div_succ_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    0 < Real.cos (Real.pi / ((n + 1 : ℕ) : ℝ)) := by
  refine Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos,
      show (0 : ℝ) < Real.pi / ((n + 1 : ℕ) : ℝ) by positivity], ?_⟩
  exact div_lt_div_of_pos_left Real.pi_pos zero_lt_two (by exact_mod_cast (by omega : 2 < n + 1))

/-- Alternating positivity of `volterraPoly (hermiteTruncArith ℝ) m` on the left ray
$(-\infty, -4 \cos^2(\pi / (n + 1)))$ for $2 \le n$ and $1 \le m \le n$. -/
theorem alternating_eval_volterraPoly_hermiteTruncArith_pos {n : ℕ} (hn : 2 ≤ n) {x' : ℝ}
    (hx' : x' < -4 * Real.cos (Real.pi / ((n + 1 : ℕ) : ℝ)) ^ 2) {m : ℕ}
    (hm : m ∈ Finset.Icc 1 n) :
    0 < (-1 : ℝ) ^ m * (volterraPoly (hermiteTruncArith ℝ) m).eval x' := by
  obtain ⟨_, hmn⟩ := Finset.mem_Icc.mp hm
  set c := Real.cos (Real.pi / ((n + 1 : ℕ) : ℝ))
  have hc_pos : 0 < c := cos_pi_div_succ_pos_of_two_le hn
  have hneg_x' : (2 * c) ^ 2 < -x' := by nlinarith
  have hx'_neg : 0 < -x' := by linarith [sq_nonneg (2 * c)]
  set u := Real.sqrt (-x')
  have hu_gt : 2 * c < u := by
    have hlt := Real.sqrt_lt_sqrt (by positivity) hneg_x'
    rwa [Real.sqrt_sq (by positivity)] at hlt
  have hhalf_gt : Real.cos (Real.pi / ((m + 1 : ℕ) : ℝ)) < u / 2 :=
    (cos_pi_div_succ_mono hmn).trans_lt (by linarith)
  rw [show x' = -(u ^ 2) by rw [Real.sq_sqrt hx'_neg.le, neg_neg],
    eval_volterraPoly_hermiteTruncArith_neg_sq, ← mul_assoc, ← mul_pow,
    show (-1 : ℝ) * -u = u by ring]
  exact mul_pos (pow_pos (Real.sqrt_pos.mpr hx'_neg) m) (eval_chebyshevU_pos_of_cos_lt m hhalf_gt)

/-- Transferred alternating positivity of `hereditaryPoly (hermiteTruncArith ℝ) m` on the left ray
$(-\infty, -4 \cos^2(\pi / (n + 1)) (n - 1))$ for $2 \le n$ and $1 \le m \le n$. -/
theorem alternating_eval_hereditaryPoly_hermiteTruncArith_pos {n : ℕ} (hn : 2 ≤ n) {y : ℝ}
    (hy : y < -4 * Real.cos (Real.pi / ((n + 1 : ℕ) : ℝ)) ^ 2 * ((n : ℝ) - 1)) {m : ℕ}
    (hm : m ∈ Finset.Icc 1 n) :
    0 < (-1 : ℝ) ^ m * (hereditaryPoly (hermiteTruncArith ℝ) m).eval y := by
  have hc_pos : 0 < Real.cos (Real.pi / ((n + 1 : ℕ) : ℝ)) := cos_pi_div_succ_pos_of_two_le hn
  have hy_max : y < -(4 * Real.cos (Real.pi / ((n + 1 : ℕ) : ℝ)) ^ 2) *
      maxPrefix (fun k : ℕ ↦ (k : ℝ)) (n - 1) := by
    rw [maxPrefix_natCast, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; linarith
  rw [hereditaryPoly_def]
  exact alternating_eval_recPoly_pos_of_lt_neg_mul_maxPrefix (hermiteTruncArith ℝ)
    isPosArith_natCast (by positivity)
    (fun _ hx' _ hm' ↦ alternating_eval_volterraPoly_hermiteTruncArith_pos hn (by linarith) hm')
    hy_max hm

/-- Quadratic zero-transfer bound for zeros of `physicistsHermite n` ($n \ge 2$): if $H_n(x) = 0$,
then $2x^2 \le 4 \cos^2(\pi / (n + 1)) (n - 1)$. -/
theorem two_mul_sq_le_of_aeval_physicistsHermite_eq_zero {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : aeval x (physicistsHermite n) = 0) :
    2 * x ^ 2 ≤ 4 * Real.cos (Real.pi / ((n + 1 : ℕ) : ℝ)) ^ 2 * ((n : ℝ) - 1) := by
  by_contra hlt; push Not at hlt
  have hpos := alternating_eval_hereditaryPoly_hermiteTruncArith_pos (y := -(2 * x ^ 2)) hn
    (by linarith) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  rw [eval_hereditaryPoly_hermiteTruncArith_neg_two_mul_sq, hx, mul_zero, zero_div,
    mul_zero] at hpos
  exact lt_irrefl 0 hpos

/-- **Zero-transfer upper bound on the real zeros of physicists' Hermite polynomials**: for every
$n \ge 2$ and $x \in \mathbb{R}$ with $H_n(x) = 0$,
$|x| \le \cos(\pi / (n + 1)) \sqrt{2n - 2}$. -/
theorem abs_le_cos_mul_sqrt_of_aeval_physicistsHermite_eq_zero {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : aeval x (physicistsHermite n) = 0) :
    |x| ≤ Real.cos (Real.pi / ((n + 1 : ℕ) : ℝ)) * Real.sqrt (2 * (n : ℝ) - 2) := by
  have hsq := two_mul_sq_le_of_aeval_physicistsHermite_eq_zero hn hx
  have h2n_nonneg : 0 ≤ 2 * (n : ℝ) - 2 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hrhs_nonneg : 0 ≤ Real.cos (Real.pi / ((n + 1 : ℕ) : ℝ)) * Real.sqrt (2 * (n : ℝ) - 2) :=
    mul_nonneg (cos_pi_div_succ_pos_of_two_le hn).le (Real.sqrt_nonneg _)
  have hsqrt := Real.sqrt_le_sqrt (show x ^ 2 ≤
      (Real.cos (Real.pi / ((n + 1 : ℕ) : ℝ)) * Real.sqrt (2 * (n : ℝ) - 2)) ^ 2 by
    rw [mul_pow, Real.sq_sqrt h2n_nonneg]; linarith)
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hrhs_nonneg] at hsqrt

/-- Uniform upper bound on the ordered real zeros `hermiteZero n k` of `physicistsHermiteR n` for
all $n \ge 2$ and $k \in \mathrm{Fin}\, n$:
$|\mathrm{hermiteZero}\, n\, k| \le \cos(\pi / (n + 1)) \sqrt{2n - 2}$. -/
theorem abs_hermiteZero_le_cos_mul_sqrt {n : ℕ} (hn : 2 ≤ n) (k : Fin n) :
    |hermiteZero n k| ≤ Real.cos (Real.pi / ((n + 1 : ℕ) : ℝ)) * Real.sqrt (2 * (n : ℝ) - 2) :=
  abs_le_cos_mul_sqrt_of_aeval_physicistsHermite_eq_zero hn
    ((eval_physicistsHermiteR n _).symm.trans (eval_hermiteZero n k))

/-- **Zero-transfer upper bound on all complex zeros of physicists' Hermite polynomials**: for
every $n \ge 2$ and $z \in \mathbb{C}$ with $H_n(z) = 0$,
$\|z\| \le \cos(\pi / (n + 1)) \sqrt{2n - 2}$. -/
theorem norm_le_cos_mul_sqrt_of_aeval_physicistsHermite_eq_zero {n : ℕ} (hn : 2 ≤ n) {z : ℂ}
    (hz : aeval z (physicistsHermite n) = 0) :
    ‖z‖ ≤ Real.cos (Real.pi / ((n + 1 : ℕ) : ℝ)) * Real.sqrt (2 * (n : ℝ) - 2) := by
  have hz_eq : z = (z.re : ℂ) :=
    Complex.ext rfl (by simp [im_eq_zero_of_aeval_physicistsHermite_eq_zero n hz])
  rw [hz_eq, Complex.norm_real, Real.norm_eq_abs]
  exact abs_le_cos_mul_sqrt_of_aeval_physicistsHermite_eq_zero hn
    (aeval_re_physicistsHermite_eq_zero n hz)

/-- **Sharpness at degree $n = 2$**: $H_2(X) = 4X^2 - 2$ has exact zeros $\pm \sqrt{2} / 2$, both
of which attain equality in $|x| \le \cos(\pi / (2 + 1)) \sqrt{2 \cdot 2 - 2} = \sqrt{2} / 2$. -/
theorem physicistsHermite_two_root_bound_sharp :
    aeval (Real.sqrt 2 / 2) (physicistsHermite 2) = 0 ∧
      aeval (-(Real.sqrt 2 / 2)) (physicistsHermite 2) = 0 ∧
      |Real.sqrt 2 / 2| =
        Real.cos (Real.pi / ((2 + 1 : ℕ) : ℝ)) * Real.sqrt (2 * ((2 : ℕ) : ℝ) - 2) ∧
      |-(Real.sqrt 2 / 2)| =
        Real.cos (Real.pi / ((2 + 1 : ℕ) : ℝ)) * Real.sqrt (2 * ((2 : ℕ) : ℝ) - 2) := by
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hbound : Real.cos (Real.pi / ((2 + 1 : ℕ) : ℝ)) * Real.sqrt (2 * ((2 : ℕ) : ℝ) - 2) =
      Real.sqrt 2 / 2 := by norm_num [Real.cos_pi_div_three]; ring
  have habs : |Real.sqrt 2 / 2| = Real.sqrt 2 / 2 := abs_of_pos (by positivity)
  refine ⟨by rw [aeval_physicistsHermite_two]; linear_combination hsq2,
    by rw [aeval_physicistsHermite_two]; linear_combination hsq2,
    habs.trans hbound.symm, (abs_neg _).trans (habs.trans hbound.symm)⟩

/-! ### Asymptotic expansion of $\cos(\pi / (n + 1)) \sqrt{2n - 2}$ -/

private lemma rpow_neg_three_halves_eq {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ (-(3 / 2 : ℝ)) = 1 / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [Real.rpow_neg hn_pos.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
    Real.rpow_add hn_pos, Real.rpow_one, ← Real.sqrt_eq_rpow, one_div]

private lemma abs_sqrt_two_mul_sub_two_diff_le {n : ℕ} (hn : 1 ≤ n) :
    |Real.sqrt (2 * (n : ℝ) - 2) - (Real.sqrt (2 * (n : ℝ)) - 1 / Real.sqrt (2 * (n : ℝ)))| ≤
      (Real.sqrt 2 / 2) * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have hs2n_pos : (0 : ℝ) < Real.sqrt (2 * (n : ℝ)) := Real.sqrt_pos.mpr h2n_pos
  set A := Real.sqrt (2 * (n : ℝ) - 2)
  set B := Real.sqrt (2 * (n : ℝ)) - 1 / Real.sqrt (2 * (n : ℝ))
  have hA_nonneg : 0 ≤ A := Real.sqrt_nonneg _
  have hB_eq : B = (2 * (n : ℝ) - 1) / Real.sqrt (2 * (n : ℝ)) := by
    dsimp only [B]; have hs_ne := hs2n_pos.ne'; field_simp; rw [Real.sq_sqrt h2n_pos.le]
  have hB_ge : (n : ℝ) / Real.sqrt (2 * (n : ℝ)) ≤ B := by
    rw [hB_eq]; exact div_le_div_of_nonneg_right (by linarith) hs2n_pos.le
  have hB_pos : 0 < B := lt_of_lt_of_le (by positivity) hB_ge
  have hBA_pos : 0 < B + A := by linarith
  have hsq_diff : B ^ 2 - A ^ 2 = 1 / (2 * (n : ℝ)) := by
    rw [hB_eq, div_pow, Real.sq_sqrt h2n_pos.le]; dsimp only [A]
    rw [Real.sq_sqrt (by linarith)]; field_simp; ring
  have hdiff_eq : B - A = 1 / (2 * (n : ℝ) * (B + A)) := by
    have hfac : (B - A) * (B + A) = 1 / (2 * (n : ℝ)) := by linear_combination hsq_diff
    calc B - A = ((B - A) * (B + A)) / (B + A) := (mul_div_cancel_right₀ _ hBA_pos.ne').symm
      _ = (1 / (2 * (n : ℝ))) / (B + A) := by rw [hfac]
      _ = 1 / (2 * (n : ℝ) * (B + A)) := div_div _ _ _
  rw [abs_sub_comm, abs_of_nonneg (by rw [hdiff_eq]; positivity), hdiff_eq,
    rpow_neg_three_halves_eq hn]
  have hden_ge : 2 * (n : ℝ) * ((n : ℝ) / Real.sqrt (2 * (n : ℝ))) ≤ 2 * (n : ℝ) * (B + A) :=
    mul_le_mul_of_nonneg_left (by linarith) h2n_pos.le
  refine (one_div_le_one_div_of_le (by positivity) hden_ge).trans_eq ?_
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hsn_ne := (Real.sqrt_pos.mpr hn_pos).ne'
  have hs2_ne := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hn_ne := hn_pos.ne'
  field_simp; rw [Real.sq_sqrt hn_pos.le]

/-- Explicit quantitative error bound valid for every $n \ge 1$:
$|\cos(\pi / (n + 1)) \sqrt{2n - 2} - (\sqrt{2n} - 1 / \sqrt{2n})|
  \le \frac{(\pi^2 + 1) \sqrt{2}}{2}\, n^{-3/2}$. -/
theorem abs_cos_mul_sqrt_sub_le {n : ℕ} (hn : 1 ≤ n) :
    |Real.cos (Real.pi / ((n + 1 : ℕ) : ℝ)) * Real.sqrt (2 * (n : ℝ) - 2) -
        (Real.sqrt (2 * (n : ℝ)) - 1 / Real.sqrt (2 * (n : ℝ)))| ≤
      ((Real.pi ^ 2 + 1) * Real.sqrt 2 / 2) * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set θ := Real.pi / ((n + 1 : ℕ) : ℝ)
  set A := Real.sqrt (2 * (n : ℝ) - 2)
  set B := Real.sqrt (2 * (n : ℝ)) - 1 / Real.sqrt (2 * (n : ℝ))
  have hcos_abs : |Real.cos θ - 1| ≤ Real.pi ^ 2 / (2 * (n : ℝ) ^ 2) := by
    have habs_θ : |Real.cos θ - 1| ≤ θ ^ 2 / 2 :=
      abs_le.mpr ⟨by linarith [Real.one_sub_sq_div_two_le_cos (x := θ)],
        by linarith [Real.cos_le_one θ, sq_nonneg θ]⟩
    refine habs_θ.trans ?_; dsimp only [θ]
    have hθ_le : Real.pi / ((n + 1 : ℕ) : ℝ) ≤ Real.pi / (n : ℝ) :=
      div_le_div_of_nonneg_left Real.pi_pos.le hn_pos (by exact_mod_cast Nat.le_succ n)
    have hsq_le := pow_le_pow_left₀ (by positivity) hθ_le 2
    calc (Real.pi / ((n + 1 : ℕ) : ℝ)) ^ 2 / 2 ≤ (Real.pi / (n : ℝ)) ^ 2 / 2 := by linarith
      _ = Real.pi ^ 2 / (2 * (n : ℝ) ^ 2) := by rw [div_pow, div_div, mul_comm _ 2]
  have hA_nonneg : 0 ≤ A := Real.sqrt_nonneg _
  have hA_le : A ≤ Real.sqrt 2 * Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by linarith)
  have hterm1 : |(Real.cos θ - 1) * A| ≤
      (Real.pi ^ 2 * Real.sqrt 2 / 2) * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [abs_mul, abs_of_nonneg hA_nonneg, rpow_neg_three_halves_eq hn]
    calc |Real.cos θ - 1| * A
        ≤ (Real.pi ^ 2 / (2 * (n : ℝ) ^ 2)) * (Real.sqrt 2 * Real.sqrt (n : ℝ)) :=
          mul_le_mul hcos_abs hA_le hA_nonneg (by positivity)
      _ = (Real.pi ^ 2 * Real.sqrt 2 / 2) * (1 / ((n : ℝ) * Real.sqrt (n : ℝ))) := by
          have hsn_ne := (Real.sqrt_pos.mpr hn_pos).ne'; have hn_ne := hn_pos.ne'
          field_simp; rw [Real.sq_sqrt hn_pos.le]
  calc |Real.cos θ * A - B|
      = |(Real.cos θ - 1) * A + (A - B)| := by ring_nf
    _ ≤ |(Real.cos θ - 1) * A| + |A - B| := abs_add_le _ _
    _ ≤ (Real.pi ^ 2 * Real.sqrt 2 / 2) * (n : ℝ) ^ (-(3 / 2 : ℝ)) +
          (Real.sqrt 2 / 2) * (n : ℝ) ^ (-(3 / 2 : ℝ)) :=
        add_le_add hterm1 (abs_sqrt_two_mul_sub_two_diff_le hn)
    _ = ((Real.pi ^ 2 + 1) * Real.sqrt 2 / 2) * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by ring

/-- **Landau $O(n^{-3/2})$ asymptotic expansion of the zero-transfer Hermite root bound** as
$n \to \infty$:
$\cos(\pi / (n + 1)) \sqrt{2n - 2} = \sqrt{2n} - 1 / \sqrt{2n} + O(n^{-3/2})$. -/
theorem cos_mul_sqrt_sub_isBigO :
    (fun n : ℕ ↦
        Real.cos (Real.pi / ((n + 1 : ℕ) : ℝ)) * Real.sqrt (2 * (n : ℝ) - 2) -
          (Real.sqrt (2 * (n : ℝ)) - 1 / Real.sqrt (2 * (n : ℝ)))) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
  refine IsBigO.of_bound ((Real.pi ^ 2 + 1) * Real.sqrt 2 / 2) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)]
  exact abs_cos_mul_sqrt_sub_le hn

/-- **Landau $O(n^{-3/2})$ asymptotic expansion** written with $(2n)^{-1/2}$:
$\cos(\pi / (n + 1)) \sqrt{2n - 2} = \sqrt{2n} - (2n)^{-1/2} + O(n^{-3/2})$. -/
theorem cos_mul_sqrt_sub_rpow_isBigO :
    (fun n : ℕ ↦
        Real.cos (Real.pi / ((n + 1 : ℕ) : ℝ)) * Real.sqrt (2 * (n : ℝ) - 2) -
          (Real.sqrt (2 * (n : ℝ)) - (2 * (n : ℝ)) ^ (-(1 / 2 : ℝ)))) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
  refine cos_mul_sqrt_sub_isBigO.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, one_div]

end Papers.arxiv_2304_02694
