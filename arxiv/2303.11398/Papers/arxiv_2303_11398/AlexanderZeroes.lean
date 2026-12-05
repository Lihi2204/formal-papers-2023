module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark E. AlSukaiti, Nafaa Chbili, "Alexander
   and Jones Polynomials of weaving 3-braid links and Whitney rank polynomials of Lucas
   lattice", arXiv:2303.11398, https://arxiv.org/abs/2303.11398v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_11398.AlexanderFormula
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complex Zeroes of the Alexander Polynomial of Weaving Knots (Section 5)

This module formalizes Section 5 of AlSukaiti–Chbili (`arXiv:2303.11398`):

- `weavingAlexanderRoot`: the explicit complex roots
  $$z = -\frac{1}{2}\left(2\cos\!\left(\frac{2k\pi}{n}\right) - 1
    \pm \sqrt{\left(2\cos\!\left(\frac{2k\pi}{n}\right) - 1\right)^2 - 4}\right)
  \qquad (1 \le k \le \lfloor n/2 \rfloor).$$
- `normalizedBurauAlexander_weavingLink_eq_zero_iff` and
  `weavingAlexanderPoly_eval_neg_eq_zero_iff`:
  **Proposition 5.1**, proving that for every $n \ge 1$ and $u \in \mathbb{C}^\times$ with
  $t = u^2$,
  $\Delta_{W(3,n)}(t) = 0$ (equivalently, for every $z \in \mathbb{C}$,
  $\sum_{k=0}^{2n-2} \alpha_{n,k} (-z)^k = 0$) if and only if
  $t$ (resp. $z$) equals $\mathrm{weavingAlexanderRoot}\,n\,k\,\varepsilon$ for some
  $1 \le k \le n / 2$ and $\varepsilon \in \{1, -1\}$.
- `re_gt_neg_one_of_normalizedBurauAlexander_weavingLink_eq_zero`,
  `re_gt_neg_one_of_weavingAlexanderPoly_eval_neg_eq_zero`,
  `norm_eq_one_of_normalizedBurauAlexander_weavingLink_eq_zero_of_im_ne_zero`, and
  `norm_eq_one_of_weavingAlexanderPoly_eval_neg_eq_zero_of_im_ne_zero`: **Corollary 5.2**,
  proving that every complex root $z$ of $\Delta_{W(3,n)}(t)$ (and of
  $\sum_{k=0}^{2n-2} \alpha_{n,k} (-z)^k$) satisfies $\mathfrak{Re}(z) > -1$ (Hoste's condition)
  and that every non-real root ($\mathfrak{Im}(z) \ne 0$) lies on the unit circle $\|z\| = 1$.
- `exists_nonreal_zero_normalizedBurauAlexander_weavingLink` and
  `exists_real_zero_normalizedBurauAlexander_weavingLink`: non-vacuity witnesses for
  Proposition 5.1 and Corollary 5.2 (for $n = 4$, $\Delta_{W(3,4)}(t)$ admits a non-real complex
  root $t = u^2$ with $\mathfrak{Im}(t) \ne 0$; for $n = 2$, $\Delta_{W(3,2)}(t)$ admits a real
  root $t = u^2$ with $\mathfrak{Im}(t) = 0$, exercising the $\Delta \ge 0$ branch).

## Source correspondence

- Proposition 5.1: `weavingAlexanderRoot`, `normalizedBurauAlexander_weavingLink_eq_zero_iff`,
  `weavingAlexanderPoly_eval_neg_eq_zero_iff`.
- Corollary 5.2: `re_gt_neg_one_of_normalizedBurauAlexander_weavingLink_eq_zero`,
  `re_gt_neg_one_of_weavingAlexanderPoly_eval_neg_eq_zero`,
  `norm_eq_one_of_normalizedBurauAlexander_weavingLink_eq_zero_of_im_ne_zero`,
  `norm_eq_one_of_weavingAlexanderPoly_eval_neg_eq_zero_of_im_ne_zero`,
  `exists_nonreal_zero_normalizedBurauAlexander_weavingLink`,
  `exists_real_zero_normalizedBurauAlexander_weavingLink`.
-/

@[expose] public section

namespace Papers.arxiv_2303_11398

open _root_.TauCeti
open scoped Polynomial Real

/-! ### 1. Explicit Root Formula and Chebyshev Peak Characterization -/

/-- The candidate complex zeroes of $\Delta_{W(3,n)}(t)$ in Proposition 5.1, indexed by
$1 \le k \le \lfloor n/2 \rfloor$ and sign $\varepsilon \in \{1, -1\}$:
$$z_{n,k,\varepsilon} = -\frac{1}{2}\left(2\cos\!\left(\frac{2k\pi}{n}\right) - 1
  + \varepsilon \sqrt{\left(2\cos\!\left(\frac{2k\pi}{n}\right) - 1\right)^2 - 4}\right).$$ -/
noncomputable def weavingAlexanderRoot (n k : ℕ) (sign : ℤ) : ℂ :=
  -(1 / 2 : ℂ) *
    (((2 * Real.cos (2 * (k : ℝ) * Real.pi / (n : ℝ)) - 1 : ℝ) : ℂ) +
      (sign : ℂ) *
        Complex.sqrt (((2 * Real.cos (2 * (k : ℝ) * Real.pi / (n : ℝ)) - 1) ^ 2 - 4 : ℝ) : ℂ))

private lemma complex_sqrt_sq (z : ℂ) : (Complex.sqrt z) ^ 2 = z := by
  dsimp only [Complex.sqrt]
  by_cases hz0 : z = 0
  · subst z
    simp
  · rw [sq, ← Complex.cpow_add _ _ hz0]
    norm_num

lemma weavingAlexanderRoot_quadratic (n k : ℕ) {sign : ℤ} (hsign : sign = 1 ∨ sign = -1) :
    let z := weavingAlexanderRoot n k sign
    let c : ℂ := ((Real.cos (2 * (k : ℝ) * Real.pi / (n : ℝ)) : ℝ) : ℂ)
    z ^ 2 + (2 * c - 1) * z + 1 = 0 := by
  intro z c
  set b : ℂ := 2 * c - 1
  set d : ℂ := Complex.sqrt (((2 * Real.cos (2 * (k : ℝ) * Real.pi / (n : ℝ)) - 1) ^ 2 - 4 : ℝ) : ℂ)
  have hd : d ^ 2 = b ^ 2 - 4 := by
    dsimp only [d, b, c]
    rw [complex_sqrt_sq]
    push_cast
    ring
  have hs2 : (sign : ℂ) ^ 2 = 1 := by
    rcases hsign with rfl | rfl <;> norm_num
  have hz : z = -(1 / 2 : ℂ) * (b + (sign : ℂ) * d) := by
    dsimp only [z, weavingAlexanderRoot, b, c, d]
    push_cast
    ring
  rw [hz]
  calc (-(1 / 2 : ℂ) * (b + (sign : ℂ) * d)) ^ 2 + b * (-(1 / 2 : ℂ) * (b + (sign : ℂ) * d)) + 1
      = (1 / 4 : ℂ) * ((sign : ℂ) ^ 2 * d ^ 2 - b ^ 2 + 4) := by ring
    _ = (1 / 4 : ℂ) * (1 * (b ^ 2 - 4) - b ^ 2 + 4) := by rw [hs2, hd]
    _ = 0 := by ring

private lemma chebyshevT_nat_add_two {R : Type*} [CommRing R] (m : ℕ) (x : R) :
    (Polynomial.Chebyshev.T R ((m + 2 : ℕ) : ℤ)).eval x =
      2 * x * (Polynomial.Chebyshev.T R ((m + 1 : ℕ) : ℤ)).eval x -
        (Polynomial.Chebyshev.T R (m : ℤ)).eval x := by
  have hcast2 : ((m + 2 : ℕ) : ℤ) = (m : ℤ) + 2 := by push_cast; ring
  have hcast1 : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; ring
  rw [hcast2, hcast1, Polynomial.Chebyshev.T_add_two]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]

private lemma two_mul_chebyshevT_eq_pow_add {R : Type*} [CommRing R] {x d : R}
    (hd : d ^ 2 = x ^ 2 - 1) (m : ℕ) :
    2 * (Polynomial.Chebyshev.T R (m : ℤ)).eval x = (x + d) ^ m + (x - d) ^ m := by
  have hprod : (x + d) * (x - d) = 1 := by
    calc (x + d) * (x - d) = x ^ 2 - d ^ 2 := by ring
      _ = 1 := by rw [hd]; ring
  induction m using Nat.twoStepInduction with
  | zero => simp; norm_num
  | one => simp; ring
  | more m ih0 ih1 =>
    rw [chebyshevT_nat_add_two]
    calc 2 * (2 * x * (Polynomial.Chebyshev.T R ((m + 1 : ℕ) : ℤ)).eval x -
          (Polynomial.Chebyshev.T R (m : ℤ)).eval x)
        = 2 * x * (2 * (Polynomial.Chebyshev.T R ((m + 1 : ℕ) : ℤ)).eval x) -
            2 * (Polynomial.Chebyshev.T R (m : ℤ)).eval x := by ring
      _ = 2 * x * ((x + d) ^ (m + 1) + (x - d) ^ (m + 1)) -
            ((x + d) ^ m + (x - d) ^ m) := by rw [ih1, ih0]
      _ = (x + d) ^ (m + 2) + (x - d) ^ (m + 2) +
            ((x + d) ^ m + (x - d) ^ m) * ((x + d) * (x - d) - 1) := by
          simp only [pow_succ']
          ring
      _ = (x + d) ^ (m + 2) + (x - d) ^ (m + 2) := by
          rw [hprod, sub_self, mul_zero, add_zero]

private lemma chebyshevT_real_cos (n : ℕ) (θ : ℝ) :
    (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval (Real.cos θ) = Real.cos ((n : ℝ) * θ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m ih0 ih1 =>
    rw [chebyshevT_nat_add_two, ih1, ih0]
    have hadd : ((m + 2 : ℕ) : ℝ) * θ = ((m + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
    have hsub : (m : ℝ) * θ = ((m + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
    rw [hadd, hsub, Real.cos_add, Real.cos_sub]
    ring

lemma chebyshevT_complex_cos (n : ℕ) (θ : ℝ) :
    (Polynomial.Chebyshev.T ℂ (n : ℤ)).eval ((Real.cos θ : ℝ) : ℂ) =
      ((Real.cos ((n : ℝ) * θ) : ℝ) : ℂ) := by
  have h := congrArg (algebraMap ℝ ℂ) (chebyshevT_real_cos n θ)
  have heval :
      algebraMap ℝ ℂ ((Polynomial.Chebyshev.T ℝ (n : ℤ)).eval (Real.cos θ)) =
        (Polynomial.Chebyshev.T ℂ (n : ℤ)).eval ((Real.cos θ : ℝ) : ℂ) := by
    rw [← Polynomial.Chebyshev.map_T (algebraMap ℝ ℂ) (n : ℤ)]
    simp
  rw [← heval, h]
  rfl

/-- Characterization of the real Chebyshev peaks: for $n \ge 1$ and $x \in \mathbb{R}$,
$T_n(x) = 1$ if and only if $x = \cos(2k\pi / n)$ for some
$k \in \{0, 1, \dots, \lfloor n/2 \rfloor\}$. -/
lemma chebyshevT_real_eq_one_iff {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval x = 1 ↔
      ∃ k ∈ Finset.range (n / 2 + 1), x = Real.cos (2 * (k : ℝ) * Real.pi / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  constructor
  · intro hTx
    have hx_le_one : |x| ≤ 1 := by
      by_contra hgt
      rw [not_le] at hgt
      have hgt1 : 1 < |(Polynomial.Chebyshev.T ℝ (n : ℤ)).eval x| := by
        have hdisc : 0 < x ^ 2 - 1 := by
          have : 1 < x ^ 2 := by nlinarith [abs_nonneg x, sq_abs x]
          linarith
        set d : ℝ := Real.sqrt (x ^ 2 - 1)
        have hd_pos : 0 < d := Real.sqrt_pos.mpr hdisc
        have hd_sq : d ^ 2 = x ^ 2 - 1 := Real.sq_sqrt hdisc.le
        have hTn := two_mul_chebyshevT_eq_pow_add hd_sq n
        rcases le_or_gt 0 x with hx0 | hx0
        · have hx1 : 1 < x := by
            rw [abs_of_nonneg hx0] at hgt; exact hgt
          have hr1 : 1 < x + d := by linarith
          have hprod : (x + d) * (x - d) = 1 := by linear_combination -hd_sq
          have hr_inv_pos : 0 < x - d := by nlinarith
          have hrn1 : 1 < (x + d) ^ n := one_lt_pow₀ hr1 (by omega)
          have hrn_inv : 0 < (x - d) ^ n := pow_pos hr_inv_pos n
          have hpow_prod : (x + d) ^ n * (x - d) ^ n = 1 := by
            rw [← mul_pow, hprod, one_pow]
          have hTn_gt : 1 < (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval x := by nlinarith
          rw [abs_of_pos (by linarith)]
          exact hTn_gt
        · have hx1 : x < -1 := by
            rw [abs_of_neg hx0] at hgt; linarith
          have hy1 : 1 < (-x) + d := by linarith
          have hprod : ((-x) + d) * ((-x) - d) = 1 := by linear_combination -hd_sq
          have hy_inv_pos : 0 < (-x) - d := by nlinarith
          have hyn1 : 1 < ((-x) + d) ^ n := one_lt_pow₀ hy1 (by omega)
          have hyn_inv : 0 < ((-x) - d) ^ n := pow_pos hy_inv_pos n
          have hpow_prod : ((-x) + d) ^ n * ((-x) - d) ^ n = 1 := by
            rw [← mul_pow, hprod, one_pow]
          have hsign_eq :
              |(x + d) ^ n + (x - d) ^ n| = ((-x) + d) ^ n + ((-x) - d) ^ n := by
            have hsum : (x + d) ^ n + (x - d) ^ n =
                (-1 : ℝ) ^ n * (((-x) + d) ^ n + ((-x) - d) ^ n) := by
              have h1 : x + d = (-1 : ℝ) * ((-x) - d) := by ring
              have h2 : x - d = (-1 : ℝ) * ((-x) + d) := by ring
              rw [h1, h2, mul_pow, mul_pow]
              ring
            rw [hsum, abs_mul, abs_neg_one_pow, one_mul, abs_of_pos (by linarith)]
          have habs2 : 2 * |(Polynomial.Chebyshev.T ℝ (n : ℤ)).eval x| =
              |(x + d) ^ n + (x - d) ^ n| := by
            rw [← hTn, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          nlinarith
      rw [hTx, abs_one] at hgt1
      exact lt_irrefl 1 hgt1
    rw [abs_le] at hx_le_one
    set θ : ℝ := Real.arccos x
    have hθ0 : 0 ≤ θ := Real.arccos_nonneg x
    have hθpi : θ ≤ Real.pi := Real.arccos_le_pi x
    have hx_cos : Real.cos θ = x := Real.cos_arccos hx_le_one.1 hx_le_one.2
    rw [← hx_cos, chebyshevT_real_cos, Real.cos_eq_one_iff] at hTx
    obtain ⟨m, hm⟩ := hTx
    have hm_nonneg : 0 ≤ m := by
      have hmul_nonneg : 0 ≤ (n : ℝ) * θ := mul_nonneg hn_pos.le hθ0
      have h2pi_pos : 0 < 2 * Real.pi := by positivity
      have hm_real : (0 : ℝ) ≤ (m : ℝ) := by nlinarith
      exact_mod_cast hm_real
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm_nonneg
    have hk_le : k ≤ n / 2 := by
      have hnθ : (n : ℝ) * θ ≤ (n : ℝ) * Real.pi := mul_le_mul_of_nonneg_left hθpi hn_pos.le
      have hpi_pos : 0 < Real.pi := Real.pi_pos
      have hle_real : 2 * (k : ℝ) ≤ (n : ℝ) := by
        have hmul : (2 * (k : ℝ)) * Real.pi ≤ (n : ℝ) * Real.pi := by
          calc (2 * (k : ℝ)) * Real.pi = ((k : ℕ) : ℝ) * (2 * Real.pi) := by ring
            _ = (n : ℝ) * θ := by exact_mod_cast hm
            _ ≤ (n : ℝ) * Real.pi := hnθ
        exact le_of_mul_le_mul_right hmul hpi_pos
      have hle_nat : 2 * k ≤ n := by exact_mod_cast hle_real
      omega
    refine ⟨k, Finset.mem_range.mpr (by omega), ?_⟩
    rw [← hx_cos]
    congr 1
    have hm' : (n : ℝ) * θ = (2 * (k : ℝ)) * Real.pi := by
      calc (n : ℝ) * θ = ((k : ℕ) : ℝ) * (2 * Real.pi) := by exact_mod_cast hm.symm
        _ = (2 * (k : ℝ)) * Real.pi := by ring
    field_simp [hn_ne]
    linarith
  · rintro ⟨k, _, rfl⟩
    rw [chebyshevT_real_cos]
    have harg : (n : ℝ) * (2 * (k : ℝ) * Real.pi / (n : ℝ)) = (k : ℤ) * (2 * Real.pi) := by
      push_cast
      field_simp [hn_ne]
    rw [harg, Real.cos_int_mul_two_pi]

/-- Every complex solution $z \in \mathbb{C}$ to $T_n(z) = 1$ ($n \ge 1$) is already real and
equals $\cos(2k\pi/n)$ for some $0 \le k \le \lfloor n/2 \rfloor$. -/
lemma chebyshevT_complex_eq_one_iff {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    (Polynomial.Chebyshev.T ℂ (n : ℤ)).eval z = 1 ↔
      ∃ k ∈ Finset.range (n / 2 + 1),
        z = ((Real.cos (2 * (k : ℝ) * Real.pi / (n : ℝ)) : ℝ) : ℂ) := by
  constructor
  · intro hTz
    set d : ℂ := Complex.sqrt (z ^ 2 - 1)
    have hd_sq : d ^ 2 = z ^ 2 - 1 := complex_sqrt_sq (z ^ 2 - 1)
    have hprod : (z + d) * (z - d) = 1 := by
      calc (z + d) * (z - d) = z ^ 2 - d ^ 2 := by ring
        _ = 1 := by rw [hd_sq]; ring
    have hsum : (z + d) ^ n + (z - d) ^ n = 2 := by
      rw [← two_mul_chebyshevT_eq_pow_add hd_sq n, hTz, mul_one]
    have hpow_prod : (z + d) ^ n * (z - d) ^ n = 1 := by
      rw [← mul_pow, hprod, one_pow]
    have hsq0 : ((z + d) ^ n - 1) ^ 2 = 0 := by
      linear_combination (z + d) ^ n * hsum - hpow_prod
    have hwn : (z + d) ^ n = 1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsq0)
    have hnorm_pow : ‖z + d‖ ^ n = 1 := by
      rw [← norm_pow, hwn, norm_one]
    have hnorm : ‖z + d‖ = 1 :=
      (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega : n ≠ 0)).mp hnorm_pow
    have hconj_mul : (z + d) * starRingEnd ℂ (z + d) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
      norm_num
    have hw_ne : z + d ≠ 0 := by
      intro hw0
      rw [hw0, zero_mul] at hconj_mul
      exact zero_ne_one hconj_mul
    have hsub_eq_conj : z - d = starRingEnd ℂ (z + d) :=
      mul_left_cancel₀ hw_ne (hprod.trans hconj_mul.symm)
    have hz_real : z = (((z + d).re : ℝ) : ℂ) := by
      have h2z : 2 * z = (z + d) + starRingEnd ℂ (z + d) := by
        rw [← hsub_eq_conj]
        ring
      rw [Complex.add_conj] at h2z
      push_cast at h2z
      linear_combination h2z / 2
    set x : ℝ := (z + d).re
    have hTx : (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval x = 1 := by
      apply Complex.ofReal_injective
      have heval :
          algebraMap ℝ ℂ ((Polynomial.Chebyshev.T ℝ (n : ℤ)).eval x) =
            (Polynomial.Chebyshev.T ℂ (n : ℤ)).eval ((x : ℝ) : ℂ) := by
        rw [← Polynomial.Chebyshev.map_T (algebraMap ℝ ℂ) (n : ℤ)]
        simp
      change algebraMap ℝ ℂ ((Polynomial.Chebyshev.T ℝ (n : ℤ)).eval x) = algebraMap ℝ ℂ 1
      rw [heval, ← hz_real, hTz, map_one]
    obtain ⟨k, hk_range, hx_eq⟩ := (chebyshevT_real_eq_one_iff hn x).mp hTx
    refine ⟨k, hk_range, ?_⟩
    rw [hz_real, hx_eq]
  · rintro ⟨k, _, rfl⟩
    rw [chebyshevT_complex_cos]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have harg : (n : ℝ) * (2 * (k : ℝ) * Real.pi / (n : ℝ)) = (k : ℤ) * (2 * Real.pi) := by
      push_cast; field_simp [hn_ne]
    rw [harg, Real.cos_int_mul_two_pi]
    simp

/-! ### 2. Proposition 5.1: Exact Roots of $\Delta_{W(3,n)}(t)$ -/

/-- **Proposition 5.1**: for every $n \ge 1$ and every $u \in \mathbb{C}^\times$ with $t = u^2$,
$\Delta_{W(3,n)}(t) = 0$ if and only if
$$t = -\frac{1}{2}\left(2\cos\!\left(\frac{2k\pi}{n}\right) - 1
  \pm \sqrt{\left(2\cos\!\left(\frac{2k\pi}{n}\right) - 1\right)^2 - 4}\right)$$
for some integer $k$ with $1 \le k \le \lfloor n/2 \rfloor$. -/
theorem normalizedBurauAlexander_weavingLink_eq_zero_iff
    {n : ℕ} (hn : 1 ≤ n) (u : ℂˣ) :
    (weavingLink n).normalizedBurauAlexander u = 0 ↔
      ∃ k ∈ Finset.Icc 1 (n / 2),
        ((u ^ 2 : ℂˣ) : ℂ) = weavingAlexanderRoot n k 1 ∨
          ((u ^ 2 : ℂˣ) : ℂ) = weavingAlexanderRoot n k (-1) := by
  set t : ℂ := ((u ^ 2 : ℂˣ) : ℂ)
  set s : ℂ := -t
  have ht_ne : t ≠ 0 := (u ^ 2).ne_zero
  have hs_ne : s ≠ 0 := neg_ne_zero.mpr ht_ne
  have heval_sum (x : ℂ) (S : Finset ℕ) (f : ℕ → ℂ[X]) :
      Polynomial.eval x (∑ k ∈ S, f k) = ∑ k ∈ S, Polynomial.eval x (f k) := by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih => simp [Finset.sum_insert ha, ih]
  have hnorm :
      (1 - s + s ^ 2) * (weavingLink n).normalizedBurauAlexander u =
        (-s) * (2 - 2 * (Polynomial.Chebyshev.T ℂ (n : ℤ)).eval ((1 + s + s ^ 2) / (2 * s))) := by
    rw [normalizedBurauAlexander_weavingLink_eq_sum hn u,
      two_sub_two_mul_chebyshevT_eq_sum hn hs_ne]
    field_simp [hs_ne]
    ring
  have hcos_ne_one {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ n / 2) :
      Real.cos (2 * (k : ℝ) * Real.pi / (n : ℝ)) ≠ 1 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hθ_pos : 0 < 2 * (k : ℝ) * Real.pi / (n : ℝ) := by positivity
    have hθ_le_pi : 2 * (k : ℝ) * Real.pi / (n : ℝ) ≤ Real.pi := by
      rw [div_le_iff₀ hn_pos]
      have : 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 * k ≤ n by omega)
      nlinarith [Real.pi_pos]
    intro hcos1
    have h0 := Real.injOn_cos ⟨hθ_pos.le, hθ_le_pi⟩ ⟨le_rfl, Real.pi_pos.le⟩
      (hcos1.trans Real.cos_zero.symm)
    linarith
  have hquad_iff (c : ℂ) :
      (1 + s + s ^ 2) / (2 * s) = c ↔ t ^ 2 + (2 * c - 1) * t + 1 = 0 := by
    have h2s : 2 * s ≠ 0 := mul_ne_zero two_ne_zero hs_ne
    rw [div_eq_iff h2s]
    dsimp only [s]
    constructor
    · intro h; linear_combination h
    · intro h; linear_combination h
  constructor
  · intro hzero
    rw [hzero, mul_zero] at hnorm
    have hT1 : (Polynomial.Chebyshev.T ℂ (n : ℤ)).eval ((1 + s + s ^ 2) / (2 * s)) = 1 := by
      have hmul0 := eq_zero_or_eq_zero_of_mul_eq_zero hnorm.symm
      rcases hmul0 with hs0 | hT0
      · exact absurd (neg_eq_zero.mp hs0) hs_ne
      · linear_combination -hT0 / (2 : ℂ)
    obtain ⟨k, hk_range, hk_eq⟩ := (chebyshevT_complex_eq_one_iff hn _).mp hT1
    have hk_le : k ≤ n / 2 := by
      have := Finset.mem_range.mp hk_range; omega
    have hk1 : 1 ≤ k := by
      by_contra hk0
      have hk_eq0 : k = 0 := by omega
      subst hk_eq0
      simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, Real.cos_zero, Complex.ofReal_one]
        at hk_eq
      have hquad1 := (hquad_iff 1).mp hk_eq
      have h1s : 1 - s + s ^ 2 = 0 := by
        dsimp only [s]
        linear_combination hquad1
      have hP_zero :
          ∑ l ∈ Finset.range (2 * n - 1), (weavingAlexanderCoeff n l : ℂ) * s ^ l = 0 := by
        have hs_shift := shift_mul_normalizedBurauAlexander_weavingLink_eq_sum hn u
        rw [hzero, mul_zero] at hs_shift
        exact hs_shift.symm
      let P : ℂ[X] :=
        ∑ l ∈ Finset.range (2 * n - 1), (weavingAlexanderCoeff n l : ℂ[X]) * Polynomial.X ^ l
      let Rpoly : ℂ[X] :=
        (1 - Polynomial.X + Polynomial.X ^ 2) * P
      have hR_deriv :
          (Polynomial.derivative Rpoly).eval s =
            (2 * s - 1) * P.eval s := by
        simp only [Rpoly, Polynomial.derivative_mul, Polynomial.derivative_add,
          Polynomial.derivative_sub, Polynomial.derivative_one, Polynomial.derivative_X,
          Polynomial.derivative_X_pow, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_sub, Polynomial.eval_zero, Polynomial.eval_one, Polynomial.eval_C,
          Polynomial.eval_X, Polynomial.eval_pow, Nat.cast_ofNat]
        linear_combination (Polynomial.derivative P).eval s * h1s
      have hP_eval_s : P.eval s = 0 := by
        dsimp only [P]
        rw [heval_sum]
        simp only [Polynomial.eval_mul, Polynomial.eval_intCast, Polynomial.eval_X_pow]
        exact hP_zero
      rw [hP_eval_s, mul_zero] at hR_deriv
      have h2s1_ne : 2 * s - 1 ≠ 0 := by
        intro h2s0
        have hsq : (2 * s - 1) ^ 2 = -3 := by linear_combination 4 * h1s
        rw [h2s0] at hsq
        norm_num at hsq
      have hR_eq :
          Rpoly = (lucasRankPoly ℂ n) - 2 * Polynomial.X ^ n := by
        refine Polynomial.eq_of_infinite_eval_eq Rpoly
          ((lucasRankPoly ℂ n) - 2 * Polynomial.X ^ n) ?_
        have hinf : Set.Infinite {z : ℂ | z ≠ 0} :=
          Set.infinite_of_finite_compl (by simp)
        refine hinf.mono fun z hz ↦ ?_
        simp only [Set.mem_ofPred_eq] at hz
        simp only [Set.mem_ofPred_eq, Rpoly, P, Polynomial.eval_sub, Polynomial.eval_mul,
          Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_ofNat,
          Polynomial.eval_X, Polynomial.eval_pow]
        rw [heval_sum]
        simp only [Polynomial.eval_mul, Polynomial.eval_intCast, Polynomial.eval_X_pow]
        have h1 :
            (1 - z + z ^ 2) *
              ∑ l ∈ Finset.range (2 * n - 1), (weavingAlexanderCoeff n l : ℂ) * z ^ l =
            z ^ (n - 1) * (-z) *
              (2 - 2 * (Polynomial.Chebyshev.T ℂ (n : ℤ)).eval ((1 + z + z ^ 2) / (2 * z))) := by
          rw [two_sub_two_mul_chebyshevT_eq_sum hn hz]
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [show (l : ℤ) - ((n - 1 : ℕ) : ℤ) = (l : ℤ) + -((n - 1 : ℕ) : ℤ) from
              sub_eq_add_neg _ _,
            zpow_add₀ hz, zpow_natCast, zpow_neg, zpow_natCast]
          field_simp [hz, pow_ne_zero (n - 1) hz]
        rw [h1, eval_lucasRankPoly_eq_chebyshevT hz n]
        have hpow : z ^ (n - 1) * z = z ^ n := by
          rw [← pow_succ, Nat.sub_add_cancel hn]
        calc z ^ (n - 1) * (-z) *
              (2 - 2 * (Polynomial.Chebyshev.T ℂ (n : ℤ)).eval ((1 + z + z ^ 2) / (2 * z)))
            = -(z ^ (n - 1) * z) *
                (2 - 2 * (Polynomial.Chebyshev.T ℂ (n : ℤ)).eval ((1 + z + z ^ 2) / (2 * z))) := by
              ring
          _ = 2 * z ^ n *
                (Polynomial.Chebyshev.T ℂ (n : ℤ)).eval ((1 + z + z ^ 2) / (2 * z)) -
              2 * z ^ n := by
              rw [hpow]; ring
      have hT_coeff_sum (m : ℕ) :
          ∑ x ∈ Finset.range (m + 1), (Polynomial.Chebyshev.T ℂ (m : ℤ)).coeff x = 1 := by
        have hdeg : (Polynomial.Chebyshev.T ℂ (m : ℤ)).natDegree < m + 1 := by
          rw [Polynomial.Chebyshev.natDegree_T]; omega
        have hT1 : (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval 1 = 1 := by
          have h := chebyshevT_complex_cos m 0
          simp
        rw [Polynomial.eval_eq_sum_range' hdeg] at hT1
        simpa using hT1
      have hT_deriv_sum (m : ℕ) :
          ∑ x ∈ Finset.range (m + 1),
            (Polynomial.Chebyshev.T ℂ (m : ℤ)).coeff x * (x : ℂ) = (m : ℂ) ^ 2 := by
        induction m using Nat.twoStepInduction with
        | zero => simp
        | one =>
          rw [Finset.sum_range_succ, Finset.sum_range_one]
          simp
        | more m ih0 ih1 =>
          have hcast2 : ((m + 2 : ℕ) : ℤ) = (m : ℤ) + 2 := by push_cast; ring
          have hcast1 : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; ring
          rw [hcast1] at ih1
          have hT_coeff (x : ℕ) :
              (Polynomial.Chebyshev.T ℂ ((m + 2 : ℕ) : ℤ)).coeff x =
                2 * (if x = 0 then 0 else (Polynomial.Chebyshev.T ℂ ((m : ℤ) + 1)).coeff (x - 1)) -
                  (Polynomial.Chebyshev.T ℂ (m : ℤ)).coeff x := by
            rw [hcast2, Polynomial.Chebyshev.T_add_two, Polynomial.coeff_sub,
              show (2 : ℂ[X]) * Polynomial.X * Polynomial.Chebyshev.T ℂ ((m : ℤ) + 1) =
                Polynomial.C 2 * (Polynomial.X * Polynomial.Chebyshev.T ℂ ((m : ℤ) + 1)) by
                rw [← Polynomial.C_ofNat, mul_assoc],
              Polynomial.coeff_C_mul]
            cases x with
            | zero => simp
            | succ x' => simp
          simp_rw [hT_coeff, sub_mul, Finset.sum_sub_distrib]
          have hsum_m :
              ∑ x ∈ Finset.range (m + 2 + 1),
                (Polynomial.Chebyshev.T ℂ (m : ℤ)).coeff x * (x : ℂ) = (m : ℂ) ^ 2 := by
            rw [← ih0]
            refine (Finset.sum_subset (Finset.range_mono (by omega)) ?_).symm
            intro x _ hx_not
            rw [Finset.mem_range, not_lt] at hx_not
            have hdeg : (Polynomial.Chebyshev.T ℂ (m : ℤ)).natDegree ≤ m := by
              rw [Polynomial.Chebyshev.natDegree_T]; omega
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
          have hsum_m1 :
              ∑ x ∈ Finset.range (m + 2 + 1),
                2 * (if x = 0 then 0 else (Polynomial.Chebyshev.T ℂ ((m : ℤ) + 1)).coeff (x - 1)) *
                  (x : ℂ) =
                2 * (((m + 1 : ℕ) : ℂ) ^ 2 + 1) := by
            rw [Finset.sum_range_succ']
            simp only [Nat.cast_zero, mul_zero, add_zero, Nat.add_sub_cancel,
              Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
            have h1 :
                ∑ k ∈ Finset.range (m + 2),
                  2 * (Polynomial.Chebyshev.T ℂ ((m : ℤ) + 1)).coeff k * ((k + 1 : ℕ) : ℂ) =
                2 * (∑ k ∈ Finset.range (m + 2),
                      (Polynomial.Chebyshev.T ℂ ((m : ℤ) + 1)).coeff k * (k : ℂ) +
                    ∑ k ∈ Finset.range (m + 2),
                      (Polynomial.Chebyshev.T ℂ ((m : ℤ) + 1)).coeff k) := by
              rw [← Finset.sum_add_distrib, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              push_cast
              ring
            have hcoeff1 :
                ∑ k ∈ Finset.range (m + 2),
                  (Polynomial.Chebyshev.T ℂ ((m : ℤ) + 1)).coeff k = 1 := by
              rw [← hcast1]
              exact hT_coeff_sum (m + 1)
            rw [h1, ih1, hcoeff1]
          rw [hsum_m1, hsum_m]
          push_cast
          ring
      let Qn : ℂ[X] :=
        ∑ j ∈ Finset.range (n + 1),
          Polynomial.C ((Polynomial.Chebyshev.T ℂ (n : ℤ)).coeff j * (2 : ℂ)⁻¹ ^ j) *
            (1 + Polynomial.X + Polynomial.X ^ 2) ^ j * Polynomial.X ^ (n - j)
      have hQn_eval (z : ℂ) (hz : z ≠ 0) :
          2 * Qn.eval z - 2 * z ^ n = (lucasRankPoly ℂ n - 2 * Polynomial.X ^ n).eval z := by
        rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_pow,
          Polynomial.eval_X, eval_lucasRankPoly_eq_chebyshevT hz n]
        congr 1
        dsimp only [Qn]
        rw [heval_sum]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
          Polynomial.eval_one, Polynomial.eval_X]
        have hdegT : (Polynomial.Chebyshev.T ℂ (n : ℤ)).natDegree < n + 1 := by
          rw [Polynomial.Chebyshev.natDegree_T]; omega
        rw [Polynomial.eval_eq_sum_range' hdegT]
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        have h2j : (2 : ℂ)⁻¹ ^ j * (2 * z) ^ j = z ^ j := by
          rw [mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow, one_mul]
        have hpow_split : z ^ j * z ^ (n - j) = z ^ n := by
          rw [← pow_add, Nat.add_sub_cancel' hjn]
        have h2z : (2 * z) ^ j ≠ 0 := pow_ne_zero j (mul_ne_zero two_ne_zero hz)
        rw [div_pow]
        have hterm :
            (2 : ℂ)⁻¹ ^ j * (1 + z + z ^ 2) ^ j * z ^ (n - j) =
              z ^ n * ((1 + z + z ^ 2) ^ j / (2 * z) ^ j) := by
          rw [← hpow_split, ← h2j]
          field_simp [h2z]
        calc 2 * ((Polynomial.Chebyshev.T ℂ (n : ℤ)).coeff j * (2 : ℂ)⁻¹ ^ j *
              (1 + z + z ^ 2) ^ j * z ^ (n - j))
            = 2 * (Polynomial.Chebyshev.T ℂ (n : ℤ)).coeff j *
                ((2 : ℂ)⁻¹ ^ j * (1 + z + z ^ 2) ^ j * z ^ (n - j)) := by ring
          _ = 2 * (Polynomial.Chebyshev.T ℂ (n : ℤ)).coeff j *
                (z ^ n * ((1 + z + z ^ 2) ^ j / (2 * z) ^ j)) := by rw [hterm]
          _ = 2 * z ^ n *
                ((Polynomial.Chebyshev.T ℂ (n : ℤ)).coeff j *
                  ((1 + z + z ^ 2) ^ j / (2 * z) ^ j)) := by ring
      have hR_eq_Qn : Rpoly = 2 * Qn - 2 * Polynomial.X ^ n := by
        rw [hR_eq]
        refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
        have hinf : Set.Infinite {z : ℂ | z ≠ 0} :=
          Set.infinite_of_finite_compl (by simp)
        refine hinf.mono fun z hz ↦ ?_
        simp only [Set.mem_ofPred_eq] at hz ⊢
        calc ((lucasRankPoly ℂ n) - 2 * Polynomial.X ^ n).eval z
            = 2 * Qn.eval z - 2 * z ^ n := (hQn_eval z hz).symm
          _ = (2 * Qn - 2 * Polynomial.X ^ n).eval z := by
            simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
              Polynomial.eval_pow, Polynomial.eval_X]
      have hderiv_term (j : ℕ) :
          (Polynomial.derivative
            (Polynomial.C ((Polynomial.Chebyshev.T ℂ (n : ℤ)).coeff j * (2 : ℂ)⁻¹ ^ j) *
              (1 + Polynomial.X + Polynomial.X ^ 2) ^ j * Polynomial.X ^ (n - j))).eval s =
          (Polynomial.Chebyshev.T ℂ (n : ℤ)).coeff j * (2 : ℂ)⁻¹ ^ j *
            ((j : ℂ) * (2 * s) ^ (j - 1) * (1 + 2 * s) * s ^ (n - j) +
              (2 * s) ^ j * (((n - j : ℕ) : ℂ) * s ^ (n - j - 1))) := by
        rw [Polynomial.derivative_mul, Polynomial.derivative_mul, Polynomial.derivative_C,
          zero_mul, zero_add, Polynomial.derivative_pow, Polynomial.derivative_X_pow]
        have hquad_deriv :
            (Polynomial.derivative (1 + Polynomial.X + Polynomial.X ^ 2 : ℂ[X])).eval s =
              1 + 2 * s := by
          simp only [Polynomial.derivative_add, Polynomial.derivative_one, Polynomial.derivative_X,
            Polynomial.derivative_X_pow, Polynomial.eval_add, Polynomial.eval_zero,
            Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X, Polynomial.eval_pow]
          ring
        have hquad_eval : (1 + Polynomial.X + Polynomial.X ^ 2 : ℂ[X]).eval s = 2 * s := by
          simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
            Polynomial.eval_pow]
          linear_combination h1s
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, hquad_deriv, hquad_eval]
        ring
      have hR_deriv2 :
          (Polynomial.derivative Rpoly).eval s =
            (n : ℂ) ^ 2 * s ^ (n - 1) * (2 * s - 1) := by
        rw [hR_eq_Qn, Polynomial.derivative_sub, Polynomial.derivative_mul,
          Polynomial.derivative_ofNat, zero_mul, zero_add, Polynomial.derivative_mul,
          Polynomial.derivative_ofNat, zero_mul, zero_add, Polynomial.derivative_X_pow]
        dsimp only [Qn]
        rw [Polynomial.derivative_sum]
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, heval_sum]
        simp_rw [hderiv_term, mul_add, Finset.sum_add_distrib]
        have hT1 := hT_coeff_sum n
        have hd1 := hT_deriv_sum n
        have hterm1 :
            (∑ x ∈ Finset.range (n + 1),
              (Polynomial.Chebyshev.T ℂ (n : ℤ)).coeff x * (2 : ℂ)⁻¹ ^ x *
                ((2 * s) ^ x * (((n - x : ℕ) : ℂ) * s ^ (n - x - 1)))) =
            s ^ (n - 1) * ((n : ℂ) - (n : ℂ) ^ 2) := by
          calc (∑ x ∈ Finset.range (n + 1),
                (Polynomial.Chebyshev.T ℂ (n : ℤ)).coeff x * (2 : ℂ)⁻¹ ^ x *
                  ((2 * s) ^ x * (((n - x : ℕ) : ℂ) * s ^ (n - x - 1))))
              = s ^ (n - 1) *
                  ∑ x ∈ Finset.range (n + 1),
                    (Polynomial.Chebyshev.T ℂ (n : ℤ)).coeff x * ((n : ℂ) - (x : ℂ)) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun x hx ↦ ?_
                have hxn : x ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hx)
                rw [Nat.cast_sub hxn]
                by_cases hxn_eq : x = n
                · subst hxn_eq; simp
                · have h2x : (2 : ℂ)⁻¹ ^ x * (2 * s) ^ x = s ^ x := by
                    rw [mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow,
                      one_mul]
                  have hsx : s ^ x * s ^ (n - x - 1) = s ^ (n - 1) := by
                    rw [← pow_add]; congr 1; omega
                  calc (Polynomial.Chebyshev.T ℂ (n : ℤ)).coeff x * (2 : ℂ)⁻¹ ^ x *
                        ((2 * s) ^ x * (((n : ℂ) - (x : ℂ)) * s ^ (n - x - 1)))
                      = (Polynomial.Chebyshev.T ℂ (n : ℤ)).coeff x *
                          ((2 : ℂ)⁻¹ ^ x * (2 * s) ^ x) * s ^ (n - x - 1) *
                          ((n : ℂ) - (x : ℂ)) := by ring
                    _ = s ^ (n - 1) *
                          ((Polynomial.Chebyshev.T ℂ (n : ℤ)).coeff x * ((n : ℂ) - (x : ℂ))) := by
                        rw [h2x, mul_assoc ((Polynomial.Chebyshev.T ℂ (n : ℤ)).coeff x), hsx]
                        ring
            _ = s ^ (n - 1) *
                  ((n : ℂ) *
                      (∑ x ∈ Finset.range (n + 1), (Polynomial.Chebyshev.T ℂ (n : ℤ)).coeff x) -
                    ∑ x ∈ Finset.range (n + 1),
                      (Polynomial.Chebyshev.T ℂ (n : ℤ)).coeff x * (x : ℂ)) := by
                simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
                congr 2
                funext x
                ring
            _ = s ^ (n - 1) * ((n : ℂ) - (n : ℂ) ^ 2) := by
                rw [hT1, hd1]; ring
        have hterm2 :
            (∑ x ∈ Finset.range (n + 1),
              (Polynomial.Chebyshev.T ℂ (n : ℤ)).coeff x * (2 : ℂ)⁻¹ ^ x *
                ((x : ℂ) * (2 * s) ^ (x - 1) * (1 + 2 * s) * s ^ (n - x))) =
            s ^ (n - 1) * ((1 + 2 * s) / 2) * (n : ℂ) ^ 2 := by
          calc (∑ x ∈ Finset.range (n + 1),
                (Polynomial.Chebyshev.T ℂ (n : ℤ)).coeff x * (2 : ℂ)⁻¹ ^ x *
                  ((x : ℂ) * (2 * s) ^ (x - 1) * (1 + 2 * s) * s ^ (n - x)))
              = s ^ (n - 1) * ((1 + 2 * s) / 2) *
                  ∑ x ∈ Finset.range (n + 1),
                    (Polynomial.Chebyshev.T ℂ (n : ℤ)).coeff x * (x : ℂ) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun x hx ↦ ?_
                have hxn : x ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hx)
                cases x with
                | zero => simp
                | succ x' =>
                  simp only [Nat.add_sub_cancel]
                  have h2x : (2 : ℂ)⁻¹ ^ (x' + 1) * (2 * s) ^ x' = (2 : ℂ)⁻¹ * s ^ x' := by
                    rw [pow_succ', mul_pow]
                    calc (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ ^ x' * ((2 : ℂ) ^ x' * s ^ x')
                        = (2 : ℂ)⁻¹ * (((2 : ℂ)⁻¹ * 2) ^ x') * s ^ x' := by
                          rw [mul_pow]; ring
                      _ = (2 : ℂ)⁻¹ * s ^ x' := by
                          rw [inv_mul_cancel₀ two_ne_zero, one_pow, mul_one]
                  have hsx : s ^ x' * s ^ (n - (x' + 1)) = s ^ (n - 1) := by
                    rw [← pow_add]; congr 1; omega
                  calc (Polynomial.Chebyshev.T ℂ (n : ℤ)).coeff (x' + 1) * (2 : ℂ)⁻¹ ^ (x' + 1) *
                        (((x' + 1 : ℕ) : ℂ) * (2 * s) ^ x' * (1 + 2 * s) * s ^ (n - (x' + 1)))
                      = (Polynomial.Chebyshev.T ℂ (n : ℤ)).coeff (x' + 1) *
                          ((2 : ℂ)⁻¹ ^ (x' + 1) * (2 * s) ^ x') * s ^ (n - (x' + 1)) *
                          ((x' + 1 : ℕ) : ℂ) * (1 + 2 * s) := by ring
                    _ = s ^ (n - 1) * ((1 + 2 * s) / 2) *
                          ((Polynomial.Chebyshev.T ℂ (n : ℤ)).coeff (x' + 1) *
                            ((x' + 1 : ℕ) : ℂ)) := by
                        rw [h2x]
                        calc (Polynomial.Chebyshev.T ℂ (n : ℤ)).coeff (x' + 1) *
                              ((2 : ℂ)⁻¹ * s ^ x') * s ^ (n - (x' + 1)) *
                              ((x' + 1 : ℕ) : ℂ) * (1 + 2 * s)
                            = (s ^ x' * s ^ (n - (x' + 1))) * ((1 + 2 * s) / 2) *
                                ((Polynomial.Chebyshev.T ℂ (n : ℤ)).coeff (x' + 1) *
                                  ((x' + 1 : ℕ) : ℂ)) := by
                              field_simp [two_ne_zero]
                          _ = s ^ (n - 1) * ((1 + 2 * s) / 2) *
                                ((Polynomial.Chebyshev.T ℂ (n : ℤ)).coeff (x' + 1) *
                                  ((x' + 1 : ℕ) : ℂ)) := by rw [hsx]
            _ = s ^ (n - 1) * ((1 + 2 * s) / 2) * (n : ℂ) ^ 2 := by rw [hd1]
        have hfactor :
            (∑ x ∈ Finset.range (n + 1),
              (Polynomial.Chebyshev.T ℂ (n : ℤ)).coeff x * (2 : ℂ)⁻¹ ^ x *
                (((x : ℂ) * (2 * s) ^ (x - 1) * 1 +
                  (x : ℂ) * (2 * s) ^ (x - 1) * (2 * s)) * s ^ (n - x))) =
            ∑ x ∈ Finset.range (n + 1),
              (Polynomial.Chebyshev.T ℂ (n : ℤ)).coeff x * (2 : ℂ)⁻¹ ^ x *
                ((x : ℂ) * (2 * s) ^ (x - 1) * (1 + 2 * s) * s ^ (n - x)) := by
          refine Finset.sum_congr rfl fun x _ ↦ by ring
        rw [hfactor, hterm2, hterm1]
        field_simp [two_ne_zero]
        ring
      rw [hR_deriv2] at hR_deriv
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hsn_ne : s ^ (n - 1) ≠ 0 := pow_ne_zero (n - 1) hs_ne
      exact absurd hR_deriv (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hn_ne) hsn_ne) h2s1_ne)
    refine ⟨k, Finset.mem_Icc.mpr ⟨hk1, hk_le⟩, ?_⟩
    have hquad := (hquad_iff ((Real.cos (2 * (k : ℝ) * Real.pi / (n : ℝ)) : ℝ) : ℂ)).mp hk_eq
    set b : ℂ := 2 * ((Real.cos (2 * (k : ℝ) * Real.pi / (n : ℝ)) : ℝ) : ℂ) - 1
    set d : ℂ :=
      Complex.sqrt (((2 * Real.cos (2 * (k : ℝ) * Real.pi / (n : ℝ)) - 1) ^ 2 - 4 : ℝ) : ℂ)
    have hd : d ^ 2 = b ^ 2 - 4 := by
      dsimp only [d, b]
      rw [complex_sqrt_sq]
      push_cast
      ring
    have hfac : (2 * t + b - d) * (2 * t + b + d) = 0 := by
      calc (2 * t + b - d) * (2 * t + b + d)
          = 4 * (t ^ 2 + b * t + 1) + (b ^ 2 - 4 - d ^ 2) := by ring
        _ = 4 * 0 + (b ^ 2 - 4 - (b ^ 2 - 4)) := by rw [hquad, hd]
        _ = 0 := by ring
    have hb :
        ((2 * Real.cos (2 * (k : ℝ) * Real.pi / (n : ℝ)) - 1 : ℝ) : ℂ) = b := by
      dsimp only [b]
      push_cast
      ring
    rcases eq_zero_or_eq_zero_of_mul_eq_zero hfac with hminus | hplus
    · right
      dsimp only [weavingAlexanderRoot]
      rw [hb]
      have hm1 : ((-1 : ℤ) : ℂ) = -1 := by norm_num
      rw [hm1]
      linear_combination hminus / 2
    · left
      dsimp only [weavingAlexanderRoot]
      rw [hb]
      have hp1 : ((1 : ℤ) : ℂ) = 1 := by norm_num
      rw [hp1]
      linear_combination hplus / 2
  · rintro ⟨k, hk_mem, ht_eq⟩
    simp only [Finset.mem_Icc] at hk_mem
    have hcos_ne := hcos_ne_one hk_mem.1 hk_mem.2
    have hquad :
        t ^ 2 + (2 * ((Real.cos (2 * (k : ℝ) * Real.pi / (n : ℝ)) : ℝ) : ℂ) - 1) * t + 1 = 0 := by
      rcases ht_eq with ht1 | htm1
      · rw [ht1]
        exact weavingAlexanderRoot_quadratic n k (Or.inl rfl)
      · rw [htm1]
        exact weavingAlexanderRoot_quadratic n k (Or.inr rfl)
    have hdiv_eq :
        (1 + s + s ^ 2) / (2 * s) =
          ((Real.cos (2 * (k : ℝ) * Real.pi / (n : ℝ)) : ℝ) : ℂ) :=
      (hquad_iff _).mpr hquad
    have h1s_ne : 1 - s + s ^ 2 ≠ 0 := by
      intro h1s0
      have hcos1 : ((Real.cos (2 * (k : ℝ) * Real.pi / (n : ℝ)) : ℝ) : ℂ) = 1 := by
        rw [← hdiv_eq]
        have h2s : 2 * s ≠ 0 := mul_ne_zero two_ne_zero hs_ne
        rw [div_eq_iff h2s]
        linear_combination h1s0
      exact hcos_ne (Complex.ofReal_injective hcos1)
    have hT1 : (Polynomial.Chebyshev.T ℂ (n : ℤ)).eval ((1 + s + s ^ 2) / (2 * s)) = 1 := by
      rw [hdiv_eq]
      exact (chebyshevT_complex_eq_one_iff hn _).mpr
        ⟨k, Finset.mem_range.mpr (by omega), rfl⟩
    rw [hT1] at hnorm
    have hmul0 : (1 - s + s ^ 2) * (weavingLink n).normalizedBurauAlexander u = 0 := by
      linear_combination hnorm
    exact (mul_eq_zero.mp hmul0).resolve_left h1s_ne

/-! ### 3. Corollary 5.2: Hoste's Condition ($\mathfrak{Re}(z) > -1$) and Unit-Circle Non-Real Roots
-/

/-- **Corollary 5.2 (Hoste's condition)**: every complex zero $z$ of $\Delta_{W(3,n)}(t)$ satisfies
$\mathfrak{Re}(z) > -1$. -/
theorem re_gt_neg_one_of_normalizedBurauAlexander_weavingLink_eq_zero
    {n : ℕ} (hn : 1 ≤ n) (u : ℂˣ)
    (hzero : (weavingLink n).normalizedBurauAlexander u = 0) :
    -1 < ((u ^ 2 : ℂˣ) : ℂ).re := by
  obtain ⟨k, hk_mem, hz⟩ := (normalizedBurauAlexander_weavingLink_eq_zero_iff hn u).mp hzero
  simp only [Finset.mem_Icc] at hk_mem
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set θ : ℝ := 2 * (k : ℝ) * Real.pi / (n : ℝ)
  have hθ_pos : 0 < θ :=
    div_pos (mul_pos (mul_pos two_pos (Nat.cast_pos.mpr (by omega))) Real.pi_pos) hn_pos
  have hθ_le_pi : θ ≤ Real.pi := by
    dsimp only [θ]
    rw [div_le_iff₀ hn_pos]
    have : 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 * k ≤ n by omega)
    nlinarith [Real.pi_pos]
  have hcos_lt_one : Real.cos θ < 1 := by
    have hle := Real.cos_le_one θ
    have hne : Real.cos θ ≠ 1 := by
      intro h1
      have h0 := Real.injOn_cos ⟨hθ_pos.le, hθ_le_pi⟩ ⟨le_rfl, Real.pi_pos.le⟩
        (h1.trans Real.cos_zero.symm)
      linarith
    exact lt_of_le_of_ne hle hne
  have hcos_ge_neg_one : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
  set b : ℝ := 2 * Real.cos θ - 1
  have hb_lt_one : b < 1 := by linarith
  have hb_ge_neg_three : -3 ≤ b := by linarith
  set Δ : ℝ := b ^ 2 - 4
  let w : ℂ := Complex.sqrt (Δ : ℂ)
  have hw2 : w ^ 2 = (Δ : ℂ) := complex_sqrt_sq (Δ : ℂ)
  have hw_re_sq : w.re ^ 2 - w.im ^ 2 = Δ := by
    have h := congrArg Complex.re hw2
    simpa [sq, Complex.mul_re] using h
  have hw_im_mul : 2 * w.re * w.im = 0 := by
    have h := congrArg Complex.im hw2
    simp only [sq, Complex.mul_im, Complex.ofReal_im] at h
    linarith
  have hroot_re (s : ℤ) :
      (weavingAlexanderRoot n k s).re = -(b + (s : ℝ) * w.re) / 2 := by
    dsimp only [weavingAlexanderRoot]
    change (-(1 / 2 : ℂ) * (((b : ℝ) : ℂ) + (s : ℂ) * w)).re = _
    simp only [Complex.mul_re, Complex.neg_re, Complex.add_re, Complex.ofReal_re,
      Complex.intCast_re, Complex.intCast_im]
    norm_num
    ring
  rcases le_or_gt 0 Δ with hΔ | hΔ
  · -- Real root case: `Δ ≥ 0`, so `b ≤ -2` and `|w.re| ≤ √5 < 3`.
    have hb_le_neg_two : b ≤ -2 := by
      have hb2 : 4 ≤ b ^ 2 := by linarith
      nlinarith
    have hΔ_le_five : Δ ≤ 5 := by
      have : b ^ 2 ≤ 9 := by nlinarith
      linarith
    have hw_im0 : w.im = 0 := by
      by_contra him0
      have hre0 : w.re = 0 := by
        rcases mul_eq_zero.mp hw_im_mul with h2re | him'
        · linarith
        · exact absurd him' him0
      have : 0 < w.im ^ 2 := sq_pos_of_ne_zero him0
      nlinarith
    have hw_re_lt_three : w.re < 3 := by
      have : w.re ^ 2 < 9 := by nlinarith
      nlinarith
    have hw_re_gt_neg_three : -3 < w.re := by
      have : w.re ^ 2 < 9 := by nlinarith
      nlinarith
    rcases hz with hz1 | hzm1
    · rw [hz1, hroot_re 1]
      norm_num
      linarith
    · rw [hzm1, hroot_re (-1)]
      norm_num
      linarith
  · -- Non-real root case: `Δ < 0`, so `w.re = 0` and `Re(z) = -b / 2 > -1 / 2 > -1`.
    have hw_re0 : w.re = 0 := by
      have him0 : w.im ≠ 0 := by
        intro h0
        rw [h0] at hw_re_sq
        nlinarith [sq_nonneg w.re]
      rcases mul_eq_zero.mp hw_im_mul with h2re | him'
      · linarith
      · exact absurd him' him0
    rcases hz with hz1 | hzm1
    · rw [hz1, hroot_re 1, hw_re0]
      norm_num
      linarith
    · rw [hzm1, hroot_re (-1), hw_re0]
      norm_num
      linarith

/-- **Corollary 5.2 (Unit-circle condition for non-real roots)**: if $z$ is a non-real complex
zero ($\mathfrak{Im}(z) \ne 0$) of $\Delta_{W(3,n)}(t)$, then $\|z\| = 1$. -/
theorem norm_eq_one_of_normalizedBurauAlexander_weavingLink_eq_zero_of_im_ne_zero
    {n : ℕ} (hn : 1 ≤ n) (u : ℂˣ)
    (hzero : (weavingLink n).normalizedBurauAlexander u = 0)
    (him : ((u ^ 2 : ℂˣ) : ℂ).im ≠ 0) :
    ‖((u ^ 2 : ℂˣ) : ℂ)‖ = 1 := by
  obtain ⟨k, hk_mem, hz⟩ := (normalizedBurauAlexander_weavingLink_eq_zero_iff hn u).mp hzero
  set θ : ℝ := 2 * (k : ℝ) * Real.pi / (n : ℝ)
  set b : ℝ := 2 * Real.cos θ - 1
  set Δ : ℝ := b ^ 2 - 4
  let w : ℂ := Complex.sqrt (Δ : ℂ)
  have hw2 : w ^ 2 = (Δ : ℂ) := complex_sqrt_sq (Δ : ℂ)
  have hw_re_sq : w.re ^ 2 - w.im ^ 2 = Δ := by
    have h := congrArg Complex.re hw2
    simpa [sq, Complex.mul_re] using h
  have hw_im_mul : 2 * w.re * w.im = 0 := by
    have h := congrArg Complex.im hw2
    simp only [sq, Complex.mul_im, Complex.ofReal_im] at h
    linarith
  have hroot_im (s : ℤ) :
      (weavingAlexanderRoot n k s).im = -((s : ℝ) * w.im) / 2 := by
    dsimp only [weavingAlexanderRoot]
    change (-(1 / 2 : ℂ) * (((b : ℝ) : ℂ) + (s : ℂ) * w)).im = _
    simp only [Complex.mul_im, Complex.neg_im, Complex.add_im, Complex.ofReal_im,
      Complex.intCast_re, Complex.intCast_im]
    norm_num
    ring
  have hw_im_ne : w.im ≠ 0 := by
    intro hw0
    rcases hz with hz1 | hzm1
    · apply him
      rw [hz1, hroot_im 1, hw0]
      norm_num
    · apply him
      rw [hzm1, hroot_im (-1), hw0]
      norm_num
  have hw_re0 : w.re = 0 := by
    rcases mul_eq_zero.mp hw_im_mul with h2re | him'
    · linarith
    · exact absurd him' hw_im_ne
  have hw_im_sq : w.im ^ 2 = -Δ := by
    rw [hw_re0] at hw_re_sq
    linarith
  have hnormSq : Complex.normSq ((u ^ 2 : ℂˣ) : ℂ) = 1 := by
    have hcalc (s : ℤ) (hs : (s : ℝ) ^ 2 = 1) :
        Complex.normSq (weavingAlexanderRoot n k s) = 1 := by
      rw [Complex.normSq_apply]
      have hre : (weavingAlexanderRoot n k s).re = -b / 2 := by
        dsimp only [weavingAlexanderRoot]
        change (-(1 / 2 : ℂ) * (((b : ℝ) : ℂ) + (s : ℂ) * w)).re = _
        simp only [Complex.mul_re, Complex.neg_re, Complex.add_re, Complex.ofReal_re,
          Complex.intCast_re, Complex.intCast_im, hw_re0]
        norm_num
        ring
      rw [hre, hroot_im]
      calc (-b / 2) * (-b / 2) + -((s : ℝ) * w.im) / 2 * (-((s : ℝ) * w.im) / 2)
          = (b ^ 2 + (s : ℝ) ^ 2 * w.im ^ 2) / 4 := by ring
        _ = (b ^ 2 + 1 * (-Δ)) / 4 := by rw [hs, hw_im_sq]
        _ = 1 := by dsimp only [Δ]; ring
    rcases hz with hz1 | hzm1
    · rw [hz1]
      exact hcalc 1 (by norm_num)
    · rw [hzm1]
      exact hcalc (-1) (by norm_num)
  rw [← Complex.sq_norm, sq_eq_one_iff] at hnormSq
  exact hnormSq.resolve_right (by linarith [norm_nonneg ((u ^ 2 : ℂˣ) : ℂ)])

/-- Non-vacuity witness for Proposition 5.1 and Corollary 5.2: for $n = 4$, the Alexander
polynomial $\Delta_{W(3,4)}(t)$ has a non-real complex root $t = u^2$ with
$\mathfrak{Im}(t) \ne 0$, verifying that the hypotheses of both parts of Corollary 5.2 are
jointly satisfiable. -/
theorem exists_nonreal_zero_normalizedBurauAlexander_weavingLink :
    ∃ (n : ℕ) (_ : 1 ≤ n) (u : ℂˣ),
      (weavingLink n).normalizedBurauAlexander u = 0 ∧ ((u ^ 2 : ℂˣ) : ℂ).im ≠ 0 := by
  set z : ℂ := weavingAlexanderRoot 4 1 1
  have hcos : Real.cos (2 * ((1 : ℕ) : ℝ) * Real.pi / ((4 : ℕ) : ℝ)) = 0 := by
    rw [show 2 * ((1 : ℕ) : ℝ) * Real.pi / ((4 : ℕ) : ℝ) = Real.pi / 2 by push_cast; ring,
      Real.cos_pi_div_two]
  have hz_quad : z ^ 2 - z + 1 = 0 := by
    have hq := weavingAlexanderRoot_quadratic 4 1 (Or.inl rfl)
    dsimp only at hq
    rw [hcos, Complex.ofReal_zero] at hq
    linear_combination hq
  have hz_ne : z ≠ 0 := by
    intro hz0
    rw [hz0] at hz_quad
    norm_num at hz_quad
  set w : ℂ := Complex.sqrt z
  have hw_sq : w ^ 2 = z := complex_sqrt_sq z
  have hw_ne : w ≠ 0 := by
    intro hw0
    rw [hw0, zero_pow (by norm_num)] at hw_sq
    exact hz_ne hw_sq.symm
  let u : ℂˣ := Units.mk0 w hw_ne
  have hu_sq : ((u ^ 2 : ℂˣ) : ℂ) = z := by
    simp [u, hw_sq]
  have hzero : (weavingLink 4).normalizedBurauAlexander u = 0 :=
    (normalizedBurauAlexander_weavingLink_eq_zero_iff (by omega : 1 ≤ 4) u).mpr
      ⟨1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Or.inl hu_sq⟩
  have hz_im : z.im ≠ 0 := by
    intro him
    have hre := congrArg Complex.re hz_quad
    simp only [sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.one_re,
      Complex.zero_re, him, mul_zero, sub_zero] at hre
    nlinarith [sq_nonneg (z.re - 1 / 2)]
  exact ⟨4, by omega, u, hzero, by rwa [hu_sq]⟩

/-- Complementary non-vacuity witness for Proposition 5.1 and the real-root ($\Delta \ge 0$)
branch of Corollary 5.2: for $n = 2$, the Alexander polynomial $\Delta_{W(3,2)}(t)$ has a real
complex root $t = u^2$ with $\mathfrak{Im}(t) = 0$. -/
theorem exists_real_zero_normalizedBurauAlexander_weavingLink :
    ∃ (n : ℕ) (_ : 1 ≤ n) (u : ℂˣ),
      (weavingLink n).normalizedBurauAlexander u = 0 ∧ ((u ^ 2 : ℂˣ) : ℂ).im = 0 := by
  set z : ℂ := weavingAlexanderRoot 2 1 1
  have hcos : Real.cos (2 * ((1 : ℕ) : ℝ) * Real.pi / ((2 : ℕ) : ℝ)) = -1 := by
    rw [show 2 * ((1 : ℕ) : ℝ) * Real.pi / ((2 : ℕ) : ℝ) = Real.pi by push_cast; ring,
      Real.cos_pi]
  have hz_quad : z ^ 2 - 3 * z + 1 = 0 := by
    have hq := weavingAlexanderRoot_quadratic 2 1 (Or.inl rfl)
    dsimp only at hq
    rw [hcos] at hq
    push_cast at hq
    linear_combination hq
  have hz_ne : z ≠ 0 := by
    intro hz0
    rw [hz0] at hz_quad
    norm_num at hz_quad
  set w : ℂ := Complex.sqrt z
  have hw_sq : w ^ 2 = z := complex_sqrt_sq z
  have hw_ne : w ≠ 0 := by
    intro hw0
    rw [hw0, zero_pow (by norm_num)] at hw_sq
    exact hz_ne hw_sq.symm
  let u : ℂˣ := Units.mk0 w hw_ne
  have hu_sq : ((u ^ 2 : ℂˣ) : ℂ) = z := by
    simp [u, hw_sq]
  have hzero : (weavingLink 2).normalizedBurauAlexander u = 0 :=
    (normalizedBurauAlexander_weavingLink_eq_zero_iff (by omega : 1 ≤ 2) u).mpr
      ⟨1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Or.inl hu_sq⟩
  have hz_im : z.im = 0 := by
    by_contra him
    have him_eq := congrArg Complex.im hz_quad
    simp only [sq, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.one_im,
      Complex.zero_im, Complex.re_ofNat, Complex.im_ofNat] at him_eq
    have hmul : (2 * z.re - 3) * z.im = 0 := by linarith
    have hre_val : z.re = 3 / 2 := by
      linarith [(mul_eq_zero.mp hmul).resolve_right him]
    have hre_eq := congrArg Complex.re hz_quad
    simp only [sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.one_re,
      Complex.zero_re, Complex.re_ofNat, Complex.im_ofNat] at hre_eq
    rw [hre_val] at hre_eq
    nlinarith [sq_pos_of_ne_zero him]
  exact ⟨2, by omega, u, hzero, by rwa [hu_sq]⟩

private lemma weavingAlexanderCoeff_zero_right {n : ℕ} (hn : 1 ≤ n) :
    weavingAlexanderCoeff n 0 = 1 := by
  refine Int.cast_injective (α := ℚ) ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [weavingAlexanderCoeff_eq_rat, Finset.sum_range_succ]
  simp only [Nat.cast_zero]
  have hsum0 :
      (∑ i ∈ Finset.range m,
        (-1 : ℚ) ^ ((0 : ℤ) - ((m + 1 : ℕ) : ℤ) + (i : ℤ) + 1) *
          ((2 * ((m + 1 : ℕ) : ℚ) * (Nat.factorial (m + 1 + i) : ℚ)) /
            ((Nat.factorial (m + 1 - i - 1) : ℚ) * (Nat.factorial (2 * i + 2) : ℚ))) *
          (if (0 + i + 1 : ℤ) < ((m + 1 : ℕ) : ℤ) then 0
          else (trinomialCoeff i (0 + i + 1 - (m + 1)) : ℚ))) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have him : i < m := Finset.mem_range.mp hi
    split_ifs with hlt
    · ring
    · omega
  rw [hsum0, zero_add]
  have hlt_false : ¬ ((0 + m + 1 : ℤ) < ((m + 1 : ℕ) : ℤ)) := by omega
  have hexp : (0 : ℤ) - ((m + 1 : ℕ) : ℤ) + (m : ℤ) + 1 = 0 := by omega
  have hsub : 0 + m + 1 - (m + 1) = 0 := by omega
  have hsub_fac : m + 1 - m - 1 = 0 := by omega
  have hfac_eq : Nat.factorial (2 * m + 2) = (2 * m + 2) * Nat.factorial (m + 1 + m) := by
    rw [show 2 * m + 2 = (m + 1 + m) + 1 by ring, Nat.factorial_succ]
  have hfac_ne : (Nat.factorial (m + 1 + m) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  split_ifs with hlt
  · exact absurd hlt hlt_false
  · rw [hexp, zpow_zero, one_mul, hsub, trinomialCoeff_zero_right, Nat.cast_one, mul_one,
      hsub_fac, Nat.factorial_zero, Nat.cast_one, one_mul, hfac_eq, Nat.cast_mul]
    push_cast
    have hm1 : (2 : ℚ) * ((m : ℚ) + 1) ≠ 0 := by positivity
    field_simp [hm1, hfac_ne]

/-- Explicit polynomial root characterization for the Alexander polynomial of $W(3,n)$:
for every $n \ge 1$ and $z \in \mathbb{C}$,
$$\sum_{k=0}^{2n-2} \alpha_{n,k} (-z)^k = 0$$
if and only if $z = \mathrm{weavingAlexanderRoot}\,n\,k\,\varepsilon$ for some
$1 \le k \le \lfloor n/2 \rfloor$ and $\varepsilon \in \{1, -1\}$. -/
theorem weavingAlexanderPoly_eval_neg_eq_zero_iff {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    (∑ k ∈ Finset.range (2 * n - 1),
      (weavingAlexanderCoeff n k : ℂ) * (-z) ^ k) = 0 ↔
      ∃ k ∈ Finset.Icc 1 (n / 2),
        z = weavingAlexanderRoot n k 1 ∨ z = weavingAlexanderRoot n k (-1) := by
  by_cases hz0 : z = 0
  · subst z
    have hrange : 2 * n - 1 = (2 * n - 2) + 1 := by omega
    have hlhs :
        (∑ k ∈ Finset.range (2 * n - 1),
          (weavingAlexanderCoeff n k : ℂ) * (-0 : ℂ) ^ k) = 1 := by
      rw [hrange, Finset.sum_range_succ']
      have htail :
          (∑ k ∈ Finset.range (2 * n - 2),
            (weavingAlexanderCoeff n (k + 1) : ℂ) * (-0 : ℂ) ^ (k + 1)) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        simp
      rw [htail, zero_add, weavingAlexanderCoeff_zero_right hn]
      simp
    have hrhs :
        ¬ ∃ k ∈ Finset.Icc 1 (n / 2),
          (0 : ℂ) = weavingAlexanderRoot n k 1 ∨ (0 : ℂ) = weavingAlexanderRoot n k (-1) := by
      rintro ⟨k, _, hroot⟩
      rcases hroot with h1 | hm1
      · have hq := weavingAlexanderRoot_quadratic n k (Or.inl rfl)
        rw [← h1] at hq
        norm_num at hq
      · have hq := weavingAlexanderRoot_quadratic n k (Or.inr rfl)
        rw [← hm1] at hq
        norm_num at hq
    rw [hlhs]
    exact iff_of_false one_ne_zero hrhs
  · set w : ℂ := Complex.sqrt z
    have hw_sq : w ^ 2 = z := complex_sqrt_sq z
    have hw_ne : w ≠ 0 := by
      intro hw0
      rw [hw0, zero_pow (by norm_num)] at hw_sq
      exact hz0 hw_sq.symm
    let u : ℂˣ := Units.mk0 w hw_ne
    have hu_sq : ((u ^ 2 : ℂˣ) : ℂ) = z := by
      simp [u, hw_sq]
    have hshift := shift_mul_normalizedBurauAlexander_weavingLink_eq_sum hn u
    rw [hu_sq] at hshift
    have hnz : (-z) ^ (n - 1) ≠ 0 := pow_ne_zero (n - 1) (neg_ne_zero.mpr hz0)
    rw [← hshift, mul_eq_zero, or_iff_right hnz,
      normalizedBurauAlexander_weavingLink_eq_zero_iff hn u]
    simp_rw [hu_sq]

private lemma exists_unit_of_weavingAlexanderPoly_eval_neg_eq_zero
    {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz0 : z ≠ 0)
    (hz : (∑ k ∈ Finset.range (2 * n - 1),
      (weavingAlexanderCoeff n k : ℂ) * (-z) ^ k) = 0) :
    ∃ u : ℂˣ, ((u ^ 2 : ℂˣ) : ℂ) = z ∧ (weavingLink n).normalizedBurauAlexander u = 0 := by
  set w : ℂ := Complex.sqrt z
  have hw_sq : w ^ 2 = z := complex_sqrt_sq z
  have hw_ne : w ≠ 0 := by
    intro hw0
    rw [hw0, zero_pow (by norm_num)] at hw_sq
    exact hz0 hw_sq.symm
  let u : ℂˣ := Units.mk0 w hw_ne
  have hu_sq : ((u ^ 2 : ℂˣ) : ℂ) = z := by
    simp [u, hw_sq]
  have hshift := shift_mul_normalizedBurauAlexander_weavingLink_eq_sum hn u
  rw [hu_sq, hz] at hshift
  have hzero : (weavingLink n).normalizedBurauAlexander u = 0 :=
    (mul_eq_zero.mp hshift).resolve_left (pow_ne_zero (n - 1) (neg_ne_zero.mpr hz0))
  exact ⟨u, hu_sq, hzero⟩

/-- Hoste's condition in shifted polynomial form: for every $n \ge 1$ and $z \in \mathbb{C}$
satisfying $\sum_{k=0}^{2n-2} \alpha_{n,k} (-z)^k = 0$, we have $\mathfrak{Re}(z) > -1$. -/
theorem re_gt_neg_one_of_weavingAlexanderPoly_eval_neg_eq_zero
    {n : ℕ} (hn : 1 ≤ n) (z : ℂ)
    (hz : (∑ k ∈ Finset.range (2 * n - 1),
      (weavingAlexanderCoeff n k : ℂ) * (-z) ^ k) = 0) :
    -1 < z.re := by
  have hz0 : z ≠ 0 := by
    intro hz_eq
    obtain ⟨k, _, hroot⟩ := (weavingAlexanderPoly_eval_neg_eq_zero_iff hn z).mp hz
    rcases hroot with h1 | hm1
    · have hq := weavingAlexanderRoot_quadratic n k (Or.inl rfl)
      rw [← h1, hz_eq] at hq
      norm_num at hq
    · have hq := weavingAlexanderRoot_quadratic n k (Or.inr rfl)
      rw [← hm1, hz_eq] at hq
      norm_num at hq
  obtain ⟨u, hu_sq, hzero⟩ := exists_unit_of_weavingAlexanderPoly_eval_neg_eq_zero hn hz0 hz
  simpa [hu_sq] using re_gt_neg_one_of_normalizedBurauAlexander_weavingLink_eq_zero hn u hzero

/-- Unit-circle condition for non-real roots in shifted polynomial form: for every $n \ge 1$ and
$z \in \mathbb{C}$ with $\sum_{k=0}^{2n-2} \alpha_{n,k} (-z)^k = 0$ and $\mathfrak{Im}(z) \ne 0$,
we have $\|z\| = 1$. -/
theorem norm_eq_one_of_weavingAlexanderPoly_eval_neg_eq_zero_of_im_ne_zero
    {n : ℕ} (hn : 1 ≤ n) (z : ℂ)
    (hz : (∑ k ∈ Finset.range (2 * n - 1),
      (weavingAlexanderCoeff n k : ℂ) * (-z) ^ k) = 0)
    (him : z.im ≠ 0) :
    ‖z‖ = 1 := by
  have hz0 : z ≠ 0 := fun hz_eq ↦ him (by rw [hz_eq, Complex.zero_im])
  obtain ⟨u, hu_sq, hzero⟩ := exists_unit_of_weavingAlexanderPoly_eval_neg_eq_zero hn hz0 hz
  have him_u : ((u ^ 2 : ℂˣ) : ℂ).im ≠ 0 := by rwa [hu_sq]
  simpa [hu_sq] using
    norm_eq_one_of_normalizedBurauAlexander_weavingLink_eq_zero_of_im_ne_zero hn u hzero him_u

end Papers.arxiv_2303_11398
