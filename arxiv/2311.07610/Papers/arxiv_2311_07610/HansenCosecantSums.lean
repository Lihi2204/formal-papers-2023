module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunle Adegoke, Robert Frontczak,
   and Taras Goy, "Fibonacci sums modulo 5", arXiv:2311.07610 (v1),
   https://arxiv.org/abs/2311.07610. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# Hansen's Finite Alternating Cosecant-Cosine Sum Identity

Lean 4 formalization (under standard Lean axioms) of Hansen's finite alternating trigonometric sum
identity `(41.2.16.1)` from Kunle Adegoke, Robert Frontczak, and Taras Goy, *Fibonacci sums modulo
5* (`arXiv:2311.07610v1`), together with its Chebyshev root-factorization proof, logarithmic
derivative infrastructure for split polynomials, complex and real specializations, and non-vanishing
domain guards (including the modulo-5 specialization guard).

## Main declarations

- **Polynomial logarithmic derivative**:
  - `Papers.arxiv_2311_07610.sub_ne_zero_of_eq_C_mul_prod_of_eval_ne_zero`
  - `Papers.arxiv_2311_07610.eval_derivative_div_eval_of_eq_C_mul_prod`
- **Chebyshev Pell identities and split root factorizations**:
  - `Papers.arxiv_2311_07610.T_sq_sub_one`
  - `Papers.arxiv_2311_07610.T_natCast_sq_sub_one`
  - `Papers.arxiv_2311_07610.strictAntiOn_cos_pi_mul_div`
  - `Papers.arxiv_2311_07610.cos_pi_mul_div_ne_of_ne`
  - `Papers.arxiv_2311_07610.eval_U_real_cos_pi_mul_div`
  - `Papers.arxiv_2311_07610.U_real_sub_one_eq_prod`
  - `Papers.arxiv_2311_07610.T_real_sq_sub_one_eq_prod`
  - `Papers.arxiv_2311_07610.isCoprime_T_sub_one_T_add_one`
  - `Papers.arxiv_2311_07610.T_real_sub_one_eq_prod`
  - `Papers.arxiv_2311_07610.T_real_add_one_eq_prod`
  - `Papers.arxiv_2311_07610.sum_neg_one_pow_div_sub_cos_pi_mul_div_complex`
- **Complex Hansen sum and non-vanishing domain guards**:
  - `Papers.arxiv_2311_07610.complex_sin_ne_zero_of_sin_natCast_mul_ne_zero`
  - `Papers.arxiv_2311_07610.complex_one_sub_cos_ne_zero_of_sin_natCast_mul_ne_zero`
  - `Papers.arxiv_2311_07610.complex_one_add_cos_ne_zero_of_sin_natCast_mul_ne_zero`
  - `Papers.arxiv_2311_07610.complex_cos_sub_cos_pi_mul_div_ne_zero`
  - `Papers.arxiv_2311_07610.complex_sum_neg_one_pow_div_cos_sub_cos_pi_mul_div`
- **Real Hansen sum and non-vanishing domain guards (including modulo 5)**:
  - `Papers.arxiv_2311_07610.real_sin_ne_zero_of_sin_natCast_mul_ne_zero`
  - `Papers.arxiv_2311_07610.real_one_sub_cos_ne_zero_of_sin_natCast_mul_ne_zero`
  - `Papers.arxiv_2311_07610.real_one_add_cos_ne_zero_of_sin_natCast_mul_ne_zero`
  - `Papers.arxiv_2311_07610.real_cos_sub_cos_pi_mul_div_ne_zero`
  - `Papers.arxiv_2311_07610.real_sum_neg_one_pow_div_cos_sub_cos_pi_mul_div`
  - `Papers.arxiv_2311_07610.sin_natCast_mul_pi_div_five_ne_zero_iff`
  - `Papers.arxiv_2311_07610.sin_three_mul_natCast_mul_pi_div_five_ne_zero_iff`
  - `Papers.arxiv_2311_07610.sin_natCast_mul_pi_div_five_ne_zero_and_three_mul`

## Source correspondence

- `arXiv:2311.07610v1`:
  - Section 4, identity `\label{eq.cscwk7d}` (Hansen `(41.2.16.1)`) and its algebraic/complex
    Chebyshev derivation:
    `Papers.arxiv_2311_07610.eval_derivative_div_eval_of_eq_C_mul_prod`,
    `Papers.arxiv_2311_07610.T_sq_sub_one`, `Papers.arxiv_2311_07610.T_natCast_sq_sub_one`,
    `Papers.arxiv_2311_07610.strictAntiOn_cos_pi_mul_div`,
    `Papers.arxiv_2311_07610.cos_pi_mul_div_ne_of_ne`,
    `Papers.arxiv_2311_07610.eval_U_real_cos_pi_mul_div`,
    `Papers.arxiv_2311_07610.U_real_sub_one_eq_prod`,
    `Papers.arxiv_2311_07610.T_real_sq_sub_one_eq_prod`,
    `Papers.arxiv_2311_07610.isCoprime_T_sub_one_T_add_one`,
    `Papers.arxiv_2311_07610.T_real_sub_one_eq_prod`,
    `Papers.arxiv_2311_07610.T_real_add_one_eq_prod`,
    `Papers.arxiv_2311_07610.sum_neg_one_pow_div_sub_cos_pi_mul_div_complex`,
    `Papers.arxiv_2311_07610.complex_sum_neg_one_pow_div_cos_sub_cos_pi_mul_div`,
    `Papers.arxiv_2311_07610.real_sum_neg_one_pow_div_cos_sub_cos_pi_mul_div`.
  - Section 4, domain non-vanishing guards for `\label{eq.cscwk7d}` and for the $x = \pi / 5$ and
    $x = 3\pi / 5$ specializations in `\label{thm.z1mhbc2}`:
    `Papers.arxiv_2311_07610.sub_ne_zero_of_eq_C_mul_prod_of_eval_ne_zero`,
    `Papers.arxiv_2311_07610.complex_sin_ne_zero_of_sin_natCast_mul_ne_zero`,
    `Papers.arxiv_2311_07610.complex_one_sub_cos_ne_zero_of_sin_natCast_mul_ne_zero`,
    `Papers.arxiv_2311_07610.complex_one_add_cos_ne_zero_of_sin_natCast_mul_ne_zero`,
    `Papers.arxiv_2311_07610.complex_cos_sub_cos_pi_mul_div_ne_zero`,
    `Papers.arxiv_2311_07610.real_sin_ne_zero_of_sin_natCast_mul_ne_zero`,
    `Papers.arxiv_2311_07610.real_one_sub_cos_ne_zero_of_sin_natCast_mul_ne_zero`,
    `Papers.arxiv_2311_07610.real_one_add_cos_ne_zero_of_sin_natCast_mul_ne_zero`,
    `Papers.arxiv_2311_07610.real_cos_sub_cos_pi_mul_div_ne_zero`,
    `Papers.arxiv_2311_07610.sin_natCast_mul_pi_div_five_ne_zero_iff`,
    `Papers.arxiv_2311_07610.sin_three_mul_natCast_mul_pi_div_five_ne_zero_iff`,
    `Papers.arxiv_2311_07610.sin_natCast_mul_pi_div_five_ne_zero_and_three_mul`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_07610

section
open Polynomial

/-- If a polynomial over a field $K$ factors as $p = C(a) \prod_{k \in s} (X - C(r_k))^{m_k}$ and
$p(u) \neq 0$, then $u - r_k \neq 0$ for every index $k \in s$ with $m_k \neq 0$. -/
theorem sub_ne_zero_of_eq_C_mul_prod_of_eval_ne_zero {K ι : Type*} [Field K]
    {s : Finset ι} {a : K} {r : ι → K} {m : ι → ℕ} {p : K[X]} {u : K}
    (hp : p = C a * ∏ k ∈ s, (X - C (r k)) ^ m k) (hu : p.eval u ≠ 0)
    {k : ι} (hk : k ∈ s) (hmk : m k ≠ 0) :
    u - r k ≠ 0 := by
  rw [hp, eval_mul, eval_C, eval_prod] at hu
  have hprod : ∏ j ∈ s, ((X - C (r j)) ^ m j).eval u ≠ 0 := right_ne_zero_of_mul hu
  have hfactor : ((X - C (r k)) ^ m k).eval u ≠ 0 :=
    Finset.prod_ne_zero_iff.mp hprod k hk
  simp only [eval_pow, eval_sub, eval_X, eval_C] at hfactor
  intro hsub
  exact hfactor (by rw [hsub, zero_pow hmk])

/-- For a polynomial over a field $K$ expressed as $p = C(a) \prod_{k \in s} (X - C(r_k))^{m_k}$,
its logarithmic derivative at any point $u \in K$ with $p(u) \neq 0$ equals
$\sum_{k \in s} m_k / (u - r_k)$. -/
theorem eval_derivative_div_eval_of_eq_C_mul_prod {K ι : Type*} [Field K]
    {s : Finset ι} {a : K} {r : ι → K} {m : ι → ℕ} {p : K[X]} {u : K}
    (hp : p = C a * ∏ k ∈ s, (X - C (r k)) ^ m k) (hu : p.eval u ≠ 0) :
    (derivative p).eval u / p.eval u = ∑ k ∈ s, (m k : K) / (u - r k) := by
  classical
  have hpeval : p.eval u = a * ∏ j ∈ s, (u - r j) ^ m j := by
    rw [hp, eval_mul, eval_C, eval_prod]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp
  have ha : a ≠ 0 := by
    rw [hpeval] at hu
    exact left_ne_zero_of_mul hu
  have hprod_ne : ∏ j ∈ s, (u - r j) ^ m j ≠ 0 := by
    rw [hpeval] at hu
    exact right_ne_zero_of_mul hu
  have hderiv : (derivative p).eval u =
      a * ∑ k ∈ s, (∏ j ∈ s.erase k, (u - r j) ^ m j) * ((m k : K) * (u - r k) ^ (m k - 1)) := by
    rw [hp, derivative_C_mul, derivative_prod_finset, eval_mul, eval_C, eval_finsetSum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [derivative_X_sub_C_pow, eval_mul, eval_mul, eval_prod]
    simp only [eval_pow, eval_sub, eval_X, eval_C]
  rw [hderiv, hpeval, mul_div_mul_left _ _ ha, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [← div_eq_mul_inv]
  rcases eq_or_ne (m k) 0 with hmk | hmk
  · simp [hmk]
  · have hpow_eq : (u - r k) ^ m k = (u - r k) ^ (m k - 1) * (u - r k) := by
      conv_lhs => rw [← Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hmk), pow_succ]
    have hsplit : ∏ j ∈ s, (u - r j) ^ m j =
        (∏ j ∈ s.erase k, (u - r j) ^ m j) * (u - r k) ^ m k :=
      (Finset.prod_erase_mul s (fun j ↦ (u - r j) ^ m j) hk).symm
    have herase_ne : ∏ j ∈ s.erase k, (u - r j) ^ m j ≠ 0 := by
      rw [hsplit] at hprod_ne
      exact left_ne_zero_of_mul hprod_ne
    have hpow_ne : (u - r k) ^ (m k - 1) ≠ 0 := by
      rw [hsplit, hpow_eq, ← mul_assoc] at hprod_ne
      exact right_ne_zero_of_mul (left_ne_zero_of_mul hprod_ne)
    rw [hsplit, hpow_eq, mul_div_mul_left _ _ herase_ne]
    calc
      (m k : K) * (u - r k) ^ (m k - 1) / ((u - r k) ^ (m k - 1) * (u - r k)) =
          (u - r k) ^ (m k - 1) * (m k : K) / ((u - r k) ^ (m k - 1) * (u - r k)) := by
        ring_nf
      _ = (m k : K) / (u - r k) := mul_div_mul_left _ _ hpow_ne

private lemma isCoprime_X_sub_C_of_eval_ne_zero {K : Type*} [Field K] {r : K} {q : K[X]}
    (hq : q.eval r ≠ 0) : IsCoprime (X - C r) q := by
  have hroot : (q - C (q.eval r)).IsRoot r := by simp
  obtain ⟨t, ht⟩ := dvd_iff_isRoot.mpr hroot
  refine ⟨-(C (q.eval r)⁻¹ * t), C (q.eval r)⁻¹, ?_⟩
  calc
    -(C (q.eval r)⁻¹ * t) * (X - C r) + C (q.eval r)⁻¹ * q =
        C (q.eval r)⁻¹ * (q - (X - C r) * t) := by ring
    _ = C (q.eval r)⁻¹ * C (q.eval r) := by
      congr 1
      linear_combination ht
    _ = 1 := by rw [← C_mul, inv_mul_cancel₀ hq, C_1]

end

section
open Polynomial
open Polynomial.Chebyshev

/-- Over any commutative ring $R$ and for any integer $n$, the Chebyshev polynomials $T_n$ and
$U_{n - 1}$ satisfy the Pell identity $T_n(X)^2 - 1 = (X^2 - 1) U_{n - 1}(X)^2$. -/
theorem T_sq_sub_one (R : Type*) [CommRing R] (n : ℤ) :
    T R n ^ 2 - 1 = (X ^ 2 - 1) * U R (n - 1) ^ 2 := by
  have hS := congr_arg (fun p : R[X] ↦ p.comp (2 * X)) (S_sq_add_S_sq R (n - 1))
  simp only [sub_comp, add_comp, mul_comp, pow_comp, X_comp, one_comp, S_comp_two_mul_X,
    sub_add_cancel] at hS
  have hT := T_eq_U_sub_X_mul_U R n
  linear_combination (T R n + U R n - X * U R (n - 1)) * hT + hS

/-- Over any commutative ring $R$ and for any natural number $n \ge 1$, the Chebyshev polynomials
$T_n$ and $U_{n - 1}$ satisfy $T_n(X)^2 - 1 = (X^2 - 1) U_{n - 1}(X)^2$. -/
theorem T_natCast_sq_sub_one (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    T R n ^ 2 - 1 = (X ^ 2 - 1) * U R (n - 1 : ℕ) ^ 2 := by
  rw [Nat.cast_sub hn, Nat.cast_one]
  exact T_sq_sub_one R n

/-- For $n \ge 1$, the Chebyshev extremal node map $k \mapsto \cos(\pi k / n)$ is strictly
antitone on $\{0, \dots, n\}$. -/
theorem strictAntiOn_cos_pi_mul_div {n : ℕ} (hn : 1 ≤ n) :
    StrictAntiOn (fun k : ℕ ↦ Real.cos (Real.pi * (k : ℝ) / (n : ℝ))) (Set.Icc 0 n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  refine Real.strictAntiOn_cos.comp_strictMonoOn ?_ fun k hk ↦ ?_
  · intro i _ j _ hij
    have hij' : (i : ℝ) < j := Nat.cast_lt.mpr hij
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hij' Real.pi_pos) hn_pos
  · rw [Set.mem_Icc] at hk ⊢
    refine ⟨by positivity, ?_⟩
    have hkn : (k : ℝ) ≤ n := Nat.cast_le.mpr hk.2
    calc
      Real.pi * (k : ℝ) / (n : ℝ) ≤ Real.pi * (n : ℝ) / (n : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hkn Real.pi_pos.le) hn_pos.le
      _ = Real.pi := mul_div_cancel_right₀ Real.pi hn_pos.ne'

/-- Distinct indices $j, k \le n$ give distinct Chebyshev extremal nodes
$\cos(\pi j / n) \neq \cos(\pi k / n)$. -/
theorem cos_pi_mul_div_ne_of_ne {n j k : ℕ} (hj : j ≤ n) (hk : k ≤ n) (hjk : j ≠ k) :
    Real.cos (Real.pi * (j : ℝ) / (n : ℝ)) ≠ Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) := by
  have hn : 1 ≤ n := by omega
  exact (strictAntiOn_cos_pi_mul_div hn).injOn.ne ⟨Nat.zero_le j, hj⟩ ⟨Nat.zero_le k, hk⟩ hjk

/-- For $1 \le k \le n - 1$, the Chebyshev polynomial $U_{n - 1}$ vanishes at
$\cos(\pi k / n)$. -/
theorem eval_U_real_cos_pi_mul_div {n k : ℕ} (hk : k ∈ Finset.Icc 1 (n - 1)) :
    (U ℝ (n - 1)).eval (Real.cos (Real.pi * (k : ℝ) / (n : ℝ))) = 0 := by
  rw [Finset.mem_Icc] at hk
  have hn : 1 ≤ n := by omega
  have hkn : k < n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h1 : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have harg_pos : 0 < Real.pi * (k : ℝ) / (n : ℝ) := by positivity
  have harg_lt : Real.pi * (k : ℝ) / (n : ℝ) < Real.pi := by
    have hkn' : (k : ℝ) < n := Nat.cast_lt.mpr hkn
    calc
      Real.pi * (k : ℝ) / (n : ℝ) < Real.pi * (n : ℝ) / (n : ℝ) :=
        div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hkn' Real.pi_pos) hn_pos
      _ = Real.pi := mul_div_cancel_right₀ Real.pi hn_pos.ne'
  have hsin_ne : Real.sin (Real.pi * (k : ℝ) / (n : ℝ)) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt).ne'
  have hmul :
      (U ℝ (n - 1)).eval (Real.cos (Real.pi * (k : ℝ) / (n : ℝ))) *
        Real.sin (Real.pi * (k : ℝ) / (n : ℝ)) = 0 := by
    rw [U_real_cos]
    have harg : ((((n : ℤ) - 1 : ℤ) : ℝ) + 1) * (Real.pi * (k : ℝ) / (n : ℝ)) =
        (k : ℝ) * Real.pi := by
      push_cast
      field_simp [hn_pos.ne']
      ring
    rw [harg, Real.sin_nat_mul_pi]
  exact (mul_eq_zero.mp hmul).resolve_right hsin_ne

/-- Explicit linear root factorization of the Chebyshev polynomial $U_{n - 1}$ over $\mathbb{R}$
for $n \ge 1$:
$U_{n - 1}(X) = 2^{n - 1} \prod_{k = 1}^{n - 1} (X - \cos(\pi k / n))$. -/
theorem U_real_sub_one_eq_prod {n : ℕ} (hn : 1 ≤ n) :
    U ℝ (n - 1) = Polynomial.C ((2 : ℝ) ^ (n - 1)) *
      ∏ k ∈ Finset.Icc 1 (n - 1),
        (X - Polynomial.C (Real.cos (Real.pi * (k : ℝ) / (n : ℝ)))) := by
  let c : ℕ → ℝ := fun k ↦ Real.cos (Real.pi * (k : ℝ) / (n : ℝ))
  have hcast : ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) := (Nat.cast_sub hn).symm
  rw [hcast]
  have hinj : Set.InjOn c ↑(Finset.Icc 1 (n - 1)) := by
    refine (strictAntiOn_cos_pi_mul_div hn).injOn.mono fun k hk ↦ ?_
    rw [Finset.mem_coe, Finset.mem_Icc] at hk
    exact ⟨Nat.zero_le k, by omega⟩
  have hroots : (U ℝ (n - 1 : ℕ)).roots = ((Finset.Icc 1 (n - 1)).image c).val := by
    rcases eq_or_ne (n - 1) 0 with hm0 | hm0
    · simp [hm0]
    · refine roots_eq_of_degree_eq_card (fun x hx ↦ ?_) ?_
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
        simpa [c, hcast] using eval_U_real_cos_pi_mul_div hk
      · rw [Finset.card_image_of_injOn hinj, Nat.card_Icc, degree_U_natCast]
        simp
  have hcard : (U ℝ (n - 1 : ℕ)).roots.card = (U ℝ (n - 1 : ℕ)).natDegree := by
    rw [hroots, Finset.card_val, Finset.card_image_of_injOn hinj, Nat.card_Icc,
      natDegree_U_natCast]
    omega
  have hprod := C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  rw [leadingCoeff_U_natCast, hroots, Finset.image_val_of_injOn hinj, Multiset.map_map] at hprod
  exact hprod.symm

/-- Explicit split root factorization of $T_n(X)^2 - 1$ over $\mathbb{R}$ for $n \ge 1$:
$T_n(X)^2 - 1 = 2^{2n - 2} (X - 1)(X + 1) \prod_{k = 1}^{n - 1} (X - \cos(\pi k / n))^2$. -/
theorem T_real_sq_sub_one_eq_prod {n : ℕ} (hn : 1 ≤ n) :
    T ℝ n ^ 2 - 1 = Polynomial.C ((2 : ℝ) ^ (2 * n - 2)) * (X - 1) * (X + 1) *
      ∏ k ∈ Finset.Icc 1 (n - 1),
        (X - Polynomial.C (Real.cos (Real.pi * (k : ℝ) / (n : ℝ)))) ^ 2 := by
  rw [T_sq_sub_one ℝ n, U_real_sub_one_eq_prod hn, mul_pow, ← Finset.prod_pow, ← Polynomial.C_pow,
    ← pow_mul]
  have hexp : (n - 1) * 2 = 2 * n - 2 := by omega
  rw [hexp]
  ring

/-- Over any field $K$ with $2 \neq 0$, the shifted Chebyshev polynomials $T_n - 1$ and $T_n + 1$
are coprime. -/
theorem isCoprime_T_sub_one_T_add_one (K : Type*) [Field K] [NeZero (2 : K)] (n : ℤ) :
    IsCoprime (T K n - 1) (T K n + 1) := by
  refine ⟨Polynomial.C (-(2 : K)⁻¹), Polynomial.C (2 : K)⁻¹, ?_⟩
  have htwo : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  calc
    Polynomial.C (-(2 : K)⁻¹) * (T K n - 1) + Polynomial.C (2 : K)⁻¹ * (T K n + 1) =
        Polynomial.C ((2 : K)⁻¹ * 2) := by
      rw [Polynomial.C_mul, Polynomial.C_neg, Polynomial.C_ofNat]
      ring
    _ = 1 := by rw [inv_mul_cancel₀ htwo, Polynomial.C_1]

private lemma prod_Icc_zero_n_filter_even_mul_odd {n : ℕ} (hn : 1 ≤ n) :
    (Polynomial.C ((2 : ℝ) ^ (n - 1)) *
        ∏ k ∈ (Finset.Icc 0 n).filter Even,
          (X - Polynomial.C (Real.cos (Real.pi * (k : ℝ) / (n : ℝ)))) ^
            (if k = 0 ∨ k = n then 1 else 2)) *
      (Polynomial.C ((2 : ℝ) ^ (n - 1)) *
        ∏ k ∈ (Finset.Icc 0 n).filter Odd,
          (X - Polynomial.C (Real.cos (Real.pi * (k : ℝ) / (n : ℝ)))) ^
            (if k = 0 ∨ k = n then 1 else 2)) =
      (T ℝ n - 1) * (T ℝ n + 1) := by
  let f : ℕ → ℝ[X] := fun k ↦
    (X - Polynomial.C (Real.cos (Real.pi * (k : ℝ) / (n : ℝ)))) ^
      (if k = 0 ∨ k = n then 1 else 2)
  have hnot : (Finset.Icc 0 n).filter Odd = (Finset.Icc 0 n).filter (fun k ↦ ¬ Even k) := by
    ext k
    simp [Nat.not_even_iff_odd]
  have hmul_prod :
      (∏ k ∈ (Finset.Icc 0 n).filter Even, f k) *
        (∏ k ∈ (Finset.Icc 0 n).filter Odd, f k) = ∏ k ∈ Finset.Icc 0 n, f k := by
    rw [hnot, Finset.prod_filter_mul_prod_filter_not]
  have hpow : Polynomial.C ((2 : ℝ) ^ (n - 1)) * Polynomial.C ((2 : ℝ) ^ (n - 1)) =
      Polynomial.C ((2 : ℝ) ^ (2 * n - 2)) := by
    rw [← Polynomial.C_mul, ← pow_add, show n - 1 + (n - 1) = 2 * n - 2 by omega]
  have hsplit_Icc : Finset.Icc 0 n = insert 0 (insert n (Finset.Icc 1 (n - 1))) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have h0_not_mem : 0 ∉ insert n (Finset.Icc 1 (n - 1)) := by
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have hn_not_mem : n ∉ Finset.Icc 1 (n - 1) := by
    simp only [Finset.mem_Icc]
    omega
  have hf0 : f 0 = X - 1 := by
    simp [f]
  have hfn : f n = X + 1 := by
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [f, or_true, ↓reduceIte, pow_one, mul_div_cancel_right₀ Real.pi hn_ne,
      Real.cos_pi, Polynomial.C_neg, Polynomial.C_1]
    ring
  have hf_mid : ∏ k ∈ Finset.Icc 1 (n - 1), f k =
      ∏ k ∈ Finset.Icc 1 (n - 1),
        (X - Polynomial.C (Real.cos (Real.pi * (k : ℝ) / (n : ℝ)))) ^ 2 := by
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hk0 : k ≠ 0 := by omega
    have hkn : k ≠ n := by omega
    simp [f, hk0, hkn]
  calc
    (Polynomial.C ((2 : ℝ) ^ (n - 1)) * ∏ k ∈ (Finset.Icc 0 n).filter Even, f k) *
        (Polynomial.C ((2 : ℝ) ^ (n - 1)) * ∏ k ∈ (Finset.Icc 0 n).filter Odd, f k) =
        (Polynomial.C ((2 : ℝ) ^ (n - 1)) * Polynomial.C ((2 : ℝ) ^ (n - 1))) *
          ((∏ k ∈ (Finset.Icc 0 n).filter Even, f k) *
            (∏ k ∈ (Finset.Icc 0 n).filter Odd, f k)) := by ring
    _ = Polynomial.C ((2 : ℝ) ^ (2 * n - 2)) * ∏ k ∈ Finset.Icc 0 n, f k := by
      rw [hpow, hmul_prod]
    _ = Polynomial.C ((2 : ℝ) ^ (2 * n - 2)) *
        (f 0 * (f n * ∏ k ∈ Finset.Icc 1 (n - 1), f k)) := by
      rw [hsplit_Icc, Finset.prod_insert h0_not_mem, Finset.prod_insert hn_not_mem]
    _ = Polynomial.C ((2 : ℝ) ^ (2 * n - 2)) * (X - 1) * (X + 1) *
        ∏ k ∈ Finset.Icc 1 (n - 1),
          (X - Polynomial.C (Real.cos (Real.pi * (k : ℝ) / (n : ℝ)))) ^ 2 := by
      rw [hf0, hfn, hf_mid]
      ring
    _ = T ℝ n ^ 2 - 1 := (T_real_sq_sub_one_eq_prod hn).symm
    _ = (T ℝ n - 1) * (T ℝ n + 1) := by ring

private lemma eval_T_real_cos_pi_mul_div {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (T ℝ n).eval (Real.cos (Real.pi * (k : ℝ) / (n : ℝ))) = (-1 : ℝ) ^ k := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [T_real_cos]
  have harg : ((n : ℤ) : ℝ) * (Real.pi * (k : ℝ) / (n : ℝ)) = (k : ℝ) * Real.pi := by
    push_cast
    field_simp [hn_ne]
  rw [harg, Real.cos_nat_mul_pi]

private lemma T_real_sub_and_add_one_eq_prod {n : ℕ} (hn : 1 ≤ n) :
    (T ℝ n - 1 = Polynomial.C ((2 : ℝ) ^ (n - 1)) *
        ∏ k ∈ (Finset.Icc 0 n).filter Even,
          (X - Polynomial.C (Real.cos (Real.pi * (k : ℝ) / (n : ℝ)))) ^
            (if k = 0 ∨ k = n then 1 else 2)) ∧
      (T ℝ n + 1 = Polynomial.C ((2 : ℝ) ^ (n - 1)) *
        ∏ k ∈ (Finset.Icc 0 n).filter Odd,
          (X - Polynomial.C (Real.cos (Real.pi * (k : ℝ) / (n : ℝ)))) ^
            (if k = 0 ∨ k = n then 1 else 2)) := by
  let f : ℕ → ℝ[X] := fun k ↦
    (X - Polynomial.C (Real.cos (Real.pi * (k : ℝ) / (n : ℝ)))) ^
      (if k = 0 ∨ k = n then 1 else 2)
  let P_minus : ℝ[X] := Polynomial.C ((2 : ℝ) ^ (n - 1)) * ∏ k ∈ (Finset.Icc 0 n).filter Even, f k
  let P_plus : ℝ[X] := Polynomial.C ((2 : ℝ) ^ (n - 1)) * ∏ k ∈ (Finset.Icc 0 n).filter Odd, f k
  have hmul : P_minus * P_plus = (T ℝ n - 1) * (T ℝ n + 1) :=
    prod_Icc_zero_n_filter_even_mul_odd hn
  have hc_ne : ((2 : ℝ) ^ (n - 1)) ≠ 0 := by positivity
  have hcop_minus : IsCoprime P_minus (T ℝ n + 1) := by
    refine IsCoprime.mul_left ?_ (IsCoprime.prod_left fun k hk ↦ ?_)
    · exact ⟨Polynomial.C ((2 : ℝ) ^ (n - 1))⁻¹, 0,
        by rw [zero_mul, add_zero, ← Polynomial.C_mul, inv_mul_cancel₀ hc_ne, Polynomial.C_1]⟩
    · rw [Finset.mem_filter] at hk
      refine IsCoprime.pow_left (isCoprime_X_sub_C_of_eval_ne_zero ?_)
      rw [eval_add, eval_one, eval_T_real_cos_pi_mul_div hn k, hk.2.neg_one_pow]
      norm_num
  have hcop_plus : IsCoprime P_plus (T ℝ n - 1) := by
    refine IsCoprime.mul_left ?_ (IsCoprime.prod_left fun k hk ↦ ?_)
    · exact ⟨Polynomial.C ((2 : ℝ) ^ (n - 1))⁻¹, 0,
        by rw [zero_mul, add_zero, ← Polynomial.C_mul, inv_mul_cancel₀ hc_ne, Polynomial.C_1]⟩
    · rw [Finset.mem_filter] at hk
      refine IsCoprime.pow_left (isCoprime_X_sub_C_of_eval_ne_zero ?_)
      rw [eval_sub, eval_one, eval_T_real_cos_pi_mul_div hn k, hk.2.neg_one_pow]
      norm_num
  have hdvd_minus : P_minus ∣ T ℝ n - 1 := by
    refine hcop_minus.dvd_of_dvd_mul_left ?_
    rw [mul_comm (T ℝ n + 1), ← hmul]
    exact dvd_mul_right P_minus P_plus
  have hdvd_plus : P_plus ∣ T ℝ n + 1 := by
    refine hcop_plus.dvd_of_dvd_mul_left ?_
    rw [← hmul]
    exact dvd_mul_left P_plus P_minus
  obtain ⟨u, hu⟩ := hdvd_minus
  obtain ⟨v, hv⟩ := hdvd_plus
  have hf_monic : ∀ k : ℕ, (f k).Monic := fun k ↦ (monic_X_sub_C _).pow _
  have hPm_monic : (∏ k ∈ (Finset.Icc 0 n).filter Even, f k).Monic :=
    monic_prod_of_monic _ _ fun k _ ↦ hf_monic k
  have hPp_monic : (∏ k ∈ (Finset.Icc 0 n).filter Odd, f k).Monic :=
    monic_prod_of_monic _ _ fun k _ ↦ hf_monic k
  have hPm_lc : P_minus.leadingCoeff = (2 : ℝ) ^ (n - 1) := by
    rw [leadingCoeff_mul, leadingCoeff_C, hPm_monic.leadingCoeff, mul_one]
  have hPm_ne : P_minus ≠ 0 := leadingCoeff_ne_zero.mp (hPm_lc ▸ hc_ne)
  have hPp_lc : P_plus.leadingCoeff = (2 : ℝ) ^ (n - 1) := by
    rw [leadingCoeff_mul, leadingCoeff_C, hPp_monic.leadingCoeff, mul_one]
  have hPp_ne : P_plus ≠ 0 := leadingCoeff_ne_zero.mp (hPp_lc ▸ hc_ne)
  have huv : u * v = 1 := by
    have hprod_eq : (P_minus * P_plus) * (u * v) = (P_minus * P_plus) * 1 := by
      calc
        (P_minus * P_plus) * (u * v) = (P_minus * u) * (P_plus * v) := by ring
        _ = (T ℝ n - 1) * (T ℝ n + 1) := by rw [← hu, ← hv]
        _ = (P_minus * P_plus) * 1 := by rw [← hmul, mul_one]
    exact mul_left_cancel₀ (mul_ne_zero hPm_ne hPp_ne) hprod_eq
  have hu_unit : IsUnit u := .of_mul_eq_one v huv
  have hu_deg : u.natDegree = 0 := natDegree_eq_zero_of_isUnit hu_unit
  have hu_eq_C : u = Polynomial.C (u.coeff 0) := eq_C_of_natDegree_eq_zero hu_deg
  have hT_sub_lc : (T ℝ n - 1).leadingCoeff = (2 : ℝ) ^ (n - 1) := by
    have hdeg_lt : (1 : ℝ[X]).degree < (T ℝ n).degree := by
      rw [degree_one, degree_T, Int.natAbs_natCast]
      exact WithBot.coe_lt_coe.mpr hn
    rw [leadingCoeff_sub_of_degree_lt hdeg_lt, leadingCoeff_T, Int.natAbs_natCast]
  have hu_coeff : u.coeff 0 = 1 := by
    have hlc := congr_arg leadingCoeff hu
    rw [hT_sub_lc, hu_eq_C, leadingCoeff_mul, hPm_lc, leadingCoeff_C] at hlc
    exact mul_left_cancel₀ hc_ne (by linarith)
  have hu1 : u = 1 := by rw [hu_eq_C, hu_coeff, Polynomial.C_1]
  have hv1 : v = 1 := by simpa [hu1] using huv
  rw [hu1, mul_one] at hu
  rw [hv1, mul_one] at hv
  exact ⟨hu, hv⟩

/-- Explicit split root factorization of $T_n(X) - 1$ over $\mathbb{R}$ for $n \ge 1$ into
its even-index Chebyshev extremal nodes, with multiplicity $1$ at boundary endpoints
$k \in \{0, n\}$ and multiplicity $2$ at interior nodes $0 < k < n$. -/
theorem T_real_sub_one_eq_prod {n : ℕ} (hn : 1 ≤ n) :
    T ℝ n - 1 = Polynomial.C ((2 : ℝ) ^ (n - 1)) *
      ∏ k ∈ (Finset.Icc 0 n).filter Even,
        (X - Polynomial.C (Real.cos (Real.pi * (k : ℝ) / (n : ℝ)))) ^
          (if k = 0 ∨ k = n then 1 else 2) :=
  (T_real_sub_and_add_one_eq_prod hn).1

/-- Explicit split root factorization of $T_n(X) + 1$ over $\mathbb{R}$ for $n \ge 1$ into
its odd-index Chebyshev extremal nodes, with multiplicity $1$ at boundary endpoints
$k \in \{0, n\}$ and multiplicity $2$ at interior nodes $0 < k < n$. -/
theorem T_real_add_one_eq_prod {n : ℕ} (hn : 1 ≤ n) :
    T ℝ n + 1 = Polynomial.C ((2 : ℝ) ^ (n - 1)) *
      ∏ k ∈ (Finset.Icc 0 n).filter Odd,
        (X - Polynomial.C (Real.cos (Real.pi * (k : ℝ) / (n : ℝ)))) ^
          (if k = 0 ∨ k = n then 1 else 2) :=
  (T_real_sub_and_add_one_eq_prod hn).2

private lemma T_complex_sub_one_eq_prod {n : ℕ} (hn : 1 ≤ n) :
    T ℂ n - 1 = Polynomial.C ((2 : ℂ) ^ (n - 1)) *
      ∏ k ∈ (Finset.Icc 0 n).filter Even,
        (X - Polynomial.C (Complex.cos ((Real.pi : ℂ) * (k : ℂ) / (n : ℂ)))) ^
          (if k = 0 ∨ k = n then 1 else 2) := by
  have h := congr_arg (Polynomial.mapRingHom Complex.ofRealHom) (T_real_sub_one_eq_prod hn)
  rw [map_sub, map_one, map_mul, map_prod] at h
  simp only [coe_mapRingHom, map_T] at h
  refine h.trans (congr_arg₂ (· * ·) (by simp) (Finset.prod_congr rfl fun k _ ↦ ?_))
  rw [Polynomial.map_pow, Polynomial.map_sub, map_X, Polynomial.map_C]
  simp [Complex.ofReal_cos]

private lemma T_complex_add_one_eq_prod {n : ℕ} (hn : 1 ≤ n) :
    T ℂ n + 1 = Polynomial.C ((2 : ℂ) ^ (n - 1)) *
      ∏ k ∈ (Finset.Icc 0 n).filter Odd,
        (X - Polynomial.C (Complex.cos ((Real.pi : ℂ) * (k : ℂ) / (n : ℂ)))) ^
          (if k = 0 ∨ k = n then 1 else 2) := by
  have h := congr_arg (Polynomial.mapRingHom Complex.ofRealHom) (T_real_add_one_eq_prod hn)
  rw [map_add, map_one, map_mul, map_prod] at h
  simp only [coe_mapRingHom, map_T] at h
  refine h.trans (congr_arg₂ (· * ·) (by simp) (Finset.prod_congr rfl fun k _ ↦ ?_))
  rw [Polynomial.map_pow, Polynomial.map_sub, map_X, Polynomial.map_C]
  simp [Complex.ofReal_cos]

/-- Rational Chebyshev form of Hansen's alternating sum identity over $\mathbb{C}$: for $n \ge 1$
and any $u \in \mathbb{C}$ with $T_n(u)^2 \neq 1$,
$\sum_{k = 1}^n (-1)^k / (u - \cos(\pi k / n)) =
\frac{1}{2}(1 / (1 - u) + (-1)^n / (1 + u)) + n U_{n - 1}(u) / (T_n(u)^2 - 1)$. -/
theorem sum_neg_one_pow_div_sub_cos_pi_mul_div_complex {n : ℕ} (hn : 1 ≤ n) {u : ℂ}
    (hu : (T ℂ n).eval u ^ 2 ≠ 1) :
    ∑ k ∈ Finset.Icc 1 n,
        (-1 : ℂ) ^ k / (u - Complex.cos ((Real.pi : ℂ) * (k : ℂ) / (n : ℂ))) =
      1 / 2 * (1 / (1 - u) + (-1 : ℂ) ^ n / (1 + u)) +
        (n : ℂ) * (U ℂ (n - 1)).eval u / ((T ℂ n).eval u ^ 2 - 1) := by
  let r : ℕ → ℂ := fun k ↦ Complex.cos ((Real.pi : ℂ) * (k : ℂ) / (n : ℂ))
  let w : ℕ → ℕ := fun k ↦ if k = 0 ∨ k = n then 1 else 2
  have hsq_sub_ne : (T ℂ n).eval u ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hu
  have hmul_ne : ((T ℂ n).eval u - 1) * ((T ℂ n).eval u + 1) ≠ 0 := by
    convert hsq_sub_ne using 1
    ring
  have hsub_ne : (T ℂ n - 1).eval u ≠ 0 := by
    rw [eval_sub, eval_one]
    exact left_ne_zero_of_mul hmul_ne
  have hadd_ne : (T ℂ n + 1).eval u ≠ 0 := by
    rw [eval_add, eval_one]
    exact right_ne_zero_of_mul hmul_ne
  have hlog_sub := eval_derivative_div_eval_of_eq_C_mul_prod (T_complex_sub_one_eq_prod hn) hsub_ne
  have hlog_add := eval_derivative_div_eval_of_eq_C_mul_prod (T_complex_add_one_eq_prod hn) hadd_ne
  rw [derivative_sub, derivative_one, sub_zero, eval_sub, eval_one] at hlog_sub
  rw [derivative_add, derivative_one, add_zero, eval_add, eval_one] at hlog_add
  have hdiff_lhs :
      (derivative (T ℂ n)).eval u / ((T ℂ n).eval u - 1) -
          (derivative (T ℂ n)).eval u / ((T ℂ n).eval u + 1) =
        2 * ((n : ℂ) * (U ℂ (n - 1)).eval u / ((T ℂ n).eval u ^ 2 - 1)) := by
    have ht1 : (T ℂ n).eval u - 1 ≠ 0 := left_ne_zero_of_mul hmul_ne
    have ht2 : (T ℂ n).eval u + 1 ≠ 0 := right_ne_zero_of_mul hmul_ne
    have hderiv_eval : (derivative (T ℂ n)).eval u = (n : ℂ) * (U ℂ (n - 1)).eval u := by
      rw [T_derivative_eq_U, eval_mul, eval_intCast, Int.cast_natCast]
    rw [hderiv_eval, div_sub_div _ _ ht1 ht2]
    have hden : ((T ℂ n).eval u - 1) * ((T ℂ n).eval u + 1) = (T ℂ n).eval u ^ 2 - 1 := by ring
    rw [hden]
    ring
  have hdiff_rhs :
      (∑ k ∈ (Finset.Icc 0 n).filter Even, (w k : ℂ) / (u - r k)) -
          (∑ k ∈ (Finset.Icc 0 n).filter Odd, (w k : ℂ) / (u - r k)) =
        ∑ k ∈ Finset.Icc 0 n, (-1 : ℂ) ^ k * (w k : ℂ) / (u - r k) := by
    have hnot : (Finset.Icc 0 n).filter Odd = (Finset.Icc 0 n).filter (fun k ↦ ¬ Even k) := by
      ext k
      simp [Nat.not_even_iff_odd]
    have heven : ∑ k ∈ (Finset.Icc 0 n).filter Even, (w k : ℂ) / (u - r k) =
        ∑ k ∈ (Finset.Icc 0 n).filter Even, (-1 : ℂ) ^ k * (w k : ℂ) / (u - r k) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_filter] at hk
      rw [hk.2.neg_one_pow, one_mul]
    have hodd : -(∑ k ∈ (Finset.Icc 0 n).filter Odd, (w k : ℂ) / (u - r k)) =
        ∑ k ∈ (Finset.Icc 0 n).filter (fun k ↦ ¬ Even k),
          (-1 : ℂ) ^ k * (w k : ℂ) / (u - r k) := by
      rw [hnot, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_filter, Nat.not_even_iff_odd] at hk
      rw [hk.2.neg_one_pow]
      ring
    rw [sub_eq_add_neg, heven, hodd, Finset.sum_filter_add_sum_filter_not]
  have hsum_decomp :
      ∑ k ∈ Finset.Icc 0 n, (-1 : ℂ) ^ k * (w k : ℂ) / (u - r k) =
        -(1 / (1 - u)) + 2 * (∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ k / (u - r k)) -
          (-1 : ℂ) ^ n / (1 + u) := by
    have hIcc0 : Finset.Icc 0 n = insert 0 (Finset.Icc 1 n) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hIcc1 : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have h0_not : 0 ∉ Finset.Icc 1 n := by simp
    have hn_not : n ∉ Finset.Icc 1 (n - 1) := by
      simp only [Finset.mem_Icc]
      omega
    have hr0 : r 0 = 1 := by simp [r]
    have hrn : r n = -1 := by
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp [r, mul_div_cancel_right₀ (Real.pi : ℂ) hn_ne]
    have hw0 : (w 0 : ℂ) = 1 := by simp [w]
    have hwn : (w n : ℂ) = 1 := by simp [w]
    have hmid : ∑ k ∈ Finset.Icc 1 (n - 1), (-1 : ℂ) ^ k * (w k : ℂ) / (u - r k) =
        2 * ∑ k ∈ Finset.Icc 1 (n - 1), (-1 : ℂ) ^ k / (u - r k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      have hk0 : k ≠ 0 := by omega
      have hkn : k ≠ n := by omega
      have hwk : (w k : ℂ) = 2 := by simp [w, hk0, hkn]
      rw [hwk]
      ring
    rw [hIcc0, Finset.sum_insert h0_not, hIcc1, Finset.sum_insert hn_not, Finset.sum_insert hn_not,
      hmid, pow_zero, hw0, hwn, hr0, hrn]
    have hu1 : u - 1 = -(1 - u) := by ring
    have hu2 : u - -1 = 1 + u := by ring
    rw [hu1, hu2, div_neg]
    ring
  have hcomb :
      -(1 / (1 - u)) + 2 * (∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ k / (u - r k)) -
          (-1 : ℂ) ^ n / (1 + u) =
        2 * ((n : ℂ) * (U ℂ (n - 1)).eval u / ((T ℂ n).eval u ^ 2 - 1)) := by
    rw [← hsum_decomp, ← hdiff_rhs, ← hlog_sub, ← hlog_add, hdiff_lhs]
  linear_combination (1 / 2 : ℂ) * hcomb

end

section

/-- For any $n \in \mathbb{N}$ and $x \in \mathbb{C}$, $\sin(n x) \neq 0$ implies
$\sin x \neq 0$. -/
theorem complex_sin_ne_zero_of_sin_natCast_mul_ne_zero {n : ℕ} {x : ℂ}
    (hsin : Complex.sin ((n : ℂ) * x) ≠ 0) :
    Complex.sin x ≠ 0 := by
  have hU := Polynomial.Chebyshev.U_complex_cos x ((n : ℤ) - 1)
  have harg : ((((n : ℤ) - 1 : ℤ) : ℂ) + 1) * x = (n : ℂ) * x := by
    push_cast
    ring
  rw [harg] at hU
  rw [← hU] at hsin
  exact right_ne_zero_of_mul hsin

/-- For any $n \in \mathbb{N}$ and $x \in \mathbb{C}$, $\sin(n x) \neq 0$ implies
$1 - \cos x \neq 0$. -/
theorem complex_one_sub_cos_ne_zero_of_sin_natCast_mul_ne_zero {n : ℕ} {x : ℂ}
    (hsin : Complex.sin ((n : ℂ) * x) ≠ 0) :
    1 - Complex.cos x ≠ 0 := by
  have hsinx : Complex.sin x ≠ 0 := complex_sin_ne_zero_of_sin_natCast_mul_ne_zero hsin
  have hsq : (1 - Complex.cos x) * (1 + Complex.cos x) ≠ 0 := by
    have hid : (1 - Complex.cos x) * (1 + Complex.cos x) = Complex.sin x ^ 2 := by
      rw [Complex.sin_sq]
      ring
    rw [hid]
    exact pow_ne_zero 2 hsinx
  exact left_ne_zero_of_mul hsq

/-- For any $n \in \mathbb{N}$ and $x \in \mathbb{C}$, $\sin(n x) \neq 0$ implies
$1 + \cos x \neq 0$. -/
theorem complex_one_add_cos_ne_zero_of_sin_natCast_mul_ne_zero {n : ℕ} {x : ℂ}
    (hsin : Complex.sin ((n : ℂ) * x) ≠ 0) :
    1 + Complex.cos x ≠ 0 := by
  have hsinx : Complex.sin x ≠ 0 := complex_sin_ne_zero_of_sin_natCast_mul_ne_zero hsin
  have hsq : (1 - Complex.cos x) * (1 + Complex.cos x) ≠ 0 := by
    have hid : (1 - Complex.cos x) * (1 + Complex.cos x) = Complex.sin x ^ 2 := by
      rw [Complex.sin_sq]
      ring
    rw [hid]
    exact pow_ne_zero 2 hsinx
  exact right_ne_zero_of_mul hsq

/-- For any $n, k \in \mathbb{N}$ and $x \in \mathbb{C}$, $\sin(n x) \neq 0$ implies
$\cos x - \cos(\pi k / n) \neq 0$. -/
theorem complex_cos_sub_cos_pi_mul_div_ne_zero {n : ℕ} (k : ℕ) {x : ℂ}
    (hsin : Complex.sin ((n : ℂ) * x) ≠ 0) :
    Complex.cos x - Complex.cos ((Real.pi : ℂ) * (k : ℂ) / (n : ℂ)) ≠ 0 := by
  have hn : (n : ℂ) ≠ 0 := by
    rintro h0
    exact hsin (by simp [h0])
  intro hsub
  have hcos_eq : Complex.cos x = Complex.cos ((Real.pi : ℂ) * (k : ℂ) / (n : ℂ)) :=
    sub_eq_zero.mp hsub
  have hT := congr_arg (Polynomial.Chebyshev.T ℂ n).eval hcos_eq
  rw [Polynomial.Chebyshev.T_complex_cos, Polynomial.Chebyshev.T_complex_cos,
    Int.cast_natCast] at hT
  have harg : (n : ℂ) * ((Real.pi : ℂ) * (k : ℂ) / (n : ℂ)) = ((k : ℝ) * Real.pi : ℝ) := by
    push_cast
    field_simp [hn]
  have hcos_k : Complex.cos ((n : ℂ) * ((Real.pi : ℂ) * (k : ℂ) / (n : ℂ))) = (-1 : ℂ) ^ k := by
    rw [harg, ← Complex.ofReal_cos, Real.cos_nat_mul_pi]
    push_cast
    rfl
  rw [hcos_k] at hT
  have hpow1 : ((-1 : ℂ) ^ k) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm k 2, pow_mul]
    norm_num
  have hsin_sq : Complex.sin ((n : ℂ) * x) ^ 2 = 0 := by
    rw [Complex.sin_sq, hT, hpow1, sub_self]
  exact hsin (eq_zero_of_pow_eq_zero hsin_sq)

/-- Complex version of Hansen's finite alternating cosine-cosecant sum identity `(41.2.16.1)`:
for $n \ge 1$ and $x \in \mathbb{C}$ with $\sin(n x) \neq 0$,
$\sum_{k = 1}^n (-1)^k / (\cos x - \cos(\pi k / n)) =
\frac{1}{2}(1 / (1 - \cos x) + (-1)^n / (1 + \cos x)) - n / (\sin x \sin(n x))$. -/
theorem complex_sum_neg_one_pow_div_cos_sub_cos_pi_mul_div {n : ℕ} (hn : 1 ≤ n) {x : ℂ}
    (hsin : Complex.sin ((n : ℂ) * x) ≠ 0) :
    ∑ k ∈ Finset.Icc 1 n,
        (-1 : ℂ) ^ k /
          (Complex.cos x - Complex.cos ((Real.pi : ℂ) * (k : ℂ) / (n : ℂ))) =
      1 / 2 * (1 / (1 - Complex.cos x) + (-1 : ℂ) ^ n / (1 + Complex.cos x)) -
        (n : ℂ) / (Complex.sin x * Complex.sin ((n : ℂ) * x)) := by
  have hsinx : Complex.sin x ≠ 0 := complex_sin_ne_zero_of_sin_natCast_mul_ne_zero hsin
  have hT_eval : (Polynomial.Chebyshev.T ℂ n).eval (Complex.cos x) = Complex.cos ((n : ℂ) * x) := by
    simp
  have hsq_sub : Complex.cos ((n : ℂ) * x) ^ 2 - 1 = -Complex.sin ((n : ℂ) * x) ^ 2 := by
    linear_combination Complex.cos_sq_add_sin_sq ((n : ℂ) * x)
  have hu : (Polynomial.Chebyshev.T ℂ n).eval (Complex.cos x) ^ 2 ≠ 1 := by
    rw [hT_eval]
    intro h1
    have h0 : -Complex.sin ((n : ℂ) * x) ^ 2 = 0 := by rw [← hsq_sub, h1, sub_self]
    exact hsin (eq_zero_of_pow_eq_zero (neg_eq_zero.mp h0))
  have hrat := sum_neg_one_pow_div_sub_cos_pi_mul_div_complex hn hu
  have hU_mul : (Polynomial.Chebyshev.U ℂ (n - 1)).eval (Complex.cos x) * Complex.sin x =
      Complex.sin ((n : ℂ) * x) := by
    have h := Polynomial.Chebyshev.U_complex_cos x ((n : ℤ) - 1)
    have harg : ((((n : ℤ) - 1 : ℤ) : ℂ) + 1) * x = (n : ℂ) * x := by
      push_cast
      ring
    rwa [harg] at h
  have hU_eval : (Polynomial.Chebyshev.U ℂ (n - 1)).eval (Complex.cos x) =
      Complex.sin ((n : ℂ) * x) / Complex.sin x :=
    eq_div_of_mul_eq hsinx hU_mul
  rw [hrat, hT_eval, hsq_sub, hU_eval]
  have htail :
      (n : ℂ) * (Complex.sin ((n : ℂ) * x) / Complex.sin x) / (-Complex.sin ((n : ℂ) * x) ^ 2) =
        -((n : ℂ) / (Complex.sin x * Complex.sin ((n : ℂ) * x))) := by
    field_simp [hsinx, hsin]
  rw [htail, ← sub_eq_add_neg]

end

section

/-- For any $n \in \mathbb{N}$ and $x \in \mathbb{R}$, $\sin(n x) \neq 0$ implies
$\sin x \neq 0$. -/
theorem real_sin_ne_zero_of_sin_natCast_mul_ne_zero {n : ℕ} {x : ℝ}
    (hsin : Real.sin ((n : ℝ) * x) ≠ 0) :
    Real.sin x ≠ 0 := by
  have hsinC : Complex.sin ((n : ℂ) * (x : ℂ)) ≠ 0 := by
    exact_mod_cast hsin
  exact_mod_cast complex_sin_ne_zero_of_sin_natCast_mul_ne_zero hsinC

/-- For any $n \in \mathbb{N}$ and $x \in \mathbb{R}$, $\sin(n x) \neq 0$ implies
$1 - \cos x \neq 0$. -/
theorem real_one_sub_cos_ne_zero_of_sin_natCast_mul_ne_zero {n : ℕ} {x : ℝ}
    (hsin : Real.sin ((n : ℝ) * x) ≠ 0) :
    1 - Real.cos x ≠ 0 := by
  have hsinC : Complex.sin ((n : ℂ) * (x : ℂ)) ≠ 0 := by
    exact_mod_cast hsin
  exact_mod_cast complex_one_sub_cos_ne_zero_of_sin_natCast_mul_ne_zero hsinC

/-- For any $n \in \mathbb{N}$ and $x \in \mathbb{R}$, $\sin(n x) \neq 0$ implies
$1 + \cos x \neq 0$. -/
theorem real_one_add_cos_ne_zero_of_sin_natCast_mul_ne_zero {n : ℕ} {x : ℝ}
    (hsin : Real.sin ((n : ℝ) * x) ≠ 0) :
    1 + Real.cos x ≠ 0 := by
  have hsinC : Complex.sin ((n : ℂ) * (x : ℂ)) ≠ 0 := by
    exact_mod_cast hsin
  exact_mod_cast complex_one_add_cos_ne_zero_of_sin_natCast_mul_ne_zero hsinC

/-- For any $n, k \in \mathbb{N}$ and $x \in \mathbb{R}$, $\sin(n x) \neq 0$ implies
$\cos x - \cos(\pi k / n) \neq 0$. -/
theorem real_cos_sub_cos_pi_mul_div_ne_zero {n : ℕ} (k : ℕ) {x : ℝ}
    (hsin : Real.sin ((n : ℝ) * x) ≠ 0) :
    Real.cos x - Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) ≠ 0 := by
  have hsinC : Complex.sin ((n : ℂ) * (x : ℂ)) ≠ 0 := by
    exact_mod_cast hsin
  have hC := complex_cos_sub_cos_pi_mul_div_ne_zero k hsinC
  exact_mod_cast hC

/-- Hansen's finite alternating cosine-cosecant sum identity `(41.2.16.1)` over $\mathbb{R}$:
for $n \ge 1$ and $x \in \mathbb{R}$ with $\sin(n x) \neq 0$,
$\sum_{k = 1}^n (-1)^k / (\cos x - \cos(\pi k / n)) =
\frac{1}{2}(1 / (1 - \cos x) + (-1)^n / (1 + \cos x)) - n / (\sin x \sin(n x))$. -/
theorem real_sum_neg_one_pow_div_cos_sub_cos_pi_mul_div {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hsin : Real.sin ((n : ℝ) * x) ≠ 0) :
    ∑ k ∈ Finset.Icc 1 n,
        (-1 : ℝ) ^ k / (Real.cos x - Real.cos (Real.pi * (k : ℝ) / (n : ℝ))) =
      1 / 2 * (1 / (1 - Real.cos x) + (-1 : ℝ) ^ n / (1 + Real.cos x)) -
        (n : ℝ) / (Real.sin x * Real.sin ((n : ℝ) * x)) := by
  have hsinC : Complex.sin ((n : ℂ) * (x : ℂ)) ≠ 0 := by
    exact_mod_cast hsin
  have hC := complex_sum_neg_one_pow_div_cos_sub_cos_pi_mul_div hn hsinC
  apply Complex.ofReal_injective
  push_cast
  exact hC

/-- For any natural number $n$, $\sin(n \pi / 5) \neq 0$ holds if and only if $5 \nmid n$. -/
theorem sin_natCast_mul_pi_div_five_ne_zero_iff (n : ℕ) :
    Real.sin ((n : ℝ) * Real.pi / 5) ≠ 0 ↔ ¬ 5 ∣ n := by
  rw [ne_eq, Real.sin_eq_zero_iff, not_iff_not]
  constructor
  · rintro ⟨k, hk⟩
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hk' : (5 * k : ℝ) = (n : ℝ) := by
      apply mul_right_cancel₀ hpi
      linear_combination 5 * hk
    have hkZ : 5 * k = (n : ℤ) := by exact_mod_cast hk'
    omega
  · rintro ⟨m, rfl⟩
    refine ⟨m, ?_⟩
    push_cast
    ring

/-- For any natural number $n$, $\sin(3 n \pi / 5) \neq 0$ holds if and only if $5 \nmid n$. -/
theorem sin_three_mul_natCast_mul_pi_div_five_ne_zero_iff (n : ℕ) :
    Real.sin (3 * (n : ℝ) * Real.pi / 5) ≠ 0 ↔ ¬ 5 ∣ n := by
  rw [ne_eq, Real.sin_eq_zero_iff, not_iff_not]
  constructor
  · rintro ⟨k, hk⟩
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hk' : (5 * k : ℝ) = (3 * n : ℝ) := by
      apply mul_right_cancel₀ hpi
      linear_combination 5 * hk
    have hkZ : 5 * k = 3 * (n : ℤ) := by exact_mod_cast hk'
    omega
  · rintro ⟨m, rfl⟩
    refine ⟨3 * m, ?_⟩
    push_cast
    ring

/-- Modulo-5 non-vanishing guard: for any natural number $n$ not divisible by $5$, both
$\sin(n \pi / 5)$ and $\sin(3 n \pi / 5)$ are nonzero. -/
theorem sin_natCast_mul_pi_div_five_ne_zero_and_three_mul {n : ℕ} (h5 : ¬ 5 ∣ n) :
    Real.sin ((n : ℝ) * Real.pi / 5) ≠ 0 ∧ Real.sin (3 * (n : ℝ) * Real.pi / 5) ≠ 0 :=
  ⟨(sin_natCast_mul_pi_div_five_ne_zero_iff n).mpr h5,
    (sin_three_mul_natCast_mul_pi_div_five_ne_zero_iff n).mpr h5⟩

end

end Papers.arxiv_2311_07610
