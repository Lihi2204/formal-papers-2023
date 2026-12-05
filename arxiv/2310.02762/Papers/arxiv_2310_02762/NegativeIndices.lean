module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mohamed Amine Boutiche, Mohamed Mechacha, and
Mourad Rahmani, "Recurrences for values of the Hurwitz type poly-Bernoulli numbers and
polynomials", arXiv:2310.02762 (v1, 2023-10-04), https://arxiv.org/abs/2310.02762v1.
Original paper copyright (c) 2023 Mohamed Amine Boutiche, Mohamed Mechacha, and Mourad Rahmani,
licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors or licensor is
implied. See README.md. -/

public import Papers.arxiv_2310_02762.MHurwitzNumbers
public import Papers.arxiv_2310_02762.MStirlingNumbers

import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# The $m$-Hurwitz-Type Poly-Bernoulli Numbers with Negative Upper Indices

This module formalizes Section 4 of Mohamed Amine Boutiche, Mohamed Mechacha, and Mourad Rahmani,
*Recurrences for values of the Hurwitz type poly-Bernoulli numbers and polynomials*
(`arXiv:2310.02762v1`). It establishes the explicit finite-sum representation of Cenkci and Young
for Hurwitz-type poly-Bernoulli numbers $\mathcal{HB}_n^{(-k)}(a)$ at nonpositive integer upper
indices, derives the explicit formula for $m$-Hurwitz-type poly-Bernoulli numbers
$\mathbb{B}_{n,m}^{(-k)}(a)$ in terms of Carlitz's weighted Stirling numbers
$\mathcal{S}_k^l(a)$ and the $m$-Stirling numbers of the second kind
$\mathcal{R}_{n+1}^{l+1}(m)$, proves the three-term recurrence relation and initial condition for
$\mathbb{B}_{n,m}^{(-k)}(a)$, and deduces Kaneko's poly-Bernoulli duality identity
$\mathcal{B}_n^{(-k)} = \mathcal{B}_k^{(-n)}$.

## Main declarations

- `Papers.arxiv_2310_02762.hurwitzPolyBernoulli_neg_natCast_eq_sum_range`,
  `Papers.arxiv_2310_02762.hurwitzPolyBernoulli_neg_natCast_eq_sum`: Cenkci–Young explicit formula
  $\mathcal{HB}_n^{(-k)}(a) = \sum_{l=0}^{\min(n, k)} (l!)^2 \mathcal{S}_k^l(a)\, S(n + 1, l + 1)$.
- `Papers.arxiv_2310_02762.mHurwitzPolyBernoulli_neg_natCast_eq_sum_range`,
  `Papers.arxiv_2310_02762.mHurwitzPolyBernoulli_neg_natCast_eq_sum`,
  `Papers.arxiv_2310_02762.mHurwitzPolyBernoulli_neg_natCast_zero_right_eq_sum`,
  `Papers.arxiv_2310_02762.mHurwitzPolyBernoulli_neg_natCast_min_discrepancy`,
  `Papers.arxiv_2310_02762.mHurwitzPolyBernoulli_neg_natCast_min_discrepancy_complex`: explicit
  formula for
  $\mathbb{B}_{n,m}^{(-k)}(a)$ summed up to $\min(n + m, k)$ (or $k$), specialization to
  $\min(n, k)$ at $m = 0$, and concrete counterexamples at $(n, m, k, a) = (1, 1, 2, 1)$ over
  $\mathbb{Q}$ and $\mathbb{C}$ showing why $\min(n + m, k)$ is required when $m \ge 1$.
- `Papers.arxiv_2310_02762.mHurwitzPolyBernoulli_neg_natCast_succ_left`,
  `Papers.arxiv_2310_02762.mHurwitzPolyBernoulli_neg_natCast_zero_left`,
  `Papers.arxiv_2310_02762.mHurwitzPolyBernoulli_neg_natCast_zero_left_of_add_ne_zero`: three-term
  recurrence
  relation and $n = 0$ initial value $\mathbb{B}_{0,m}^{(-k)}(a) = a^k$.
- `Papers.arxiv_2310_02762.hurwitzPolyBernoulli_neg_natCast_one_eq_sum`,
  `Papers.arxiv_2310_02762.hurwitzPolyBernoulli_neg_natCast_one_symm`,
  `Papers.arxiv_2310_02762.mHurwitzPolyBernoulli_neg_natCast_zero_right_one_symm`,
  `Papers.arxiv_2310_02762.hurwitzPolyBernoulli_neg_one_two_eq_four`: Kaneko's symmetric
  Stirling-sum formula and
  duality $\mathcal{B}_n^{(-k)} = \mathcal{B}_k^{(-n)}$ at $m = 0, a = 1$.

## Source correspondence

Corresponds to `main.tex` (Section 4, lines 712–771):

- Proof prerequisite citing Cenkci–Young Theorem 2.2 (`line 729`):
  `Papers.arxiv_2310_02762.hurwitzPolyBernoulli_neg_natCast_eq_sum_range`,
  `Papers.arxiv_2310_02762.hurwitzPolyBernoulli_neg_natCast_eq_sum`.
- Theorem 4.1 (`\label{ist1}`, `lines 719–745`):
  `Papers.arxiv_2310_02762.mHurwitzPolyBernoulli_neg_natCast_eq_sum_range`,
  `Papers.arxiv_2310_02762.mHurwitzPolyBernoulli_neg_natCast_eq_sum`,
  `Papers.arxiv_2310_02762.mHurwitzPolyBernoulli_neg_natCast_zero_right_eq_sum`,
  `Papers.arxiv_2310_02762.mHurwitzPolyBernoulli_neg_natCast_min_discrepancy`,
  `Papers.arxiv_2310_02762.mHurwitzPolyBernoulli_neg_natCast_min_discrepancy_complex`.
- Corollary 4.2 (`lines 750–763`):
  `Papers.arxiv_2310_02762.mHurwitzPolyBernoulli_neg_natCast_succ_left`,
  `Papers.arxiv_2310_02762.mHurwitzPolyBernoulli_neg_natCast_zero_left`,
  `Papers.arxiv_2310_02762.mHurwitzPolyBernoulli_neg_natCast_zero_left_of_add_ne_zero`.
- Corollary 4.3 (`lines 764–771`):
  `Papers.arxiv_2310_02762.hurwitzPolyBernoulli_neg_natCast_one_eq_sum`,
  `Papers.arxiv_2310_02762.hurwitzPolyBernoulli_neg_natCast_one_symm`,
  `Papers.arxiv_2310_02762.mHurwitzPolyBernoulli_neg_natCast_zero_right_one_symm`,
  `Papers.arxiv_2310_02762.hurwitzPolyBernoulli_neg_one_two_eq_four`.

## Formalization Notes

- **Upper summation bound in Theorem 4.1 (`\label{ist1}`, `line 724` of `arXiv:2310.02762v1`)**:
  The statement of Theorem 4.1 writes the upper summation limit as $\min(n, k)$, carrying over the
  $m = 0$ bound from Cenkci–Young's formula for $\mathcal{HB}_n^{(-k)}(a)$. In the proof
  (`lines 731–742`), the inner sum runs over $0 \le i \le m$, so $S(n + i + 1, l + 1)$ and hence
  $\mathcal{R}_{n+1}^{l+1}(m)$ vanish only for $l > n + m$ rather than $l > n$ when $m \ge 1$.
  Consequently, the sharp upper summation limit for general $m \ge 0$ is $\min(n + m, k)$ (or $k$),
  proved in `Papers.arxiv_2310_02762.mHurwitzPolyBernoulli_neg_natCast_eq_sum` and
  `Papers.arxiv_2310_02762.mHurwitzPolyBernoulli_neg_natCast_eq_sum_range`, while $\min(n, k)$
  holds at $m = 0$
  (`Papers.arxiv_2310_02762.mHurwitzPolyBernoulli_neg_natCast_zero_right_eq_sum`). At $(n, m, k,
  a) = (1, 1, 2,
  1)$, $\mathbb{B}_{1,1}^{(-2)}(1) = 7/2$ whereas the sum truncated at $\min(1, 2) = 1$ evaluates
  to $5/2$ (`Papers.arxiv_2310_02762.mHurwitzPolyBernoulli_neg_natCast_min_discrepancy` and
  `Papers.arxiv_2310_02762.mHurwitzPolyBernoulli_neg_natCast_min_discrepancy_complex`).
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2310_02762

/-! ### Cenkci–Young formula for Hurwitz-type poly-Bernoulli numbers at negative upper indices -/

section HurwitzNegativeIndices

variable {K : Type*} [Field K]

private lemma one_div_zpow_neg_natCast (x : K) (k : ℕ) : 1 / x ^ (-(k : ℤ)) = x ^ k := by
  rcases k with _ | k
  · simp
  · rcases eq_or_ne x 0 with rfl | hx
    · rw [zpow_neg, zpow_natCast, zero_pow (Nat.succ_ne_zero k), inv_zero, div_zero]
    · rw [zpow_neg, zpow_natCast, one_div, inv_inv]

private lemma div_zpow_neg_natCast (y x : K) (k : ℕ) : y / x ^ (-(k : ℤ)) = y * x ^ k := by
  rw [div_eq_mul_one_div, one_div_zpow_neg_natCast]

private lemma eq_of_sum_mul_choose_eq_local (r : ℕ) (a b : ℕ → ℤ)
    (h : ∀ m : ℕ, ∑ l ∈ Finset.range (r + 1), a l * (m.choose l : ℤ) =
      ∑ l ∈ Finset.range (r + 1), b l * (m.choose l : ℤ)) : ∀ l ≤ r, a l = b l := by
  intro l; refine Nat.strong_induction_on l fun m ih hmr ↦ ?_
  have hm := h m
  have hsplit (c : ℕ → ℤ) : ∑ k ∈ Finset.range (r + 1), c k * (m.choose k : ℤ) =
      (∑ k ∈ Finset.range m, c k * (m.choose k : ℤ)) + c m := by
    have hhigh : ∑ k ∈ Finset.range (r - m), c (m + 1 + k) * (m.choose (m + 1 + k) : ℤ) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        rw [Nat.choose_eq_zero_of_lt (by omega : m < m + 1 + k), Nat.cast_zero, mul_zero]
    rw [show r + 1 = (m + 1) + (r - m) by omega, Finset.sum_range_add, hhigh, add_zero,
      Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one]
  rw [hsplit a, hsplit b] at hm
  have hlow : ∑ k ∈ Finset.range m, a k * (m.choose k : ℤ) =
      ∑ k ∈ Finset.range m, b k * (m.choose k : ℤ) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [ih k (Finset.mem_range.1 hk) (le_trans (Finset.mem_range.1 hk).le hmr)]
  exact add_left_cancel (hlow ▸ hm)

private lemma eval_descPochhammer_neg_succ_local (m i : ℕ) :
    (descPochhammer ℤ i).eval (-(m : ℤ) - 1) =
      (-1 : ℤ) ^ i * (i.factorial : ℤ) * ((m + i).choose i : ℤ) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have habs : (m + i + 1) * (m + i).choose i = (i + 1) * (m + (i + 1)).choose (i + 1) := by
      simpa [add_assoc, mul_comm] using Nat.add_one_mul_choose_eq (m + i) i
    have hint : ((m : ℤ) + (i : ℤ) + 1) * ((i.factorial : ℤ) * ((m + i).choose i : ℤ)) =
        ((i + 1).factorial : ℤ) * ((m + (i + 1)).choose (i + 1) : ℤ) := by
      exact_mod_cast (by rw [← mul_left_comm, habs, Nat.factorial_succ]; ring :
        (m + i + 1) * (i.factorial * (m + i).choose i) =
          (i + 1).factorial * (m + (i + 1)).choose (i + 1))
    rw [descPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_natCast, ih]
    calc
      (-1 : ℤ) ^ i * (i.factorial : ℤ) * ((m + i).choose i : ℤ) * (-(m : ℤ) - 1 - (i : ℤ))
          = (-1 : ℤ) ^ (i + 1) *
              (((m : ℤ) + (i : ℤ) + 1) * ((i.factorial : ℤ) * ((m + i).choose i : ℤ))) := by
            rw [pow_succ]; ring
      _ = (-1 : ℤ) ^ (i + 1) * ((i + 1).factorial : ℤ) * ((m + (i + 1)).choose (i + 1) : ℤ) := by
            rw [hint, mul_assoc]

private lemma sum_neg_one_pow_factorial_mul_choose_mul_stirlingSecond_local (r l : ℕ) :
    ∑ i ∈ Finset.range (r + 1),
        (-1 : ℤ) ^ (r - i) * (i.factorial : ℤ) * (i.choose l : ℤ) * (Nat.stirlingSecond r i : ℤ) =
      (l.factorial : ℤ) * (Nat.stirlingSecond (r + 1) (l + 1) : ℤ) := by
  rcases le_or_gt l r with hlr | hrl
  · refine eq_of_sum_mul_choose_eq_local r
      (fun k ↦ ∑ i ∈ Finset.range (r + 1),
        (-1 : ℤ) ^ (r - i) * (i.factorial : ℤ) * (i.choose k : ℤ) *
          (Nat.stirlingSecond r i : ℤ))
      (fun k ↦ (k.factorial : ℤ) * (Nat.stirlingSecond (r + 1) (k + 1) : ℤ)) (fun m ↦ ?_) l hlr
    have h1 : ((1 : ℤ) + (m : ℤ)) ^ r = ∑ k ∈ Finset.range (r + 1),
        ((k.factorial : ℤ) * (Nat.stirlingSecond (r + 1) (k + 1) : ℤ)) * (m.choose k : ℤ) := by
      rw [add_natCast_pow_eq_sum_weightedStirlingSecond r m (1 : ℤ)]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [weightedStirlingSecond_one_eval]; ring
    have hp := congrArg (fun p : Polynomial ℤ ↦ (-1 : ℤ) ^ r * p.eval (-(m : ℤ) - 1))
      (X_pow_eq_sum_stirlingSecond_descPochhammer ℤ r)
    simp only [Polynomial.smul_eq_C_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_finsetSum, Polynomial.eval_C_mul] at hp
    rw [show (-1 : ℤ) ^ r * (-(m : ℤ) - 1) ^ r = ((1 : ℤ) + (m : ℤ)) ^ r by
      rw [← mul_pow]; congr 1; ring, Finset.mul_sum] at hp
    have hchu (i : ℕ) (hir : i ≤ r) : ((m + i).choose i : ℤ) =
        ∑ k ∈ Finset.range (r + 1), (i.choose k : ℤ) * (m.choose k : ℤ) := by
      have hv : (m + i).choose i = ∑ k ∈ Finset.range (i + 1), i.choose k * m.choose k := by
        rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        exact Finset.sum_congr rfl fun k hk ↦ by
          rw [Nat.choose_symm (Finset.mem_range_succ_iff.mp hk), mul_comm]
      rw [hv, Nat.cast_sum]
      refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hir)) fun k _ hki ↦ ?_).trans
        (Finset.sum_congr rfl fun _ _ ↦ by push_cast; rfl)
      have hlt : i < k := by simp only [Finset.mem_range, not_lt] at hki; omega
      rw [Nat.choose_eq_zero_of_lt hlt, zero_mul, Nat.cast_zero]
    refine (hp.trans ?_).symm.trans h1
    calc
      ∑ i ∈ Finset.range (r + 1),
          (-1 : ℤ) ^ r * ((Nat.stirlingSecond r i : ℤ) *
            (descPochhammer ℤ i).eval (-(m : ℤ) - 1))
          = ∑ i ∈ Finset.range (r + 1),
              (-1 : ℤ) ^ (r - i) * (i.factorial : ℤ) * (Nat.stirlingSecond r i : ℤ) *
                ∑ k ∈ Finset.range (r + 1), (i.choose k : ℤ) * (m.choose k : ℤ) := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hir : i ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
            have hsign : (-1 : ℤ) ^ r * (-1 : ℤ) ^ i = (-1 : ℤ) ^ (r - i) := by
              rw [show (-1 : ℤ) ^ r = (-1 : ℤ) ^ (r - i) * (-1 : ℤ) ^ i by
                rw [← pow_add, Nat.sub_add_cancel hir], mul_assoc, ← mul_pow]; simp
            rw [eval_descPochhammer_neg_succ_local, hchu i hir]
            linear_combination (i.factorial : ℤ) * (Nat.stirlingSecond r i : ℤ) *
              (∑ k ∈ Finset.range (r + 1), (i.choose k : ℤ) * (m.choose k : ℤ)) * hsign
      _ = ∑ k ∈ Finset.range (r + 1),
            (∑ i ∈ Finset.range (r + 1), (-1 : ℤ) ^ (r - i) * (i.factorial : ℤ) *
              (i.choose k : ℤ) * (Nat.stirlingSecond r i : ℤ)) * (m.choose k : ℤ) := by
            simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  · rw [Nat.stirlingSecond_eq_zero_of_lt (Nat.succ_lt_succ hrl), Nat.cast_zero, mul_zero]
    exact Finset.sum_eq_zero fun i hi ↦ by
      rw [Nat.choose_eq_zero_of_lt
        (lt_of_le_of_lt (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) hrl), Nat.cast_zero]; ring

/-- Explicit finite-sum formula
$\mathcal{HB}_n^{(-k)}(a) = \sum_{l=0}^{k} (l!)^2\, \mathcal{S}_k^l(a)\, S(n + 1, l + 1)$
for Hurwitz-type poly-Bernoulli numbers with nonpositive integer upper index $-k$ over any field
`K`. -/
theorem hurwitzPolyBernoulli_neg_natCast_eq_sum_range (k n : ℕ) (a : K) :
    hurwitzPolyBernoulli (-(k : ℤ)) n a =
      ∑ l ∈ Finset.range (k + 1),
        (l.factorial : K) ^ 2 * weightedStirlingSecond k l a *
          (Nat.stirlingSecond (n + 1) (l + 1) : K) := by
  rw [hurwitzPolyBernoulli_eq_sum_sub]
  have hterm : ∀ i ∈ Finset.range (n + 1),
      (-1 : K) ^ (n - i) * (i.factorial : K) * (Nat.stirlingSecond n i : K) /
          ((i : K) + a) ^ (-(k : ℤ)) =
        ∑ l ∈ Finset.range (k + 1),
          ((-1 : K) ^ (n - i) * (i.factorial : K) * (i.choose l : K) *
              (Nat.stirlingSecond n i : K)) *
            ((l.factorial : K) * weightedStirlingSecond k l a) := fun i _ ↦ by
    rw [div_zpow_neg_natCast, add_comm (i : K) a,
      add_natCast_pow_eq_sum_weightedStirlingSecond k i a, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Finset.sum_mul]
  have hinner :
      ∑ i ∈ Finset.range (n + 1),
          (-1 : K) ^ (n - i) * (i.factorial : K) * (i.choose l : K) *
            (Nat.stirlingSecond n i : K) =
        (l.factorial : K) * (Nat.stirlingSecond (n + 1) (l + 1) : K) := by
    have hz := congrArg (Int.castRingHom K)
      (sum_neg_one_pow_factorial_mul_choose_mul_stirlingSecond_local n l)
    simpa only [map_sum, map_mul, map_pow, map_neg, map_one, map_natCast] using hz
  rw [hinner]
  ring

/-- Explicit finite-sum formula
$\mathcal{HB}_n^{(-k)}(a) = \sum_{l=0}^{\min(n, k)} (l!)^2\, \mathcal{S}_k^l(a)\, S(n + 1, l + 1)$
for Hurwitz-type poly-Bernoulli numbers with nonpositive integer upper index $-k$ over any field
`K`. -/
theorem hurwitzPolyBernoulli_neg_natCast_eq_sum (k n : ℕ) (a : K) :
    hurwitzPolyBernoulli (-(k : ℤ)) n a =
      ∑ l ∈ Finset.range (min n k + 1),
        (l.factorial : K) ^ 2 * weightedStirlingSecond k l a *
          (Nat.stirlingSecond (n + 1) (l + 1) : K) := by
  rw [hurwitzPolyBernoulli_neg_natCast_eq_sum_range]
  refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (Nat.min_le_right n k)))
    fun l hl hnot ↦ ?_).symm
  have hlt : n + 1 < l + 1 := by
    simp only [Finset.mem_range, not_lt] at hl hnot
    omega
  rw [Nat.stirlingSecond_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]

end HurwitzNegativeIndices

/-! ### Explicit formula for $m$-Hurwitz-type poly-Bernoulli numbers with negative upper indices -/

section MHurwitzNegativeIndices

variable {K : Type*} [Field K] [CharZero K]

/-- Explicit finite-sum formula
$$\mathbb{B}_{n,m}^{(-k)}(a) = \frac{a^k}{m!\, (m + a)^k} \sum_{l=0}^{k}
(l!)^2\, \mathcal{S}_k^l(a)\, \mathcal{R}_{n+1}^{l+1}(m)$$
over any characteristic-zero field `K` when $a \notin \{0, -1, -2, \dots\}$. -/
theorem mHurwitzPolyBernoulli_neg_natCast_eq_sum_range (k n m : ℕ) {a : K}
    (ha : ∀ j : ℕ, (j : K) + a ≠ 0) :
    mHurwitzPolyBernoulli (-(k : ℤ)) n m a =
      (a ^ k / ((m.factorial : K) * ((m : K) + a) ^ k)) *
        ∑ l ∈ Finset.range (k + 1),
          (l.factorial : K) ^ 2 * weightedStirlingSecond k l a *
            mStirlingSecond (K := K) (n + 1) (l + 1) m := by
  have ha0 : a ≠ 0 := by simpa using ha 0
  have hma : (m : K) + a ≠ 0 := ha m
  have hmf : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hpre : (((m : K) + a) ^ (-(k : ℤ)) / ((m.factorial : K) * a ^ (-(k : ℤ)))) =
      a ^ k / ((m.factorial : K) * ((m : K) + a) ^ k) := by
    rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
    field_simp [ha0, hma, hmf]
  rw [mHurwitzPolyBernoulli_eq_sum_signedStirlingFirst, hpre]
  congr 1
  simp_rw [hurwitzPolyBernoulli_neg_natCast_eq_sum_range, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [mStirlingSecond_eq_sum_signedStirlingFirst_mul_stirlingSecond, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show n + i + 1 = n + 1 + i by omega]
  ring

/-- Sharp explicit finite-sum formula
$$\mathbb{B}_{n,m}^{(-k)}(a) = \frac{a^k}{m!\, (m + a)^k} \sum_{l=0}^{\min(n + m, k)}
(l!)^2\, \mathcal{S}_k^l(a)\, \mathcal{R}_{n+1}^{l+1}(m)$$
over any characteristic-zero field `K` when $a \notin \{0, -1, -2, \dots\}$. -/
theorem mHurwitzPolyBernoulli_neg_natCast_eq_sum (k n m : ℕ) {a : K}
    (ha : ∀ j : ℕ, (j : K) + a ≠ 0) :
    mHurwitzPolyBernoulli (-(k : ℤ)) n m a =
      (a ^ k / ((m.factorial : K) * ((m : K) + a) ^ k)) *
        ∑ l ∈ Finset.range (min (n + m) k + 1),
          (l.factorial : K) ^ 2 * weightedStirlingSecond k l a *
            mStirlingSecond (K := K) (n + 1) (l + 1) m := by
  rw [mHurwitzPolyBernoulli_neg_natCast_eq_sum_range k n m ha]
  congr 1
  refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (Nat.min_le_right (n + m) k)))
    fun l hl hnot ↦ ?_).symm
  have hgt : (n + 1) + m < l + 1 := by
    simp only [Finset.mem_range, not_lt] at hl hnot
    omega
  rw [mStirlingSecond_eq_zero_of_gt hgt, mul_zero]

/-- At $m = 0$ and $a \ne 0$, the upper summation limit $\min(n, k)$ holds:
$\mathbb{B}_{n,0}^{(-k)}(a) = \sum_{l=0}^{\min(n, k)} (l!)^2\, \mathcal{S}_k^l(a)\,
\mathcal{R}_{n+1}^{l+1}(0)$. -/
theorem mHurwitzPolyBernoulli_neg_natCast_zero_right_eq_sum (k n : ℕ) {a : K} (ha : a ≠ 0) :
    mHurwitzPolyBernoulli (-(k : ℤ)) n 0 a =
      ∑ l ∈ Finset.range (min n k + 1),
        (l.factorial : K) ^ 2 * weightedStirlingSecond k l a *
          mStirlingSecond (K := K) (n + 1) (l + 1) 0 := by
  rw [mHurwitzPolyBernoulli_zero_right (-(k : ℤ)) n ha, hurwitzPolyBernoulli_neg_natCast_eq_sum]
  simp only [mStirlingSecond_zero_right]

end MHurwitzNegativeIndices

/-- Concrete counterexample over $\mathbb{Q}$ at $(n, m, k, a) = (1, 1, 2, 1)$ satisfying
$j + 1 \ne 0$ for all $j \in \mathbb{N}$: $\mathbb{B}_{1,1}^{(-2)}(1) = 7 / 2$, whereas truncating
the weighted-$m$-Stirling sum at $\min(1, 2) = 1$ yields $5 / 2 \ne 7 / 2$. -/
theorem mHurwitzPolyBernoulli_neg_natCast_min_discrepancy :
    (∀ j : ℕ, (j : ℚ) + (1 : ℚ) ≠ 0) ∧
    mHurwitzPolyBernoulli (-2) 1 1 (1 : ℚ) = 7 / 2 ∧
    ((1 : ℚ) ^ 2 / (((1 : ℕ).factorial : ℚ) * ((1 : ℚ) + 1) ^ 2)) *
        ∑ l ∈ Finset.range (min 1 2 + 1),
          (l.factorial : ℚ) ^ 2 * weightedStirlingSecond 2 l (1 : ℚ) *
            mStirlingSecond (K := ℚ) (1 + 1) (l + 1) 1 = 5 / 2 ∧
    mHurwitzPolyBernoulli (-2) 1 1 (1 : ℚ) ≠
      ((1 : ℚ) ^ 2 / (((1 : ℕ).factorial : ℚ) * ((1 : ℚ) + 1) ^ 2)) *
        ∑ l ∈ Finset.range (min 1 2 + 1),
          (l.factorial : ℚ) ^ 2 * weightedStirlingSecond 2 l (1 : ℚ) *
            mStirlingSecond (K := ℚ) (1 + 1) (l + 1) 1 := by
  have ha : ∀ j : ℕ, (j : ℚ) + (1 : ℚ) ≠ 0 := fun j ↦ by exact_mod_cast Nat.succ_ne_zero j
  have hs31 : Nat.stirlingSecond 3 1 = 1 := by decide
  have hs32 : Nat.stirlingSecond 3 2 = 3 := by decide
  have hs33 : Nat.stirlingSecond 3 3 = 1 := by decide
  have hlhs : mHurwitzPolyBernoulli (-2) 1 1 (1 : ℚ) = 7 / 2 := by
    have h := mHurwitzPolyBernoulli_neg_natCast_eq_sum 2 1 1 ha
    rw [show (-(2 : ℕ) : ℤ) = -2 from rfl, show min (1 + 1) 2 + 1 = 3 from rfl,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
    simp only [weightedStirlingSecond_one_eval, mStirlingSecond_one_right, hs31, hs32, hs33] at h
    norm_num at h
    exact h
  have hrhs : ((1 : ℚ) ^ 2 / (((1 : ℕ).factorial : ℚ) * ((1 : ℚ) + 1) ^ 2)) *
        ∑ l ∈ Finset.range (min 1 2 + 1),
          (l.factorial : ℚ) ^ 2 * weightedStirlingSecond 2 l (1 : ℚ) *
            mStirlingSecond (K := ℚ) (1 + 1) (l + 1) 1 = 5 / 2 := by
    rw [show min 1 2 + 1 = 2 from rfl, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [weightedStirlingSecond_one_eval, mStirlingSecond_one_right, hs31, hs32]
    norm_num
  refine ⟨ha, hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]
  norm_num

/-- Concrete counterexample over $\mathbb{C}$ at $(n, m, k, a) = (1, 1, 2, 1)$ satisfying
$j + 1 \ne 0$ for all $j \in \mathbb{N}$: $\mathbb{B}_{1,1}^{(-2)}(1) = 7 / 2$, whereas truncating
the weighted-$m$-Stirling sum at $\min(1, 2) = 1$ yields $5 / 2 \ne 7 / 2$. -/
theorem mHurwitzPolyBernoulli_neg_natCast_min_discrepancy_complex :
    (∀ j : ℕ, (j : ℂ) + (1 : ℂ) ≠ 0) ∧
    mHurwitzPolyBernoulli (-2) 1 1 (1 : ℂ) = 7 / 2 ∧
    ((1 : ℂ) ^ 2 / (((1 : ℕ).factorial : ℂ) * ((1 : ℂ) + 1) ^ 2)) *
        ∑ l ∈ Finset.range (min 1 2 + 1),
          (l.factorial : ℂ) ^ 2 * weightedStirlingSecond 2 l (1 : ℂ) *
            mStirlingSecond (K := ℂ) (1 + 1) (l + 1) 1 = 5 / 2 ∧
    mHurwitzPolyBernoulli (-2) 1 1 (1 : ℂ) ≠
      ((1 : ℂ) ^ 2 / (((1 : ℕ).factorial : ℂ) * ((1 : ℂ) + 1) ^ 2)) *
        ∑ l ∈ Finset.range (min 1 2 + 1),
          (l.factorial : ℂ) ^ 2 * weightedStirlingSecond 2 l (1 : ℂ) *
            mStirlingSecond (K := ℂ) (1 + 1) (l + 1) 1 := by
  obtain ⟨_, hq_lhs, hq_rhs, _⟩ := mHurwitzPolyBernoulli_neg_natCast_min_discrepancy
  have ha : ∀ j : ℕ, (j : ℂ) + (1 : ℂ) ≠ 0 := fun j ↦ by exact_mod_cast Nat.succ_ne_zero j
  have hlhs : mHurwitzPolyBernoulli (-2) 1 1 (1 : ℂ) = 7 / 2 := by
    have hm := map_mHurwitzPolyBernoulli (Rat.castHom ℂ) (-2) 1 1 (1 : ℚ)
    rw [hq_lhs] at hm
    simpa using hm.symm
  have hrhs : ((1 : ℂ) ^ 2 / (((1 : ℕ).factorial : ℂ) * ((1 : ℂ) + 1) ^ 2)) *
        ∑ l ∈ Finset.range (min 1 2 + 1),
          (l.factorial : ℂ) ^ 2 * weightedStirlingSecond 2 l (1 : ℂ) *
            mStirlingSecond (K := ℂ) (1 + 1) (l + 1) 1 = 5 / 2 := by
    have hm := congrArg (Rat.castHom ℂ) hq_rhs
    simpa only [map_mul, map_div₀, map_pow, map_add, map_one, map_natCast, map_sum,
      RingHom.map_weightedStirlingSecond, map_mStirlingSecond, map_ofNat] using hm
  refine ⟨ha, hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]
  norm_num

/-! ### Three-term recurrence and initial value at negative upper indices -/

section MHurwitzNegativeRecurrence

variable {K : Type*} [Field K] [CharZero K]

/-- Three-term recurrence relation
$$\mathbb{B}_{n+1,m}^{(-k)}(a) = \frac{(m + 1)(m + a + 1)^k}{(m + a)^k}
\mathbb{B}_{n,m+1}^{(-k)}(a) - m\, \mathbb{B}_{n,m}^{(-k)}(a)$$
over any characteristic-zero field `K` when $a \notin \{0, -1, -2, \dots\}$. -/
theorem mHurwitzPolyBernoulli_neg_natCast_succ_left (k n m : ℕ) {a : K}
    (ha : ∀ j : ℕ, (j : K) + a ≠ 0) :
    mHurwitzPolyBernoulli (-(k : ℤ)) (n + 1) m a =
      ((m + 1 : K) * ((m : K) + a + 1) ^ k / ((m : K) + a) ^ k) *
        mHurwitzPolyBernoulli (-(k : ℤ)) n (m + 1) a -
      (m : K) * mHurwitzPolyBernoulli (-(k : ℤ)) n m a := by
  rw [mHurwitzPolyBernoulli_succ_left (-(k : ℤ)) n m ha, div_zpow_neg_natCast, zpow_neg,
    zpow_natCast]
  ring

/-- Initial condition $\mathbb{B}_{0,m}^{(-k)}(a) = a^k$ at $n = 0$ over any characteristic-zero
field `K` whenever $m + a \ne 0$. -/
theorem mHurwitzPolyBernoulli_neg_natCast_zero_left_of_add_ne_zero (k m : ℕ) {a : K}
    (hma : (m : K) + a ≠ 0) :
    mHurwitzPolyBernoulli (-(k : ℤ)) 0 m a = a ^ k := by
  rw [mHurwitzPolyBernoulli_zero_left (-(k : ℤ)) m hma, one_div_zpow_neg_natCast]

/-- Initial condition $\mathbb{B}_{0,m}^{(-k)}(a) = a^k$ at $n = 0$ over any characteristic-zero
field `K` when $a \notin \{0, -1, -2, \dots\}$. -/
theorem mHurwitzPolyBernoulli_neg_natCast_zero_left (k m : ℕ) {a : K}
    (ha : ∀ j : ℕ, (j : K) + a ≠ 0) :
    mHurwitzPolyBernoulli (-(k : ℤ)) 0 m a = a ^ k :=
  mHurwitzPolyBernoulli_neg_natCast_zero_left_of_add_ne_zero k m (ha m)

end MHurwitzNegativeRecurrence

/-! ### Kaneko's poly-Bernoulli duality at $m = 0$ and $a = 1$ -/

section PolyBernoulliDuality

variable {K : Type*} [Field K]

/-- Symmetric Stirling-second sum representation
$\mathcal{HB}_n^{(-k)}(1) = \sum_{l=0}^{\min(n, k)} (l!)^2\, S(k + 1, l + 1)\, S(n + 1, l + 1)$
for poly-Bernoulli numbers $\mathcal{B}_n^{(-k)} = \mathcal{HB}_n^{(-k)}(1)$ with nonpositive
integer upper index over any field `K`. -/
theorem hurwitzPolyBernoulli_neg_natCast_one_eq_sum (k n : ℕ) :
    hurwitzPolyBernoulli (-(k : ℤ)) n (1 : K) =
      ∑ l ∈ Finset.range (min n k + 1),
        (l.factorial : K) ^ 2 * (Nat.stirlingSecond (k + 1) (l + 1) : K) *
          (Nat.stirlingSecond (n + 1) (l + 1) : K) := by
  rw [hurwitzPolyBernoulli_neg_natCast_eq_sum]
  simp only [weightedStirlingSecond_one_eval]

/-- Kaneko's duality identity $\mathcal{B}_n^{(-k)} = \mathcal{B}_k^{(-n)}$, expressed at $a = 1$
as $\mathcal{HB}_n^{(-k)}(1) = \mathcal{HB}_k^{(-n)}(1)$ over any field `K`. -/
theorem hurwitzPolyBernoulli_neg_natCast_one_symm (k n : ℕ) :
    hurwitzPolyBernoulli (-(k : ℤ)) n (1 : K) = hurwitzPolyBernoulli (-(n : ℤ)) k (1 : K) := by
  rw [hurwitzPolyBernoulli_neg_natCast_one_eq_sum, hurwitzPolyBernoulli_neg_natCast_one_eq_sum,
    Nat.min_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Specialization of $m$-Hurwitz-type poly-Bernoulli numbers at $m = 0$ and $a = 1$ to Kaneko's
duality $\mathbb{B}_{n,0}^{(-k)}(1) = \mathbb{B}_{k,0}^{(-n)}(1)$ over any field `K`. -/
theorem mHurwitzPolyBernoulli_neg_natCast_zero_right_one_symm (k n : ℕ) :
    mHurwitzPolyBernoulli (-(k : ℤ)) n 0 (1 : K) =
      mHurwitzPolyBernoulli (-(n : ℤ)) k 0 (1 : K) := by
  rw [mHurwitzPolyBernoulli_zero_right _ _ one_ne_zero,
    mHurwitzPolyBernoulli_zero_right _ _ one_ne_zero,
    hurwitzPolyBernoulli_neg_natCast_one_symm]

end PolyBernoulliDuality

/-- Concrete witness $\mathcal{HB}_1^{(-2)}(1) = 4$ and $\mathcal{HB}_2^{(-1)}(1) = 4$ for Kaneko's
poly-Bernoulli duality over $\mathbb{Q}$. -/
theorem hurwitzPolyBernoulli_neg_one_two_eq_four :
    hurwitzPolyBernoulli (-2) 1 (1 : ℚ) = 4 ∧ hurwitzPolyBernoulli (-1) 2 (1 : ℚ) = 4 := by
  have hs21 : Nat.stirlingSecond 2 1 = 1 := by decide
  have hs22 : Nat.stirlingSecond 2 2 = 1 := by decide
  have hs31 : Nat.stirlingSecond 3 1 = 1 := by decide
  have hs32 : Nat.stirlingSecond 3 2 = 3 := by decide
  have h12 : hurwitzPolyBernoulli (-2) 1 (1 : ℚ) = 4 := by
    have h := hurwitzPolyBernoulli_neg_natCast_one_eq_sum (K := ℚ) 2 1
    rw [show (-(2 : ℕ) : ℤ) = -2 from rfl, show min 1 2 + 1 = 2 from rfl,
      Finset.sum_range_succ, Finset.sum_range_one, hs31, hs21, hs32, hs22] at h
    norm_num at h
    exact h
  have h21 : hurwitzPolyBernoulli (-1) 2 (1 : ℚ) = 4 := by
    simpa using (hurwitzPolyBernoulli_neg_natCast_one_symm (K := ℚ) 1 2).trans h12
  exact ⟨h12, h21⟩

end Papers.arxiv_2310_02762
