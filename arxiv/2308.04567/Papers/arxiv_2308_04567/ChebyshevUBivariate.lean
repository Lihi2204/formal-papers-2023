module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunle Adegoke, Robert Frontczak, Taras Goy,
   "Binomial Fibonacci sums from Chebyshev polynomials", arXiv:2308.04567,
   https://arxiv.org/abs/2308.04567. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_04567.ChebyshevUSums

/-!
# Bivariate Girard--Waring Fibonacci and Lucas Sums from $U_{2n-1}(x)$

Formalization of Theorem 21 from the end of Section 3 of Adegoke,
Frontczak, and Goy (`arXiv:2308.04567`, lines 917--962), inside
`namespace Papers.arxiv_2308_04567`. (The complex radical `U_{2n-1}` evaluations of Lemma 6,
lines 890--914, are formalized in `ChebyshevULemma6.lean`.)

## Main declarations

* `Papers.arxiv_2308_04567.thm21_bivariate_fib_lucas`,
  `Papers.arxiv_2308_04567.thm21_bivariate_fib_fib`,
  `Papers.arxiv_2308_04567.thm21_bivariate_lucas_fib`,
  `Papers.arxiv_2308_04567.thm21_bivariate_lucas_lucas`:
  four-parameter bivariate Fibonacci and Lucas Girard--Waring identities (Theorem 21).

## Source correspondence

* Section 3 (end) of `main.tex` (lines 917--962), Theorem 21: `thm21_bivariate_fib_lucas`,
  `thm21_bivariate_fib_fib`, `thm21_bivariate_lucas_fib`, `thm21_bivariate_lucas_lucas`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_04567

open Polynomial Polynomial.Chebyshev

/-! ### Private Girard--Waring Binet identities -/

private lemma waring_chebU_binet_of_z {n : ℕ} {z y : ℂ} (hz : z ≠ 0) (hy : 4 * y = z + 2 + z⁻¹) :
    (z - z⁻¹) * ∑ k ∈ Finset.Icc 1 n, (-4 : ℂ) ^ k * ((k : ℂ) / ((n : ℂ) + (k : ℂ))) *
        ((n + k).choose (n - k) : ℂ) * y ^ k =
      (-1 : ℂ) ^ n * (2 * y) * (z ^ n - z⁻¹ ^ n) := by
  set w : ℂ := z ^ (1 / 2 : ℂ)
  set x : ℂ := (w + w⁻¹) / 2
  have hw : w ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hz)
  have hw2 : w ^ 2 = z := by
    rw [sq, ← Complex.cpow_add _ _ hz, add_halves, Complex.cpow_one]
  have hwi : w⁻¹ ^ 2 = z⁻¹ := by rw [← hw2, inv_pow]
  have hx2 : x ^ 2 = y := by
    have hww : w * w⁻¹ = 1 := mul_inv_cancel₀ hw
    simp only [x]
    linear_combination (1 / 4 : ℂ) * hw2 + (1 / 4 : ℂ) * hwi + (1 / 2 : ℂ) * hww -
      (1 / 4 : ℂ) * hy
  have hU := sub_inv_mul_chebU_eval_eq_zpow_sub_inv hw
    (by simp only [x]; ring : w + w⁻¹ = 2 * x) (2 * (n : ℤ))
  have h2n : 2 * (n : ℤ) = ((2 * n : ℕ) : ℤ) := by push_cast; ring
  rw [h2n, zpow_natCast, zpow_natCast, pow_mul w 2 n, pow_mul w⁻¹ 2 n, hw2, hwi, ← h2n] at hU
  have hsum : ∑ k ∈ Finset.Icc 1 n, (-4 : ℂ) ^ k * ((k : ℂ) / ((n : ℂ) + (k : ℂ))) *
        ((n + k).choose (n - k) : ℂ) * y ^ k =
      (-1 : ℂ) ^ n * x * (U ℂ (2 * n - 1 : ℤ)).eval x := by
    convert sum_neg_four_pow_mul_sq_chebU n x using 2 with k _
    rw [pow_mul, hx2]
  have hdiff : (w - w⁻¹) * (w + w⁻¹) = z - z⁻¹ := by linear_combination hw2 - hwi
  have hsum2 : (w + w⁻¹) ^ 2 = 4 * y := by
    have hx2' : ((w + w⁻¹) / 2) ^ 2 = y := hx2
    linear_combination 4 * hx2'
  rw [hsum, ← hdiff,
    show (w - w⁻¹) * (w + w⁻¹) * ((-1 : ℂ) ^ n * x * (U ℂ (2 * n - 1 : ℤ)).eval x) =
      (-1 : ℂ) ^ n * (w + w⁻¹) * x * ((w - w⁻¹) * (U ℂ (2 * n - 1 : ℤ)).eval x) by ring,
    hU]
  simp only [x]
  linear_combination ((1 / 2 : ℂ) * (-1 : ℂ) ^ n * (z ^ n - z⁻¹ ^ n)) * hsum2

private lemma waring_chebU_uv_zero {n : ℕ} (hn : 1 ≤ n) (u : ℂ) :
    ∑ k ∈ Finset.Icc 1 n, ((k : ℂ) / ((n : ℂ) + (k : ℂ))) *
        ((n + k).choose (n - k) : ℂ) * (u * 0) ^ (n - k) * (u - 0) ^ (2 * k) =
      (1 / 2 : ℂ) * u ^ (2 * n) := by
  have hsum : ∑ k ∈ Finset.Icc 1 n, ((k : ℂ) / ((n : ℂ) + (k : ℂ))) *
        ((n + k).choose (n - k) : ℂ) * (u * 0) ^ (n - k) * (u - 0) ^ (2 * k) =
      ((n : ℂ) / ((n : ℂ) + (n : ℂ))) * ((n + n).choose (n - n) : ℂ) *
        (u * 0) ^ (n - n) * (u - 0) ^ (2 * n) := by
    refine Finset.sum_eq_single n (fun k hk hkne ↦ ?_) (fun hnot ↦ ?_)
    · have hk_le : k ≤ n := (Finset.mem_Icc.mp hk).2
      rw [mul_zero, zero_pow (by omega : n - k ≠ 0)]; ring
    · exfalso; exact hnot (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)
  rw [hsum, Nat.sub_self, pow_zero, mul_one, Nat.choose_zero_right, Nat.cast_one, mul_one,
    sub_zero]
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn_ne]; ring

private lemma waring_chebU_uv_id {n : ℕ} (hn : 1 ≤ n) (u v : ℂ) :
    (u + v) * ∑ k ∈ Finset.Icc 1 n, ((k : ℂ) / ((n : ℂ) + (k : ℂ))) *
        ((n + k).choose (n - k) : ℂ) * (u * v) ^ (n - k) * (u - v) ^ (2 * k) =
      (1 / 2 : ℂ) * (u - v) * (u ^ (2 * n) - v ^ (2 * n)) := by
  by_cases hv : v = 0
  · subst hv
    rw [waring_chebU_uv_zero hn u, add_zero, sub_zero, zero_pow (by omega : 2 * n ≠ 0), sub_zero]
    ring
  · by_cases hu : u = 0
    · subst hu
      have hsymm : ∑ k ∈ Finset.Icc 1 n, ((k : ℂ) / ((n : ℂ) + (k : ℂ))) *
            ((n + k).choose (n - k) : ℂ) * (0 * v) ^ (n - k) * (0 - v) ^ (2 * k) =
          ∑ k ∈ Finset.Icc 1 n, ((k : ℂ) / ((n : ℂ) + (k : ℂ))) *
            ((n + k).choose (n - k) : ℂ) * (v * 0) ^ (n - k) * (v - 0) ^ (2 * k) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [zero_mul, mul_zero, zero_sub, sub_zero, neg_pow,
          Even.neg_one_pow ⟨k, two_mul k⟩, one_mul]
      rw [hsymm, waring_chebU_uv_zero hn v, zero_add, zero_sub,
        zero_pow (by omega : 2 * n ≠ 0), zero_sub]
      ring
    · by_cases huv : u = v
      · subst huv
        have hzero : ∀ k ∈ Finset.Icc 1 n, ((k : ℂ) / ((n : ℂ) + (k : ℂ))) *
            ((n + k).choose (n - k) : ℂ) * (u * u) ^ (n - k) * (u - u) ^ (2 * k) = 0 := by
          intro k hk
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          rw [sub_self, zero_pow (by omega : 2 * k ≠ 0), mul_zero]
        rw [Finset.sum_eq_zero hzero, mul_zero, sub_self, mul_zero, zero_mul]
      · set y : ℂ := -(u - v) ^ 2 / (4 * u * v)
        set z : ℂ := -(u / v)
        set S : ℂ := ∑ k ∈ Finset.Icc 1 n, (-4 : ℂ) ^ k * ((k : ℂ) / ((n : ℂ) + (k : ℂ))) *
          ((n + k).choose (n - k) : ℂ) * y ^ k
        set T : ℂ := ∑ k ∈ Finset.Icc 1 n, ((k : ℂ) / ((n : ℂ) + (k : ℂ))) *
          ((n + k).choose (n - k) : ℂ) * (u * v) ^ (n - k) * (u - v) ^ (2 * k)
        have hz : z ≠ 0 := neg_ne_zero.mpr (div_ne_zero hu hv)
        have hy : 4 * y = z + 2 + z⁻¹ := by simp only [y, z]; field_simp [hu, hv]; ring
        have hmul := congrArg (-(u * v) ^ (n + 1) * ·) (waring_chebU_binet_of_z (n := n) hz hy)
        have hz_eq : -(u * v) * (z - z⁻¹) = (u - v) * (u + v) := by
          simp only [z]; field_simp [hu, hv]; ring
        have hsum_eq : (u * v) ^ n * S = T := by
          simp only [S, T, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk_le : k ≤ n := (Finset.mem_Icc.mp hk).2
          have huv_pow : (u * v) ^ n = (u * v) ^ (n - k) * (u * v) ^ k := by
            rw [← pow_add, show (n - k) + k = n by omega]
          have hyk : (-4 : ℂ) ^ k * (u * v) ^ k * y ^ k = (u - v) ^ (2 * k) := by
            rw [← mul_pow, ← mul_pow, show (-4 : ℂ) * (u * v) * y = (u - v) ^ 2 by
              simp only [y]; field_simp [hu, hv], ← pow_mul]
          rw [huv_pow]; linear_combination (((k : ℂ) / ((n : ℂ) + (k : ℂ))) *
            ((n + k).choose (n - k) : ℂ) * (u * v) ^ (n - k)) * hyk
        have hlhs : -(u * v) ^ (n + 1) * ((z - z⁻¹) * S) = (u - v) * ((u + v) * T) := by
          rw [pow_succ', show -(u * v * (u * v) ^ n) * ((z - z⁻¹) * S) =
            (-(u * v) * (z - z⁻¹)) * ((u * v) ^ n * S) by ring, hz_eq, hsum_eq]; ring
        have hrhs : -(u * v) ^ (n + 1) * ((-1 : ℂ) ^ n * (2 * y) * (z ^ n - z⁻¹ ^ n)) =
            (u - v) * ((1 / 2 : ℂ) * (u - v) * (u ^ (2 * n) - v ^ (2 * n))) := by
          have hy_eq : -(u * v) * (2 * y) = (1 / 2 : ℂ) * (u - v) ^ 2 := by
            simp only [y]; field_simp [hu, hv]; ring
          have hzn_eq : (u * v) ^ n * ((-1 : ℂ) ^ n * (z ^ n - z⁻¹ ^ n)) =
              u ^ (2 * n) - v ^ (2 * n) := by
            have hzn : z ^ n = (-1 : ℂ) ^ n * (u ^ n / v ^ n) := by
              simp only [z]; rw [neg_eq_neg_one_mul, mul_pow, div_pow]
            have hzin : z⁻¹ ^ n = (-1 : ℂ) ^ n * (v ^ n / u ^ n) := by
              simp only [z]; rw [inv_neg, neg_eq_neg_one_mul, mul_pow, inv_div, div_pow]
            have h1n : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
              rw [← pow_add, ← two_mul, Even.neg_one_pow ⟨n, two_mul n⟩]
            have h2n : ∀ w : ℂ, w ^ (2 * n) = (w ^ n) ^ 2 := fun w ↦ by rw [mul_comm, pow_mul]
            rw [hzn, hzin, mul_pow, ← mul_sub,
              show u ^ n * v ^ n *
                  ((-1 : ℂ) ^ n * ((-1 : ℂ) ^ n * (u ^ n / v ^ n - v ^ n / u ^ n))) =
                ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) *
                  (u ^ n * v ^ n * (u ^ n / v ^ n - v ^ n / u ^ n)) by ring,
              h1n, one_mul, h2n u, h2n v]
            field_simp [pow_ne_zero n hu, pow_ne_zero n hv]
          rw [pow_succ',
            show -(u * v * (u * v) ^ n) * ((-1 : ℂ) ^ n * (2 * y) * (z ^ n - z⁻¹ ^ n)) =
              (-(u * v) * (2 * y)) * ((u * v) ^ n * ((-1 : ℂ) ^ n * (z ^ n - z⁻¹ ^ n))) by ring,
            hy_eq, hzn_eq]; ring
        rw [hlhs, hrhs] at hmul
        exact mul_left_cancel₀ (sub_ne_zero.mpr huv) hmul

/-! ### Private unified Theorem 21 root branch and Binet combination helpers -/

private noncomputable def binetNum (A B : ℂ) (n : ℕ) (p q : ℤ) (γ : ℂ) : ℂ :=
  B ^ (2 * n) * (B * γ ^ (p + q * (n : ℤ)) + A * γ ^ (q + p + q * (n : ℤ))) -
    A ^ (2 * n) * (B * γ ^ (p - q * (n : ℤ)) + A * γ ^ (q + p - q * (n : ℤ)))

private lemma thm21_branch {n : ℕ} (hn : 1 ≤ n) (p q : ℤ) (A B F γ : ℂ) (hγ : γ ≠ 0)
    (hγ_id : B * γ ^ q - (-1 : ℂ) ^ q * A = F * γ ^ (p + q)) :
    (B ^ 2 + A * B * (γ ^ q + (-1 : ℂ) ^ q * γ ^ (-q)) + (-1 : ℂ) ^ q * A ^ 2) *
      ∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ (q * ((n : ℤ) - (k : ℤ))) *
        ((k : ℂ) / ((n : ℂ) + (k : ℂ))) * ((n + k).choose (n - k) : ℂ) *
        A ^ (n - k) * B ^ (n - k) * F ^ (2 * k) * γ ^ ((2 * p + q) * (k : ℤ)) =
      (1 / 2 : ℂ) * F * binetNum A B n p q γ := by
  set S0 : ℂ := ∑ k ∈ Finset.Icc 1 n, ((k : ℂ) / ((n : ℂ) + (k : ℂ))) *
    ((n + k).choose (n - k) : ℂ) * ((B * γ ^ q) * ((-1 : ℂ) ^ q * A)) ^ (n - k) *
    (F * γ ^ (p + q)) ^ (2 * k)
  set S1 : ℂ := ∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ (q * ((n : ℤ) - (k : ℤ))) *
    ((k : ℂ) / ((n : ℂ) + (k : ℂ))) * ((n + k).choose (n - k) : ℂ) *
    A ^ (n - k) * B ^ (n - k) * F ^ (2 * k) * γ ^ ((2 * p + q) * (k : ℤ))
  have h := waring_chebU_uv_id hn (B * γ ^ q) ((-1 : ℂ) ^ q * A)
  rw [hγ_id] at h
  have hmul : γ ^ (-q * (n : ℤ)) * (B * γ ^ (-q) + A) * ((B * γ ^ q + (-1 : ℂ) ^ q * A) * S0) =
      γ ^ (-q * (n : ℤ)) * (B * γ ^ (-q) + A) * ((1 / 2 : ℂ) * (F * γ ^ (p + q)) *
        ((B * γ ^ q) ^ (2 * n) - ((-1 : ℂ) ^ q * A) ^ (2 * n))) :=
    congrArg (γ ^ (-q * (n : ℤ)) * (B * γ ^ (-q) + A) * ·) h
  have hden : (B * γ ^ (-q) + A) * (B * γ ^ q + (-1 : ℂ) ^ q * A) =
      B ^ 2 + A * B * (γ ^ q + (-1 : ℂ) ^ q * γ ^ (-q)) + (-1 : ℂ) ^ q * A ^ 2 := by
    have hgg : γ ^ (-q) * γ ^ q = 1 := by rw [← zpow_add₀ hγ, neg_add_cancel, zpow_zero]
    linear_combination B ^ 2 * hgg
  have hsum : γ ^ (-q * (n : ℤ)) * S0 = S1 := by
    simp only [S0, S1, Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := (Finset.mem_Icc.mp hk).2
    have h1q : ((-1 : ℂ) ^ q) ^ (n - k) = (-1 : ℂ) ^ (q * ((n : ℤ) - (k : ℤ))) := by
      rw [← zpow_natCast ((-1 : ℂ) ^ q) (n - k), ← zpow_mul, Nat.cast_sub hk_le]
    have hg_pow : γ ^ (-q * (n : ℤ)) * (γ ^ q) ^ (n - k) * (γ ^ (p + q)) ^ (2 * k) =
        γ ^ ((2 * p + q) * (k : ℤ)) := by
      rw [← zpow_natCast (γ ^ q) (n - k), ← zpow_natCast (γ ^ (p + q)) (2 * k),
        ← zpow_mul, ← zpow_mul, ← zpow_add₀ hγ, ← zpow_add₀ hγ, Nat.cast_sub hk_le]
      congr 1; push_cast; ring
    simp only [mul_pow]
    calc
      γ ^ (-q * (n : ℤ)) * (((k : ℂ) / ((n : ℂ) + (k : ℂ))) * ((n + k).choose (n - k) : ℂ) *
          (B ^ (n - k) * (γ ^ q) ^ (n - k) * (((-1 : ℂ) ^ q) ^ (n - k) * A ^ (n - k))) *
          (F ^ (2 * k) * (γ ^ (p + q)) ^ (2 * k)))
        = ((-1 : ℂ) ^ q) ^ (n - k) * ((k : ℂ) / ((n : ℂ) + (k : ℂ))) *
            ((n + k).choose (n - k) : ℂ) * A ^ (n - k) * B ^ (n - k) * F ^ (2 * k) *
            (γ ^ (-q * (n : ℤ)) * (γ ^ q) ^ (n - k) * (γ ^ (p + q)) ^ (2 * k)) := by ring
      _ = _ := by rw [h1q, hg_pow]
  have hrhs : γ ^ (-q * (n : ℤ)) * (B * γ ^ (-q) + A) *
      ((1 / 2 : ℂ) * (F * γ ^ (p + q)) * ((B * γ ^ q) ^ (2 * n) - ((-1 : ℂ) ^ q * A) ^ (2 * n))) =
      (1 / 2 : ℂ) * F * binetNum A B n p q γ := by
    have h1q : ((-1 : ℂ) ^ q) ^ (2 * n) = 1 := by
      rw [← zpow_natCast ((-1 : ℂ) ^ q) (2 * n), ← zpow_mul]
      exact neg_one_zpow_even ⟨q * (n : ℤ), by push_cast; ring⟩
    have hg1 : γ ^ (-q * (n : ℤ)) * γ ^ (-q) * γ ^ (p + q) * (γ ^ q) ^ (2 * n) =
        γ ^ (p + q * (n : ℤ)) := by
      rw [← zpow_natCast (γ ^ q) (2 * n), ← zpow_mul, ← zpow_add₀ hγ,
        ← zpow_add₀ hγ, ← zpow_add₀ hγ]
      congr 1; push_cast; ring
    have hg2 : γ ^ (-q * (n : ℤ)) * γ ^ (p + q) * (γ ^ q) ^ (2 * n) =
        γ ^ (q + p + q * (n : ℤ)) := by
      rw [← zpow_natCast (γ ^ q) (2 * n), ← zpow_mul, ← zpow_add₀ hγ, ← zpow_add₀ hγ]
      congr 1; push_cast; ring
    have hg3 : γ ^ (-q * (n : ℤ)) * γ ^ (-q) * γ ^ (p + q) = γ ^ (p - q * (n : ℤ)) := by
      rw [← zpow_add₀ hγ, ← zpow_add₀ hγ]; congr 1; ring
    have hg4 : γ ^ (-q * (n : ℤ)) * γ ^ (p + q) = γ ^ (q + p - q * (n : ℤ)) := by
      rw [← zpow_add₀ hγ]; congr 1; ring
    simp only [mul_pow, h1q, one_mul, binetNum]
    calc
      γ ^ (-q * (n : ℤ)) * (B * γ ^ (-q) + A) *
          ((1 / 2 : ℂ) * (F * γ ^ (p + q)) * (B ^ (2 * n) * (γ ^ q) ^ (2 * n) - A ^ (2 * n)))
        = (1 / 2 : ℂ) * F *
            (B ^ (2 * n) * (B * (γ ^ (-q * (n : ℤ)) * γ ^ (-q) * γ ^ (p + q) * (γ ^ q) ^ (2 * n)) +
                A * (γ ^ (-q * (n : ℤ)) * γ ^ (p + q) * (γ ^ q) ^ (2 * n))) -
              A ^ (2 * n) * (B * (γ ^ (-q * (n : ℤ)) * γ ^ (-q) * γ ^ (p + q)) +
                A * (γ ^ (-q * (n : ℤ)) * γ ^ (p + q)))) := by ring
      _ = _ := by rw [hg1, hg2, hg3, hg4]
  change (B ^ 2 + A * B * (γ ^ q + (-1 : ℂ) ^ q * γ ^ (-q)) + (-1 : ℂ) ^ q * A ^ 2) * S1 = _
  rw [← hden, ← hsum,
    show (B * γ ^ (-q) + A) * (B * γ ^ q + (-1 : ℂ) ^ q * A) * (γ ^ (-q * (n : ℤ)) * S0) =
      γ ^ (-q * (n : ℤ)) * (B * γ ^ (-q) + A) * ((B * γ ^ q + (-1 : ℂ) ^ q * A) * S0) by ring,
    hmul, hrhs]

private lemma complex_binet_zpow_id (s : ℂ) {γ δ : ℂ} (hγ : γ ≠ 0) (hδ : δ ≠ 0)
    (hγδ : γ * δ = -1) (p q : ℤ) :
    (γ ^ (p + q) + s * δ ^ (p + q)) * γ ^ q - (-1 : ℂ) ^ q * (γ ^ p + s * δ ^ p) =
      (γ ^ q - δ ^ q) * γ ^ (p + q) := by
  have h1 : γ ^ q * δ ^ q = (-1 : ℂ) ^ q := by rw [← mul_zpow, hγδ]
  rw [zpow_add₀ hγ, zpow_add₀ hδ]
  linear_combination (γ ^ p + s * δ ^ p) * h1

private lemma complex_fib_zpow_id {γ δ : ℂ} (ε : ℂ) (hγ : γ ≠ 0) (hδ : δ ≠ 0)
    (hγδ : γ * δ = -1) (hF : ∀ m : ℤ, (Int.fib m : ℂ) = ε * (γ ^ m - δ ^ m) / (√5 : ℂ))
    (p q : ℤ) :
    (Int.fib (p + q) : ℂ) * γ ^ q - (-1 : ℂ) ^ q * (Int.fib p : ℂ) =
      (Int.fib q : ℂ) * γ ^ (p + q) := by
  have hs5 : (√5 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (√5 : ℝ) ≠ 0)
  have h := complex_binet_zpow_id (-1) hγ hδ hγδ p q
  rw [hF (p + q), hF p, hF q]; field_simp [hs5]; linear_combination ε * h

private lemma complex_lucas_zpow_id {γ δ : ℂ} (ε : ℂ) (hε : ε ^ 2 = 1) (hγ : γ ≠ 0) (hδ : δ ≠ 0)
    (hγδ : γ * δ = -1) (hL : ∀ m : ℤ, (Int.lucas m : ℂ) = γ ^ m + δ ^ m)
    (hF : ∀ m : ℤ, (Int.fib m : ℂ) = ε * (γ ^ m - δ ^ m) / (√5 : ℂ)) (p q : ℤ) :
    (Int.lucas (p + q) : ℂ) * γ ^ q - (-1 : ℂ) ^ q * (Int.lucas p : ℂ) =
      ε * (√5 : ℂ) * (Int.fib q : ℂ) * γ ^ (p + q) := by
  have hs5 : (√5 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (√5 : ℝ) ≠ 0)
  have h := complex_binet_zpow_id 1 hγ hδ hγδ p q
  rw [hL (p + q), hL p, hF q]; field_simp [hs5]
  linear_combination h + (γ ^ (p + q) * δ ^ q - γ ^ (p + q) * γ ^ q) * hε

private lemma complexAlpha_quad_lucas (q : ℤ) :
    complexAlpha ^ q + (-1 : ℂ) ^ q * complexAlpha ^ (-q) = (Int.lucas q : ℂ) := by
  have h1q : (-1 : ℂ) ^ q * (-1 : ℂ) ^ q = 1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), ← two_mul]
    exact neg_one_zpow_even ⟨q, two_mul q⟩
  rw [complexAlpha_zpow_neg, ← mul_assoc, h1q, one_mul]
  simpa [complexAlpha_def, complexBeta_def] using (complex_lucas_eq q).symm

private lemma complexBeta_quad_lucas (q : ℤ) :
    complexBeta ^ q + (-1 : ℂ) ^ q * complexBeta ^ (-q) = (Int.lucas q : ℂ) := by
  have h1q : (-1 : ℂ) ^ q * (-1 : ℂ) ^ q = 1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), ← two_mul]
    exact neg_one_zpow_even ⟨q, two_mul q⟩
  rw [complexBeta_zpow_neg, ← mul_assoc, h1q, one_mul, add_comm]
  simpa [complexAlpha_def, complexBeta_def] using (complex_lucas_eq q).symm

private lemma sum_weighted_lucas_of_branch {n : ℕ} (p q t : ℤ) (D cA cB : ℂ) (W : ℕ → ℂ)
    (NA NB : ℂ)
    (hA : D * ∑ k ∈ Finset.Icc 1 n, W k * complexAlpha ^ ((2 * p + q) * (k : ℤ)) = cA * NA)
    (hB : D * ∑ k ∈ Finset.Icc 1 n, W k * complexBeta ^ ((2 * p + q) * (k : ℤ)) = cB * NB) :
    D * ∑ k ∈ Finset.Icc 1 n, W k * (Int.lucas ((2 * p + q) * (k : ℤ) + t) : ℂ) =
      cA * (complexAlpha ^ t * NA) + cB * (complexBeta ^ t * NB) := by
  have hsum := congrArg₂ (· + ·) (congrArg (complexAlpha ^ t * ·) hA)
    (congrArg (complexBeta ^ t * ·) hB)
  have hlhs : complexAlpha ^ t *
        (D * ∑ k ∈ Finset.Icc 1 n, W k * complexAlpha ^ ((2 * p + q) * (k : ℤ))) +
      complexBeta ^ t *
        (D * ∑ k ∈ Finset.Icc 1 n, W k * complexBeta ^ ((2 * p + q) * (k : ℤ))) =
      D * ∑ k ∈ Finset.Icc 1 n, W k * (Int.lucas ((2 * p + q) * (k : ℤ) + t) : ℂ) := by
    rw [mul_left_comm (complexAlpha ^ t) D, mul_left_comm (complexBeta ^ t) D, ← mul_add,
      mul_comm (complexAlpha ^ t), mul_comm (complexBeta ^ t),
      Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hL : complexAlpha ^ ((2 * p + q) * (k : ℤ)) * complexAlpha ^ t +
        complexBeta ^ ((2 * p + q) * (k : ℤ)) * complexBeta ^ t =
        (Int.lucas ((2 * p + q) * (k : ℤ) + t) : ℂ) := by
      rw [← zpow_add₀ complexAlpha_ne_zero, ← zpow_add₀ complexBeta_ne_zero]
      simpa [complexAlpha_def, complexBeta_def] using
        (complex_lucas_eq ((2 * p + q) * (k : ℤ) + t)).symm
    linear_combination W k * hL
  rw [hlhs] at hsum; rw [hsum]; ring

private lemma sum_weighted_fib_of_branch {n : ℕ} (p q t : ℤ) (D cA cB : ℂ) (W : ℕ → ℂ)
    (NA NB : ℂ)
    (hA : D * ∑ k ∈ Finset.Icc 1 n, W k * complexAlpha ^ ((2 * p + q) * (k : ℤ)) = cA * NA)
    (hB : D * ∑ k ∈ Finset.Icc 1 n, W k * complexBeta ^ ((2 * p + q) * (k : ℤ)) = cB * NB) :
    D * ∑ k ∈ Finset.Icc 1 n, W k * (Int.fib ((2 * p + q) * (k : ℤ) + t) : ℂ) =
      (cA * (complexAlpha ^ t * NA) - cB * (complexBeta ^ t * NB)) / (√5 : ℂ) := by
  have hsub := congrArg (· / (√5 : ℂ)) (congrArg₂ (· - ·)
    (congrArg (complexAlpha ^ t * ·) hA) (congrArg (complexBeta ^ t * ·) hB))
  have hlhs : (complexAlpha ^ t *
        (D * ∑ k ∈ Finset.Icc 1 n, W k * complexAlpha ^ ((2 * p + q) * (k : ℤ))) -
      complexBeta ^ t *
        (D * ∑ k ∈ Finset.Icc 1 n, W k * complexBeta ^ ((2 * p + q) * (k : ℤ)))) / (√5 : ℂ) =
      D * ∑ k ∈ Finset.Icc 1 n, W k * (Int.fib ((2 * p + q) * (k : ℤ) + t) : ℂ) := by
    rw [mul_left_comm (complexAlpha ^ t) D, mul_left_comm (complexBeta ^ t) D, ← mul_sub,
      mul_div_assoc, mul_comm (complexAlpha ^ t), mul_comm (complexBeta ^ t),
      Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, div_eq_mul_inv, Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hF : (complexAlpha ^ ((2 * p + q) * (k : ℤ)) * complexAlpha ^ t -
        complexBeta ^ ((2 * p + q) * (k : ℤ)) * complexBeta ^ t) / (√5 : ℂ) =
        (Int.fib ((2 * p + q) * (k : ℤ) + t) : ℂ) := by
      rw [← zpow_add₀ complexAlpha_ne_zero, ← zpow_add₀ complexBeta_ne_zero]
      simpa [complexAlpha_def, complexBeta_def] using
        (complex_fib_eq ((2 * p + q) * (k : ℤ) + t)).symm
    rw [← div_eq_mul_inv, ← hF]; ring
  rw [hlhs] at hsub; rw [hsub]; ring

private lemma binetNum_lincomb (A B c1 c2 : ℂ) (n : ℕ) (p q t : ℤ)
    (g : ℤ → ℂ) (hg : ∀ m : ℤ, c1 * complexAlpha ^ (t + m) + c2 * complexBeta ^ (t + m) = g m) :
    c1 * (complexAlpha ^ t * binetNum A B n p q complexAlpha) +
      c2 * (complexBeta ^ t * binetNum A B n p q complexBeta) =
      B ^ (2 * n) * (B * g (p + q * n) + A * g (q + p + q * n)) -
        A ^ (2 * n) * (B * g (p - q * n) + A * g (q + p - q * n)) := by
  have hterm : ∀ m : ℤ, c1 * (complexAlpha ^ t * complexAlpha ^ m) +
      c2 * (complexBeta ^ t * complexBeta ^ m) = g m := fun m ↦ by
    rw [← zpow_add₀ complexAlpha_ne_zero, ← zpow_add₀ complexBeta_ne_zero]; exact hg m
  simp only [binetNum]
  rw [show c1 * (complexAlpha ^ t * (B ^ (2 * n) * (B * complexAlpha ^ (p + q * (n : ℤ)) +
          A * complexAlpha ^ (q + p + q * (n : ℤ))) -
        A ^ (2 * n) * (B * complexAlpha ^ (p - q * (n : ℤ)) +
          A * complexAlpha ^ (q + p - q * (n : ℤ))))) +
      c2 * (complexBeta ^ t * (B ^ (2 * n) * (B * complexBeta ^ (p + q * (n : ℤ)) +
          A * complexBeta ^ (q + p + q * (n : ℤ))) -
        A ^ (2 * n) * (B * complexBeta ^ (p - q * (n : ℤ)) +
          A * complexBeta ^ (q + p - q * (n : ℤ))))) =
    B ^ (2 * n) * (B * (c1 * (complexAlpha ^ t * complexAlpha ^ (p + q * (n : ℤ))) +
          c2 * (complexBeta ^ t * complexBeta ^ (p + q * (n : ℤ)))) +
        A * (c1 * (complexAlpha ^ t * complexAlpha ^ (q + p + q * (n : ℤ))) +
          c2 * (complexBeta ^ t * complexBeta ^ (q + p + q * (n : ℤ))))) -
      A ^ (2 * n) * (B * (c1 * (complexAlpha ^ t * complexAlpha ^ (p - q * (n : ℤ))) +
          c2 * (complexBeta ^ t * complexBeta ^ (p - q * (n : ℤ)))) +
        A * (c1 * (complexAlpha ^ t * complexAlpha ^ (q + p - q * (n : ℤ))) +
          c2 * (complexBeta ^ t * complexBeta ^ (q + p - q * (n : ℤ))))) by ring,
    hterm, hterm, hterm, hterm]

private lemma alpha_t_binetNum_add_beta_t (A B : ℂ) (n : ℕ) (p q t : ℤ) :
    complexAlpha ^ t * binetNum A B n p q complexAlpha +
      complexBeta ^ t * binetNum A B n p q complexBeta =
      B ^ (2 * n) * (B * (Int.lucas (p + t + q * n) : ℂ) +
          A * (Int.lucas (q + p + t + q * n) : ℂ)) -
        A ^ (2 * n) * (B * (Int.lucas (p + t - q * n) : ℂ) +
          A * (Int.lucas (q + p + t - q * n) : ℂ)) := by
  have h := binetNum_lincomb A B 1 1 n p q t (fun m ↦ (Int.lucas (t + m) : ℂ)) (fun m ↦ by
    simpa [complexAlpha_def, complexBeta_def] using (complex_lucas_eq (t + m)).symm)
  simpa only [one_mul, show t + (p + q * n) = p + t + q * n by ring,
    show t + (q + p + q * n) = q + p + t + q * n by ring,
    show t + (p - q * n) = p + t - q * n by ring,
    show t + (q + p - q * n) = q + p + t - q * n by ring] using h

private lemma alpha_t_binetNum_sub_beta_t_div_sqrt5 (A B : ℂ) (n : ℕ) (p q t : ℤ) :
    (complexAlpha ^ t * binetNum A B n p q complexAlpha -
        complexBeta ^ t * binetNum A B n p q complexBeta) / (√5 : ℂ) =
      B ^ (2 * n) * (B * (Int.fib (p + t + q * n) : ℂ) +
          A * (Int.fib (q + p + t + q * n) : ℂ)) -
        A ^ (2 * n) * (B * (Int.fib (p + t - q * n) : ℂ) +
          A * (Int.fib (p + q + t - q * n) : ℂ)) := by
  have h := binetNum_lincomb A B (√5 : ℂ)⁻¹ (-(√5 : ℂ)⁻¹) n p q t
    (fun m ↦ (Int.fib (t + m) : ℂ)) (fun m ↦ by
      rw [neg_mul, ← sub_eq_add_neg, ← mul_sub, mul_comm, ← div_eq_mul_inv]
      simpa [complexAlpha_def, complexBeta_def] using (complex_fib_eq (t + m)).symm)
  rw [div_eq_mul_inv, mul_comm _ (√5 : ℂ)⁻¹, mul_sub, sub_eq_add_neg, ← neg_mul (√5 : ℂ)⁻¹]
  simpa only [show t + (p + q * n) = p + t + q * n by ring,
    show t + (q + p + q * n) = q + p + t + q * n by ring,
    show t + (p - q * n) = p + t - q * n by ring,
    show t + (q + p - q * n) = p + q + t - q * n by ring] using h

private lemma thm21_fib_complex_sums {n : ℕ} (hn : 1 ≤ n) (p q t : ℤ) :
    ((Int.fib (p + q) : ℂ) ^ 2 +
        (Int.fib p : ℂ) * (Int.fib (p + q) : ℂ) * (Int.lucas q : ℂ) +
        (-1 : ℂ) ^ q * (Int.fib p : ℂ) ^ 2) *
      ∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ (q * ((n : ℤ) - (k : ℤ))) *
        ((k : ℂ) / ((n : ℂ) + (k : ℂ))) * ((n + k).choose (n - k) : ℂ) *
        (Int.fib p : ℂ) ^ (n - k) * (Int.fib (p + q) : ℂ) ^ (n - k) *
        (Int.fib q : ℂ) ^ (2 * k) * (Int.lucas ((2 * p + q) * (k : ℤ) + t) : ℂ) =
      (1 / 2 : ℂ) * (Int.fib q : ℂ) *
        ((Int.fib (p + q) : ℂ) ^ (2 * n) *
            ((Int.fib (p + q) : ℂ) * (Int.lucas (p + t + q * n) : ℂ) +
              (Int.fib p : ℂ) * (Int.lucas (q + p + t + q * n) : ℂ)) -
          (Int.fib p : ℂ) ^ (2 * n) *
            ((Int.fib (p + q) : ℂ) * (Int.lucas (p + t - q * n) : ℂ) +
              (Int.fib p : ℂ) * (Int.lucas (q + p + t - q * n) : ℂ))) ∧
    ((Int.fib (p + q) : ℂ) ^ 2 +
        (Int.fib p : ℂ) * (Int.fib (p + q) : ℂ) * (Int.lucas q : ℂ) +
        (-1 : ℂ) ^ q * (Int.fib p : ℂ) ^ 2) *
      ∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ (q * ((n : ℤ) - (k : ℤ))) *
        ((k : ℂ) / ((n : ℂ) + (k : ℂ))) * ((n + k).choose (n - k) : ℂ) *
        (Int.fib p : ℂ) ^ (n - k) * (Int.fib (p + q) : ℂ) ^ (n - k) *
        (Int.fib q : ℂ) ^ (2 * k) * (Int.fib ((2 * p + q) * (k : ℤ) + t) : ℂ) =
      (1 / 2 : ℂ) * (Int.fib q : ℂ) *
        ((Int.fib (p + q) : ℂ) ^ (2 * n) *
            ((Int.fib (p + q) : ℂ) * (Int.fib (p + t + q * n) : ℂ) +
              (Int.fib p : ℂ) * (Int.fib (q + p + t + q * n) : ℂ)) -
          (Int.fib p : ℂ) ^ (2 * n) *
            ((Int.fib (p + q) : ℂ) * (Int.fib (p + t - q * n) : ℂ) +
              (Int.fib p : ℂ) * (Int.fib (p + q + t - q * n) : ℂ))) := by
  have hF_a : ∀ m : ℤ, (Int.fib m : ℂ) =
      1 * (complexAlpha ^ m - complexBeta ^ m) / (√5 : ℂ) := fun m ↦ by
    simpa [complexAlpha_def, complexBeta_def] using complex_fib_eq m
  have hF_b : ∀ m : ℤ, (Int.fib m : ℂ) =
      (-1) * (complexBeta ^ m - complexAlpha ^ m) / (√5 : ℂ) := fun m ↦ by
    rw [hF_a m]; ring
  have hA := thm21_branch hn p q (Int.fib p : ℂ) (Int.fib (p + q) : ℂ) (Int.fib q : ℂ)
    complexAlpha complexAlpha_ne_zero (complex_fib_zpow_id 1 complexAlpha_ne_zero
      complexBeta_ne_zero complexAlpha_mul_complexBeta hF_a p q)
  have hB := thm21_branch hn p q (Int.fib p : ℂ) (Int.fib (p + q) : ℂ) (Int.fib q : ℂ)
    complexBeta complexBeta_ne_zero (complex_fib_zpow_id (-1) complexBeta_ne_zero
      complexAlpha_ne_zero (by rw [mul_comm, complexAlpha_mul_complexBeta]) hF_b p q)
  rw [complexAlpha_quad_lucas] at hA; rw [complexBeta_quad_lucas] at hB
  refine ⟨?_, ?_⟩
  · have hsum := sum_weighted_lucas_of_branch p q t _ _ _ _ _ _ hA hB
    rw [hsum, ← mul_add, alpha_t_binetNum_add_beta_t]
  · have hsub := sum_weighted_fib_of_branch p q t _ _ _ _ _ _ hA hB
    rw [hsub, ← mul_sub, mul_div_assoc, alpha_t_binetNum_sub_beta_t_div_sqrt5]

private lemma thm21_lucas_complex_sums {n : ℕ} (hn : 1 ≤ n) (p q t : ℤ) :
    ((Int.lucas (p + q) : ℂ) ^ 2 +
        (Int.lucas p : ℂ) * (Int.lucas (p + q) : ℂ) * (Int.lucas q : ℂ) +
        (-1 : ℂ) ^ q * (Int.lucas p : ℂ) ^ 2) *
      ∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ (q * ((n : ℤ) - (k : ℤ))) *
        ((k : ℂ) / ((n : ℂ) + (k : ℂ))) * ((n + k).choose (n - k) : ℂ) *
        (Int.lucas p : ℂ) ^ (n - k) * (Int.lucas (p + q) : ℂ) ^ (n - k) *
        (Int.fib q : ℂ) ^ (2 * k) * (5 : ℂ) ^ k * (Int.fib ((2 * p + q) * (k : ℤ) + t) : ℂ) =
      (1 / 2 : ℂ) * (Int.fib q : ℂ) *
        ((Int.lucas (p + q) : ℂ) ^ (2 * n) *
            ((Int.lucas (p + q) : ℂ) * (Int.lucas (p + t + q * n) : ℂ) +
              (Int.lucas p : ℂ) * (Int.lucas (q + p + t + q * n) : ℂ)) -
          (Int.lucas p : ℂ) ^ (2 * n) *
            ((Int.lucas (p + q) : ℂ) * (Int.lucas (p + t - q * n) : ℂ) +
              (Int.lucas p : ℂ) * (Int.lucas (p + q + t - q * n) : ℂ))) ∧
    ((Int.lucas (p + q) : ℂ) ^ 2 +
        (Int.lucas p : ℂ) * (Int.lucas (p + q) : ℂ) * (Int.lucas q : ℂ) +
        (-1 : ℂ) ^ q * (Int.lucas p : ℂ) ^ 2) *
      ∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ (q * ((n : ℤ) - (k : ℤ))) *
        ((k : ℂ) / ((n : ℂ) + (k : ℂ))) * ((n + k).choose (n - k) : ℂ) *
        (Int.lucas p : ℂ) ^ (n - k) * (Int.lucas (p + q) : ℂ) ^ (n - k) *
        (Int.fib q : ℂ) ^ (2 * k) * (5 : ℂ) ^ k * (Int.lucas ((2 * p + q) * (k : ℤ) + t) : ℂ) =
      (5 / 2 : ℂ) * (Int.fib q : ℂ) *
        ((Int.lucas (p + q) : ℂ) ^ (2 * n) *
            ((Int.lucas (p + q) : ℂ) * (Int.fib (q * n + p + t) : ℂ) +
              (Int.lucas p : ℂ) * (Int.fib (q + p + t + q * n) : ℂ)) -
          (Int.lucas p : ℂ) ^ (2 * n) *
            ((Int.lucas (p + q) : ℂ) * (Int.fib (p + t - q * n) : ℂ) +
              (Int.lucas p : ℂ) * (Int.fib (p + q + t - q * n) : ℂ))) := by
  have hs5 : (√5 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (√5 : ℝ) ≠ 0)
  have hsq5 : (√5 : ℂ) ^ 2 = 5 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hL_a : ∀ m : ℤ, (Int.lucas m : ℂ) = complexAlpha ^ m + complexBeta ^ m := fun m ↦ by
    simpa [complexAlpha_def, complexBeta_def] using complex_lucas_eq m
  have hL_b : ∀ m : ℤ, (Int.lucas m : ℂ) = complexBeta ^ m + complexAlpha ^ m := fun m ↦ by
    rw [hL_a m, add_comm]
  have hF_a : ∀ m : ℤ, (Int.fib m : ℂ) =
      1 * (complexAlpha ^ m - complexBeta ^ m) / (√5 : ℂ) := fun m ↦ by
    simpa [complexAlpha_def, complexBeta_def] using complex_fib_eq m
  have hF_b : ∀ m : ℤ, (Int.fib m : ℂ) =
      (-1) * (complexBeta ^ m - complexAlpha ^ m) / (√5 : ℂ) := fun m ↦ by
    rw [hF_a m]; ring
  set D : ℂ := (Int.lucas (p + q) : ℂ) ^ 2 +
    (Int.lucas p : ℂ) * (Int.lucas (p + q) : ℂ) * (Int.lucas q : ℂ) +
    (-1 : ℂ) ^ q * (Int.lucas p : ℂ) ^ 2
  set W : ℕ → ℂ := fun k ↦ (-1 : ℂ) ^ (q * ((n : ℤ) - (k : ℤ))) *
    ((k : ℂ) / ((n : ℂ) + (k : ℂ))) * ((n + k).choose (n - k) : ℂ) *
    (Int.lucas p : ℂ) ^ (n - k) * (Int.lucas (p + q) : ℂ) ^ (n - k) *
    (Int.fib q : ℂ) ^ (2 * k) * (5 : ℂ) ^ k
  set NA : ℂ := binetNum (Int.lucas p : ℂ) (Int.lucas (p + q) : ℂ) n p q complexAlpha
  set NB : ℂ := binetNum (Int.lucas p : ℂ) (Int.lucas (p + q) : ℂ) n p q complexBeta
  have hF2k : ∀ (ε : ℂ) (k : ℕ), ε ^ 2 = 1 →
      (ε * (√5 : ℂ) * (Int.fib q : ℂ)) ^ (2 * k) = (Int.fib q : ℂ) ^ (2 * k) * (5 : ℂ) ^ k :=
    fun ε k hε ↦ by
      rw [mul_pow, mul_pow, pow_mul ε 2 k, hε, one_pow, one_mul, pow_mul (√5 : ℂ) 2 k, hsq5]
      ring
  have hA := thm21_branch hn p q (Int.lucas p : ℂ) (Int.lucas (p + q) : ℂ)
    (1 * (√5 : ℂ) * (Int.fib q : ℂ)) complexAlpha complexAlpha_ne_zero
    (complex_lucas_zpow_id 1 (by norm_num) complexAlpha_ne_zero complexBeta_ne_zero
      complexAlpha_mul_complexBeta hL_a hF_a p q)
  have hB := thm21_branch hn p q (Int.lucas p : ℂ) (Int.lucas (p + q) : ℂ)
    ((-1) * (√5 : ℂ) * (Int.fib q : ℂ)) complexBeta complexBeta_ne_zero
    (complex_lucas_zpow_id (-1) (by norm_num) complexBeta_ne_zero complexAlpha_ne_zero
      (by rw [mul_comm, complexAlpha_mul_complexBeta]) hL_b hF_b p q)
  rw [complexAlpha_quad_lucas] at hA; rw [complexBeta_quad_lucas] at hB
  have hA' : D * ∑ k ∈ Finset.Icc 1 n, W k * complexAlpha ^ ((2 * p + q) * (k : ℤ)) =
      ((1 / 2 : ℂ) * (√5 : ℂ) * (Int.fib q : ℂ)) * NA := by
    have hsum : ∑ k ∈ Finset.Icc 1 n, W k * complexAlpha ^ ((2 * p + q) * (k : ℤ)) =
        ∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ (q * ((n : ℤ) - (k : ℤ))) *
          ((k : ℂ) / ((n : ℂ) + (k : ℂ))) * ((n + k).choose (n - k) : ℂ) *
          (Int.lucas p : ℂ) ^ (n - k) * (Int.lucas (p + q) : ℂ) ^ (n - k) *
          (1 * (√5 : ℂ) * (Int.fib q : ℂ)) ^ (2 * k) * complexAlpha ^ ((2 * p + q) * (k : ℤ)) :=
      Finset.sum_congr rfl fun k _ ↦ by dsimp only [W]; rw [hF2k 1 k (by norm_num)]; ring
    change D * _ = _; rw [hsum, hA]; ring
  have hB' : D * ∑ k ∈ Finset.Icc 1 n, W k * complexBeta ^ ((2 * p + q) * (k : ℤ)) =
      (-(1 / 2 : ℂ) * (√5 : ℂ) * (Int.fib q : ℂ)) * NB := by
    have hsum : ∑ k ∈ Finset.Icc 1 n, W k * complexBeta ^ ((2 * p + q) * (k : ℤ)) =
        ∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ (q * ((n : ℤ) - (k : ℤ))) *
          ((k : ℂ) / ((n : ℂ) + (k : ℂ))) * ((n + k).choose (n - k) : ℂ) *
          (Int.lucas p : ℂ) ^ (n - k) * (Int.lucas (p + q) : ℂ) ^ (n - k) *
          ((-1) * (√5 : ℂ) * (Int.fib q : ℂ)) ^ (2 * k) * complexBeta ^ ((2 * p + q) * (k : ℤ)) :=
      Finset.sum_congr rfl fun k _ ↦ by dsimp only [W]; rw [hF2k (-1) k (by norm_num)]; ring
    change D * _ = _; rw [hsum, hB]; ring
  refine ⟨?_, ?_⟩
  · have hsub := sum_weighted_fib_of_branch p q t D _ _ W NA NB hA' hB'
    have hadd := alpha_t_binetNum_add_beta_t (Int.lucas p : ℂ) (Int.lucas (p + q) : ℂ) n p q t
    rw [show q + p + t - q * n = p + q + t - q * n by ring] at hadd
    have hrhs_eq : (((1 / 2 : ℂ) * (√5 : ℂ) * (Int.fib q : ℂ)) * (complexAlpha ^ t * NA) -
        (-(1 / 2 : ℂ) * (√5 : ℂ) * (Int.fib q : ℂ)) * (complexBeta ^ t * NB)) / (√5 : ℂ) =
        (1 / 2 : ℂ) * (Int.fib q : ℂ) * (complexAlpha ^ t * NA + complexBeta ^ t * NB) := by
      field_simp [hs5]; ring
    change D * _ = _; rw [hsub, hrhs_eq, hadd]
  · have hsum := sum_weighted_lucas_of_branch p q t D _ _ W NA NB hA' hB'
    have hsub := alpha_t_binetNum_sub_beta_t_div_sqrt5
      (Int.lucas p : ℂ) (Int.lucas (p + q) : ℂ) n p q t
    rw [show p + t + q * n = q * n + p + t by ring] at hsub
    have hrhs_eq : ((1 / 2 : ℂ) * (√5 : ℂ) * (Int.fib q : ℂ)) * (complexAlpha ^ t * NA) +
        (-(1 / 2 : ℂ) * (√5 : ℂ) * (Int.fib q : ℂ)) * (complexBeta ^ t * NB) =
        (5 / 2 : ℂ) * (Int.fib q : ℂ) *
          ((complexAlpha ^ t * NA - complexBeta ^ t * NB) / (√5 : ℂ)) := by
      field_simp [hs5]; rw [hsq5]; ring
    change D * _ = _; rw [hsum, hrhs_eq, hsub]

/-! ### Private rational and characteristic-zero field lifting helper -/

private lemma neg_one_pow_natAbs_cast (q : ℤ) :
    (-1 : ℂ) ^ q.natAbs = (-1 : ℂ) ^ q := by
  rcases Int.even_or_odd q with hq | hq
  · rw [(Int.natAbs_even.mpr hq).neg_one_pow, neg_one_zpow_even hq]
  · rw [(Int.natAbs_odd.mpr hq).neg_one_pow, neg_one_zpow_odd hq]

private lemma fib_quad_denom_cast_ne_zero {p q : ℤ} (hpq : p ≠ 0 ∨ q ≠ 0) :
    (Int.fib (p + q) : ℂ) ^ 2 +
      (Int.fib p : ℂ) * (Int.fib (p + q) : ℂ) * (Int.lucas q : ℂ) +
      (-1 : ℂ) ^ q * (Int.fib p : ℂ) ^ 2 ≠ 0 := by
  have hnz := (fib_quad_denom_eq_zero_iff p q).not.mpr (by tauto)
  have hcast : ((Int.fib (p + q) ^ 2 + Int.fib p * Int.fib (p + q) * Int.lucas q +
      (-1 : ℤ) ^ q.natAbs * Int.fib p ^ 2 : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hnz
  simpa [neg_one_pow_natAbs_cast] using hcast

private lemma lucas_quad_denom_cast_ne_zero (p q : ℤ) :
    (Int.lucas (p + q) : ℂ) ^ 2 +
      (Int.lucas p : ℂ) * (Int.lucas (p + q) : ℂ) * (Int.lucas q : ℂ) +
      (-1 : ℂ) ^ q * (Int.lucas p : ℂ) ^ 2 ≠ 0 := by
  have hnz := lucas_quad_denom_ne_zero p q
  have hcast : ((Int.lucas (p + q) ^ 2 + Int.lucas p * Int.lucas (p + q) * Int.lucas q +
      (-1 : ℤ) ^ q.natAbs * Int.lucas p ^ 2 : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hnz
  simpa [neg_one_pow_natAbs_cast] using hcast

private lemma thm21_rat_lift {R : Type*} [Field R] [CharZero R] (n : ℕ)
    (q : ℤ) (a b m c : ℚ) (s g : ℕ → ℚ) (N : ℚ) (hm : m ≠ 0)
    (hd : (b : ℂ) ^ 2 + (a : ℂ) * (b : ℂ) * (Int.lucas q : ℂ) + (-1 : ℂ) ^ q * (a : ℂ) ^ 2 ≠ 0)
    (hs : ∀ k ∈ Finset.Icc 1 n, (m : ℂ) * (s k : ℂ) = (c : ℂ) ^ k)
    (hq0 : q = 0 → N = 0)
    (hC : ((b : ℂ) ^ 2 + (a : ℂ) * (b : ℂ) * (Int.lucas q : ℂ) + (-1 : ℂ) ^ q * (a : ℂ) ^ 2) *
        ∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ (q * ((n : ℤ) - (k : ℤ))) *
          ((k : ℂ) / ((n : ℂ) + (k : ℂ))) * ((n + k).choose (n - k) : ℂ) *
          (a : ℂ) ^ (n - k) * (b : ℂ) ^ (n - k) * (Int.fib q : ℂ) ^ (2 * k) *
          (c : ℂ) ^ k * (g k : ℂ) =
        ((m : ℂ) / 2) * (Int.fib q : ℂ) * (N : ℂ)) :
    ∑ k ∈ Finset.Icc 1 n, (-1 : R) ^ (q * ((n : ℤ) - (k : ℤ))) *
        ((k : R) / ((n : R) + (k : R))) * ((n + k).choose (n - k) : R) *
        (a : R) ^ (n - k) * (b : R) ^ (n - k) * (Int.fib q : R) ^ (2 * k - 1) *
        (s k : R) * (g k : R) =
      (N : R) / (2 * ((b : R) ^ 2 +
        (a : R) * (b : R) * (Int.lucas q : R) + (-1 : R) ^ q * (a : R) ^ 2)) := by
  have hQ : ∑ k ∈ Finset.Icc 1 n, (-1 : ℚ) ^ (q * ((n : ℤ) - (k : ℤ))) *
        ((k : ℚ) / ((n : ℚ) + (k : ℚ))) * ((n + k).choose (n - k) : ℚ) *
        (a : ℚ) ^ (n - k) * (b : ℚ) ^ (n - k) * (Int.fib q : ℚ) ^ (2 * k - 1) *
        (s k : ℚ) * (g k : ℚ) =
      (N : ℚ) / (2 * ((b : ℚ) ^ 2 +
        (a : ℚ) * (b : ℚ) * (Int.lucas q : ℚ) + (-1 : ℚ) ^ q * (a : ℚ) ^ 2)) := by
    apply Rat.cast_injective (α := ℂ); push_cast
    rcases eq_or_ne q 0 with rfl | hq_ne
    · rw [hq0 rfl, Int.fib_zero, Int.cast_zero, Rat.cast_zero, zero_div]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [zero_pow (by omega : 2 * k - 1 ≠ 0)]; ring
    · have hFq : (Int.fib q : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (mt Int.fib_eq_zero.mp hq_ne)
      have hmC : (m : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hm
      have hsum_f : ∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ (q * ((n : ℤ) - (k : ℤ))) *
            ((k : ℂ) / ((n : ℂ) + (k : ℂ))) * ((n + k).choose (n - k) : ℂ) *
            (a : ℂ) ^ (n - k) * (b : ℂ) ^ (n - k) * (Int.fib q : ℂ) ^ (2 * k) *
            (c : ℂ) ^ k * (g k : ℂ) =
          (m : ℂ) * (Int.fib q : ℂ) *
            ∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ (q * ((n : ℤ) - (k : ℤ))) *
              ((k : ℂ) / ((n : ℂ) + (k : ℂ))) * ((n + k).choose (n - k) : ℂ) *
              (a : ℂ) ^ (n - k) * (b : ℂ) ^ (n - k) * (Int.fib q : ℂ) ^ (2 * k - 1) *
              (s k : ℂ) * (g k : ℂ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hpow : (Int.fib q : ℂ) ^ (2 * k) =
            (Int.fib q : ℂ) ^ (2 * k - 1) * (Int.fib q : ℂ) := by
          conv_lhs => rw [show 2 * k = (2 * k - 1) + 1 by omega, pow_succ]
        rw [hpow, ← hs k hk]; ring
      rw [hsum_f] at hC
      rw [eq_div_iff (mul_ne_zero (by norm_num) hd)]
      apply mul_left_cancel₀ (mul_ne_zero hmC hFq)
      linear_combination 2 * hC
  simpa [map_sum] using congrArg (algebraMap ℚ R) hQ

/-! ### Public Theorem 21 bivariate Fibonacci and Lucas Girard--Waring identities -/

/-- Bivariate Fibonacci--Lucas Girard--Waring sum over any characteristic-zero field `R`,
for `1 ≤ n`, `(p, q) ≠ (0, 0)`, and arbitrary `t : ℤ`. -/
theorem thm21_bivariate_fib_lucas {R : Type*} [Field R] [CharZero R]
    {n : ℕ} (hn : 1 ≤ n) {p q : ℤ} (hpq : p ≠ 0 ∨ q ≠ 0) (t : ℤ) :
    ∑ k ∈ Finset.Icc 1 n, (-1 : R) ^ (q * ((n : ℤ) - (k : ℤ))) *
        ((k : R) / ((n : R) + (k : R))) * ((n + k).choose (n - k) : R) *
        (Int.fib p : R) ^ (n - k) * (Int.fib (p + q) : R) ^ (n - k) *
        (Int.fib q : R) ^ (2 * k - 1) * (Int.lucas ((2 * p + q) * (k : ℤ) + t) : R) =
      ((Int.fib (p + q) : R) ^ (2 * n) *
          ((Int.fib (p + q) : R) * (Int.lucas (p + t + q * n) : R) +
            (Int.fib p : R) * (Int.lucas (q + p + t + q * n) : R)) -
        (Int.fib p : R) ^ (2 * n) *
          ((Int.fib (p + q) : R) * (Int.lucas (p + t - q * n) : R) +
            (Int.fib p : R) * (Int.lucas (q + p + t - q * n) : R))) /
      (2 * ((Int.fib (p + q) : R) ^ 2 +
        (Int.fib p : R) * (Int.fib (p + q) : R) * (Int.lucas q : R) +
        (-1 : R) ^ q * (Int.fib p : R) ^ 2)) := by
  have h := thm21_rat_lift (R := R) n q (Int.fib p) (Int.fib (p + q)) 1 1 (fun _ ↦ 1)
    (fun k ↦ (Int.lucas ((2 * p + q) * (k : ℤ) + t) : ℚ))
    ((Int.fib (p + q) : ℚ) ^ (2 * n) *
        ((Int.fib (p + q) : ℚ) * (Int.lucas (p + t + q * n) : ℚ) +
          (Int.fib p : ℚ) * (Int.lucas (q + p + t + q * n) : ℚ)) -
      (Int.fib p : ℚ) ^ (2 * n) *
        ((Int.fib (p + q) : ℚ) * (Int.lucas (p + t - q * n) : ℚ) +
          (Int.fib p : ℚ) * (Int.lucas (q + p + t - q * n) : ℚ)))
    one_ne_zero (by simpa using fib_quad_denom_cast_ne_zero hpq)
    (fun _ _ ↦ by norm_num)
    (by rintro rfl; simp only [zero_mul, zero_add, add_zero, sub_zero]; ring)
    (by simpa using (thm21_fib_complex_sums hn p q t).1)
  simpa using h

/-- Bivariate Fibonacci--Fibonacci Girard--Waring sum over any characteristic-zero field `R`,
for `1 ≤ n`, `(p, q) ≠ (0, 0)`, and arbitrary `t : ℤ`. -/
theorem thm21_bivariate_fib_fib {R : Type*} [Field R] [CharZero R]
    {n : ℕ} (hn : 1 ≤ n) {p q : ℤ} (hpq : p ≠ 0 ∨ q ≠ 0) (t : ℤ) :
    ∑ k ∈ Finset.Icc 1 n, (-1 : R) ^ (q * ((n : ℤ) - (k : ℤ))) *
        ((k : R) / ((n : R) + (k : R))) * ((n + k).choose (n - k) : R) *
        (Int.fib p : R) ^ (n - k) * (Int.fib (p + q) : R) ^ (n - k) *
        (Int.fib q : R) ^ (2 * k - 1) * (Int.fib ((2 * p + q) * (k : ℤ) + t) : R) =
      ((Int.fib (p + q) : R) ^ (2 * n) *
          ((Int.fib (p + q) : R) * (Int.fib (p + t + q * n) : R) +
            (Int.fib p : R) * (Int.fib (q + p + t + q * n) : R)) -
        (Int.fib p : R) ^ (2 * n) *
          ((Int.fib (p + q) : R) * (Int.fib (p + t - q * n) : R) +
            (Int.fib p : R) * (Int.fib (p + q + t - q * n) : R))) /
      (2 * ((Int.fib (p + q) : R) ^ 2 +
        (Int.fib p : R) * (Int.fib (p + q) : R) * (Int.lucas q : R) +
        (-1 : R) ^ q * (Int.fib p : R) ^ 2)) := by
  have h := thm21_rat_lift (R := R) n q (Int.fib p) (Int.fib (p + q)) 1 1 (fun _ ↦ 1)
    (fun k ↦ (Int.fib ((2 * p + q) * (k : ℤ) + t) : ℚ))
    ((Int.fib (p + q) : ℚ) ^ (2 * n) *
        ((Int.fib (p + q) : ℚ) * (Int.fib (p + t + q * n) : ℚ) +
          (Int.fib p : ℚ) * (Int.fib (q + p + t + q * n) : ℚ)) -
      (Int.fib p : ℚ) ^ (2 * n) *
        ((Int.fib (p + q) : ℚ) * (Int.fib (p + t - q * n) : ℚ) +
          (Int.fib p : ℚ) * (Int.fib (p + q + t - q * n) : ℚ)))
    one_ne_zero (by simpa using fib_quad_denom_cast_ne_zero hpq)
    (fun _ _ ↦ by norm_num)
    (by rintro rfl; simp only [zero_mul, zero_add, add_zero, sub_zero]; ring)
    (by simpa using (thm21_fib_complex_sums hn p q t).2)
  simpa using h

/-- Bivariate Lucas--Fibonacci Girard--Waring sum of `5^k F_{(2p+q)k + t}` over any
characteristic-zero field `R`, for `1 ≤ n` and arbitrary `p, q, t : ℤ`. -/
theorem thm21_bivariate_lucas_fib {R : Type*} [Field R] [CharZero R]
    {n : ℕ} (hn : 1 ≤ n) (p q t : ℤ) :
    ∑ k ∈ Finset.Icc 1 n, (-1 : R) ^ (q * ((n : ℤ) - (k : ℤ))) *
        ((k : R) / ((n : R) + (k : R))) * ((n + k).choose (n - k) : R) *
        (Int.lucas p : R) ^ (n - k) * (Int.lucas (p + q) : R) ^ (n - k) *
        (Int.fib q : R) ^ (2 * k - 1) * (5 : R) ^ k * (Int.fib ((2 * p + q) * (k : ℤ) + t) : R) =
      ((Int.lucas (p + q) : R) ^ (2 * n) *
          ((Int.lucas (p + q) : R) * (Int.lucas (p + t + q * n) : R) +
            (Int.lucas p : R) * (Int.lucas (q + p + t + q * n) : R)) -
        (Int.lucas p : R) ^ (2 * n) *
          ((Int.lucas (p + q) : R) * (Int.lucas (p + t - q * n) : R) +
            (Int.lucas p : R) * (Int.lucas (p + q + t - q * n) : R))) /
      (2 * ((Int.lucas (p + q) : R) ^ 2 +
        (Int.lucas p : R) * (Int.lucas (p + q) : R) * (Int.lucas q : R) +
        (-1 : R) ^ q * (Int.lucas p : R) ^ 2)) := by
  have h := thm21_rat_lift (R := R) n q (Int.lucas p) (Int.lucas (p + q)) 1 5 (fun k ↦ (5 : ℚ) ^ k)
    (fun k ↦ (Int.fib ((2 * p + q) * (k : ℤ) + t) : ℚ))
    ((Int.lucas (p + q) : ℚ) ^ (2 * n) *
        ((Int.lucas (p + q) : ℚ) * (Int.lucas (p + t + q * n) : ℚ) +
          (Int.lucas p : ℚ) * (Int.lucas (q + p + t + q * n) : ℚ)) -
      (Int.lucas p : ℚ) ^ (2 * n) *
        ((Int.lucas (p + q) : ℚ) * (Int.lucas (p + t - q * n) : ℚ) +
          (Int.lucas p : ℚ) * (Int.lucas (p + q + t - q * n) : ℚ)))
    one_ne_zero (by simpa using lucas_quad_denom_cast_ne_zero p q)
    (fun _ _ ↦ by push_cast; ring)
    (by rintro rfl; simp only [zero_mul, zero_add, add_zero, sub_zero]; ring)
    (by simpa using (thm21_lucas_complex_sums hn p q t).1)
  simpa using h

/-- Bivariate Lucas--Lucas Girard--Waring sum of `5^{k-1} L_{(2p+q)k + t}` over any
characteristic-zero field `R`, for `1 ≤ n` and arbitrary `p, q, t : ℤ`. -/
theorem thm21_bivariate_lucas_lucas {R : Type*} [Field R] [CharZero R]
    {n : ℕ} (hn : 1 ≤ n) (p q t : ℤ) :
    ∑ k ∈ Finset.Icc 1 n, (-1 : R) ^ (q * ((n : ℤ) - (k : ℤ))) *
        ((k : R) / ((n : R) + (k : R))) * ((n + k).choose (n - k) : R) *
        (Int.lucas p : R) ^ (n - k) * (Int.lucas (p + q) : R) ^ (n - k) *
        (Int.fib q : R) ^ (2 * k - 1) * (5 : R) ^ (k - 1) *
        (Int.lucas ((2 * p + q) * (k : ℤ) + t) : R) =
      ((Int.lucas (p + q) : R) ^ (2 * n) *
          ((Int.lucas (p + q) : R) * (Int.fib (q * n + p + t) : R) +
            (Int.lucas p : R) * (Int.fib (q + p + t + q * n) : R)) -
        (Int.lucas p : R) ^ (2 * n) *
          ((Int.lucas (p + q) : R) * (Int.fib (p + t - q * n) : R) +
            (Int.lucas p : R) * (Int.fib (p + q + t - q * n) : R))) /
      (2 * ((Int.lucas (p + q) : R) ^ 2 +
        (Int.lucas p : R) * (Int.lucas (p + q) : R) * (Int.lucas q : R) +
        (-1 : R) ^ q * (Int.lucas p : R) ^ 2)) := by
  have h := thm21_rat_lift (R := R) n q (Int.lucas p) (Int.lucas (p + q)) 5 5
    (fun k ↦ (5 : ℚ) ^ (k - 1))
    (fun k ↦ (Int.lucas ((2 * p + q) * (k : ℤ) + t) : ℚ))
    ((Int.lucas (p + q) : ℚ) ^ (2 * n) *
        ((Int.lucas (p + q) : ℚ) * (Int.fib (q * n + p + t) : ℚ) +
          (Int.lucas p : ℚ) * (Int.fib (q + p + t + q * n) : ℚ)) -
      (Int.lucas p : ℚ) ^ (2 * n) *
        ((Int.lucas (p + q) : ℚ) * (Int.fib (p + t - q * n) : ℚ) +
          (Int.lucas p : ℚ) * (Int.fib (p + q + t - q * n) : ℚ)))
    (by norm_num) (by simpa using lucas_quad_denom_cast_ne_zero p q)
    (fun k hk ↦ by
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      push_cast; conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ'])
    (by rintro rfl; simp only [zero_mul, zero_add, add_zero, sub_zero]; ring)
    (by simpa using (thm21_lucas_complex_sums hn p q t).2)
  simpa using h

end Papers.arxiv_2308_04567
