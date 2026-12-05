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

/-!
# Algebraic Waring Formulas and Multiple-Angle Trigonometric Expansions

Lean 4 formalization (under standard Lean axioms) of the algebraic Waring and dual Waring identities
and their multiple-angle sine and cosine power-sum expansions from Kunle Adegoke, Robert Frontczak,
and Taras Goy, *Fibonacci sums modulo 5* (`arXiv:2311.07610v1`).

## Main declarations

- **Combinatorial binomial bridge**:
  - `Papers.arxiv_2311_07610.mul_choose_sub_eq`
- **Algebraic dual Waring and Waring formulas**:
  - `Papers.arxiv_2311_07610.sub_mul_sum_dual_waring`
  - `Papers.arxiv_2311_07610.sum_dual_waring_eq_div`
  - `Papers.arxiv_2311_07610.sum_waring`
- **Multiple-angle trigonometric expansions**:
  - `Papers.arxiv_2311_07610.sum_Icc_cos_eq_two_pow_mul_cos_pow_sub_cos_mul`
  - `Papers.arxiv_2311_07610.sin_mul_sum_cos_eq_sin_mul`,
    `Papers.arxiv_2311_07610.sum_cos_eq_sin_mul_div_sin`
  - `Papers.arxiv_2311_07610.sum_waring_cos_eq_cos_mul`
  - `Papers.arxiv_2311_07610.sum_waring_sin_eq_sin_mul_of_odd`
  - `Papers.arxiv_2311_07610.sum_waring_sin_eq_cos_mul_of_even`
  - `Papers.arxiv_2311_07610.sin_mul_sum_dual_waring_cos_eq_sin`,
    `Papers.arxiv_2311_07610.sum_dual_waring_cos_eq_sin_div_sin`
  - `Papers.arxiv_2311_07610.cos_mul_sum_dual_waring_sin_eq_sin_of_odd`,
    `Papers.arxiv_2311_07610.sum_dual_waring_sin_eq_sin_div_cos_of_odd`
  - `Papers.arxiv_2311_07610.cos_mul_sum_dual_waring_sin_eq_cos_of_even`,
    `Papers.arxiv_2311_07610.sum_dual_waring_sin_eq_cos_div_cos_of_even`

## Source correspondence

- `arXiv:2311.07610v1`:
  - Section 2, Lemma 1:
    `Papers.arxiv_2311_07610.sum_Icc_cos_eq_two_pow_mul_cos_pow_sub_cos_mul`,
    `Papers.arxiv_2311_07610.sin_mul_sum_cos_eq_sin_mul`,
    `Papers.arxiv_2311_07610.sum_cos_eq_sin_mul_div_sin`.
  - Section 3, Lemma 4 and Waring formula in its proof:
    `Papers.arxiv_2311_07610.mul_choose_sub_eq`, `Papers.arxiv_2311_07610.sum_waring`,
    `Papers.arxiv_2311_07610.sum_waring_cos_eq_cos_mul`,
    `Papers.arxiv_2311_07610.sum_waring_sin_eq_sin_mul_of_odd`,
    `Papers.arxiv_2311_07610.sum_waring_sin_eq_cos_mul_of_even`.
  - Section 3, Lemma 5 (`\label{eq.yyyaaa}` and companion odd/even sine expansions) and dual Waring
    formula in its proof:
    `Papers.arxiv_2311_07610.sub_mul_sum_dual_waring`,
    `Papers.arxiv_2311_07610.sum_dual_waring_eq_div`,
    `Papers.arxiv_2311_07610.sin_mul_sum_dual_waring_cos_eq_sin`,
    `Papers.arxiv_2311_07610.sum_dual_waring_cos_eq_sin_div_sin`,
    `Papers.arxiv_2311_07610.cos_mul_sum_dual_waring_sin_eq_sin_of_odd`,
    `Papers.arxiv_2311_07610.sum_dual_waring_sin_eq_sin_div_cos_of_odd`,
    `Papers.arxiv_2311_07610.cos_mul_sum_dual_waring_sin_eq_cos_of_even`,
    `Papers.arxiv_2311_07610.sum_dual_waring_sin_eq_cos_div_cos_of_even`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_07610

/-- For natural numbers $1 \le k$ and $2k \le n$, the product $n \binom{n - k}{k}$ splits as
$(n - k)\bigl(\binom{n - k}{k} + \binom{n - k - 1}{k - 1}\bigr)$. -/
theorem mul_choose_sub_eq {n k : ℕ} (hk : 1 ≤ k) (h2k : 2 * k ≤ n) :
    n * Nat.choose (n - k) k =
      (n - k) * (Nat.choose (n - k) k + Nat.choose (n - k - 1) (k - 1)) := by
  have hnk : 1 ≤ n - k := by omega
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hnk
  have hn : n = (m + 1) + (j + 1) := by omega
  have hstep := Nat.add_one_mul_choose_eq m j
  rw [hm, show m + 1 - 1 = m by omega, show j + 1 - 1 = j by omega, hn]
  calc
    (m + 1 + (j + 1)) * (m + 1).choose (j + 1)
      = (m + 1) * (m + 1).choose (j + 1) + (m + 1).choose (j + 1) * (j + 1) := by ring
    _ = (m + 1) * (m + 1).choose (j + 1) + (m + 1) * m.choose j := by rw [← hstep]
    _ = (m + 1) * ((m + 1).choose (j + 1) + m.choose j) := by ring

private def dualWaringSum {R : Type*} [CommRing R] (n : ℕ) (x₁ x₂ : R) : R :=
  ∑ k ∈ Finset.range (n / 2 + 1),
    (-1 : R) ^ k * ((n - k).choose k : R) * (x₁ + x₂) ^ (n - 2 * k) * (x₁ * x₂) ^ k

private lemma dualWaringSum_zero {R : Type*} [CommRing R] (x₁ x₂ : R) :
    dualWaringSum 0 x₁ x₂ = 1 := by
  simp [dualWaringSum]

private lemma dualWaringSum_one {R : Type*} [CommRing R] (x₁ x₂ : R) :
    dualWaringSum 1 x₁ x₂ = x₁ + x₂ := by
  simp [dualWaringSum]

private lemma dualWaringSum_add_two {R : Type*} [CommRing R] (n : ℕ) (x₁ x₂ : R) :
    dualWaringSum (n + 2) x₁ x₂ =
      (x₁ + x₂) * dualWaringSum (n + 1) x₁ x₂ - (x₁ * x₂) * dualWaringSum n x₁ x₂ := by
  unfold dualWaringSum
  have hdiv : (n + 2) / 2 + 1 = (n / 2 + 1) + 1 := by omega
  rw [hdiv, Finset.sum_range_succ']
  have hsplit :
      (∑ j ∈ Finset.range (n / 2 + 1),
          (-1 : R) ^ (j + 1) * (((n + 2 - (j + 1)).choose (j + 1) : ℕ) : R) *
            (x₁ + x₂) ^ (n + 2 - 2 * (j + 1)) * (x₁ * x₂) ^ (j + 1)) =
        (∑ j ∈ Finset.range (n / 2 + 1),
            (-1 : R) ^ (j + 1) * (((n - j).choose (j + 1) : ℕ) : R) *
              (x₁ + x₂) ^ (n - 2 * j) * (x₁ * x₂) ^ (j + 1)) -
          (x₁ * x₂) * ∑ j ∈ Finset.range (n / 2 + 1),
            (-1 : R) ^ j * (((n - j).choose j : ℕ) : R) *
              (x₁ + x₂) ^ (n - 2 * j) * (x₁ * x₂) ^ j := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : 2 * j ≤ n := by
      rw [Finset.mem_range] at hj
      omega
    have hsub1 : n + 2 - (j + 1) = n - j + 1 := by omega
    have hsub2 : n + 2 - 2 * (j + 1) = n - 2 * j := by omega
    rw [hsub1, hsub2, Nat.choose_succ_succ', Nat.cast_add, pow_succ (-1 : R),
      pow_succ (x₁ * x₂)]
    ring
  have hmul :
      (x₁ + x₂) * (∑ k ∈ Finset.range ((n + 1) / 2 + 1),
          (-1 : R) ^ k * (((n + 1 - k).choose k : ℕ) : R) *
            (x₁ + x₂) ^ (n + 1 - 2 * k) * (x₁ * x₂) ^ k) =
        (∑ j ∈ Finset.range (n / 2 + 1),
            (-1 : R) ^ (j + 1) * (((n - j).choose (j + 1) : ℕ) : R) *
              (x₁ + x₂) ^ (n - 2 * j) * (x₁ * x₂) ^ (j + 1)) +
          (x₁ + x₂) ^ (n + 2) := by
    rw [Finset.sum_range_succ', mul_add, Finset.mul_sum]
    congr 1
    · have hsub_range : Finset.range ((n + 1) / 2) ⊆ Finset.range (n / 2 + 1) :=
        Finset.range_mono (by omega)
      calc
        (∑ j ∈ Finset.range ((n + 1) / 2),
            (x₁ + x₂) * ((-1 : R) ^ (j + 1) * (((n + 1 - (j + 1)).choose (j + 1) : ℕ) : R) *
              (x₁ + x₂) ^ (n + 1 - 2 * (j + 1)) * (x₁ * x₂) ^ (j + 1)))
          = ∑ j ∈ Finset.range ((n + 1) / 2),
              (-1 : R) ^ (j + 1) * (((n - j).choose (j + 1) : ℕ) : R) *
                (x₁ + x₂) ^ (n - 2 * j) * (x₁ * x₂) ^ (j + 1) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [Finset.mem_range] at hj
            have hsub1 : n + 1 - (j + 1) = n - j := by omega
            have hpow :
                (x₁ + x₂) * (x₁ + x₂) ^ (n + 1 - 2 * (j + 1)) = (x₁ + x₂) ^ (n - 2 * j) := by
              rw [← pow_succ', show n + 1 - 2 * (j + 1) + 1 = n - 2 * j by omega]
            rw [hsub1]
            linear_combination
              ((-1 : R) ^ (j + 1) * (((n - j).choose (j + 1) : ℕ) : R) *
                (x₁ * x₂) ^ (j + 1)) * hpow
        _ = ∑ j ∈ Finset.range (n / 2 + 1),
              (-1 : R) ^ (j + 1) * (((n - j).choose (j + 1) : ℕ) : R) *
                (x₁ + x₂) ^ (n - 2 * j) * (x₁ * x₂) ^ (j + 1) :=
            Finset.sum_subset hsub_range fun j hj₁ hj₂ ↦ by
              rw [Finset.mem_range] at hj₁ hj₂
              have hlt : n - j < j + 1 := by omega
              simp [Nat.choose_eq_zero_of_lt hlt]
    · simp [pow_succ']
  rw [hsplit, hmul]
  simp only [pow_zero, Nat.mul_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
    one_mul]
  ring

private lemma dualWaringSum_add_two_sub {R : Type*} [CommRing R] (n : ℕ) (x₁ x₂ : R) :
    dualWaringSum (n + 2) x₁ x₂ - (x₁ * x₂) * dualWaringSum n x₁ x₂ =
      x₁ ^ (n + 2) + x₂ ^ (n + 2) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [dualWaringSum_add_two, dualWaringSum_one, dualWaringSum_zero]
    ring
  | one =>
    rw [dualWaringSum_add_two 1, dualWaringSum_add_two 0, dualWaringSum_one, dualWaringSum_zero]
    ring
  | more n ih₀ ih₁ =>
    have h4 := dualWaringSum_add_two (n + 2) x₁ x₂
    have h2 := dualWaringSum_add_two n x₁ x₂
    linear_combination h4 - (x₁ * x₂) * h2 + (x₁ + x₂) * ih₁ - (x₁ * x₂) * ih₀

/-- Division-free dual Waring identity over any commutative ring: multiplying
$\sum_{k=0}^{\lfloor n/2 \rfloor} (-1)^k \binom{n-k}{k} (x_1 + x_2)^{n-2k} (x_1 x_2)^k$ by
$x_1 - x_2$ yields $x_1^{n+1} - x_2^{n+1}$. -/
theorem sub_mul_sum_dual_waring {R : Type*} [CommRing R] (n : ℕ) (x₁ x₂ : R) :
    (x₁ - x₂) * ∑ k ∈ Finset.range (n / 2 + 1),
        (-1 : R) ^ k * ((n - k).choose k : R) * (x₁ + x₂) ^ (n - 2 * k) * (x₁ * x₂) ^ k =
      x₁ ^ (n + 1) - x₂ ^ (n + 1) := by
  change (x₁ - x₂) * dualWaringSum n x₁ x₂ = x₁ ^ (n + 1) - x₂ ^ (n + 1)
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [dualWaringSum_zero]
    ring
  | one =>
    rw [dualWaringSum_one]
    ring
  | more n ih₀ ih₁ =>
    rw [dualWaringSum_add_two]
    linear_combination (x₁ + x₂) * ih₁ - (x₁ * x₂) * ih₀

/-- Dual Waring formula over a field for distinct $x_1 \ne x_2$, expressing
$(x_1^{n+1} - x_2^{n+1}) / (x_1 - x_2)$ as a binomial sum in $x_1 + x_2$ and $x_1 x_2$. -/
theorem sum_dual_waring_eq_div {K : Type*} [Field K] (n : ℕ) {x₁ x₂ : K} (h : x₁ ≠ x₂) :
    ∑ k ∈ Finset.range (n / 2 + 1),
        (-1 : K) ^ k * ((n - k).choose k : K) * (x₁ + x₂) ^ (n - 2 * k) * (x₁ * x₂) ^ k =
      (x₁ ^ (n + 1) - x₂ ^ (n + 1)) / (x₁ - x₂) := by
  rw [eq_div_iff (sub_ne_zero.mpr h), mul_comm]
  exact sub_mul_sum_dual_waring n x₁ x₂

/-- Waring's power-sum formula over a field of characteristic zero: for $1 \le n$,
$x_1^n + x_2^n$ equals
$\sum_{k=0}^{\lfloor n/2 \rfloor} (-1)^k \frac{n}{n-k} \binom{n-k}{k} (x_1 + x_2)^{n-2k}
(x_1 x_2)^k$. -/
theorem sum_waring {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n) (x₁ x₂ : K) :
    ∑ k ∈ Finset.range (n / 2 + 1),
        (-1 : K) ^ k * ((n : K) / ((n - k : ℕ) : K)) * ((n - k).choose k : K) *
          (x₁ + x₂) ^ (n - 2 * k) * (x₁ * x₂) ^ k =
      x₁ ^ n + x₂ ^ n := by
  have hcases : n = 1 ∨ ∃ m, n = m + 2 := by
    rcases eq_or_lt_of_le hn with rfl | hlt
    · exact Or.inl rfl
    · exact Or.inr ⟨n - 2, by omega⟩
  rcases hcases with rfl | ⟨m, rfl⟩
  · simp
  · have hdiv : (m + 2) / 2 + 1 = (m / 2 + 1) + 1 := by omega
    have hne0 : ((m + 2 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hdiv, Finset.sum_range_succ']
    have hsplit :
        (∑ j ∈ Finset.range (m / 2 + 1),
            (-1 : K) ^ (j + 1) * (((m + 2 : ℕ) : K) / ((m + 2 - (j + 1) : ℕ) : K)) *
              (((m + 2 - (j + 1)).choose (j + 1) : ℕ) : K) *
              (x₁ + x₂) ^ (m + 2 - 2 * (j + 1)) * (x₁ * x₂) ^ (j + 1)) =
          (∑ j ∈ Finset.range (m / 2 + 1),
              (-1 : K) ^ (j + 1) * (((m + 2 - (j + 1)).choose (j + 1) : ℕ) : K) *
                (x₁ + x₂) ^ (m + 2 - 2 * (j + 1)) * (x₁ * x₂) ^ (j + 1)) -
            (x₁ * x₂) * dualWaringSum m x₁ x₂ := by
      unfold dualWaringSum
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have h2j : 2 * (j + 1) ≤ m + 2 := by omega
      have hnk_ne : ((m + 2 - (j + 1) : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hbridge :
          (((m + 2 : ℕ) : K) / ((m + 2 - (j + 1) : ℕ) : K)) *
              (((m + 2 - (j + 1)).choose (j + 1) : ℕ) : K) =
            (((m + 2 - (j + 1)).choose (j + 1) : ℕ) : K) + (((m - j).choose j : ℕ) : K) := by
        rw [div_mul_eq_mul_div, div_eq_iff hnk_ne]
        have hnat := mul_choose_sub_eq (n := m + 2) (k := j + 1) (by omega) h2j
        rw [show m + 2 - (j + 1) - 1 = m - j by omega, Nat.add_sub_cancel] at hnat
        have hcast :
            ((m + 2 : ℕ) : K) * (((m + 2 - (j + 1)).choose (j + 1) : ℕ) : K) =
              ((m + 2 - (j + 1) : ℕ) : K) *
                ((((m + 2 - (j + 1)).choose (j + 1) : ℕ) : K) +
                  (((m - j).choose j : ℕ) : K)) := by
          exact_mod_cast hnat
        linear_combination hcast
      have hexp : m + 2 - 2 * (j + 1) = m - 2 * j := by omega
      rw [mul_assoc ((-1 : K) ^ (j + 1)), hbridge, hexp, pow_succ (-1 : K), pow_succ (x₁ * x₂)]
      ring
    have hhead :
        (-1 : K) ^ 0 * (((m + 2 : ℕ) : K) / ((m + 2 - 0 : ℕ) : K)) *
            (((m + 2 - 0).choose 0 : ℕ) : K) * (x₁ + x₂) ^ (m + 2 - 2 * 0) * (x₁ * x₂) ^ 0 =
          (x₁ + x₂) ^ (m + 2) := by
      rw [Nat.sub_zero, div_self hne0]
      simp
    have hfull :
        (∑ j ∈ Finset.range (m / 2 + 1),
            (-1 : K) ^ (j + 1) * (((m + 2 - (j + 1)).choose (j + 1) : ℕ) : K) *
              (x₁ + x₂) ^ (m + 2 - 2 * (j + 1)) * (x₁ * x₂) ^ (j + 1)) +
          (x₁ + x₂) ^ (m + 2) = dualWaringSum (m + 2) x₁ x₂ := by
      unfold dualWaringSum
      conv_rhs => rw [hdiv, Finset.sum_range_succ']
      simp
    rw [hsplit, hhead]
    linear_combination hfull + dualWaringSum_add_two_sub m x₁ x₂

private noncomputable def cisHalf (x : ℝ) : ℂ :=
  Complex.exp ((x : ℂ) * Complex.I) / 2

private noncomputable def cisNegHalf (x : ℝ) : ℂ :=
  Complex.exp (-((x : ℂ) * Complex.I)) / 2

private lemma cisHalf_add_cisNegHalf (x : ℝ) :
    cisHalf x + cisNegHalf x = (Real.cos x : ℂ) := by
  dsimp [cisHalf, cisNegHalf]
  rw [Complex.ofReal_cos, Complex.cos, neg_mul]
  ring

private lemma cisHalf_sub_cisNegHalf (x : ℝ) :
    cisHalf x - cisNegHalf x = Complex.I * (Real.sin x : ℂ) := by
  dsimp [cisHalf, cisNegHalf]
  rw [Complex.ofReal_sin, Complex.sin, neg_mul]
  calc
    Complex.exp ((x : ℂ) * Complex.I) / 2 - Complex.exp (-((x : ℂ) * Complex.I)) / 2
      = ((Complex.exp (-((x : ℂ) * Complex.I)) - Complex.exp ((x : ℂ) * Complex.I)) / 2) *
          (-1) := by ring
    _ = ((Complex.exp (-((x : ℂ) * Complex.I)) - Complex.exp ((x : ℂ) * Complex.I)) / 2) *
          (Complex.I * Complex.I) := by rw [Complex.I_mul_I]
    _ = Complex.I * ((Complex.exp (-((x : ℂ) * Complex.I)) -
          Complex.exp ((x : ℂ) * Complex.I)) * Complex.I / 2) := by ring

private lemma cisHalf_mul_cisNegHalf (x : ℝ) :
    cisHalf x * cisNegHalf x = (1 / 4 : ℂ) := by
  dsimp [cisHalf, cisNegHalf]
  rw [div_mul_div_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  norm_num

private lemma cisHalf_pow_add_cisNegHalf_pow (m : ℕ) (x : ℝ) :
    cisHalf x ^ m + cisNegHalf x ^ m =
      (2 / (2 : ℂ) ^ m) * (Real.cos ((m : ℝ) * x) : ℂ) := by
  dsimp [cisHalf, cisNegHalf]
  rw [div_pow, div_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, Complex.ofReal_cos,
    Complex.ofReal_mul, Complex.ofReal_natCast, Complex.cos]
  have h1 : (m : ℂ) * ((x : ℂ) * Complex.I) = (m : ℂ) * (x : ℂ) * Complex.I := by ring
  have h2 : (m : ℂ) * -((x : ℂ) * Complex.I) = -((m : ℂ) * (x : ℂ)) * Complex.I := by ring
  rw [h1, h2]
  ring

private lemma cisHalf_pow_sub_cisNegHalf_pow (m : ℕ) (x : ℝ) :
    cisHalf x ^ m - cisNegHalf x ^ m =
      (2 / (2 : ℂ) ^ m) * Complex.I * (Real.sin ((m : ℝ) * x) : ℂ) := by
  have heq1 : cisHalf x ^ m = cisHalf ((m : ℝ) * x) * 2 / (2 : ℂ) ^ m := by
    dsimp [cisHalf]
    rw [div_pow, ← Complex.exp_nat_mul, Complex.ofReal_mul, Complex.ofReal_natCast]
    have h1 : (m : ℂ) * ((x : ℂ) * Complex.I) = (m : ℂ) * (x : ℂ) * Complex.I := by ring
    rw [h1]
    ring
  have heq2 : cisNegHalf x ^ m = cisNegHalf ((m : ℝ) * x) * 2 / (2 : ℂ) ^ m := by
    dsimp [cisNegHalf]
    rw [div_pow, ← Complex.exp_nat_mul, Complex.ofReal_mul, Complex.ofReal_natCast]
    have h2 : (m : ℂ) * -((x : ℂ) * Complex.I) = -((m : ℂ) * (x : ℂ) * Complex.I) := by ring
    rw [h2]
    ring
  rw [heq1, heq2]
  have hsub := cisHalf_sub_cisNegHalf ((m : ℝ) * x)
  linear_combination (2 / (2 : ℂ) ^ m) * hsub

private lemma two_pow_sub_one_mul_quarter_pow (n k : ℕ) :
    ((2 : ℝ) ^ ((n : ℤ) - 1) : ℝ) * ((1 / 4 : ℝ) ^ k) =
      (2 : ℝ) ^ ((n : ℤ) - 2 * (k : ℤ) - 1) := by
  have h4 : ((1 / 4 : ℝ) ^ k) = (2 : ℝ) ^ (-2 * (k : ℤ)) := by
    rw [show (1 / 4 : ℝ) = ((2 : ℝ) ^ (2 : ℤ))⁻¹ by norm_num, inv_pow, ← zpow_natCast,
      ← zpow_mul, ← zpow_neg, neg_mul]
  rw [h4, ← zpow_add₀ (by norm_num)]
  congr 1
  omega

private lemma neg_one_pow_mul_neg_one_pow_sub {m k : ℕ} (hk : k ≤ m) :
    (-1 : ℝ) ^ m * (-1 : ℝ) ^ k = (-1 : ℝ) ^ (m - k) := by
  have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    (-1 : ℝ) ^ m * (-1 : ℝ) ^ k = (-1 : ℝ) ^ (m - k + k) * (-1 : ℝ) ^ k := by
      rw [Nat.sub_add_cancel hk]
    _ = (-1 : ℝ) ^ (m - k) * ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) := by rw [pow_add, mul_assoc]
    _ = (-1 : ℝ) ^ (m - k) := by rw [hsq, mul_one]

private lemma mul_sum_range_neg_one_pow_sub_eq (c : ℝ) (m : ℕ) (g : ℕ → ℝ) {r : ℝ}
    (h : c * ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * g k = (-1 : ℝ) ^ m * r) :
    c * ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ (m - k) * g k = r := by
  have hmul := congr_arg (fun t : ℝ ↦ (-1 : ℝ) ^ m * t) h
  rw [← mul_assoc, mul_comm ((-1 : ℝ) ^ m) c, mul_assoc, Finset.mul_sum,
    ← mul_assoc ((-1 : ℝ) ^ m), ← mul_pow, show (-1 : ℝ) * -1 = 1 by norm_num, one_pow,
    one_mul] at hmul
  refine Eq.trans ?_ hmul
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  rw [← mul_assoc, neg_one_pow_mul_neg_one_pow_sub (by omega)]

/-- Multiple-angle cosine expansion from Waring's formula: for any integer $n \ge 1$ and
$x \in \mathbb{R}$, $\cos(nx)$ equals
$\sum_{k=0}^{\lfloor n/2 \rfloor} (-1)^k \frac{n}{n-k} \binom{n-k}{k} 2^{n-2k-1} \cos^{n-2k} x$.
-/
theorem sum_waring_cos_eq_cos_mul {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    ∑ k ∈ Finset.range (n / 2 + 1),
        (-1 : ℝ) ^ k * ((n : ℝ) / ((n - k : ℕ) : ℝ)) * ((n - k).choose k : ℝ) *
          (2 : ℝ) ^ ((n : ℤ) - 2 * (k : ℤ) - 1) * Real.cos x ^ (n - 2 * k) =
      Real.cos ((n : ℝ) * x) := by
  have hw := sum_waring hn (cisHalf x) (cisNegHalf x)
  rw [cisHalf_add_cisNegHalf, cisHalf_mul_cisNegHalf, cisHalf_pow_add_cisNegHalf_pow] at hw
  have hreal :
      ∑ k ∈ Finset.range (n / 2 + 1),
          (-1 : ℝ) ^ k * ((n : ℝ) / ((n - k : ℕ) : ℝ)) * ((n - k).choose k : ℝ) *
            Real.cos x ^ (n - 2 * k) * (1 / 4 : ℝ) ^ k =
        (2 / (2 : ℝ) ^ n) * Real.cos ((n : ℝ) * x) := by
    apply Complex.ofReal_injective
    push_cast
    simpa using hw
  have hscale := congr_arg (fun t : ℝ ↦ (2 : ℝ) ^ ((n : ℤ) - 1) * t) hreal
  rw [Finset.mul_sum] at hscale
  have hrhs : (2 : ℝ) ^ ((n : ℤ) - 1) * (2 / (2 : ℝ) ^ n * Real.cos ((n : ℝ) * x)) =
      Real.cos ((n : ℝ) * x) := by
    have h2 : (2 : ℝ) ^ ((n : ℤ) - 1) * (2 / (2 : ℝ) ^ n) = 1 := by
      rw [show (2 : ℝ) ^ ((n : ℤ) - 1) = (2 : ℝ) ^ (n - 1 : ℕ) by
        rw [← zpow_natCast]; congr 1; omega]
      have hpow : (2 : ℝ) ^ (n - 1) * 2 = (2 : ℝ) ^ n := by
        rw [← pow_succ, show n - 1 + 1 = n by omega]
      rw [mul_div_assoc', hpow, div_self (by positivity)]
    linear_combination Real.cos ((n : ℝ) * x) * h2
  rw [hrhs] at hscale
  refine Eq.trans ?_ hscale
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← two_pow_sub_one_mul_quarter_pow]
  ring

/-- Multiple-angle sine expansion for positive odd integers: if $1 \le n$ and $n$ is odd, then
$\sin(nx)$ equals
$\sum_{k=0}^{(n-1)/2} (-1)^{(n-1)/2 - k} \frac{n}{n-k} \binom{n-k}{k} 2^{n-2k-1} \sin^{n-2k} x$.
-/
theorem sum_waring_sin_eq_sin_mul_of_odd {n : ℕ} (hn : 1 ≤ n) (hodd : Odd n) (x : ℝ) :
    ∑ k ∈ Finset.range ((n - 1) / 2 + 1),
        (-1 : ℝ) ^ ((n - 1) / 2 - k) * ((n : ℝ) / ((n - k : ℕ) : ℝ)) *
          ((n - k).choose k : ℝ) * (2 : ℝ) ^ ((n : ℤ) - 2 * (k : ℤ) - 1) *
          Real.sin x ^ (n - 2 * k) =
      Real.sin ((n : ℝ) * x) := by
  have hcos := sum_waring_cos_eq_cos_mul hn (Real.pi / 2 - x)
  obtain ⟨m, rfl⟩ := hodd
  have hdiv1 : (2 * m + 1 - 1) / 2 = m := by omega
  have hdiv2 : (2 * m + 1) / 2 = m := by omega
  have hrhs : Real.cos (((2 * m + 1 : ℕ) : ℝ) * (Real.pi / 2 - x)) =
      (-1 : ℝ) ^ m * Real.sin (((2 * m + 1 : ℕ) : ℝ) * x) := by
    have harg : ((2 * m + 1 : ℕ) : ℝ) * (Real.pi / 2 - x) =
        (Real.pi / 2 - ((2 * m + 1 : ℕ) : ℝ) * x) + ((m : ℤ) : ℝ) * Real.pi := by
      push_cast
      ring
    rw [harg, Real.cos_add_int_mul_pi, zpow_natCast, Real.cos_pi_div_two_sub]
  rw [Real.cos_pi_div_two_sub, hdiv2, hrhs] at hcos
  rw [hdiv1, ← one_mul (∑ _ ∈ _, _)]
  simp only [mul_assoc] at hcos ⊢
  exact mul_sum_range_neg_one_pow_sub_eq 1 m _ (by simpa only [one_mul] using hcos)

/-- Multiple-angle cosine-in-sine expansion for positive even integers: if $1 \le n$ and $n$ is
even, then $\cos(nx)$ equals
$\sum_{k=0}^{n/2} (-1)^{n/2 - k} \frac{n}{n-k} \binom{n-k}{k} 2^{n-2k-1} \sin^{n-2k} x$. -/
theorem sum_waring_sin_eq_cos_mul_of_even {n : ℕ} (hn : 1 ≤ n) (heven : Even n) (x : ℝ) :
    ∑ k ∈ Finset.range (n / 2 + 1),
        (-1 : ℝ) ^ (n / 2 - k) * ((n : ℝ) / ((n - k : ℕ) : ℝ)) *
          ((n - k).choose k : ℝ) * (2 : ℝ) ^ ((n : ℤ) - 2 * (k : ℤ) - 1) *
          Real.sin x ^ (n - 2 * k) =
      Real.cos ((n : ℝ) * x) := by
  have hcos := sum_waring_cos_eq_cos_mul hn (Real.pi / 2 - x)
  obtain ⟨m, rfl⟩ := heven
  have hdiv : (m + m) / 2 = m := by omega
  have hrhs : Real.cos (((m + m : ℕ) : ℝ) * (Real.pi / 2 - x)) =
      (-1 : ℝ) ^ m * Real.cos (((m + m : ℕ) : ℝ) * x) := by
    have harg : ((m + m : ℕ) : ℝ) * (Real.pi / 2 - x) =
        -(((m + m : ℕ) : ℝ) * x) + ((m : ℤ) : ℝ) * Real.pi := by
      push_cast
      ring
    rw [harg, Real.cos_add_int_mul_pi, zpow_natCast, Real.cos_neg]
  rw [Real.cos_pi_div_two_sub, hdiv, hrhs] at hcos
  rw [hdiv, ← one_mul (∑ _ ∈ _, _)]
  simp only [mul_assoc] at hcos ⊢
  exact mul_sum_range_neg_one_pow_sub_eq 1 m _ (by simpa only [one_mul] using hcos)

/-- Difference identity $2^{n-1} \cos^n x - \cos(nx)$ for any positive integer $n \ge 1$ as a sum
over $1 \le k \le \lfloor n / 2 \rfloor$. -/
theorem sum_Icc_cos_eq_two_pow_mul_cos_pow_sub_cos_mul {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    ∑ k ∈ Finset.Icc 1 (n / 2),
        (-1 : ℝ) ^ (k - 1) * ((n : ℝ) / (k : ℝ)) * ((n - k - 1).choose (k - 1) : ℝ) *
          (2 : ℝ) ^ ((n : ℤ) - 2 * (k : ℤ) - 1) * Real.cos x ^ (n - 2 * k) =
      (2 : ℝ) ^ (n - 1) * Real.cos x ^ n - Real.cos ((n : ℝ) * x) := by
  have hw := sum_waring_cos_eq_cos_mul hn x
  have hrange : Finset.range (n / 2 + 1) = insert 0 (Finset.Icc 1 (n / 2)) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hrange, Finset.sum_insert (by simp)] at hw
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h0 :
      (-1 : ℝ) ^ 0 * ((n : ℝ) / ((n - 0 : ℕ) : ℝ)) * (((n - 0).choose 0 : ℕ) : ℝ) *
          (2 : ℝ) ^ ((n : ℤ) - 2 * ((0 : ℕ) : ℤ) - 1) * Real.cos x ^ (n - 2 * 0) =
        (2 : ℝ) ^ (n - 1) * Real.cos x ^ n := by
    have hzpow : (2 : ℝ) ^ ((n : ℤ) - 1) = (2 : ℝ) ^ (n - 1) := by
      rw [← zpow_natCast]
      congr 1
      omega
    simp only [pow_zero, Nat.sub_zero, div_self hn_ne, Nat.choose_zero_right, Nat.cast_one,
      Nat.cast_zero, mul_zero, sub_zero, mul_one, one_mul, hzpow]
  rw [h0] at hw
  have hrest :
      (∑ k ∈ Finset.Icc 1 (n / 2),
          (-1 : ℝ) ^ (k - 1) * ((n : ℝ) / (k : ℝ)) * ((n - k - 1).choose (k - 1) : ℝ) *
            (2 : ℝ) ^ ((n : ℤ) - 2 * (k : ℤ) - 1) * Real.cos x ^ (n - 2 * k)) =
        -(∑ k ∈ Finset.Icc 1 (n / 2),
            (-1 : ℝ) ^ k * ((n : ℝ) / ((n - k : ℕ) : ℝ)) * ((n - k).choose k : ℝ) *
              (2 : ℝ) ^ ((n : ℤ) - 2 * (k : ℤ) - 1) * Real.cos x ^ (n - 2 * k)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnk_ne : ((n - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hchoose : ((n - k : ℕ) : ℝ) * (((n - k - 1).choose (k - 1) : ℕ) : ℝ) =
        (((n - k).choose k : ℕ) : ℝ) * (k : ℝ) := by
      have hnat := Nat.add_one_mul_choose_eq (n - k - 1) (k - 1)
      rw [show n - k - 1 + 1 = n - k by omega, show k - 1 + 1 = k by omega] at hnat
      exact_mod_cast hnat
    have hcoeff : ((n : ℝ) / (k : ℝ)) * (((n - k - 1).choose (k - 1) : ℕ) : ℝ) =
        ((n : ℝ) / ((n - k : ℕ) : ℝ)) * (((n - k).choose k : ℕ) : ℝ) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff hk_ne hnk_ne]
      linear_combination (n : ℝ) * hchoose
    have hsign : (-1 : ℝ) ^ k = -((-1 : ℝ) ^ (k - 1)) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
      ring
    rw [mul_assoc ((-1 : ℝ) ^ (k - 1)), hcoeff, hsign]
    ring
  rw [hrest]
  linarith

/-- Cleared-denominator multiple-angle sine expansion in powers of $\cos x$: for any integer
$n \ge 1$ and $x \in \mathbb{R}$, multiplying
$\sum_{k=0}^{\lfloor (n-1)/2 \rfloor} (-1)^k \binom{n-k-1}{k} 2^{n-2k-1} \cos^{n-2k-1} x$ by
$\sin x$ yields $\sin(nx)$. -/
theorem sin_mul_sum_cos_eq_sin_mul {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    Real.sin x * ∑ k ∈ Finset.range ((n - 1) / 2 + 1),
        (-1 : ℝ) ^ k * ((n - k - 1).choose k : ℝ) * (2 : ℝ) ^ (n - 2 * k - 1) *
          Real.cos x ^ (n - 2 * k - 1) =
      Real.sin ((n : ℝ) * x) := by
  have hdw := sub_mul_sum_dual_waring (n - 1) (cisHalf x) (cisNegHalf x)
  rw [Nat.sub_add_cancel hn, cisHalf_sub_cisNegHalf, cisHalf_add_cisNegHalf,
    cisHalf_mul_cisNegHalf, cisHalf_pow_sub_cisNegHalf_pow] at hdw
  have hscale := congr_arg (fun z : ℂ ↦ (-Complex.I) * (2 : ℂ) ^ (n - 1) * z) hdw
  have hI : (-Complex.I) * Complex.I = 1 := by
    rw [neg_mul, Complex.I_mul_I, neg_neg]
  have hrhs : (-Complex.I) * (2 : ℂ) ^ (n - 1) *
      (2 / (2 : ℂ) ^ n * Complex.I * (Real.sin ((n : ℝ) * x) : ℂ)) =
      (Real.sin ((n : ℝ) * x) : ℂ) := by
    have hpow : (2 : ℂ) ^ (n - 1) * 2 = (2 : ℂ) ^ n := by
      rw [← pow_succ, Nat.sub_add_cancel hn]
    have h2 : (2 : ℂ) ^ (n - 1) * (2 / (2 : ℂ) ^ n) = 1 := by
      rw [mul_div_assoc', hpow, div_self (pow_ne_zero n (by norm_num))]
    calc
      (-Complex.I) * (2 : ℂ) ^ (n - 1) *
          (2 / (2 : ℂ) ^ n * Complex.I * (Real.sin ((n : ℝ) * x) : ℂ))
        = ((-Complex.I) * Complex.I) * ((2 : ℂ) ^ (n - 1) * (2 / (2 : ℂ) ^ n)) *
            (Real.sin ((n : ℝ) * x) : ℂ) := by ring
      _ = (Real.sin ((n : ℝ) * x) : ℂ) := by rw [hI, h2, one_mul, one_mul]
  have hlhs : (-Complex.I) * (2 : ℂ) ^ (n - 1) *
      (Complex.I * (Real.sin x : ℂ) * ∑ k ∈ Finset.range ((n - 1) / 2 + 1),
        (-1 : ℂ) ^ k * (((n - 1 - k).choose k : ℕ) : ℂ) *
          (Real.cos x : ℂ) ^ (n - 1 - 2 * k) * (1 / 4 : ℂ) ^ k) =
      ((Real.sin x * ∑ k ∈ Finset.range ((n - 1) / 2 + 1),
        (-1 : ℝ) ^ k * ((n - k - 1).choose k : ℝ) * (2 : ℝ) ^ (n - 2 * k - 1) *
          Real.cos x ^ (n - 2 * k - 1) : ℝ) : ℂ) := by
    have hcancel : (-Complex.I) * (2 : ℂ) ^ (n - 1) * (Complex.I * (Real.sin x : ℂ)) =
        (Real.sin x : ℂ) * (2 : ℂ) ^ (n - 1) := by
      linear_combination (2 : ℂ) ^ (n - 1) * (Real.sin x : ℂ) * hI
    rw [← mul_assoc, hcancel, mul_assoc, Finset.mul_sum]
    simp only [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_neg,
      Complex.ofReal_one, Complex.ofReal_natCast, Complex.ofReal_ofNat]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hsub1 : n - 1 - k = n - k - 1 := by omega
    have hsub2 : n - 1 - 2 * k = n - 2 * k - 1 := by omega
    have h2pow : (2 : ℂ) ^ (n - 1) * (1 / 4 : ℂ) ^ k = (2 : ℂ) ^ (n - 2 * k - 1) := by
      have hdecomp : n - 1 = (n - 2 * k - 1) + 2 * k := by omega
      rw [hdecomp, pow_add, pow_mul, show (2 : ℂ) ^ 2 = 4 by norm_num, mul_assoc, ← mul_pow,
        show (4 : ℂ) * (1 / 4 : ℂ) = 1 by norm_num, one_pow, mul_one]
    rw [hsub1, hsub2]
    linear_combination
      (-1 : ℂ) ^ k * (((n - k - 1).choose k : ℕ) : ℂ) *
        (Real.cos x : ℂ) ^ (n - 2 * k - 1) * h2pow
  rw [hlhs, hrhs] at hscale
  exact Complex.ofReal_injective hscale

/-- Quotient multiple-angle sine expansion $\sin(nx) / \sin x$ for $1 \le n$ and $\sin x \ne 0$. -/
theorem sum_cos_eq_sin_mul_div_sin {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hsin : Real.sin x ≠ 0) :
    ∑ k ∈ Finset.range ((n - 1) / 2 + 1),
        (-1 : ℝ) ^ k * ((n - k - 1).choose k : ℝ) * (2 : ℝ) ^ (n - 2 * k - 1) *
          Real.cos x ^ (n - 2 * k - 1) =
      Real.sin ((n : ℝ) * x) / Real.sin x := by
  rw [eq_div_iff hsin, mul_comm]
  exact sin_mul_sum_cos_eq_sin_mul hn x

/-- Cleared-denominator dual Waring expansion of $\sin((n + 1)x)$ in powers of $2 \cos x$ for any
positive integer $n \ge 1$. -/
theorem sin_mul_sum_dual_waring_cos_eq_sin {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    Real.sin x * ∑ k ∈ Finset.range (n / 2 + 1),
        (-1 : ℝ) ^ k * ((n - k).choose k : ℝ) * (2 : ℝ) ^ (n - 2 * k) *
          Real.cos x ^ (n - 2 * k) =
      Real.sin (((n : ℝ) + 1) * x) := by
  have hs := sin_mul_sum_cos_eq_sin_mul hn x
  have hc := sum_waring_cos_eq_cos_mul hn x
  have hadd : Real.sin (((n : ℝ) + 1) * x) =
      Real.sin ((n : ℝ) * x) * Real.cos x + Real.cos ((n : ℝ) * x) * Real.sin x := by
    rw [show ((n : ℝ) + 1) * x = (n : ℝ) * x + x by ring, Real.sin_add]
  rw [hadd, ← hs, ← hc]
  have hext :
      (∑ k ∈ Finset.range ((n - 1) / 2 + 1),
          (-1 : ℝ) ^ k * ((n - k - 1).choose k : ℝ) * (2 : ℝ) ^ (n - 2 * k - 1) *
            Real.cos x ^ (n - 2 * k - 1)) * Real.cos x =
        ∑ k ∈ Finset.range (n / 2 + 1),
          (-1 : ℝ) ^ k * ((n - k - 1).choose k : ℝ) * (1 / 2 : ℝ) * (2 : ℝ) ^ (n - 2 * k) *
            Real.cos x ^ (n - 2 * k) := by
    rw [Finset.sum_mul]
    have hsub_range : Finset.range ((n - 1) / 2 + 1) ⊆ Finset.range (n / 2 + 1) :=
      Finset.range_mono (by omega)
    calc
      (∑ k ∈ Finset.range ((n - 1) / 2 + 1),
          (-1 : ℝ) ^ k * ((n - k - 1).choose k : ℝ) * (2 : ℝ) ^ (n - 2 * k - 1) *
            Real.cos x ^ (n - 2 * k - 1) * Real.cos x)
        = ∑ k ∈ Finset.range ((n - 1) / 2 + 1),
            (-1 : ℝ) ^ k * ((n - k - 1).choose k : ℝ) * (1 / 2 : ℝ) * (2 : ℝ) ^ (n - 2 * k) *
              Real.cos x ^ (n - 2 * k) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [Finset.mem_range] at hk
          have hc_pow : Real.cos x ^ (n - 2 * k - 1) * Real.cos x = Real.cos x ^ (n - 2 * k) := by
            rw [← pow_succ, show n - 2 * k - 1 + 1 = n - 2 * k by omega]
          have h2_pow : (2 : ℝ) ^ (n - 2 * k - 1) = (1 / 2 : ℝ) * (2 : ℝ) ^ (n - 2 * k) := by
            conv_rhs => rw [show n - 2 * k = (n - 2 * k - 1) + 1 by omega, pow_succ]
            ring
          rw [h2_pow]
          linear_combination
            (-1 : ℝ) ^ k * ((n - k - 1).choose k : ℝ) * (1 / 2 : ℝ) *
              (2 : ℝ) ^ (n - 2 * k) * hc_pow
      _ = ∑ k ∈ Finset.range (n / 2 + 1),
            (-1 : ℝ) ^ k * ((n - k - 1).choose k : ℝ) * (1 / 2 : ℝ) * (2 : ℝ) ^ (n - 2 * k) *
              Real.cos x ^ (n - 2 * k) :=
          Finset.sum_subset hsub_range fun k hk₁ hk₂ ↦ by
            rw [Finset.mem_range] at hk₁ hk₂
            have hlt : n - k - 1 < k := by omega
            simp [Nat.choose_eq_zero_of_lt hlt]
  have hcomb :
      (∑ k ∈ Finset.range (n / 2 + 1),
          (-1 : ℝ) ^ k * ((n - k - 1).choose k : ℝ) * (1 / 2 : ℝ) * (2 : ℝ) ^ (n - 2 * k) *
            Real.cos x ^ (n - 2 * k)) +
        (∑ k ∈ Finset.range (n / 2 + 1),
          (-1 : ℝ) ^ k * ((n : ℝ) / ((n - k : ℕ) : ℝ)) * ((n - k).choose k : ℝ) *
            (2 : ℝ) ^ ((n : ℤ) - 2 * (k : ℤ) - 1) * Real.cos x ^ (n - 2 * k)) =
        ∑ k ∈ Finset.range (n / 2 + 1),
          (-1 : ℝ) ^ k * ((n - k).choose k : ℝ) * (2 : ℝ) ^ (n - 2 * k) *
            Real.cos x ^ (n - 2 * k) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hzpow :
        (2 : ℝ) ^ ((n : ℤ) - 2 * (k : ℤ) - 1) = (1 / 2 : ℝ) * (2 : ℝ) ^ (n - 2 * k) := by
      rw [show (n : ℤ) - 2 * (k : ℤ) - 1 = ((n - 2 * k : ℕ) : ℤ) - 1 by omega,
        zpow_sub₀ (by norm_num), zpow_natCast, zpow_one]
      ring
    rw [hzpow]
    rcases eq_or_ne k 0 with rfl | hk0
    · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp [hn_ne]
      ring
    · have hk1 : 1 ≤ k := by omega
      have h2k : 2 * k ≤ n := by omega
      have hnk_ne : ((n - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hbridge : ((n : ℝ) / ((n - k : ℕ) : ℝ)) * (((n - k).choose k : ℕ) : ℝ) =
          (((n - k).choose k : ℕ) : ℝ) + (((n - k - 1).choose (k - 1) : ℕ) : ℝ) := by
        rw [div_mul_eq_mul_div, div_eq_iff hnk_ne]
        have hnat := mul_choose_sub_eq hk1 h2k
        have hcast : (n : ℝ) * (((n - k).choose k : ℕ) : ℝ) =
            ((n - k : ℕ) : ℝ) * ((((n - k).choose k : ℕ) : ℝ) +
              (((n - k - 1).choose (k - 1) : ℕ) : ℝ)) := by
          exact_mod_cast hnat
        linear_combination hcast
      have hpascal : (((n - k - 1).choose k : ℕ) : ℝ) +
          (((n - k - 1).choose (k - 1) : ℕ) : ℝ) = (((n - k).choose k : ℕ) : ℝ) := by
        have hnat := (Nat.choose_eq_choose_pred_add (n := n - k) (k := k) (by omega)
          (by omega)).symm
        have hcast : (((n - k - 1).choose (k - 1) : ℕ) : ℝ) +
            (((n - k - 1).choose k : ℕ) : ℝ) = (((n - k).choose k : ℕ) : ℝ) := by
          exact_mod_cast hnat
        linarith
      rw [mul_assoc ((-1 : ℝ) ^ k) ((n : ℝ) / ((n - k : ℕ) : ℝ)), hbridge, ← hpascal]
      ring
  linear_combination Real.sin x * (-hext - hcomb)

/-- Dual Waring expansion of $\sin((n + 1)x) / \sin x$ for $1 \le n$ and $\sin x \ne 0$. -/
theorem sum_dual_waring_cos_eq_sin_div_sin {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hsin : Real.sin x ≠ 0) :
    ∑ k ∈ Finset.range (n / 2 + 1),
        (-1 : ℝ) ^ k * ((n - k).choose k : ℝ) * (2 : ℝ) ^ (n - 2 * k) *
          Real.cos x ^ (n - 2 * k) =
      Real.sin (((n : ℝ) + 1) * x) / Real.sin x := by
  rw [eq_div_iff hsin, mul_comm]
  exact sin_mul_sum_dual_waring_cos_eq_sin hn x

/-- Cleared-denominator dual Waring expansion of $\sin((n + 1)x)$ in powers of $2 \sin x$ for any
positive odd integer $n$. -/
theorem cos_mul_sum_dual_waring_sin_eq_sin_of_odd {n : ℕ} (hn : 1 ≤ n) (hodd : Odd n)
    (x : ℝ) :
    Real.cos x * ∑ k ∈ Finset.range ((n - 1) / 2 + 1),
        (-1 : ℝ) ^ ((n - 1) / 2 - k) * ((n - k).choose k : ℝ) * (2 : ℝ) ^ (n - 2 * k) *
          Real.sin x ^ (n - 2 * k) =
      Real.sin (((n : ℝ) + 1) * x) := by
  have hdu := sin_mul_sum_dual_waring_cos_eq_sin hn (Real.pi / 2 - x)
  obtain ⟨m, rfl⟩ := hodd
  have hdiv1 : (2 * m + 1 - 1) / 2 = m := by omega
  have hdiv2 : (2 * m + 1) / 2 = m := by omega
  have hrhs : Real.sin ((((2 * m + 1 : ℕ) : ℝ) + 1) * (Real.pi / 2 - x)) =
      (-1 : ℝ) ^ m * Real.sin ((((2 * m + 1 : ℕ) : ℝ) + 1) * x) := by
    have harg : (((2 * m + 1 : ℕ) : ℝ) + 1) * (Real.pi / 2 - x) =
        -((((2 * m + 1 : ℕ) : ℝ) + 1) * x) + ((m + 1 : ℤ) : ℝ) * Real.pi := by
      push_cast
      ring
    rw [harg, Real.sin_add_int_mul_pi, zpow_add₀ (by norm_num), zpow_natCast, zpow_one,
      Real.sin_neg]
    ring
  rw [Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub, hdiv2, hrhs] at hdu
  rw [hdiv1]
  simp only [mul_assoc] at hdu ⊢
  exact mul_sum_range_neg_one_pow_sub_eq (Real.cos x) m _ hdu

/-- Dual Waring expansion of $\sin((n + 1)x) / \cos x$ in powers of $2 \sin x$ for $1 \le n$,
$n$ odd, and $\cos x \ne 0$. -/
theorem sum_dual_waring_sin_eq_sin_div_cos_of_odd {n : ℕ} (hn : 1 ≤ n) (hodd : Odd n)
    {x : ℝ} (hcos : Real.cos x ≠ 0) :
    ∑ k ∈ Finset.range ((n - 1) / 2 + 1),
        (-1 : ℝ) ^ ((n - 1) / 2 - k) * ((n - k).choose k : ℝ) * (2 : ℝ) ^ (n - 2 * k) *
          Real.sin x ^ (n - 2 * k) =
      Real.sin (((n : ℝ) + 1) * x) / Real.cos x := by
  rw [eq_div_iff hcos, mul_comm]
  exact cos_mul_sum_dual_waring_sin_eq_sin_of_odd hn hodd x

/-- Cleared-denominator dual Waring expansion of $\cos((n + 1)x)$ in powers of $2 \sin x$ for any
positive even integer $n$. -/
theorem cos_mul_sum_dual_waring_sin_eq_cos_of_even {n : ℕ} (hn : 1 ≤ n) (heven : Even n)
    (x : ℝ) :
    Real.cos x * ∑ k ∈ Finset.range (n / 2 + 1),
        (-1 : ℝ) ^ (n / 2 - k) * ((n - k).choose k : ℝ) * (2 : ℝ) ^ (n - 2 * k) *
          Real.sin x ^ (n - 2 * k) =
      Real.cos (((n : ℝ) + 1) * x) := by
  have hdu := sin_mul_sum_dual_waring_cos_eq_sin hn (Real.pi / 2 - x)
  obtain ⟨m, rfl⟩ := heven
  have hdiv : (m + m) / 2 = m := by omega
  have hrhs : Real.sin ((((m + m : ℕ) : ℝ) + 1) * (Real.pi / 2 - x)) =
      (-1 : ℝ) ^ m * Real.cos ((((m + m : ℕ) : ℝ) + 1) * x) := by
    have harg : (((m + m : ℕ) : ℝ) + 1) * (Real.pi / 2 - x) =
        (Real.pi / 2 - (((m + m : ℕ) : ℝ) + 1) * x) + ((m : ℤ) : ℝ) * Real.pi := by
      push_cast
      ring
    rw [harg, Real.sin_add_int_mul_pi, zpow_natCast, Real.sin_pi_div_two_sub]
  rw [Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub, hdiv, hrhs] at hdu
  rw [hdiv]
  simp only [mul_assoc] at hdu ⊢
  exact mul_sum_range_neg_one_pow_sub_eq (Real.cos x) m _ hdu

/-- Dual Waring expansion of $\cos((n + 1)x) / \cos x$ in powers of $2 \sin x$ for $1 \le n$,
$n$ even, and $\cos x \ne 0$. -/
theorem sum_dual_waring_sin_eq_cos_div_cos_of_even {n : ℕ} (hn : 1 ≤ n) (heven : Even n)
    {x : ℝ} (hcos : Real.cos x ≠ 0) :
    ∑ k ∈ Finset.range (n / 2 + 1),
        (-1 : ℝ) ^ (n / 2 - k) * ((n - k).choose k : ℝ) * (2 : ℝ) ^ (n - 2 * k) *
          Real.sin x ^ (n - 2 * k) =
      Real.cos (((n : ℝ) + 1) * x) / Real.cos x := by
  rw [eq_div_iff hcos, mul_comm]
  exact cos_mul_sum_dual_waring_sin_eq_cos_of_even hn heven x

end Papers.arxiv_2311_07610
