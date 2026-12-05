module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jitender Singh, Sanjeev Kumar, "Another
   irreducibility criterion", arXiv:2301.00107, https://arxiv.org/abs/2301.00107. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_00107.IrreducibilityCriterion

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.NormNum

/-!
# Infinite Irreducible Polynomial Families (Examples 1, 2, and 4)

This module formalizes the three infinite parameterized polynomial families from the paper:
- Example 1 (`example1Poly`): $X = -p + x \pm p^{k-m} d x^m$ for $k \ge m + 2 \ge 4$ and
  $p \ge 1 + d$.
- Example 2 (`example2Poly`): $Y = \sum_{j=1}^{m-1} (x - p)^j \pm p^{2k-1} d x^m$ for
  $k \ge m \ge 2$ and $p \ge 1 + d$, together with the sharp coefficient and sum-of-moduli repair
  and counterexamples to the literal display slips at $m = 3, p = 2$.
- Example 4 (`example4Poly`): $Z_d = p^k - x \pm p^k d x^m$ for $k \ge 2$, $2 \le d \le p^k - 1$,
  and $m \ge 1$ (including $Z_{p^k - 1}$), together with a counterexample showing that the literal
  $a_1 = -1$ coefficient display requires $m \ge 2$ while irreducibility holds for all $m \ge 1$.

## Main declarations

- `Papers.arxiv_2301_00107.example1Poly`, `Papers.arxiv_2301_00107.irreducible_example1Poly`
- `Papers.arxiv_2301_00107.example2Poly`, `Papers.arxiv_2301_00107.irreducible_example2Poly`,
  `Papers.arxiv_2301_00107.not_example2Poly_coeff_zero_from_zero`,
  `Papers.arxiv_2301_00107.not_example2Poly_sum_abs_eq_upper`
- `Papers.arxiv_2301_00107.example4Poly`, `Papers.arxiv_2301_00107.irreducible_example4Poly`,
  `Papers.arxiv_2301_00107.irreducible_example4Poly_pred`,
  `Papers.arxiv_2301_00107.not_example4Poly_coeff_one_eq_neg_one_at_one`

## Source correspondence

- `main.tex` (`arXiv:2301.00107`):
  - Example 1 (`main.tex:111-121`) ↔ `Papers.arxiv_2301_00107.example1Poly`,
    `Papers.arxiv_2301_00107.irreducible_example1Poly`
  - Example 2 (`main.tex:122-132`) ↔ `Papers.arxiv_2301_00107.example2Poly`,
    `Papers.arxiv_2301_00107.irreducible_example2Poly`
  - Example 4 (`main.tex:181-195`) ↔ `Papers.arxiv_2301_00107.example4Poly`,
    `Papers.arxiv_2301_00107.irreducible_example4Poly`,
    `Papers.arxiv_2301_00107.irreducible_example4Poly_pred`

## Formalization Notes

- Example 2 (`main.tex:127, 129`): the displayed coefficient sum for $a_0$ begins at $j = 0$
  rather than $j = 1$, and the final step writes equality instead of $\ge$ for
  $\sum_{i=0}^{m-1} |a_i|$ (refuted at $m = 3, p = 2$ by
  `not_example2Poly_coeff_zero_from_zero` and `not_example2Poly_sum_abs_eq_upper`).
- Example 4 (`main.tex:186, 189`): when $m = 1$, $Z_d = p^k + (\pm p^k d - 1)x$ combines the
  $-x$ and $\pm p^k d x^m$ terms so $a_1 \ne -1$ (refuted at $m = 1, p = 2, k = 2, d = 2$ by
  `not_example4Poly_coeff_one_eq_neg_one_at_one`), while irreducibility still holds for all
  $m \ge 1$.
-/

public section

namespace Papers.arxiv_2301_00107

open Polynomial

private lemma coprime_pow_of_int_deriv_modEq {p r : ℕ} (hp : p.Prime) {z : ℤ}
    (hmod : z ≡ 1 [ZMOD p] ∨ z ≡ -1 [ZMOD p]) :
    Nat.Coprime (p ^ r) z.natAbs := by
  have hndvd : ¬ p ∣ z.natAbs := by
    intro hdvd
    have hz_dvd : (p : ℤ) ∣ z := Int.natCast_dvd.mpr hdvd
    have hp_one : (p : ℤ) ∣ 1 := by
      rcases hmod with h1 | h1
      · have hd1 : (p : ℤ) ∣ z - 1 := h1.symm.dvd
        simpa using dvd_sub hz_dvd hd1
      · have hd1 : (p : ℤ) ∣ z - (-1) := h1.symm.dvd
        simpa using dvd_sub hd1 hz_dvd
    exact hp.not_dvd_one (Int.natCast_dvd.mp hp_one)
  exact (hp.coprime_pow_of_not_dvd hndvd).symm

private lemma isPrimitive_of_coeff_isUnit {f : ℤ[X]} {i : ℕ} (hi : IsUnit (f.coeff i)) :
    f.IsPrimitive := by
  rw [isPrimitive_iff_isUnit_of_C_dvd]
  intro r hr
  rcases hr with ⟨g, rfl⟩
  rw [coeff_C_mul] at hi
  exact isUnit_of_mul_isUnit_left hi

private lemma finset_sum_coeff_int {ι : Type*} (s : Finset ι) (g : ι → ℤ[X]) (i : ℕ) :
    (∑ j ∈ s, g j).coeff i = ∑ j ∈ s, (g j).coeff i :=
  map_sum (lcoeff ℤ i) g s

private lemma eval_finset_sum_int {ι : Type*} (s : Finset ι) (g : ι → ℤ[X]) (x : ℤ) :
    (∑ j ∈ s, g j).eval x = ∑ j ∈ s, (g j).eval x :=
  map_sum (evalRingHom x) g s

private lemma sum_range_split_two {m : ℕ} (hm : 2 ≤ m) (g : ℕ → ℝ) :
    ∑ i ∈ Finset.range m, g i = g 0 + g 1 + ∑ i ∈ Finset.Ico 2 m, g i := by
  have h01 : Finset.range m = insert 0 (insert 1 (Finset.Ico 2 m)) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [h01, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  ring

section Example1

/-- Polynomial family from Example 1: $X = -p + x + s p^{k - m} d x^m$ with $s \in \{1, -1\}$. -/
noncomputable def example1Poly (m k d p : ℕ) (s : ℤ) : ℤ[X] :=
  C (-(p : ℤ)) + X + C (s * ((p : ℤ) ^ (k - m) * d)) * X ^ m

/-- Definitional unfolding of `example1Poly`. -/
theorem example1Poly_def (m k d p : ℕ) (s : ℤ) :
    example1Poly m k d p s = C (-(p : ℤ)) + X + C (s * ((p : ℤ) ^ (k - m) * d)) * X ^ m := by
  delta example1Poly
  rfl

@[simp]
theorem example1Poly_coeff_zero {m : ℕ} (hm : 2 ≤ m) (k d p : ℕ) (s : ℤ) :
    (example1Poly m k d p s).coeff 0 = -(p : ℤ) := by
  rw [example1Poly_def, coeff_add, coeff_add, coeff_C, coeff_X, coeff_C_mul_X_pow]
  split_ifs <;> first | contradiction | omega

@[simp]
theorem example1Poly_coeff_one {m : ℕ} (hm : 2 ≤ m) (k d p : ℕ) (s : ℤ) :
    (example1Poly m k d p s).coeff 1 = 1 := by
  rw [example1Poly_def, coeff_add, coeff_add, coeff_C, coeff_X, coeff_C_mul_X_pow]
  split_ifs <;> first | contradiction | omega

theorem example1Poly_coeff_of_two_le_lt {m i : ℕ} (hi2 : 2 ≤ i) (him : i < m)
    (k d p : ℕ) (s : ℤ) :
    (example1Poly m k d p s).coeff i = 0 := by
  rw [example1Poly_def, coeff_add, coeff_add, coeff_C, coeff_X, coeff_C_mul_X_pow]
  split_ifs <;> omega

@[simp]
theorem example1Poly_coeff_top {m : ℕ} (hm : 2 ≤ m) (k d p : ℕ) (s : ℤ) :
    (example1Poly m k d p s).coeff m = s * ((p : ℤ) ^ (k - m) * d) := by
  rw [example1Poly_def, coeff_add, coeff_add, coeff_C, coeff_X, coeff_C_mul_X_pow]
  split_ifs <;> first | contradiction | omega

theorem example1Poly_natDegree {m k d p : ℕ} (hm : 2 ≤ m) (hp : p.Prime) (hd : 0 < d)
    {s : ℤ} (hs : s = 1 ∨ s = -1) :
    (example1Poly m k d p s).natDegree = m := by
  have hlead_ne : s * ((p : ℤ) ^ (k - m) * d) ≠ 0 := by
    have hp0 : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
    have hd0 : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hd.ne'
    rcases hs with rfl | rfl <;> positivity [pow_ne_zero (k - m) hp0]
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · rw [example1Poly_def]
    have h1 : (C (-(p : ℤ)) + X).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le (by simp) natDegree_X_le)
    have h2 : (C (s * ((p : ℤ) ^ (k - m) * d)) * X ^ m).natDegree ≤ m :=
      (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le m)
    exact (natDegree_add_le _ _).trans (max_le (h1.trans (by omega)) h2)
  · rwa [example1Poly_coeff_top hm]

theorem example1Poly_leadingCoeff {m k d p : ℕ} (hm : 2 ≤ m) (hp : p.Prime) (hd : 0 < d)
    {s : ℤ} (hs : s = 1 ∨ s = -1) :
    (example1Poly m k d p s).leadingCoeff = s * ((p : ℤ) ^ (k - m) * d) := by
  rw [Polynomial.leadingCoeff, example1Poly_natDegree hm hp hd hs, example1Poly_coeff_top hm]

theorem example1Poly_isPrimitive {m : ℕ} (hm : 2 ≤ m) (k d p : ℕ) (s : ℤ) :
    (example1Poly m k d p s).IsPrimitive :=
  isPrimitive_of_coeff_isUnit (i := 1) (by rw [example1Poly_coeff_one hm]; exact isUnit_one)

@[simp]
theorem example1Poly_eval_prime {m k d p : ℕ} (hk : m + 2 ≤ k) :
    ∀ s : ℤ, (example1Poly m k d p s).eval (p : ℤ) = s * ((p : ℤ) ^ k * d) := by
  intro s
  rw [example1Poly_def]
  simp only [eval_add, eval_C, eval_X, eval_mul, eval_pow]
  have hpow : (p : ℤ) ^ (k - m) * (p : ℤ) ^ m = (p : ℤ) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  calc
    -(p : ℤ) + p + s * ((p : ℤ) ^ (k - m) * d) * (p : ℤ) ^ m
        = s * ((p : ℤ) ^ (k - m) * (p : ℤ) ^ m * d) := by ring
    _ = s * ((p : ℤ) ^ k * d) := by rw [hpow]

theorem example1Poly_derivative_eval_prime_mod {m k d p : ℕ} (hm : 2 ≤ m) (hk : m + 2 ≤ k)
    (s : ℤ) :
    (example1Poly m k d p s).derivative.eval (p : ℤ) ≡ 1 [ZMOD p] := by
  rw [example1Poly_def, derivative_add, derivative_add, derivative_C, zero_add, derivative_X,
    derivative_C_mul, derivative_X_pow]
  simp only [eval_add, eval_one, eval_mul, eval_C, eval_pow, eval_X]
  have hpow : (p : ℤ) ^ (k - m) * (p : ℤ) ^ (m - 1) = (p : ℤ) * (p : ℤ) ^ (k - 2) := by
    rw [← pow_add, ← pow_succ', show k - m + (m - 1) = k - 2 + 1 by omega]
  have hfac :
      1 + s * ((p : ℤ) ^ (k - m) * d) * ((m : ℤ) * (p : ℤ) ^ (m - 1)) =
        1 + (p : ℤ) * (s * d * m * (p : ℤ) ^ (k - 2)) := by
    linear_combination s * d * m * hpow
  rw [hfac, Int.modEq_iff_dvd]
  exact ⟨-(s * d * m * (p : ℤ) ^ (k - 2)), by ring⟩

/-- Irreducibility of the trinomial family $X = -p + x + s p^{k - m} d x^m$ when
$k \ge m + 2 \ge 4$, $p$ is prime, $d \ge 1$, $p \ge 1 + d$, and $s \in \{1, -1\}$. -/
theorem irreducible_example1Poly {m k d p : ℕ} (hm : 2 ≤ m) (hk : m + 2 ≤ k) (hp : p.Prime)
    (hd : 0 < d) (hpd : 1 + d ≤ p) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    Irreducible (example1Poly m k d p s) := by
  set f := example1Poly m k d p s
  have hf_prim : f.IsPrimitive := example1Poly_isPrimitive hm k d p s
  have hf_deg : f.natDegree = m := example1Poly_natDegree hm hp hd hs
  have hf_lead : f.leadingCoeff = s * ((p : ℤ) ^ (k - m) * d) :=
    example1Poly_leadingCoeff hm hp hd hs
  have hp_ge2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hsum_eq : ∑ i ∈ Finset.range f.natDegree, |(f.coeff i : ℝ)| * (1 : ℝ) ^ i =
      (p : ℝ) + 1 := by
    rw [hf_deg]
    have hsplit : ∑ i ∈ Finset.range m, |(f.coeff i : ℝ)| =
        |(f.coeff 0 : ℝ)| + |(f.coeff 1 : ℝ)| +
          ∑ i ∈ Finset.Ico 2 m, |(f.coeff i : ℝ)| :=
      sum_range_split_two hm _
    have hzero : ∑ i ∈ Finset.Ico 2 m, |(f.coeff i : ℝ)| = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rcases Finset.mem_Ico.mp hi with ⟨hi2, him⟩
        rw [example1Poly_coeff_of_two_le_lt hi2 him]
        simp
    simp only [one_pow, mul_one]
    rw [hsplit, hzero, add_zero, example1Poly_coeff_zero hm, example1Poly_coeff_one hm]
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    simp [abs_of_nonneg hp0]
  have hlead_abs : |(f.leadingCoeff : ℝ)| * (1 : ℝ) ^ f.natDegree = (p : ℝ) ^ (k - m) * d := by
    rw [hf_lead, one_pow, mul_one]
    have hs_abs : |(s : ℝ)| = 1 := by rcases hs with rfl | rfl <;> simp
    push_cast
    rw [abs_mul, hs_abs, one_mul, abs_of_nonneg (by positivity)]
  have hdom : ∑ i ∈ Finset.range f.natDegree, |(f.coeff i : ℝ)| * (1 : ℝ) ^ i <
      |(f.leadingCoeff : ℝ)| * (1 : ℝ) ^ f.natDegree := by
    rw [hsum_eq, hlead_abs]
    have hkm : 2 ≤ k - m := by omega
    have hp_sq : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ (k - m) := by
      exact_mod_cast Nat.pow_le_pow_right hp.pos hkm
    have hp_sq_gt : (p : ℝ) + 1 < (p : ℝ) ^ 2 := by nlinarith
    calc
      (p : ℝ) + 1 < (p : ℝ) ^ 2 := hp_sq_gt
      _ ≤ (p : ℝ) ^ (k - m) := hp_sq
      _ ≤ (p : ℝ) ^ (k - m) * d := le_mul_of_one_le_right (by positivity) hd_ge1
  have hn : (1 : ℝ) + (d : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpd
  have heval : f.eval (p : ℤ) = (p : ℤ) ^ k * d ∨ f.eval (p : ℤ) = -((p : ℤ) ^ k * d) := by
    rw [example1Poly_eval_prime hk s]
    rcases hs with rfl | rfl
    · exact Or.inl (by ring)
    · exact Or.inr (by ring)
  have hcop : Nat.Coprime (p ^ k) (f.derivative.eval (p : ℤ)).natAbs :=
    coprime_pow_of_int_deriv_modEq hp (Or.inl (example1Poly_derivative_eval_prime_mod hm hk s))
  exact irreducible_of_domCoeff_primePow_mul hf_prim one_pos hdom hd hn hp (by omega)
    heval (Or.inr hcop)

end Example1

section Example2

/-- Shifted polynomial family $Y = \sum_{j=1}^{m-1} (x - p)^j + s p^{2k - 1} d x^m$. -/
noncomputable def example2Poly (m k d p : ℕ) (s : ℤ) : ℤ[X] :=
  (∑ j ∈ Finset.Icc 1 (m - 1), (X - C (p : ℤ)) ^ j) + C (s * ((p : ℤ) ^ (2 * k - 1) * d)) * X ^ m

/-- Definitional unfolding of `example2Poly`. -/
theorem example2Poly_def (m k d p : ℕ) (s : ℤ) :
    example2Poly m k d p s =
      (∑ j ∈ Finset.Icc 1 (m - 1), (X - C (p : ℤ)) ^ j) +
        C (s * ((p : ℤ) ^ (2 * k - 1) * d)) * X ^ m := by
  delta example2Poly
  rfl

private lemma coeff_X_sub_C_pow (c : ℤ) (j i : ℕ) :
    ((X - C c) ^ j).coeff i = if i ≤ j then (Nat.choose j i : ℤ) * (-c) ^ (j - i) else 0 := by
  have hsub : X - C c = X + C (-c) := by rw [sub_eq_add_neg, map_neg]
  rw [hsub, add_pow]
  have hsum : ∑ l ∈ Finset.range (j + 1), X ^ l * C (-c) ^ (j - l) * (Nat.choose j l : ℤ[X]) =
      ∑ l ∈ Finset.range (j + 1), C ((Nat.choose j l : ℤ) * (-c) ^ (j - l)) * X ^ l := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← map_pow, ← C_eq_natCast, map_mul]
    ring
  rw [hsum, finset_sum_coeff_int]
  have hterm : ∀ l ∈ Finset.range (j + 1),
      (C ((Nat.choose j l : ℤ) * (-c) ^ (j - l)) * X ^ l).coeff i =
        if l = i then (Nat.choose j i : ℤ) * (-c) ^ (j - i) else 0 := by
    intro l _
    rw [coeff_C_mul_X_pow]
    by_cases hli : l = i
    · subst hli; simp
    · simp [Ne.symm hli, hli]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp only [Finset.mem_range]
  by_cases hij : i ≤ j
  · simp [hij, Nat.lt_add_one_iff.mpr hij]
  · simp [hij, show ¬ i < j + 1 by omega]

/-- Exact formula for the constant coefficient of `example2Poly`:
$a_0 = \sum_{j=1}^{m-1} (-p)^j$ for $m \ge 2$ (starting at $j = 1$). -/
theorem example2Poly_coeff_zero {m : ℕ} (hm : 2 ≤ m) (k d p : ℕ) (s : ℤ) :
    (example2Poly m k d p s).coeff 0 = ∑ j ∈ Finset.Icc 1 (m - 1), (-(p : ℤ)) ^ j := by
  rw [example2Poly_def, coeff_add, coeff_C_mul_X_pow]
  split_ifs with hm0
  · exfalso; omega
  · rw [add_zero, finset_sum_coeff_int]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [coeff_X_sub_C_pow]
    simp

/-- Exact binomial expansion for the coefficients $a_i$ ($0 < i < m$) of `example2Poly`:
$a_i = \sum_{j=i}^{m-1} \binom{j}{i} (-p)^{j-i}$. -/
theorem example2Poly_coeff_of_pos_lt {m i : ℕ} (hi1 : 1 ≤ i) (him : i < m)
    (k d p : ℕ) (s : ℤ) :
    (example2Poly m k d p s).coeff i =
      ∑ j ∈ Finset.Icc i (m - 1), (Nat.choose j i : ℤ) * (-(p : ℤ)) ^ (j - i) := by
  rw [example2Poly_def, coeff_add, coeff_C_mul_X_pow]
  split_ifs with him_eq
  · exfalso; omega
  · rw [add_zero, finset_sum_coeff_int]
    have h1 : ∑ j ∈ Finset.Icc 1 (m - 1), ((X - C (p : ℤ)) ^ j).coeff i =
        ∑ j ∈ Finset.Icc 1 (m - 1),
          if i ≤ j then (Nat.choose j i : ℤ) * (-(p : ℤ)) ^ (j - i) else 0 :=
      Finset.sum_congr rfl fun j _ ↦ coeff_X_sub_C_pow (p : ℤ) j i
    rw [h1, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega

theorem example2Poly_coeff_pred {m : ℕ} (hm : 2 ≤ m) (k d p : ℕ) (s : ℤ) :
    (example2Poly m k d p s).coeff (m - 1) = 1 := by
  rw [example2Poly_coeff_of_pos_lt (by omega) (by omega)]
  simp

theorem example2Poly_coeff_top {m : ℕ} (hm : 2 ≤ m) (k d p : ℕ) (s : ℤ) :
    (example2Poly m k d p s).coeff m = s * ((p : ℤ) ^ (2 * k - 1) * d) := by
  rw [example2Poly_def, coeff_add, coeff_C_mul_X_pow]
  split_ifs with hmm
  · rw [finset_sum_coeff_int]
    have h0 : ∑ j ∈ Finset.Icc 1 (m - 1), ((X - C (p : ℤ)) ^ j).coeff m = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjm : j ≤ m - 1 := (Finset.mem_Icc.mp hj).2
      rw [coeff_X_sub_C_pow]
      split_ifs with hmj
      · exfalso; omega
      · rfl
    rw [h0, zero_add]
  · exact absurd rfl hmm

theorem example2Poly_natDegree {m k d p : ℕ} (hm : 2 ≤ m) (hp : p.Prime) (hd : 0 < d)
    {s : ℤ} (hs : s = 1 ∨ s = -1) :
    (example2Poly m k d p s).natDegree = m := by
  have hlead_ne : s * ((p : ℤ) ^ (2 * k - 1) * d) ≠ 0 := by
    have hp0 : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
    have hd0 : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hd.ne'
    rcases hs with rfl | rfl <;> positivity [pow_ne_zero (2 * k - 1) hp0]
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · rw [example2Poly_def]
    have hsum_deg : (∑ j ∈ Finset.Icc 1 (m - 1), (X - C (p : ℤ)) ^ j).natDegree ≤ m := by
      refine (natDegree_sum_le _ _).trans ?_
      refine Finset.sup_le fun j hj ↦ ?_
      have hjm : j ≤ m - 1 := (Finset.mem_Icc.mp hj).2
      have hsub_deg : (X - C (p : ℤ)).natDegree ≤ 1 := by
        rw [sub_eq_add_neg]
        exact (natDegree_add_le _ _).trans (max_le natDegree_X_le (by simp))
      exact (natDegree_pow_le.trans (Nat.mul_le_mul_left j hsub_deg)).trans (by omega)
    have htop_deg : (C (s * ((p : ℤ) ^ (2 * k - 1) * d)) * X ^ m).natDegree ≤ m :=
      (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le m)
    exact (natDegree_add_le _ _).trans (max_le hsum_deg htop_deg)
  · rwa [example2Poly_coeff_top hm]

theorem example2Poly_leadingCoeff {m k d p : ℕ} (hm : 2 ≤ m) (hp : p.Prime) (hd : 0 < d)
    {s : ℤ} (hs : s = 1 ∨ s = -1) :
    (example2Poly m k d p s).leadingCoeff = s * ((p : ℤ) ^ (2 * k - 1) * d) := by
  rw [Polynomial.leadingCoeff, example2Poly_natDegree hm hp hd hs, example2Poly_coeff_top hm]

theorem example2Poly_isPrimitive {m : ℕ} (hm : 2 ≤ m) (k d p : ℕ) (s : ℤ) :
    (example2Poly m k d p s).IsPrimitive :=
  isPrimitive_of_coeff_isUnit (i := m - 1)
    (by rw [example2Poly_coeff_pred hm]; exact isUnit_one)

@[simp]
theorem example2Poly_eval_prime {m k : ℕ} (hm : 2 ≤ m) (hk : 0 < k) (d p : ℕ) (s : ℤ) :
    (example2Poly m k d p s).eval (p : ℤ) = s * ((p : ℤ) ^ (2 * k + m - 1) * d) := by
  rw [example2Poly_def, eval_add, eval_finset_sum_int]
  have hsum0 : ∑ j ∈ Finset.Icc 1 (m - 1), ((X - C (p : ℤ)) ^ j).eval (p : ℤ) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    simp [zero_pow (by omega : j ≠ 0)]
  rw [hsum0, zero_add]
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  have hpow : (p : ℤ) ^ (2 * k - 1) * (p : ℤ) ^ m = (p : ℤ) ^ (2 * k + m - 1) := by
    rw [← pow_add, show 2 * k - 1 + m = 2 * k + m - 1 by omega]
  calc
    s * ((p : ℤ) ^ (2 * k - 1) * d) * (p : ℤ) ^ m
        = s * ((p : ℤ) ^ (2 * k - 1) * (p : ℤ) ^ m * d) := by ring
    _ = s * ((p : ℤ) ^ (2 * k + m - 1) * d) := by rw [hpow]

theorem example2Poly_derivative_eval_prime_mod {m k d p : ℕ} (hm : 2 ≤ m) (hk : m ≤ k)
    (s : ℤ) :
    (example2Poly m k d p s).derivative.eval (p : ℤ) ≡ 1 [ZMOD p] := by
  rw [example2Poly_def, derivative_add, derivative_sum, derivative_C_mul, derivative_X_pow]
  rw [eval_add, eval_finset_sum_int]
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  have hderiv_j : ∀ j ∈ Finset.Icc 1 (m - 1),
      ((X - C (p : ℤ)) ^ j).derivative.eval (p : ℤ) = if j = 1 then 1 else 0 := by
    intro j _
    rw [derivative_X_sub_C_pow]
    simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X, sub_self]
    split_ifs with hj1
    · simp [hj1]
    · rcases Nat.eq_zero_or_pos (j - 1) with h0 | hpos
      · have : j = 0 := by omega
        simp [this]
      · rw [zero_pow hpos.ne', mul_zero]
  have hsum1 : ∑ j ∈ Finset.Icc 1 (m - 1), ((X - C (p : ℤ)) ^ j).derivative.eval (p : ℤ) = 1 := by
    rw [Finset.sum_congr rfl hderiv_j, Finset.sum_ite_eq']
    simp [show 1 ≤ m - 1 by omega]
  rw [hsum1]
  have hk_ge2 : 2 ≤ k := by omega
  have hpow : (p : ℤ) ^ (2 * k - 1) * (p : ℤ) ^ (m - 1) = (p : ℤ) * (p : ℤ) ^ (2 * k + m - 3) := by
    rw [← pow_add, ← pow_succ', show 2 * k - 1 + (m - 1) = 2 * k + m - 3 + 1 by omega]
  have hfac :
      1 + s * ((p : ℤ) ^ (2 * k - 1) * d) * ((m : ℤ) * (p : ℤ) ^ (m - 1)) =
        1 + (p : ℤ) * (s * d * m * (p : ℤ) ^ (2 * k + m - 3)) := by
    linear_combination s * d * m * hpow
  rw [hfac, Int.modEq_iff_dvd]
  exact ⟨-(s * d * m * (p : ℤ) ^ (2 * k + m - 3)), by ring⟩

/-- Sharp sum-of-moduli upper bound for `example2Poly`:
$\sum_{i=0}^{m-1} |a_i| \le (1 + p)\frac{(1 + p)^{m - 1} - 1}{p}$ for $m \ge 2$ and $p > 0$. -/
theorem example2Poly_sum_abs_le {m : ℕ} (hm : 2 ≤ m) (k d : ℕ) {p : ℕ} (hp : 0 < p) (s : ℤ) :
    ∑ i ∈ Finset.range m, |((example2Poly m k d p s).coeff i : ℝ)| ≤
      (1 + (p : ℝ)) * (((1 + (p : ℝ)) ^ (m - 1) - 1) / (p : ℝ)) := by
  have hterm_le : ∀ i ∈ Finset.range m,
      |((example2Poly m k d p s).coeff i : ℝ)| ≤
        ∑ j ∈ Finset.Icc 1 (m - 1),
          if i ≤ j then (Nat.choose j i : ℝ) * (p : ℝ) ^ (j - i) else 0 := by
    intro i hi
    have him : i < m := Finset.mem_range.mp hi
    rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · rw [example2Poly_coeff_zero hm]
      push_cast
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.choose_zero_right, Nat.sub_zero, abs_pow, abs_neg]
      simp [abs_of_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
    · rw [example2Poly_coeff_of_pos_lt hi_pos him]
      push_cast
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have h1 :
          ∑ j ∈ Finset.Icc i (m - 1),
              |(Nat.choose j i : ℝ) * (-(p : ℝ)) ^ (j - i)| =
            ∑ j ∈ Finset.Icc 1 (m - 1),
              if i ≤ j then (Nat.choose j i : ℝ) * (p : ℝ) ^ (j - i) else 0 := by
        rw [← Finset.sum_filter]
        have hf : (Finset.Icc 1 (m - 1)).filter (i ≤ ·) = Finset.Icc i (m - 1) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_Icc]
          omega
        rw [hf]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [abs_mul, abs_pow, abs_neg, abs_of_nonneg (Nat.cast_nonneg _),
          abs_of_nonneg (Nat.cast_nonneg _)]
      exact h1.le
  have hsum_le :
      ∑ i ∈ Finset.range m, |((example2Poly m k d p s).coeff i : ℝ)| ≤
        ∑ j ∈ Finset.Icc 1 (m - 1), (1 + (p : ℝ)) ^ j := by
    refine (Finset.sum_le_sum hterm_le).trans_eq ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m - 1 := (Finset.mem_Icc.mp hj).2
    rw [← Finset.sum_filter]
    have hfilt : (Finset.range m).filter (· ≤ j) = Finset.range (j + 1) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hfilt, add_pow]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mul_comm]
  have hgeom :
      ∑ j ∈ Finset.Icc 1 (m - 1), (1 + (p : ℝ)) ^ j =
        (1 + (p : ℝ)) * (((1 + (p : ℝ)) ^ (m - 1) - 1) / (p : ℝ)) := by
    have him : Finset.Icc 1 (m - 1) = (Finset.range (m - 1)).map
        ⟨Nat.succ, Nat.succ_injective⟩ := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨j - 1, by omega, by omega⟩
      · rintro ⟨t, ht, rfl⟩
        omega
    rw [him, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, pow_succ', ← Finset.mul_sum]
    have hp_ne : (1 + (p : ℝ)) ≠ 1 := by
      have : (0 : ℝ) < p := Nat.cast_pos.mpr hp
      linarith
    rw [geom_sum_eq hp_ne (m - 1)]
    ring_nf
  exact hsum_le.trans_eq hgeom

/-- Irreducibility of $Y = \sum_{j=1}^{m-1}(x - p)^j + s p^{2k - 1} d x^m$ when
$k \ge m \ge 2$, $p$ is prime, $d \ge 1$, $p \ge 1 + d$, and $s \in \{1, -1\}$. -/
theorem irreducible_example2Poly {m k d p : ℕ} (hm : 2 ≤ m) (hk : m ≤ k) (hp : p.Prime)
    (hd : 0 < d) (hpd : 1 + d ≤ p) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    Irreducible (example2Poly m k d p s) := by
  set f := example2Poly m k d p s
  have hf_prim : f.IsPrimitive := example2Poly_isPrimitive hm k d p s
  have hf_deg : f.natDegree = m := example2Poly_natDegree hm hp hd hs
  have hf_lead : f.leadingCoeff = s * ((p : ℤ) ^ (2 * k - 1) * d) :=
    example2Poly_leadingCoeff hm hp hd hs
  have hp_pos_R : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp_ge2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hsum_le := example2Poly_sum_abs_le hm k d hp.pos s
  have h1p_lt_sq : 1 + (p : ℝ) < (p : ℝ) ^ 2 := by nlinarith
  have hpow_lt : (1 + (p : ℝ)) ^ m < ((p : ℝ) ^ 2) ^ m :=
    pow_lt_pow_left₀ h1p_lt_sq (by positivity) (by omega)
  have hpow_2m : ((p : ℝ) ^ 2) ^ m = (p : ℝ) ^ (2 * m) := by rw [← pow_mul]
  have hpow_le_k : (p : ℝ) ^ (2 * m - 1) ≤ (p : ℝ) ^ (2 * k - 1) := by
    exact_mod_cast Nat.pow_le_pow_right hp.pos (by omega)
  have hdiv_lt : (1 + (p : ℝ)) * (((1 + (p : ℝ)) ^ (m - 1) - 1) / (p : ℝ)) <
      (1 + (p : ℝ)) ^ m / (p : ℝ) := by
    have hnum_eq : (1 + (p : ℝ)) * ((1 + (p : ℝ)) ^ (m - 1) - 1) =
        (1 + (p : ℝ)) ^ m - (1 + (p : ℝ)) := by
      rw [mul_sub, ← pow_succ', show m - 1 + 1 = m by omega, mul_one]
    rw [← mul_div_assoc, hnum_eq, div_lt_div_iff_of_pos_right hp_pos_R]
    linarith
  have hpow_div : (p : ℝ) ^ (2 * m) * d / (p : ℝ) = (p : ℝ) ^ (2 * m - 1) * d := by
    have hsplit : (p : ℝ) ^ (2 * m) = (p : ℝ) * (p : ℝ) ^ (2 * m - 1) := by
      rw [← pow_succ', show 2 * m - 1 + 1 = 2 * m by omega]
    rw [hsplit, mul_assoc, mul_div_cancel_left₀ _ hp_pos_R.ne']
  have hlead_abs : |(f.leadingCoeff : ℝ)| * (1 : ℝ) ^ f.natDegree = (p : ℝ) ^ (2 * k - 1) * d := by
    rw [hf_lead, one_pow, mul_one]
    have hs_abs : |(s : ℝ)| = 1 := by rcases hs with rfl | rfl <;> simp
    push_cast
    rw [abs_mul, hs_abs, one_mul, abs_of_nonneg (by positivity)]
  have hdom : ∑ i ∈ Finset.range f.natDegree, |(f.coeff i : ℝ)| * (1 : ℝ) ^ i <
      |(f.leadingCoeff : ℝ)| * (1 : ℝ) ^ f.natDegree := by
    rw [hlead_abs, hf_deg]
    simp only [one_pow, mul_one]
    calc
      ∑ i ∈ Finset.range m, |(f.coeff i : ℝ)|
          ≤ (1 + (p : ℝ)) * (((1 + (p : ℝ)) ^ (m - 1) - 1) / (p : ℝ)) := hsum_le
      _ < (1 + (p : ℝ)) ^ m / (p : ℝ) := hdiv_lt
      _ < ((p : ℝ) ^ 2) ^ m / (p : ℝ) := div_lt_div_of_pos_right hpow_lt hp_pos_R
      _ ≤ (p : ℝ) ^ (2 * m) * d / (p : ℝ) := by
            rw [hpow_2m]
            exact div_le_div_of_nonneg_right
              (le_mul_of_one_le_right (by positivity) hd_ge1) hp_pos_R.le
      _ = (p : ℝ) ^ (2 * m - 1) * d := hpow_div
      _ ≤ (p : ℝ) ^ (2 * k - 1) * d := mul_le_mul_of_nonneg_right hpow_le_k (by positivity)
  have hn : (1 : ℝ) + (d : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpd
  have heval : f.eval (p : ℤ) = (p : ℤ) ^ (2 * k + m - 1) * d ∨
      f.eval (p : ℤ) = -((p : ℤ) ^ (2 * k + m - 1) * d) := by
    rw [example2Poly_eval_prime hm (by omega) d p s]
    rcases hs with rfl | rfl
    · exact Or.inl (by ring)
    · exact Or.inr (by ring)
  have hcop : Nat.Coprime (p ^ (2 * k + m - 1)) (f.derivative.eval (p : ℤ)).natAbs :=
    coprime_pow_of_int_deriv_modEq hp (Or.inl (example2Poly_derivative_eval_prime_mod hm hk s))
  exact irreducible_of_domCoeff_primePow_mul hf_prim one_pos hdom hd hn hp (by omega)
    heval (Or.inr hcop)

/-- Counterexample showing that the constant coefficient $a_0$ of `example2Poly` does not
include a $j = 0$ binomial summand: at $m = 3, k = 3, d = 1, p = 2, s = 1$, $a_0 = 2 \ne 3$. -/
theorem not_example2Poly_coeff_zero_from_zero :
    (example2Poly 3 3 1 2 1).coeff 0 ≠
      ∑ j ∈ Finset.range 3, (Nat.choose j 0 : ℤ) * (-(2 : ℤ)) ^ (j - 0) := by
  rw [example2Poly_coeff_zero (by decide)]
  decide

/-- Counterexample showing that the sum-of-moduli bound for `example2Poly` is strict in
general: at $m = 3, k = 3, d = 1, p = 2, s = 1$, $\sum_{i=0}^2 |a_i| = 6 \ne 12$. -/
theorem not_example2Poly_sum_abs_eq_upper :
    ∑ i ∈ Finset.range 3, |((example2Poly 3 3 1 2 1).coeff i : ℝ)| ≠
      (1 + (2 : ℝ)) * (((1 + (2 : ℝ)) ^ (3 - 1) - 1) / (2 : ℝ)) := by
  have hsum : ∑ i ∈ Finset.range 3, |((example2Poly 3 3 1 2 1).coeff i : ℝ)| = 6 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    rw [example2Poly_coeff_zero (by decide), example2Poly_coeff_of_pos_lt (by decide) (by decide),
      example2Poly_coeff_of_pos_lt (by decide) (by decide)]
    norm_num [Finset.sum_Icc_succ_top]
  rw [hsum]
  norm_num

end Example2

section Example4

/-- Polynomial family $Z_d = p^k - x + s (p^k d) x^m$ with $s \in \{1, -1\}$. -/
noncomputable def example4Poly (p k d m : ℕ) (s : ℤ) : ℤ[X] :=
  C ((p : ℤ) ^ k) - X + C (s * ((p : ℤ) ^ k * d)) * X ^ m

/-- Definitional unfolding of `example4Poly`. -/
theorem example4Poly_def (p k d m : ℕ) (s : ℤ) :
    example4Poly p k d m s = C ((p : ℤ) ^ k) - X + C (s * ((p : ℤ) ^ k * d)) * X ^ m := by
  delta example4Poly
  rfl

@[simp]
theorem example4Poly_coeff_zero {m : ℕ} (hm : 0 < m) (p k d : ℕ) (s : ℤ) :
    (example4Poly p k d m s).coeff 0 = (p : ℤ) ^ k := by
  rw [example4Poly_def, coeff_add, coeff_sub, coeff_C, coeff_X, coeff_C_mul_X_pow]
  split_ifs <;> first | contradiction | omega

theorem example4Poly_coeff_one_of_two_le {m : ℕ} (hm : 2 ≤ m) (p k d : ℕ) (s : ℤ) :
    (example4Poly p k d m s).coeff 1 = -1 := by
  rw [example4Poly_def, coeff_add, coeff_sub, coeff_C, coeff_X, coeff_C_mul_X_pow]
  split_ifs <;> first | contradiction | omega

theorem example4Poly_coeff_of_two_le_lt {m i : ℕ} (hi2 : 2 ≤ i) (him : i < m)
    (p k d : ℕ) (s : ℤ) :
    (example4Poly p k d m s).coeff i = 0 := by
  rw [example4Poly_def, coeff_add, coeff_sub, coeff_C, coeff_X, coeff_C_mul_X_pow]
  split_ifs <;> omega

theorem example4Poly_coeff_top_of_two_le {m : ℕ} (hm : 2 ≤ m) (p k d : ℕ) (s : ℤ) :
    (example4Poly p k d m s).coeff m = s * ((p : ℤ) ^ k * d) := by
  rw [example4Poly_def, coeff_add, coeff_sub, coeff_C, coeff_X, coeff_C_mul_X_pow]
  split_ifs <;> first | contradiction | omega

theorem example4Poly_coeff_one_eq_one (p k d : ℕ) (s : ℤ) :
    (example4Poly p k d 1 s).coeff 1 = s * ((p : ℤ) ^ k * d) - 1 := by
  rw [example4Poly_def, coeff_add, coeff_sub, coeff_C, coeff_X, pow_one, coeff_C_mul_X]
  split_ifs <;> first | contradiction | omega

theorem example4Poly_natDegree {p k d m : ℕ} (hp : p.Prime) (hk : 2 ≤ k) (hm : 0 < m)
    (hd : 2 ≤ d) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    (example4Poly p k d m s).natDegree = m := by
  have hpk_ge4 : (4 : ℤ) ≤ (p : ℤ) ^ k := by
    exact_mod_cast (Nat.pow_le_pow_left hp.two_le k).trans'
      (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk)
  have hd2 : (2 : ℤ) ≤ d := by exact_mod_cast hd
  have hsub1 : (C ((p : ℤ) ^ k) - X).natDegree ≤ 1 := by
    rw [sub_eq_add_neg]
    exact (natDegree_add_le _ _).trans (max_le (by simp) (by simp))
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with h1 | hm2
  · have hm1 : m = 1 := h1.symm
    subst hm1
    have hc1 : (example4Poly p k d 1 s).coeff 1 ≠ 0 := by
      rw [example4Poly_coeff_one_eq_one]
      rcases hs with rfl | rfl <;> nlinarith
    refine natDegree_eq_of_le_of_coeff_ne_zero ?_ hc1
    rw [example4Poly_def]
    have h2 : (C (s * ((p : ℤ) ^ k * d)) * X ^ 1).natDegree ≤ 1 :=
      (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le 1)
    exact (natDegree_add_le _ _).trans (max_le hsub1 h2)
  · have hcm : (example4Poly p k d m s).coeff m ≠ 0 := by
      rw [example4Poly_coeff_top_of_two_le hm2]
      rcases hs with rfl | rfl <;> nlinarith
    refine natDegree_eq_of_le_of_coeff_ne_zero ?_ hcm
    rw [example4Poly_def]
    have h2 : (C (s * ((p : ℤ) ^ k * d)) * X ^ m).natDegree ≤ m :=
      (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le m)
    exact (natDegree_add_le _ _).trans (max_le (hsub1.trans (by omega)) h2)

theorem example4Poly_isPrimitive {p k d m : ℕ} (hm : 0 < m) (s : ℤ) :
    (example4Poly p k d m s).IsPrimitive := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with h1 | hm2
  · have hm1 : m = 1 := h1.symm
    subst hm1
    rw [isPrimitive_iff_isUnit_of_C_dvd]
    rintro r ⟨g, hg⟩
    have h0 : r ∣ (example4Poly p k d 1 s).coeff 0 := ⟨g.coeff 0, by rw [hg, coeff_C_mul]⟩
    have h1 : r ∣ (example4Poly p k d 1 s).coeff 1 := ⟨g.coeff 1, by rw [hg, coeff_C_mul]⟩
    rw [example4Poly_coeff_zero one_pos] at h0
    rw [example4Poly_coeff_one_eq_one] at h1
    have hmul : r ∣ s * d * (p : ℤ) ^ k := dvd_mul_of_dvd_right h0 (s * d)
    have hr1 : r ∣ 1 := by
      have hsub := dvd_sub hmul h1
      have heq : s * d * (p : ℤ) ^ k - (s * ((p : ℤ) ^ k * d) - 1) = 1 := by ring
      rwa [heq] at hsub
    exact isUnit_of_dvd_one hr1
  · exact isPrimitive_of_coeff_isUnit (i := 1)
      (by rw [example4Poly_coeff_one_of_two_le hm2]; exact isUnit_neg_one)

@[simp]
theorem example4Poly_eval_primePow (p k d m : ℕ) (s : ℤ) :
    (example4Poly p k d m s).eval ((p : ℤ) ^ k) = s * ((p : ℤ) ^ (k * (1 + m)) * d) := by
  rw [example4Poly_def]
  simp only [eval_add, eval_sub, eval_C, eval_X, eval_mul, eval_pow]
  have hpow : (p : ℤ) ^ k * ((p : ℤ) ^ k) ^ m = (p : ℤ) ^ (k * (1 + m)) := by
    rw [← pow_mul, ← pow_add, show k + k * m = k * (1 + m) by ring]
  calc
    (p : ℤ) ^ k - (p : ℤ) ^ k + s * ((p : ℤ) ^ k * d) * ((p : ℤ) ^ k) ^ m
        = s * ((p : ℤ) ^ k * ((p : ℤ) ^ k) ^ m * d) := by ring
    _ = s * ((p : ℤ) ^ (k * (1 + m)) * d) := by rw [hpow]

theorem example4Poly_derivative_eval_primePow_mod {p k d m : ℕ} (hk : 2 ≤ k) (hm : 0 < m)
    (s : ℤ) :
    (example4Poly p k d m s).derivative.eval ((p : ℤ) ^ k) ≡ -1 [ZMOD p] := by
  rw [example4Poly_def, derivative_add, derivative_sub, derivative_C, zero_sub, derivative_X,
    derivative_C_mul, derivative_X_pow]
  simp only [eval_add, eval_neg, eval_one, eval_mul, eval_C, eval_pow, eval_X]
  have hkm_pos : 0 < k * m := Nat.mul_pos (by omega) hm
  have hpow : (p : ℤ) ^ k * ((p : ℤ) ^ k) ^ (m - 1) = (p : ℤ) * (p : ℤ) ^ (k * m - 1) := by
    rw [← pow_mul, ← pow_add, ← pow_succ']
    congr 1
    calc
      k + k * (m - 1) = k * (1 + (m - 1)) := by ring
      _ = k * m := by rw [show 1 + (m - 1) = m by omega]
      _ = k * m - 1 + 1 := (Nat.sub_add_cancel hkm_pos).symm
  have hfac :
      -1 + s * ((p : ℤ) ^ k * d) * ((m : ℤ) * ((p : ℤ) ^ k) ^ (m - 1)) =
        -1 + (p : ℤ) * (s * d * m * (p : ℤ) ^ (k * m - 1)) := by
    linear_combination s * d * m * hpow
  rw [hfac, Int.modEq_iff_dvd]
  exact ⟨-(s * d * m * (p : ℤ) ^ (k * m - 1)), by ring⟩

/-- Irreducibility of $Z_d = p^k - x + s (p^k d) x^m$ for all $m \ge 1$, $k \ge 2$, prime $p$,
$2 \le d \le p^k - 1$, and $s \in \{1, -1\}$. -/
theorem irreducible_example4Poly {p k d m : ℕ} (hp : p.Prime) (hk : 2 ≤ k) (hm : 0 < m)
    (hd_lo : 2 ≤ d) (hd_hi : d ≤ p ^ k - 1) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    Irreducible (example4Poly p k d m s) := by
  set f := example4Poly p k d m s
  have hf_prim : f.IsPrimitive := example4Poly_isPrimitive hm s
  have hf_deg : f.natDegree = m := example4Poly_natDegree hp hk hm hd_lo hs
  have hpk_ge4 : 4 ≤ p ^ k :=
    (Nat.pow_le_pow_left hp.two_le k).trans' (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk)
  have hd_pos : 0 < d := by omega
  have hdom : ∑ i ∈ Finset.range f.natDegree, |(f.coeff i : ℝ)| * (1 : ℝ) ^ i <
      |(f.leadingCoeff : ℝ)| * (1 : ℝ) ^ f.natDegree := by
    rw [hf_deg]
    simp only [one_pow, mul_one]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with h1 | hm2
    · have hm1 : m = 1 := h1.symm
      subst hm1
      rw [Finset.sum_range_one, example4Poly_coeff_zero one_pos, Polynomial.leadingCoeff,
        hf_deg, example4Poly_coeff_one_eq_one]
      have hpk_R : (4 : ℝ) ≤ (p : ℝ) ^ k := by exact_mod_cast hpk_ge4
      have hd_R : (2 : ℝ) ≤ d := by exact_mod_cast hd_lo
      rcases hs with rfl | rfl
      · push_cast
        have hpos : 0 ≤ (1 : ℝ) * ((p : ℝ) ^ k * d) - 1 := by nlinarith
        rw [abs_of_nonneg (by positivity), abs_of_nonneg hpos]
        nlinarith
      · push_cast
        have hneg : (-1 : ℝ) * ((p : ℝ) ^ k * d) - 1 ≤ 0 := by nlinarith
        rw [abs_of_nonneg (by positivity), abs_of_nonpos hneg]
        nlinarith
    · have hsplit : ∑ i ∈ Finset.range m, |(f.coeff i : ℝ)| =
          |(f.coeff 0 : ℝ)| + |(f.coeff 1 : ℝ)| + ∑ i ∈ Finset.Ico 2 m, |(f.coeff i : ℝ)| :=
        sum_range_split_two hm2 _
      have hzero : ∑ i ∈ Finset.Ico 2 m, |(f.coeff i : ℝ)| = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          rcases Finset.mem_Ico.mp hi with ⟨hi2, him⟩
          rw [example4Poly_coeff_of_two_le_lt hi2 him]
          simp
      rw [hsplit, hzero, add_zero, example4Poly_coeff_zero hm,
        example4Poly_coeff_one_of_two_le hm2, Polynomial.leadingCoeff, hf_deg,
        example4Poly_coeff_top_of_two_le hm2]
      have hs_abs : |(s : ℝ)| = 1 := by rcases hs with rfl | rfl <;> simp
      have hpk_R : (4 : ℝ) ≤ (p : ℝ) ^ k := by exact_mod_cast hpk_ge4
      have hd_R : (2 : ℝ) ≤ d := by exact_mod_cast hd_lo
      push_cast
      rw [abs_of_nonneg (by positivity), abs_neg, abs_one, abs_mul, hs_abs, one_mul,
        abs_of_nonneg (by positivity)]
      nlinarith
  have hn : (1 : ℝ) + (d : ℝ) ≤ ((p ^ k : ℕ) : ℝ) := by
    have hle : 1 + d ≤ p ^ k := by omega
    push_cast
    exact_mod_cast hle
  have heval : f.eval ((p ^ k : ℕ) : ℤ) = (p : ℤ) ^ (k * (1 + m)) * d ∨
      f.eval ((p ^ k : ℕ) : ℤ) = -((p : ℤ) ^ (k * (1 + m)) * d) := by
    push_cast
    rw [example4Poly_eval_primePow]
    rcases hs with rfl | rfl
    · exact Or.inl (by ring)
    · exact Or.inr (by ring)
  have hcop : Nat.Coprime (p ^ (k * (1 + m))) (f.derivative.eval ((p ^ k : ℕ) : ℤ)).natAbs := by
    push_cast
    exact coprime_pow_of_int_deriv_modEq hp
      (Or.inr (example4Poly_derivative_eval_primePow_mod hk hm s))
  exact irreducible_of_domCoeff_primePow_mul hf_prim one_pos hdom hd_pos hn hp
    (Nat.mul_pos (by omega) (by omega)) heval (Or.inr hcop)

/-- Irreducibility of the boundary polynomial $Z_{p^k - 1}$ for prime $p$, $k \ge 2$,
$m \ge 1$, and $s \in \{1, -1\}$. -/
theorem irreducible_example4Poly_pred {p k m : ℕ} (hp : p.Prime) (hk : 2 ≤ k) (hm : 0 < m)
    {s : ℤ} (hs : s = 1 ∨ s = -1) :
    Irreducible (example4Poly p k (p ^ k - 1) m s) := by
  have hpk_ge4 : 4 ≤ p ^ k :=
    (Nat.pow_le_pow_left hp.two_le k).trans' (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk)
  exact irreducible_example4Poly hp hk hm (by omega) le_rfl hs

/-- Counterexample at $m = 1$ showing that $Z_d$ combines the $-x$ and $s p^k d x$ terms: at
$p = 2, k = 2, d = 2, m = 1, s = 1$, $a_1 = 7 \ne -1$ and $|a_0| = 4 \ne 2^2 + 1$. -/
theorem not_example4Poly_coeff_one_eq_neg_one_at_one :
    (example4Poly 2 2 2 1 1).coeff 1 ≠ -1 ∧
      ∑ i ∈ Finset.range 1, |((example4Poly 2 2 2 1 1).coeff i : ℝ)| ≠ (2 : ℝ) ^ 2 + 1 := by
  constructor
  · rw [example4Poly_coeff_one_eq_one]
    decide
  · rw [Finset.sum_range_one, example4Poly_coeff_zero one_pos]
    norm_num

end Example4

end Papers.arxiv_2301_00107
