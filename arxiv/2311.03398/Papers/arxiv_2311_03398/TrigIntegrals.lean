module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hayato Isa, "Generalized Werner's formula
   and the connection between trigonometry with target sum problems", arXiv:2311.03398 (v1),
   https://arxiv.org/abs/2311.03398. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2311_03398.GeneralizedWerner
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Trigonometric Product Integrals and Target Sum Counts

This module establishes the two main theorems of the paper connecting target sum counts $T(X_n)$
and $T_{e,m}(X_n)$ with definite integrals of products of sines and cosines:

- `Papers.arxiv_2311_03398.targetSum_eq_integral_prod_cos`: Theorem 5 of the paper,
  $T(X_n) = \frac{2^n}{\pi} \int_0^\pi \prod_{i=0}^n \cos(b_i x)\,dx$.
- `Papers.arxiv_2311_03398.integral_prod_sin_cos_eq`: Theorem 6 of the paper (including the
  factor of $\pi$ in the odd-$m$ branches), expressing
  $\int_{-q\pi}^{p\pi} \prod_{i=0}^m \sin(b_i x) \prod_{i=m+1}^n \cos(b_i x)\,dx$ for even
  $p + q$ in terms of $T(X_n)$ and $T_{e,m}(X_n)$ according to $m \bmod 4$.
- `Papers.arxiv_2311_03398.theorem6_literal_counterexample`: concrete verification on
  $n = 1, m = 1, b = (1, 1), p = q = 1$ that the integral equals $\pi \neq 1$ (see
  `README.md` for formalization notes).

## Source correspondence

- `main.tex`, Section 1.2 (`lines 54-67`) and Section 2, Theorem 5
  (`lines 141-152`): `targetSum_eq_integral_prod_cos`.
- `main.tex`, Section 1.2 (`lines 58-67`) and Section 2, Theorem 6
  (`lines 154-198`): `integral_prod_sin_cos_eq`.
-/

public section

namespace Papers.arxiv_2311_03398

/-- **Theorem 5** (`main.tex`, lines 141–152): For every sequence $X_n = \{b_i\}_{i=0}^n$,
$$T(X_n) = \frac{2^n}{\pi} \int_0^\pi \prod_{i=0}^n \cos(b_i x)\,dx.$$ -/
theorem targetSum_eq_integral_prod_cos {n : ℕ} (b : Fin (n + 1) → ℤ) :
    (targetSum b : ℝ) =
      ((2 : ℝ) ^ n / Real.pi) *
        ∫ x in (0 : ℝ)..Real.pi, ∏ i : Fin (n + 1), Real.cos ((b i : ℝ) * x) := by
  simp_rw [prod_cos_eq_sum_cos b]
  rw [intervalIntegral.integral_const_mul, integral_sum_cos_eq_targetSum_mul_pi b]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h2 : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  field_simp [hpi, h2]

private lemma prod_sin_cos_update_zero_neg {n : ℕ} (b : Fin (n + 1) → ℤ) {m : ℤ}
    (hm0 : 0 ≤ m) (x : ℝ) :
    (∏ i : Fin (n + 1) with (i.1 : ℤ) ≤ m,
        Real.sin ((Function.update b 0 (-b 0) i : ℝ) * x)) *
      (∏ i : Fin (n + 1) with m < (i.1 : ℤ),
        Real.cos ((Function.update b 0 (-b 0) i : ℝ) * x)) =
      -((∏ i : Fin (n + 1) with (i.1 : ℤ) ≤ m, Real.sin ((b i : ℝ) * x)) *
        (∏ i : Fin (n + 1) with m < (i.1 : ℤ), Real.cos ((b i : ℝ) * x))) := by
  let b' : Fin (n + 1) → ℤ := Function.update b 0 (-b 0)
  have h0_mem : (0 : Fin (n + 1)) ∈ Finset.univ.filter fun i : Fin (n + 1) ↦ (i.1 : ℤ) ≤ m := by
    simp [hm0]
  have hsin :
      (∏ i : Fin (n + 1) with (i.1 : ℤ) ≤ m, Real.sin ((b' i : ℝ) * x)) =
        -(∏ i : Fin (n + 1) with (i.1 : ℤ) ≤ m, Real.sin ((b i : ℝ) * x)) := by
    rw [← Finset.mul_prod_erase _ _ h0_mem, ← Finset.mul_prod_erase _ _ h0_mem]
    have hrest :
        (∏ i ∈ (Finset.univ.filter fun i : Fin (n + 1) ↦ (i.1 : ℤ) ≤ m).erase 0,
            Real.sin ((b' i : ℝ) * x)) =
          ∏ i ∈ (Finset.univ.filter fun i : Fin (n + 1) ↦ (i.1 : ℤ) ≤ m).erase 0,
            Real.sin ((b i : ℝ) * x) := by
      apply Finset.prod_congr rfl
      intro i hi
      have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
      simp [b', hi0]
    rw [hrest]
    simp [b', neg_mul, Real.sin_neg]
  have hcos :
      (∏ i : Fin (n + 1) with m < (i.1 : ℤ), Real.cos ((b' i : ℝ) * x)) =
        ∏ i : Fin (n + 1) with m < (i.1 : ℤ), Real.cos ((b i : ℝ) * x) := by
    apply Finset.prod_congr rfl
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hi0 : i ≠ 0 := by
      intro heq
      subst heq
      simp at hi
      omega
    simp [b', hi0]
  change (∏ i : Fin (n + 1) with (i.1 : ℤ) ≤ m, Real.sin ((b' i : ℝ) * x)) *
      (∏ i : Fin (n + 1) with m < (i.1 : ℤ), Real.cos ((b' i : ℝ) * x)) = _
  rw [hsin, hcos, neg_mul]

private lemma sum_neg_prefixSignProd_eq {n : ℕ} (b : Fin (n + 1) → ℤ) {m : ℤ}
    (hm1 : 1 ≤ m) (hmn : m ≤ n) (hm_odd : Odd m) :
    (∑ s : Fin n → Bool,
      (if -b 0 + signedSum b s = 0 then (1 : ℝ) else 0) * -(prefixSignProd m s : ℝ)) =
      2 * (evenPosTargetSum b m : ℝ) - (targetSum b : ℝ) := by
  have hterm :
      ∀ s : Fin n → Bool,
        (if -b 0 + signedSum b s = 0 then (1 : ℝ) else 0) * -(prefixSignProd m s : ℝ) =
          (if signedSum b s = b 0 ∧ Even (posSignCount m s) then (2 : ℝ) else 0) -
            (if signedSum b s = b 0 then (1 : ℝ) else 0) := by
    intro s
    rw [neg_prefixSignProd_eq_ite_even hm1 hmn hm_odd s]
    have hcond : (-b 0 + signedSum b s = 0) ↔ (signedSum b s = b 0) := by omega
    by_cases h1 : signedSum b s = b 0
    · by_cases h2 : Even (posSignCount m s)
      · simp [h1, h2]
        norm_num
      · simp [h1, h2]
    · simp [mt hcond.mp h1, h1]
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    evenPosTargetSum_def, targetSum_def]
  ring

/-- **Theorem 6** (`main.tex`, lines 154–198, with the missing factor of $\pi$ restored):
For every sequence $X_n = \{b_i\}_{i=0}^n$, integer $-1 \le m \le n$, and integers $p, q$ with
$p + q$ even,
$$\int_{-q\pi}^{p\pi} \prod_{i=0}^m \sin(b_i x) \prod_{i=m+1}^n \cos(b_i x)\,dx =
\begin{cases}
0 & m \equiv 0 \pmod 4,\\
-\frac{\pi}{2^n}(p+q)\big(2T_{e,m}(X_n)-T(X_n)\big) & m \equiv 1 \pmod 4,\\
0 & m \equiv 2 \pmod 4,\\
\frac{\pi}{2^n}(p+q)\big(2T_{e,m}(X_n)-T(X_n)\big) & m \equiv 3 \pmod 4.
\end{cases}$$ -/
theorem integral_prod_sin_cos_eq {n : ℕ} (b : Fin (n + 1) → ℤ) {m p q : ℤ}
    (hm1 : -1 ≤ m) (hmn : m ≤ n) (hpq : Even (p + q)) :
    (∫ x in ((-q : ℤ) : ℝ) * Real.pi..((p : ℤ) : ℝ) * Real.pi,
      (∏ i : Fin (n + 1) with (i.1 : ℤ) ≤ m, Real.sin ((b i : ℝ) * x)) *
        (∏ i : Fin (n + 1) with m < (i.1 : ℤ), Real.cos ((b i : ℝ) * x))) =
      if m % 4 = 1 then
        -(Real.pi / (2 : ℝ) ^ n) * ((p + q : ℤ) : ℝ) *
          (2 * (evenPosTargetSum b m : ℝ) - (targetSum b : ℝ))
      else if m % 4 = 3 then
        (Real.pi / (2 : ℝ) ^ n) * ((p + q : ℤ) : ℝ) *
          (2 * (evenPosTargetSum b m : ℝ) - (targetSum b : ℝ))
      else
        0 := by
  let b' : Fin (n + 1) → ℤ := Function.update b 0 (-b 0)
  have hb'0 : b' 0 = -b 0 := by simp [b']
  have hb'_signedSum : ∀ s : Fin n → Bool, signedSum b' s = signedSum b s := by
    intro s
    rw [signedSum_def, signedSum_def]
    apply Finset.sum_congr rfl
    intro i _
    simp [b', Fin.succ_ne_zero i]
  by_cases hm_neg1 : m = -1
  · subst hm_neg1
    simp only [evenPosTargetSum_neg_one]
    have hsin_empty :
        ∀ x : ℝ, (∏ i : Fin (n + 1) with (i.1 : ℤ) ≤ -1, Real.sin ((b i : ℝ) * x)) = 1 := by
      intro x
      apply Finset.prod_eq_one
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      omega
    have hcos_all :
        ∀ x : ℝ,
          (∏ i : Fin (n + 1) with (-1 : ℤ) < (i.1 : ℤ), Real.cos ((b i : ℝ) * x)) =
            ∏ i : Fin (n + 1), Real.cos ((b i : ℝ) * x) := by
      intro x
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro (by linarith [Nat.cast_nonneg (α := ℤ) i.1])
    simp_rw [hsin_empty, one_mul, hcos_all, prod_cos_eq_sum_cos b]
    rw [intervalIntegral.integral_const_mul]
    have hint :
        ∀ s ∈ (Finset.univ : Finset (Fin n → Bool)),
          IntervalIntegrable
            (fun x ↦ Real.cos (((-b 0 + signedSum b s : ℤ) : ℝ) * x))
            MeasureTheory.volume (((-q : ℤ) : ℝ) * Real.pi) (((p : ℤ) : ℝ) * Real.pi) :=
      fun s _ ↦
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    rw [intervalIntegral.integral_finsetSum hint]
    simp_rw [integral_cos_int_mul]
    have hsum :
        (∑ s : Fin n → Bool,
          if -b 0 + signedSum b s = 0 then ((p + q : ℤ) : ℝ) * Real.pi else 0) =
          (targetSum b : ℝ) * (((p + q : ℤ) : ℝ) * Real.pi) := by
      have hrewrite :
          (∑ s : Fin n → Bool,
            if -b 0 + signedSum b s = 0 then ((p + q : ℤ) : ℝ) * Real.pi else 0) =
            ∑ s : Fin n → Bool,
              if signedSum b s = b 0 then ((p + q : ℤ) : ℝ) * Real.pi else 0 := by
        apply Finset.sum_congr rfl
        intro s _
        have hcond : (-b 0 + signedSum b s = 0) ↔ (signedSum b s = b 0) := by omega
        by_cases h : signedSum b s = b 0
        · simp [h]
        · simp only [mt hcond.mp h, h, ↓reduceIte]
      rw [hrewrite, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, targetSum_def]
    rw [hsum]
    norm_num
    ring
  · have hm0 : 0 ≤ m := by omega
    have hrew :
        (∫ x in ((-q : ℤ) : ℝ) * Real.pi..((p : ℤ) : ℝ) * Real.pi,
          (∏ i : Fin (n + 1) with (i.1 : ℤ) ≤ m, Real.sin ((b i : ℝ) * x)) *
            (∏ i : Fin (n + 1) with m < (i.1 : ℤ), Real.cos ((b i : ℝ) * x))) =
          -∫ x in ((-q : ℤ) : ℝ) * Real.pi..((p : ℤ) : ℝ) * Real.pi,
            (∏ i : Fin (n + 1) with (i.1 : ℤ) ≤ m, Real.sin ((b' i : ℝ) * x)) *
              (∏ i : Fin (n + 1) with m < (i.1 : ℤ), Real.cos ((b' i : ℝ) * x)) := by
      have hfun :
          (fun x : ℝ ↦
            (∏ i : Fin (n + 1) with (i.1 : ℤ) ≤ m, Real.sin ((b i : ℝ) * x)) *
              (∏ i : Fin (n + 1) with m < (i.1 : ℤ), Real.cos ((b i : ℝ) * x))) =
            fun x : ℝ ↦
              -((∏ i : Fin (n + 1) with (i.1 : ℤ) ≤ m, Real.sin ((b' i : ℝ) * x)) *
                (∏ i : Fin (n + 1) with m < (i.1 : ℤ), Real.cos ((b' i : ℝ) * x))) := by
        funext x
        linarith [prod_sin_cos_update_zero_neg b hm0 x]
      rw [hfun, intervalIntegral.integral_neg]
    rw [hrew]
    simp_rw [generalized_werner_formula b' hm1 hmn, hb'0, hb'_signedSum]
    by_cases hm_odd : Odd m
    · have hm_ge1 : 1 ≤ m := by
        obtain ⟨u, hu⟩ := hm_odd
        omega
      simp only [hm_odd, ↓reduceIte, intervalIntegral.integral_const_mul]
      have hint :
          ∀ s ∈ (Finset.univ : Finset (Fin n → Bool)),
            IntervalIntegrable
              (fun x ↦
                Real.cos (((-b 0 + signedSum b s : ℤ) : ℝ) * x) * (prefixSignProd m s : ℝ))
              MeasureTheory.volume (((-q : ℤ) : ℝ) * Real.pi) (((p : ℤ) : ℝ) * Real.pi) :=
        fun s _ ↦
          ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
            continuous_const).intervalIntegrable _ _
      rw [intervalIntegral.integral_finsetSum hint]
      have hterm :
          ∀ s : Fin n → Bool,
            (∫ x in ((-q : ℤ) : ℝ) * Real.pi..((p : ℤ) : ℝ) * Real.pi,
              Real.cos (((-b 0 + signedSum b s : ℤ) : ℝ) * x) * (prefixSignProd m s : ℝ)) =
              ((p + q : ℤ) : ℝ) * Real.pi *
                ((if -b 0 + signedSum b s = 0 then (1 : ℝ) else 0) *
                  (prefixSignProd m s : ℝ)) := by
        intro s
        rw [intervalIntegral.integral_mul_const, integral_cos_int_mul]
        split_ifs <;> ring
      simp_rw [hterm]
      have hpull :
          -( ((-1 : ℝ) ^ ((m + 1) / 2) / (2 : ℝ) ^ n) *
              ∑ s : Fin n → Bool,
                ((p + q : ℤ) : ℝ) * Real.pi *
                  ((if -b 0 + signedSum b s = 0 then (1 : ℝ) else 0) *
                    (prefixSignProd m s : ℝ)) ) =
            ((-1 : ℝ) ^ ((m + 1) / 2) / (2 : ℝ) ^ n) * (((p + q : ℤ) : ℝ) * Real.pi) *
              ∑ s : Fin n → Bool,
                (if -b 0 + signedSum b s = 0 then (1 : ℝ) else 0) *
                  -(prefixSignProd m s : ℝ) := by
        rw [← Finset.mul_sum]
        have hneg_sum :
            -(∑ s : Fin n → Bool,
              (if -b 0 + signedSum b s = 0 then (1 : ℝ) else 0) * (prefixSignProd m s : ℝ)) =
              ∑ s : Fin n → Bool,
                (if -b 0 + signedSum b s = 0 then (1 : ℝ) else 0) *
                  -(prefixSignProd m s : ℝ) := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro s _
          ring
        calc
          -( ((-1 : ℝ) ^ ((m + 1) / 2) / (2 : ℝ) ^ n) *
              (((p + q : ℤ) : ℝ) * Real.pi *
                ∑ s : Fin n → Bool,
                  (if -b 0 + signedSum b s = 0 then (1 : ℝ) else 0) *
                    (prefixSignProd m s : ℝ)) )
            = ((-1 : ℝ) ^ ((m + 1) / 2) / (2 : ℝ) ^ n) * (((p + q : ℤ) : ℝ) * Real.pi) *
                -(∑ s : Fin n → Bool,
                  (if -b 0 + signedSum b s = 0 then (1 : ℝ) else 0) *
                    (prefixSignProd m s : ℝ)) := by ring
          _ = _ := by rw [hneg_sum]
      rw [hpull, sum_neg_prefixSignProd_eq b hm_ge1 hmn hm_odd]
      obtain ⟨r, hr⟩ := hm_odd
      have hmod_cases : m % 4 = 1 ∨ m % 4 = 3 := by omega
      rcases hmod_cases with hmod1 | hmod3
      · simp only [hmod1, ↓reduceIte]
        have hexp : (m + 1) / 2 = 2 * ((m - 1) / 4) + 1 := by omega
        have hpow : (-1 : ℝ) ^ ((m + 1) / 2) = -1 := by
          rw [hexp, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_mul, zpow_one]
          norm_num
        rw [hpow]
        ring
      · simp only [hmod3]
        have hexp : (m + 1) / 2 = 2 * ((r + 1) / 2) := by omega
        have hpow : (-1 : ℝ) ^ ((m + 1) / 2) = 1 := by
          rw [hexp, zpow_mul]
          norm_num
        rw [hpow]
        norm_num
        left
        ring
    · simp only [hm_odd, ↓reduceIte, intervalIntegral.integral_const_mul]
      have hint :
          ∀ s ∈ (Finset.univ : Finset (Fin n → Bool)),
            IntervalIntegrable
              (fun x ↦
                Real.sin (((-b 0 + signedSum b s : ℤ) : ℝ) * x) * (prefixSignProd m s : ℝ))
              MeasureTheory.volume (((-q : ℤ) : ℝ) * Real.pi) (((p : ℤ) : ℝ) * Real.pi) :=
        fun s _ ↦
          ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
            continuous_const).intervalIntegrable _ _
      rw [intervalIntegral.integral_finsetSum hint]
      have hterm :
          ∀ s : Fin n → Bool,
            (∫ x in ((-q : ℤ) : ℝ) * Real.pi..((p : ℤ) : ℝ) * Real.pi,
              Real.sin (((-b 0 + signedSum b s : ℤ) : ℝ) * x) * (prefixSignProd m s : ℝ)) = 0 := by
        intro s
        rw [intervalIntegral.integral_mul_const, integral_sin_int_mul_of_even_add _ hpq, zero_mul]
      simp_rw [hterm, Finset.sum_const_zero, mul_zero, neg_zero]
      have hm_even : Even m := Int.not_odd_iff_even.mp hm_odd
      obtain ⟨r, hr⟩ := hm_even
      have hne1 : m % 4 ≠ 1 := by omega
      have hne3 : m % 4 ≠ 3 := by omega
      simp [hne1, hne3]

/-- Concrete evaluation of Theorem 5 on `X₃ = (0, 1, 2, 3)`:
`(8 / π) * ∫ x in 0..π, cos(0*x) cos(x) cos(2x) cos(3x) dx = 2`. -/
theorem integral_prod_cos_example_zero_one_two_three :
    ((2 : ℝ) ^ 3 / Real.pi) *
      (∫ x in (0 : ℝ)..Real.pi,
        ∏ i : Fin 4, Real.cos (((![0, 1, 2, 3] : Fin 4 → ℤ) i : ℝ) * x)) = 2 := by
  rw [← targetSum_eq_integral_prod_cos (![0, 1, 2, 3] : Fin 4 → ℤ),
    targetSum_example_zero_one_two_three]
  norm_num

/-- **Counterexample to the literal $\pi$-omitted statement of Theorem 6** (`main.tex`, lines 63,
65, 159, 161, 190): for $n = 1, m = 1, b = (1, 1), p = 1, q = 1$ (so $p + q = 2$ is even and
$m \equiv 1 \pmod 4$), the integral equals $\pi$, whereas the literal formula
$-\frac{1}{2^n}(p+q)(2T_{e,m}(X_n)-T(X_n))$ without $\pi$ evaluates to $1 \neq \pi$. -/
theorem theorem6_literal_counterexample :
    let b : Fin 2 → ℤ := ![1, 1]
    (∫ x in ((-1 : ℤ) : ℝ) * Real.pi..((1 : ℤ) : ℝ) * Real.pi,
      (∏ i : Fin 2 with (i.1 : ℤ) ≤ 1, Real.sin ((b i : ℝ) * x)) *
        (∏ i : Fin 2 with (1 : ℤ) < (i.1 : ℤ), Real.cos ((b i : ℝ) * x))) = Real.pi ∧
      -(1 / (2 : ℝ) ^ 1) * (((1 : ℤ) + (1 : ℤ) : ℤ) : ℝ) *
        (2 * (evenPosTargetSum b 1 : ℝ) - (targetSum b : ℝ)) = 1 ∧
      (Real.pi : ℝ) ≠ 1 := by
  dsimp only
  have hT : targetSum (![1, 1] : Fin 2 → ℤ) = 1 := by
    rw [targetSum_def]
    simp only [signedSum_def, signVal_def]
    decide
  have hTe : evenPosTargetSum (![1, 1] : Fin 2 → ℤ) 1 = 0 := by
    rw [evenPosTargetSum_def]
    simp only [signedSum_def, posSignCount_def, signVal_def]
    decide
  refine ⟨?_, ?_, ?_⟩
  · have h := integral_prod_sin_cos_eq (![1, 1] : Fin 2 → ℤ) (m := 1) (p := 1) (q := 1)
      (by omega) (by omega) ⟨1, by norm_num⟩
    have hmod1 : (1 : ℤ) % 4 = 1 := by decide
    simp only [hmod1, ↓reduceIte, hT, hTe] at h
    rw [h]
    norm_num
  · rw [hT, hTe]
    norm_num
  · linarith [Real.two_le_pi]

end Papers.arxiv_2311_03398
end
