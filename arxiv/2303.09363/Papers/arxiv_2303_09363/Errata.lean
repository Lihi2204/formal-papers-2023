module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arya Chandran and K Vishnu Namboothiri,
   "Some asymptotic formulae involving Cohen-Ramanujan expansions", arXiv:2303.09363 (v1),
   https://arxiv.org/abs/2303.09363. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09363.Expansions

import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# Statement Discrepancies and Counterexamples (`arXiv:2303.09363v1`)

Formal counterexamples on canonical arithmetic functions and parameter choices satisfying all
standing assumptions of Arya Chandran and K Vishnu Namboothiri, *Some asymptotic formulae involving
Cohen-Ramanujan expansions* (`main.tex`, `arXiv:2303.09363v1`),
witnessing each compiled-source statement discrepancy:

1. **Lemma 2.2**: asserts convergence of $\zeta(z)$ and its Euler product
   for $\mathrm{Re}(z) \ge 1$; at $z = 1$, both the Dirichlet series and the Euler product diverge
   (`Papers.arxiv_2303_09363.erratum_lemma_prod_zeta_at_one`).
2. **Theorems 1.1 and 1.2**: Theorem 1.1 carries a diagonal
   index typo $\lvert \widehat{f}(k)\widehat{g}(k) \rvert$ inside the double sum that forces
   $\widehat{f}(k)\widehat{g}(k) = 0$ for all $k \ge 1$
   (`Papers.arxiv_2303_09363.erratum_theo1_diagonal_cond_forces_zero`), and both theorems assert
   asymptotic equivalence $\sim$ even when the limiting sum is $0$ and the partial sums take
   nonzero values infinitely often (`f = c_1^s`, `g = c_2^s`, `h = 0` or `h = 1` at
   `N = 2^s q + 1`; `Papers.arxiv_2303_09363.erratum_theo1_isEquivalent_zero_counterexample`,
   `Papers.arxiv_2303_09363.erratum_thm_con_sum_isEquivalent_zero_counterexample`).
3. **Theorem 1.3**: the candidate shifted series with coefficients
   $\widehat{f}(r) c_r^s(h) / \Phi_s(r^s)$ need not converge to $f(n + h)$
   (`f(n) = c_3^s(n)`, `h = 1`, `n = 1`;
   `Papers.arxiv_2303_09363.erratum_th_fhexpansion_counterexample`).
4. **Line 450 and Corollary 3.1**: line 450 writes $\zeta(k+1)$ instead of $\zeta((k+1)s)$
   (`Papers.arxiv_2303_09363.erratum_line450_counterexample`), and at `s = 2, a = 2, b = 2, h = 1`
   Corollary 3.1 predicts a mean value exceeding $6/5$ whereas the actual Cesàro averages are
   bounded by $\zeta(5)^2 + \zeta(4)^2 / N < 6/5$ for all $N \ge 45$
   (`Papers.arxiv_2303_09363.erratum_cor_sigma_counterexample`), proved via elementary rational
   bounds on $\zeta(3), \zeta(4), \zeta(5), \zeta(6)$
   (`Papers.arxiv_2303_09363.one_add_eighth_lt_riemannZeta_three_re`,
   `Papers.arxiv_2303_09363.riemannZeta_five_re_lt`,
   `Papers.arxiv_2303_09363.riemannZeta_four_re_lt`,
   `Papers.arxiv_2303_09363.riemannZeta_six_re_lt`).
5. **Corollary 3.2**: at `s = 2, a = 3, b = 3, h = 1`, the summands satisfy
   $(J_3(n)/n^3)(J_3(n+1)/(n+1)^3) \le 7/8$ pointwise, whereas the stated Euler product
   $\prod_p ((1 - p^{-5})^2 - p^{-10}) = \prod_p (1 - 2 p^{-5}) \ge 389/432 > 7/8$
   (`Papers.arxiv_2303_09363.two_mul_tsum_primes_inv_rpow_five_lt`,
   `Papers.arxiv_2303_09363.erratum_cor_jordan_counterexample`).

## Main declarations

- `Papers.arxiv_2303_09363.erratum_lemma_prod_zeta_at_one`
- `Papers.arxiv_2303_09363.erratum_theo1_diagonal_cond_forces_zero`
- `Papers.arxiv_2303_09363.erratum_theo1_isEquivalent_zero_counterexample`
- `Papers.arxiv_2303_09363.erratum_thm_con_sum_isEquivalent_zero_counterexample`
- `Papers.arxiv_2303_09363.erratum_th_fhexpansion_counterexample`
- `Papers.arxiv_2303_09363.one_add_eighth_lt_riemannZeta_three_re`
- `Papers.arxiv_2303_09363.riemannZeta_five_re_lt`
- `Papers.arxiv_2303_09363.riemannZeta_four_re_lt`
- `Papers.arxiv_2303_09363.riemannZeta_six_re_lt`
- `Papers.arxiv_2303_09363.erratum_line450_counterexample`
- `Papers.arxiv_2303_09363.mean_sigma_four_shift_le`
- `Papers.arxiv_2303_09363.erratum_cor_sigma_counterexample`
- `Papers.arxiv_2303_09363.two_mul_tsum_primes_inv_rpow_five_lt`
- `Papers.arxiv_2303_09363.erratum_cor_jordan_counterexample`

## Source correspondence

- `main.tex` (`arXiv:2303.09363v1`):
  - Lemma 2.2: `erratum_lemma_prod_zeta_at_one`.
  - Theorem 1.1: `erratum_theo1_diagonal_cond_forces_zero`,
    `erratum_theo1_isEquivalent_zero_counterexample`.
  - Theorem 1.2: `erratum_thm_con_sum_isEquivalent_zero_counterexample`.
  - Theorem 1.3: `erratum_th_fhexpansion_counterexample`.
  - Line 450 & Corollary 3.1: `erratum_line450_counterexample`, `erratum_cor_sigma_counterexample`.
  - Corollary 3.2: `erratum_cor_jordan_counterexample`.

## Formalization Notes

All compiled-source statement discrepancies from `arXiv:2303.09363v1` are witnessed here.
-/

public section

namespace Papers.arxiv_2303_09363

open Filter Finset PaperLib
open scoped Asymptotics Topology

/-! ### 1. Lemma 2.2: Divergence at $z = 1$ -/

section LemmaProdZeta

/-- Counterexample to Lemma 2.2 (`\label{prod_zeta}`, `arXiv:2303.09363v1`): `z = 1` satisfies
`1 ≤ z.re`, yet both `∑ n, n ^ (-1)` and `∏ p, (1 - p ^ (-1))⁻¹` fail to converge. -/
theorem erratum_lemma_prod_zeta_at_one :
    (1 : ℝ) ≤ (1 : ℂ).re ∧
      ¬ Summable (fun n : ℕ ↦ (n : ℂ) ^ (-(1 : ℂ))) ∧
        ¬ Multipliable (fun p : Nat.Primes ↦ (1 - (p : ℂ) ^ (-(1 : ℂ)))⁻¹) := by
  refine ⟨by simp, ?_, not_multipliable_riemannZeta_eulerProduct_one⟩
  intro hsum
  apply not_summable_one_div_natCast_complex
  refine hsum.congr fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Complex.zero_cpow (by norm_num : (-(1 : ℂ)) ≠ 0)]
  · exact Complex.cpow_neg_one (n : ℂ)

end LemmaProdZeta

/-! ### 2. Theorems 1.1 and 1.2: Diagonal Index Typo and Zero-Limit Equivalence -/

section TheoremsOneAndTwo

/-- The literal diagonal-index condition `∑_{r,k} |fHat(k) gHat(k)| (r^s, k^s)_s τ_s(r^s) τ_s(k^s)
< ∞` in Theorem 1.1 (`\label{theo1}`, `arXiv:2303.09363v1`) forces `fHat k * gHat k = 0` for
every `k ≥ 1`. -/
theorem erratum_theo1_diagonal_cond_forces_zero {s : ℕ} (hs : 1 ≤ s) (fHat gHat : ℕ → ℂ)
    (hcond : Summable (fun p : ℕ × ℕ ↦
      if p.1 = 0 ∨ p.2 = 0 then 0
      else ‖fHat p.2 * gHat p.2‖ * (Nat.genGcd s (p.1 ^ s) (p.2 ^ s) : ℝ) *
        (ArithmeticFunction.powDivisorCount s (p.1 ^ s) : ℝ) *
        (ArithmeticFunction.powDivisorCount s (p.2 ^ s) : ℝ))) :
    ∀ k : ℕ, 1 ≤ k → fHat k * gHat k = 0 := by
  intro k hk
  let u : ℕ → ℝ := fun r ↦
    if r = 0 ∨ k = 0 then 0
    else ‖fHat k * gHat k‖ * (Nat.genGcd s (r ^ s) (k ^ s) : ℝ) *
      (ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ) *
      (ArithmeticFunction.powDivisorCount s (k ^ s) : ℝ)
  have hinj : Function.Injective (fun r : ℕ ↦ (r, k)) :=
    fun _ _ h ↦ (Prod.ext_iff.mp h).1
  have hu : Summable u := hcond.comp_injective hinj
  have hle : ∀ r : ℕ, 1 ≤ r → ‖fHat k * gHat k‖ ≤ u r := by
    intro r hr
    have hr0 : r ≠ 0 := by omega
    have hk0 : k ≠ 0 := by omega
    have hgcd1 : (1 : ℝ) ≤ (Nat.genGcd s (r ^ s) (k ^ s) : ℝ) := by
      exact_mod_cast Nat.genGcd_pos hs (Or.inl (pow_ne_zero s hr0))
    have htau_r1 : (1 : ℝ) ≤ (ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ) := by
      exact_mod_cast ArithmeticFunction.powDivisorCount_pos hs (Nat.one_le_pow s r hr)
    have htau_k1 : (1 : ℝ) ≤ (ArithmeticFunction.powDivisorCount s (k ^ s) : ℝ) := by
      exact_mod_cast ArithmeticFunction.powDivisorCount_pos hs (Nat.one_le_pow s k hk)
    dsimp [u]
    rw [ite_eq_right (by omega)]
    have hmul0 : 1 ≤ (Nat.genGcd s (r ^ s) (k ^ s) : ℝ) *
        (ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ) := by nlinarith
    have hmul1 : 1 ≤ (Nat.genGcd s (r ^ s) (k ^ s) : ℝ) *
        (ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ) *
        (ArithmeticFunction.powDivisorCount s (k ^ s) : ℝ) := by
      nlinarith
    calc
      ‖fHat k * gHat k‖ = ‖fHat k * gHat k‖ * 1 := (mul_one _).symm
      _ ≤ ‖fHat k * gHat k‖ *
          ((Nat.genGcd s (r ^ s) (k ^ s) : ℝ) *
            (ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ) *
            (ArithmeticFunction.powDivisorCount s (k ^ s) : ℝ)) :=
          mul_le_mul_of_nonneg_left hmul1 (norm_nonneg _)
      _ = ‖fHat k * gHat k‖ * (Nat.genGcd s (r ^ s) (k ^ s) : ℝ) *
          (ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ) *
          (ArithmeticFunction.powDivisorCount s (k ^ s) : ℝ) := by ring
  have hle0 : ‖fHat k * gHat k‖ ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hu.tendsto_atTop_zero
      (Filter.eventually_atTop.mpr ⟨1, hle⟩)
  exact norm_le_zero_iff.mp hle0

private lemma not_isEquivalent_zero_of_frequently_ne_zero {u : ℕ → ℂ}
    (hfreq : ∀ N₀ : ℕ, ∃ N ≥ N₀, u N ≠ 0) :
    ¬ (u ~[atTop] (fun N : ℕ ↦ (N : ℂ) * 0)) := by
  intro heq
  have h0 : (fun N : ℕ ↦ u N - (N : ℂ) * 0) =o[atTop] (fun N : ℕ ↦ (N : ℂ) * 0) := heq.isLittleO
  simp only [mul_zero, sub_zero] at h0
  have hev : ∀ᶠ N in atTop, ‖u N‖ ≤ 1 * ‖(0 : ℂ)‖ :=
    (Asymptotics.isLittleO_iff.mp h0) zero_lt_one
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  obtain ⟨N, hNN₀, hne⟩ := hfreq N₀
  have hle := hN₀ N hNN₀
  simp only [norm_zero, mul_zero] at hle
  exact hne (norm_le_zero_iff.mp hle)

private lemma sum_Icc_cohenRamanujanSum_two_full_period {s : ℕ} (hs : 1 ≤ s) (h : ℕ) :
    ∑ n ∈ Finset.Icc (1 : ℕ) (2 ^ s), Complex.cohenRamanujanSum s 2 ((n + h : ℕ) : ℤ) = 0 := by
  induction h with
  | zero =>
    have horth := Complex.sum_Icc_cohenRamanujanSum_mul hs (by decide : 1 ≤ 2) (one_dvd 2) dvd_rfl
    have heq : ∑ n ∈ Finset.Icc (1 : ℕ) (2 ^ s),
          Complex.cohenRamanujanSum s 2 ((n + 0 : ℕ) : ℤ) =
        ∑ n ∈ Finset.Icc (1 : ℕ) (2 ^ s),
          Complex.cohenRamanujanSum s 1 n * Complex.cohenRamanujanSum s 2 n := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [add_zero, Complex.cohenRamanujanSum_one_middle hs, one_mul]
    rw [heq, horth]
    simp
  | succ h ih =>
    have h2s : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by decide)
    have hper : Complex.cohenRamanujanSum s 2 ((2 ^ s + 1 + h : ℕ) : ℤ) =
        Complex.cohenRamanujanSum s 2 ((1 + h : ℕ) : ℤ) := by
      have harg : ((2 ^ s + 1 + h : ℕ) : ℤ) =
          ((1 + h : ℕ) : ℤ) + 1 * ((2 ^ s : ℕ) : ℤ) := by
        push_cast; ring
      rw [harg, Complex.cohenRamanujanSum_add_mul_right]
    have hsplit1 : Finset.Icc (1 : ℕ) (2 ^ s) =
        insert (2 ^ s) (Finset.Icc (1 : ℕ) (2 ^ s - 1)) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot1 : 2 ^ s ∉ Finset.Icc (1 : ℕ) (2 ^ s - 1) := by
      simp only [Finset.mem_Icc]
      omega
    have hsplit2 : Finset.Icc (1 : ℕ) (2 ^ s) =
        insert 1 (Finset.Icc (2 : ℕ) (2 ^ s)) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot2 : (1 : ℕ) ∉ Finset.Icc (2 : ℕ) (2 ^ s) := by
      simp only [Finset.mem_Icc]
      omega
    have hshift :
        ∑ n ∈ Finset.Icc (1 : ℕ) (2 ^ s - 1),
            Complex.cohenRamanujanSum s 2 ((n + (h + 1) : ℕ) : ℤ) =
          ∑ m ∈ Finset.Icc (2 : ℕ) (2 ^ s),
            Complex.cohenRamanujanSum s 2 ((m + h : ℕ) : ℤ) := by
      refine Finset.sum_bij (fun n _ ↦ n + 1) ?_ ?_ ?_ ?_
      · intro n hn
        simp only [Finset.mem_Icc] at hn ⊢
        omega
      · intro n₁ _ n₂ _ heq
        omega
      · intro m hm
        simp only [Finset.mem_Icc] at hm
        exact ⟨m - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro n _
        congr 2
        omega
    rw [hsplit1, Finset.sum_insert hnot1, hshift,
      show 2 ^ s + (h + 1) = 2 ^ s + 1 + h by omega, hper]
    rw [hsplit2, Finset.sum_insert hnot2] at ih
    exact ih

private lemma sum_Icc_cohenRamanujanSum_two_add_mul {s : ℕ} (hs : 1 ≤ s) (h q m : ℕ) :
    ∑ n ∈ Finset.Icc (1 : ℕ) (2 ^ s * q + m),
        Complex.cohenRamanujanSum s 2 ((n + h : ℕ) : ℤ) =
      ∑ n ∈ Finset.Icc (1 : ℕ) m, Complex.cohenRamanujanSum s 2 ((n + h : ℕ) : ℤ) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h2s : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by decide)
    have hmul : 2 ^ s * (q + 1) = 2 ^ s + 2 ^ s * q := by ring
    rw [hmul, add_assoc]
    have hpart : Finset.Icc (1 : ℕ) (2 ^ s + (2 ^ s * q + m)) =
        Finset.Icc (1 : ℕ) (2 ^ s) ∪
          Finset.Icc (2 ^ s + 1) (2 ^ s + (2 ^ s * q + m)) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Icc (1 : ℕ) (2 ^ s))
        (Finset.Icc (2 ^ s + 1) (2 ^ s + (2 ^ s * q + m))) := by
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      simp only [Finset.mem_Icc] at hn1 hn2
      omega
    have hshift :
        ∑ n ∈ Finset.Icc (2 ^ s + 1) (2 ^ s + (2 ^ s * q + m)),
            Complex.cohenRamanujanSum s 2 ((n + h : ℕ) : ℤ) =
          ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ s * q + m),
            Complex.cohenRamanujanSum s 2 ((k + h : ℕ) : ℤ) := by
      refine Finset.sum_bij (fun n _ ↦ n - 2 ^ s) ?_ ?_ ?_ ?_
      · intro n hn
        simp only [Finset.mem_Icc] at hn ⊢
        omega
      · intro n₁ hn₁ n₂ hn₂ heq
        simp only [Finset.mem_Icc] at hn₁ hn₂
        omega
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        refine ⟨k + 2 ^ s, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro n hn
        simp only [Finset.mem_Icc] at hn
        have hle : 2 ^ s ≤ n := by omega
        have harg : ((n + h : ℕ) : ℤ) =
            (((n - 2 ^ s + h : ℕ) : ℤ)) + 1 * ((2 ^ s : ℕ) : ℤ) := by
          zify [hle]
          ring
        rw [harg, Complex.cohenRamanujanSum_add_mul_right]
    rw [hpart, Finset.sum_union hdisj, sum_Icc_cohenRamanujanSum_two_full_period hs h, zero_add,
      hshift, ih]

private lemma arithMeanValue_cohenRamanujanSum_one_two_zero {s : ℕ} (hs : 1 ≤ s) (h : ℕ) :
    ArithMeanValue
      (fun n ↦ Complex.cohenRamanujanSum s 1 n * Complex.cohenRamanujanSum s 2 ((n + h : ℕ) : ℤ))
      0 := by
  rw [arithMeanValue_iff]
  have h2s_pos : 0 < 2 ^ s := pow_pos (by decide) s
  have hbound : ∀ N : ℕ,
      ‖∑ n ∈ Finset.Icc 1 N,
          Complex.cohenRamanujanSum s 1 n * Complex.cohenRamanujanSum s 2 ((n + h : ℕ) : ℤ)‖ ≤
        ((2 ^ s : ℕ) : ℝ) * ((2 ^ s : ℕ) : ℝ) := by
    intro N
    have hcongr :
        ∑ n ∈ Finset.Icc 1 N,
            Complex.cohenRamanujanSum s 1 n * Complex.cohenRamanujanSum s 2 ((n + h : ℕ) : ℤ) =
          ∑ n ∈ Finset.Icc 1 (2 ^ s * (N / 2 ^ s) + N % 2 ^ s),
            Complex.cohenRamanujanSum s 2 ((n + h : ℕ) : ℤ) := by
      rw [Nat.div_add_mod N (2 ^ s)]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Complex.cohenRamanujanSum_one_middle hs, one_mul]
    rw [hcongr, sum_Icc_cohenRamanujanSum_two_add_mul hs h (N / 2 ^ s) (N % 2 ^ s)]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ n ∈ Finset.Icc 1 (N % 2 ^ s),
        ‖Complex.cohenRamanujanSum s 2 ((n + h : ℕ) : ℤ)‖ ≤ ((2 ^ s : ℕ) : ℝ) := fun n _ ↦ by
      simpa only [Nat.cast_pow] using Complex.norm_cohenRamanujanSum_le s 2 ((n + h : ℕ) : ℤ)
    have hmod : N % 2 ^ s < 2 ^ s := Nat.mod_lt N h2s_pos
    calc
      ∑ n ∈ Finset.Icc 1 (N % 2 ^ s), ‖Complex.cohenRamanujanSum s 2 ((n + h : ℕ) : ℤ)‖
        ≤ ∑ _n ∈ Finset.Icc 1 (N % 2 ^ s), ((2 ^ s : ℕ) : ℝ) := Finset.sum_le_sum hterm
      _ = ((Finset.Icc 1 (N % 2 ^ s)).card : ℝ) * ((2 ^ s : ℕ) : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 ^ s : ℕ) : ℝ) * ((2 ^ s : ℕ) : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
          rw [Nat.card_Icc]
          exact_mod_cast (by omega : N % 2 ^ s + 1 - 1 ≤ 2 ^ s)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (((2 ^ s : ℕ) : ℝ) * ((2 ^ s : ℕ) : ℝ) / ε)
  refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right N₀ 1) hN
  have hNN₀ : N₀ ≤ N := le_trans (le_max_left N₀ 1) hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  rw [dist_zero_right, norm_mul, norm_inv, Complex.norm_natCast]
  calc
    (N : ℝ)⁻¹ *
        ‖∑ n ∈ Finset.Icc 1 N,
          Complex.cohenRamanujanSum s 1 n * Complex.cohenRamanujanSum s 2 ((n + h : ℕ) : ℤ)‖
      ≤ (N : ℝ)⁻¹ * (((2 ^ s : ℕ) : ℝ) * ((2 ^ s : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (hbound N) (inv_nonneg.mpr hN_pos.le)
    _ < ε := by
        rw [inv_mul_eq_div, div_lt_iff₀ hN_pos, mul_comm ε]
        have hlt : ((2 ^ s : ℕ) : ℝ) * ((2 ^ s : ℕ) : ℝ) / ε < (N : ℝ) :=
          hN₀.trans_le (Nat.cast_le.mpr hNN₀)
        exact (div_lt_iff₀ hε).mp hlt

private lemma cohenRamanujanSum_two_one_ne_zero {s : ℕ} (hs : 1 ≤ s) :
    Complex.cohenRamanujanSum s 2 1 ≠ 0 := by
  rw [Complex.cohenRamanujanSum_prime Nat.prime_two 1]
  have h2s : 2 ≤ 2 ^ s := by
    calc
      2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hs
  have hndvd : ¬ ((2 ^ s : ℕ) : ℤ) ∣ 1 := by
    intro h
    have h1 := Int.natCast_dvd_natCast.mp h
    have hle := Nat.le_of_dvd one_pos h1
    linarith
  rw [ite_eq_right hndvd]
  norm_num

private lemma cohenRamanujanSum_two_two_ne_zero {s : ℕ} (hs : 1 ≤ s) :
    Complex.cohenRamanujanSum s 2 2 ≠ 0 := by
  rw [Complex.cohenRamanujanSum_prime Nat.prime_two 2]
  by_cases hs1 : s = 1
  · subst hs1
    norm_num
  · have hs2 : 2 ≤ s := by omega
    have h4 : 4 ≤ 2 ^ s := by
      calc
        4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hs2
    have hndvd : ¬ ((2 ^ s : ℕ) : ℤ) ∣ (2 : ℕ) := by
      intro h
      have h1 := Int.natCast_dvd_natCast.mp h
      have hle := Nat.le_of_dvd (by decide) h1
      linarith
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, ite_eq_right hndvd]
    norm_num

/-- Counterexample to Theorem 1.1 (`\label{theo1}`, `arXiv:2303.09363v1`) when the limiting sum
is zero: for `f = c_1^s` and `g = c_2^s` (`1 ≤ s`), all expansion and double-sum conditions hold
with limiting mean value `0`, yet `∑_{n ≤ N} f(n) g(n) ~ N * 0` fails since the sum equals `-1` at
every `N = 2 ^ s * q + 1`. -/
theorem erratum_theo1_isEquivalent_zero_counterexample {s : ℕ} (hs : 1 ≤ s) :
    let fHat : ℕ → ℂ := fun r ↦ if r = 1 then 1 else 0
    let gHat : ℕ → ℂ := fun k ↦ if k = 2 then 1 else 0
    let f : ℕ → ℂ := fun n ↦ Complex.cohenRamanujanSum s 1 n
    let g : ℕ → ℂ := fun n ↦ Complex.cohenRamanujanSum s 2 n
    HasAbsConvCohenRamanujanExpansion s f fHat ∧
      HasAbsConvCohenRamanujanExpansion s g gHat ∧
      Summable (fun p : ℕ × ℕ ↦
        if p.1 = 0 ∨ p.2 = 0 then 0
        else ‖fHat p.2 * gHat p.2‖ * (Nat.genGcd s (p.1 ^ s) (p.2 ^ s) : ℝ) *
          (ArithmeticFunction.powDivisorCount s (p.1 ^ s) : ℝ) *
          (ArithmeticFunction.powDivisorCount s (p.2 ^ s) : ℝ)) ∧
      Summable (fun p : ℕ × ℕ ↦
        if p.1 = 0 ∨ p.2 = 0 then 0
        else ‖fHat p.1‖ * ‖gHat p.2‖ * (Nat.genGcd s (p.1 ^ s) (p.2 ^ s) : ℝ) *
          (ArithmeticFunction.powDivisorCount s (p.1 ^ s) : ℝ) *
          (ArithmeticFunction.powDivisorCount s (p.2 ^ s) : ℝ)) ∧
      (∑' r : ℕ, if r = 0 then (0 : ℂ)
        else fHat r * gHat r * (ArithmeticFunction.kleeTotient s (r ^ s) : ℂ)) = 0 ∧
      ArithMeanValue (fun n ↦ f n * g n) 0 ∧
      ¬ ((fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, f n * g n) ~[atTop]
        (fun N : ℕ ↦ (N : ℂ) * 0)) := by
  intro fHat gHat f g
  have hf_exp : HasAbsConvCohenRamanujanExpansion s f fHat :=
    hasAbsConvCohenRamanujanExpansion_of_finset {1}
      (fun r hr ↦ ite_eq_right (Finset.mem_singleton.not.mp hr))
      (fun n _ ↦ by simp [fHat, f])
  have hg_exp : HasAbsConvCohenRamanujanExpansion s g gHat :=
    hasAbsConvCohenRamanujanExpansion_of_finset {2}
      (fun k hk ↦ ite_eq_right (Finset.mem_singleton.not.mp hk))
      (fun n _ ↦ by simp [gHat, g])
  have hdiag_zero : (fun p : ℕ × ℕ ↦
      if p.1 = 0 ∨ p.2 = 0 then 0
      else ‖fHat p.2 * gHat p.2‖ * (Nat.genGcd s (p.1 ^ s) (p.2 ^ s) : ℝ) *
        (ArithmeticFunction.powDivisorCount s (p.1 ^ s) : ℝ) *
        (ArithmeticFunction.powDivisorCount s (p.2 ^ s) : ℝ)) = fun _ ↦ 0 := by
    ext p
    by_cases h0 : p.1 = 0 ∨ p.2 = 0
    · simp [h0]
    · by_cases h2 : p.2 = 2
      · simp [fHat, gHat, h2]
      · simp [fHat, gHat, h2]
  have hdiag_sum : Summable (fun p : ℕ × ℕ ↦
      if p.1 = 0 ∨ p.2 = 0 then 0
      else ‖fHat p.2 * gHat p.2‖ * (Nat.genGcd s (p.1 ^ s) (p.2 ^ s) : ℝ) *
        (ArithmeticFunction.powDivisorCount s (p.1 ^ s) : ℝ) *
        (ArithmeticFunction.powDivisorCount s (p.2 ^ s) : ℝ)) := by
    rw [hdiag_zero]
    exact summable_zero
  have hrep_sum : Summable (fun p : ℕ × ℕ ↦
      if p.1 = 0 ∨ p.2 = 0 then 0
      else ‖fHat p.1‖ * ‖gHat p.2‖ * (Nat.genGcd s (p.1 ^ s) (p.2 ^ s) : ℝ) *
        (ArithmeticFunction.powDivisorCount s (p.1 ^ s) : ℝ) *
        (ArithmeticFunction.powDivisorCount s (p.2 ^ s) : ℝ)) := by
    refine summable_of_ne_finset_zero (s := {(1, 2)}) fun p hp ↦ ?_
    rw [Finset.mem_singleton] at hp
    have hne : p.1 ≠ 1 ∨ p.2 ≠ 2 := by
      by_contra h
      push Not at h
      exact hp (Prod.ext h.1 h.2)
    rcases hne with h1 | h2
    · by_cases h0 : p.1 = 0 ∨ p.2 = 0
      · simp [h0]
      · simp [fHat, h0, h1]
    · by_cases h0 : p.1 = 0 ∨ p.2 = 0
      · simp [h0]
      · simp [gHat, h0, h2]
  have htsum0 : (∑' r : ℕ, if r = 0 then (0 : ℂ)
      else fHat r * gHat r * (ArithmeticFunction.kleeTotient s (r ^ s) : ℂ)) = 0 := by
    have hzero : (fun r : ℕ ↦ if r = 0 then (0 : ℂ)
        else fHat r * gHat r * (ArithmeticFunction.kleeTotient s (r ^ s) : ℂ)) = fun _ ↦ 0 := by
      ext r
      by_cases h0 : r = 0
      · simp [h0]
      · by_cases h1 : r = 1
        · simp [fHat, gHat, h1]
        · simp [fHat, gHat, h1]
    rw [hzero, tsum_zero]
  have hmean : ArithMeanValue (fun n ↦ f n * g n) 0 := by
    simpa [f, g] using arithMeanValue_cohenRamanujanSum_one_two_zero hs 0
  have hnot : ¬ ((fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, f n * g n) ~[atTop]
      (fun N : ℕ ↦ (N : ℂ) * 0)) := by
    refine not_isEquivalent_zero_of_frequently_ne_zero fun N₀ ↦ ?_
    refine ⟨2 ^ s * N₀ + 1, ?_, ?_⟩
    · have h2s : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by decide)
      nlinarith
    · have hsum_eq : ∑ n ∈ Finset.Icc 1 (2 ^ s * N₀ + 1), f n * g n =
          Complex.cohenRamanujanSum s 2 1 := by
        have hcongr : ∑ n ∈ Finset.Icc 1 (2 ^ s * N₀ + 1), f n * g n =
            ∑ n ∈ Finset.Icc 1 (2 ^ s * N₀ + 1),
              Complex.cohenRamanujanSum s 2 ((n + 0 : ℕ) : ℤ) := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          dsimp [f, g]
          rw [Complex.cohenRamanujanSum_one_middle hs, one_mul]
        rw [hcongr, sum_Icc_cohenRamanujanSum_two_add_mul hs 0 N₀ 1, Finset.Icc_self,
          Finset.sum_singleton]
        rfl
      rw [hsum_eq]
      exact cohenRamanujanSum_two_one_ne_zero hs
  exact ⟨hf_exp, hg_exp, hdiag_sum, hrep_sum, htsum0, hmean, hnot⟩

/-- Counterexample to Theorem 1.2 (`\label{con-sum}`, `arXiv:2303.09363v1`) when the limiting sum
is zero: for `f = c_1^s`, `g = c_2^s`, and `h = 1`, all hypotheses hold with mean value `0`, yet
`∑_{n ≤ N} f(n) g(n + 1) ~ N * 0` fails since the sum equals `c_2^s(2) ∈ {1, -1}` at every
`N = 2 ^ s * q + 1`. -/
theorem erratum_thm_con_sum_isEquivalent_zero_counterexample {s : ℕ} (hs : 1 ≤ s) :
    let fHat : ℕ → ℂ := fun r ↦ if r = 1 then 1 else 0
    let gHat : ℕ → ℂ := fun k ↦ if k = 2 then 1 else 0
    let f : ℕ → ℂ := fun n ↦ Complex.cohenRamanujanSum s 1 n
    let g : ℕ → ℂ := fun n ↦ Complex.cohenRamanujanSum s 2 n
    HasAbsConvCohenRamanujanExpansion s f fHat ∧
      HasAbsConvCohenRamanujanExpansion s g gHat ∧
      Summable (fun p : ℕ × ℕ ↦
        if p.1 = 0 ∨ p.2 = 0 then 0
        else ‖fHat p.1‖ * ‖gHat p.2‖ * Real.sqrt ((p.1 ^ s * p.2 ^ s : ℕ) : ℝ) *
          (ArithmeticFunction.powDivisorCount s (p.1 ^ s) : ℝ) *
          (ArithmeticFunction.powDivisorCount s (p.2 ^ s) : ℝ)) ∧
      (∑' r : ℕ, if r = 0 then (0 : ℂ)
        else fHat r * gHat r * Complex.cohenRamanujanSum s r 1) = 0 ∧
      ArithMeanValue (fun n ↦ f n * g (n + 1)) 0 ∧
      ¬ ((fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, f n * g (n + 1)) ~[atTop]
        (fun N : ℕ ↦ (N : ℂ) * 0)) := by
  intro fHat gHat f g
  have hf_exp : HasAbsConvCohenRamanujanExpansion s f fHat :=
    hasAbsConvCohenRamanujanExpansion_of_finset {1}
      (fun r hr ↦ ite_eq_right (Finset.mem_singleton.not.mp hr))
      (fun n _ ↦ by simp [fHat, f])
  have hg_exp : HasAbsConvCohenRamanujanExpansion s g gHat :=
    hasAbsConvCohenRamanujanExpansion_of_finset {2}
      (fun k hk ↦ ite_eq_right (Finset.mem_singleton.not.mp hk))
      (fun n _ ↦ by simp [gHat, g])
  have hcond : Summable (fun p : ℕ × ℕ ↦
      if p.1 = 0 ∨ p.2 = 0 then 0
      else ‖fHat p.1‖ * ‖gHat p.2‖ * Real.sqrt ((p.1 ^ s * p.2 ^ s : ℕ) : ℝ) *
        (ArithmeticFunction.powDivisorCount s (p.1 ^ s) : ℝ) *
        (ArithmeticFunction.powDivisorCount s (p.2 ^ s) : ℝ)) := by
    refine summable_of_ne_finset_zero (s := {(1, 2)}) fun p hp ↦ ?_
    rw [Finset.mem_singleton] at hp
    have hne : p.1 ≠ 1 ∨ p.2 ≠ 2 := by
      by_contra h
      push Not at h
      exact hp (Prod.ext h.1 h.2)
    rcases hne with h1 | h2
    · by_cases h0 : p.1 = 0 ∨ p.2 = 0
      · simp [h0]
      · simp [fHat, h0, h1]
    · by_cases h0 : p.1 = 0 ∨ p.2 = 0
      · simp [h0]
      · simp [gHat, h0, h2]
  have htsum0 : (∑' r : ℕ, if r = 0 then (0 : ℂ)
      else fHat r * gHat r * Complex.cohenRamanujanSum s r 1) = 0 := by
    have hzero : (fun r : ℕ ↦ if r = 0 then (0 : ℂ)
        else fHat r * gHat r * Complex.cohenRamanujanSum s r 1) = fun _ ↦ 0 := by
      ext r
      by_cases h0 : r = 0
      · simp [h0]
      · by_cases h1 : r = 1
        · simp [fHat, gHat, h1]
        · simp [fHat, gHat, h1]
    rw [hzero, tsum_zero]
  have hmean : ArithMeanValue (fun n ↦ f n * g (n + 1)) 0 := by
    simpa [f, g] using arithMeanValue_cohenRamanujanSum_one_two_zero hs 1
  have hnot : ¬ ((fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, f n * g (n + 1)) ~[atTop]
      (fun N : ℕ ↦ (N : ℂ) * 0)) := by
    refine not_isEquivalent_zero_of_frequently_ne_zero fun N₀ ↦ ?_
    refine ⟨2 ^ s * N₀ + 1, ?_, ?_⟩
    · have h2s : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by decide)
      nlinarith
    · have hsum_eq : ∑ n ∈ Finset.Icc 1 (2 ^ s * N₀ + 1), f n * g (n + 1) =
          Complex.cohenRamanujanSum s 2 2 := by
        have hcongr : ∑ n ∈ Finset.Icc 1 (2 ^ s * N₀ + 1), f n * g (n + 1) =
            ∑ n ∈ Finset.Icc 1 (2 ^ s * N₀ + 1),
              Complex.cohenRamanujanSum s 2 ((n + 1 : ℕ) : ℤ) := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          dsimp [f, g]
          rw [Complex.cohenRamanujanSum_one_middle hs, one_mul]
        rw [hcongr, sum_Icc_cohenRamanujanSum_two_add_mul hs 1 N₀ 1, Finset.Icc_self,
          Finset.sum_singleton]
        rfl
      rw [hsum_eq]
      exact cohenRamanujanSum_two_two_ne_zero hs
  exact ⟨hf_exp, hg_exp, hcond, htsum0, hmean, hnot⟩

end TheoremsOneAndTwo

/-! ### 3. Theorem 1.3: Shifted Expansion Counterexample -/

section TheoremThree

/-- Counterexample to Theorem 1.3 (`\label{th:fhexpansion}`, `arXiv:2303.09363v1`): for every
`1 ≤ s`, `f(n) = c_3^s(n)` has an absolutely convergent Cohen–Ramanujan expansion with
`∑ |fHat(q)| τ(q) < ∞`, yet at `h = 1, n = 1` the candidate shifted series evaluates to
`1 / (3 ^ s - 1) > 0` whereas `f(1 + 1) = -1`. -/
theorem erratum_th_fhexpansion_counterexample {s : ℕ} (hs : 1 ≤ s) :
    let fHat : ℕ → ℂ := fun q ↦ if q = 3 then 1 else 0
    let f : ℕ → ℂ := fun n ↦ Complex.cohenRamanujanSum s 3 n
    HasAbsConvCohenRamanujanExpansion s f fHat ∧
      Summable (fun q : ℕ ↦ ‖fHat q‖ * (ArithmeticFunction.sigma 0 q : ℝ)) ∧
      (∑' r : ℕ, (if r = 0 then (0 : ℂ)
        else fHat r * Complex.cohenRamanujanSum s r 1 /
          (ArithmeticFunction.kleeTotient s (r ^ s) : ℂ)) *
        Complex.cohenRamanujanSum s r 1) ≠ f (1 + 1) := by
  intro fHat f
  have hf_exp : HasAbsConvCohenRamanujanExpansion s f fHat :=
    hasAbsConvCohenRamanujanExpansion_of_finset {3}
      (fun q hq ↦ ite_eq_right (Finset.mem_singleton.not.mp hq))
      (fun n _ ↦ by simp [fHat, f])
  have hsum : Summable (fun q : ℕ ↦ ‖fHat q‖ * (ArithmeticFunction.sigma 0 q : ℝ)) := by
    refine summable_of_ne_finset_zero (s := {3}) fun q hq ↦ ?_
    rw [Finset.mem_singleton] at hq
    simp [fHat, hq]
  have h3s : 3 ≤ 3 ^ s := by
    calc
      3 = 3 ^ 1 := (pow_one 3).symm
      _ ≤ 3 ^ s := Nat.pow_le_pow_right (by decide) hs
  have hc3_1 : Complex.cohenRamanujanSum s 3 1 = -1 := by
    rw [Complex.cohenRamanujanSum_prime (by decide : Nat.Prime 3) 1]
    have hndvd : ¬ ((3 ^ s : ℕ) : ℤ) ∣ 1 := fun h ↦ by
      have hle := Nat.le_of_dvd one_pos (Int.natCast_dvd_natCast.mp h)
      linarith
    rw [ite_eq_right hndvd]
  have hc3_2 : Complex.cohenRamanujanSum s 3 2 = -1 := by
    rw [Complex.cohenRamanujanSum_prime (by decide : Nat.Prime 3) 2]
    have hndvd : ¬ ((3 ^ s : ℕ) : ℤ) ∣ (2 : ℕ) := fun h ↦ by
      have hle := Nat.le_of_dvd (by decide) (Int.natCast_dvd_natCast.mp h)
      linarith
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, ite_eq_right hndvd]
  have hklee : ArithmeticFunction.kleeTotient s (3 ^ s) = 3 ^ s - 1 := by
    rw [ArithmeticFunction.kleeTotient_pow_eq_jordanTotient hs,
      ArithmeticFunction.jordanTotient_apply_prime (by decide : Nat.Prime 3)]
  have htsum_eq : (∑' r : ℕ, (if r = 0 then (0 : ℂ)
      else fHat r * Complex.cohenRamanujanSum s r 1 /
        (ArithmeticFunction.kleeTotient s (r ^ s) : ℂ)) *
      Complex.cohenRamanujanSum s r 1) = 1 / ((3 ^ s : ℂ) - 1) := by
    rw [tsum_eq_single 3]
    · simp only [fHat, ite_eq_right (by decide : (3 : ℕ) ≠ 0), ite_eq_left rfl, one_mul, hc3_1,
        hklee]
      have hcast : ((3 ^ s - 1 : ℕ) : ℂ) = (3 ^ s : ℂ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 3 ^ s), Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]
      rw [hcast]
      ring
    · intro r hr
      simp [fHat, hr]
  have hne : (1 / ((3 ^ s : ℂ) - 1)) ≠ f (1 + 1) := by
    have hf2 : f (1 + 1) = -1 := by
      dsimp [f]
      simpa using hc3_2
    rw [hf2]
    intro heq
    have hre := congrArg Complex.re heq
    have hc_eq : (1 / ((3 ^ s : ℂ) - 1)) = ((((3 : ℝ) ^ s - 1)⁻¹ : ℝ) : ℂ) := by
      push_cast
      rw [one_div]
    rw [hc_eq, Complex.ofReal_re, Complex.neg_re, Complex.one_re] at hre
    have h3r : (3 : ℝ) ≤ (3 : ℝ) ^ s := by exact_mod_cast h3s
    have hpos : (0 : ℝ) < ((3 : ℝ) ^ s - 1)⁻¹ := inv_pos.mpr (by linarith)
    linarith
  exact ⟨hf_exp, hsum, htsum_eq ▸ hne⟩

end TheoremThree

/-! ### 4. Elementary Zeta Bounds, Line 450, and Corollary 3.1 -/

section Line450AndCorollarySigma

private lemma riemannZeta_nat_re_le {m : ℕ} (hm : 4 ≤ m) :
    (riemannZeta (m : ℂ)).re ≤ 1 + (2 : ℝ)⁻¹ ^ m + ((3 : ℝ) ^ (m - 2) * 2)⁻¹ := by
  have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
  rw [show (m : ℂ) = (((m : ℝ) : ℂ)) from rfl, riemannZeta_ofReal_eq_tsum hm1]
  let f : ℕ → ℝ := fun n ↦ if n = 0 then 0 else (n : ℝ) ^ (-(m : ℝ))
  have hf_sum : Summable f := summable_one_div_rpow_of_one_lt hm1
  have htend := hf_sum.hasSum.tendsto_sum_nat
  refine le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨3, fun M hM ↦ ?_⟩)
  have hsplit : Finset.range M = insert 0 (insert 1 (insert 2 (Finset.Ico 3 M))) := by
    ext n
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have hnot0 : (0 : ℕ) ∉ insert 1 (insert 2 (Finset.Ico 3 M)) := by simp
  have hnot1 : (1 : ℕ) ∉ insert 2 (Finset.Ico 3 M) := by simp
  have hnot2 : (2 : ℕ) ∉ Finset.Ico 3 M := by simp
  rw [hsplit, Finset.sum_insert hnot0, Finset.sum_insert hnot1, Finset.sum_insert hnot2]
  have hf0 : f 0 = 0 := by simp [f]
  have hf1 : f 1 = 1 := by simp [f]
  have hf2 : f 2 = (2 : ℝ)⁻¹ ^ m := by
    dsimp [f]
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]
  have htail : ∑ n ∈ Finset.Ico 3 M, f n ≤ ((3 : ℝ) ^ (m - 2) * 2)⁻¹ := by
    let g : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) - 1)
    have htele : ∑ n ∈ Finset.Ico 3 M, (g n - g (n + 1)) = g 3 - g M := by
      rw [Finset.sum_Ico_eq_sub _ hM, Finset.sum_range_sub' g M, Finset.sum_range_sub' g 3]
      ring
    have hterm : ∀ n ∈ Finset.Ico 3 M,
        f n ≤ ((3 : ℝ) ^ (m - 2))⁻¹ * (g n - g (n + 1)) := by
      intro n hn
      rw [Finset.mem_Ico] at hn
      have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn.1
      have hn_pos : (0 : ℝ) < n := by linarith
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
      have hdiff : g n - g (n + 1) = 1 / ((n : ℝ) * ((n : ℝ) - 1)) := by
        dsimp [g]
        push_cast
        field_simp [hn_pos.ne', hn1_pos.ne']
        ring
      have hpow_le : (3 : ℝ) ^ (m - 2) ≤ (n : ℝ) ^ (m - 2) :=
        pow_le_pow_left₀ (by norm_num) hn3 (m - 2)
      have hden_le : (3 : ℝ) ^ (m - 2) * ((n : ℝ) * ((n : ℝ) - 1)) ≤ (n : ℝ) ^ m := by
        have hm_split : (n : ℝ) ^ m = (n : ℝ) ^ (m - 2) * (n : ℝ) ^ 2 := by
          rw [← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ m)]
        rw [hm_split]
        refine mul_le_mul hpow_le ?_ (by positivity) (by positivity)
        nlinarith
      have hf_eq : f n = ((n : ℝ) ^ m)⁻¹ := by
        dsimp [f]
        rw [ite_eq_right (by omega), Real.rpow_neg hn_pos.le, Real.rpow_natCast]
      calc
        f n = ((n : ℝ) ^ m)⁻¹ := hf_eq
        _ ≤ ((3 : ℝ) ^ (m - 2) * ((n : ℝ) * ((n : ℝ) - 1)))⁻¹ :=
            inv_anti₀ (by positivity) hden_le
        _ = ((3 : ℝ) ^ (m - 2))⁻¹ * (g n - g (n + 1)) := by
            rw [hdiff, mul_inv, one_div]
    have hsum_le : ∑ n ∈ Finset.Ico 3 M, f n ≤
        ((3 : ℝ) ^ (m - 2))⁻¹ * (g 3 - g M) := by
      calc
        ∑ n ∈ Finset.Ico 3 M, f n
          ≤ ∑ n ∈ Finset.Ico 3 M, ((3 : ℝ) ^ (m - 2))⁻¹ * (g n - g (n + 1)) :=
            Finset.sum_le_sum hterm
        _ = ((3 : ℝ) ^ (m - 2))⁻¹ * ∑ n ∈ Finset.Ico 3 M, (g n - g (n + 1)) :=
            (Finset.mul_sum _ _ _).symm
        _ = ((3 : ℝ) ^ (m - 2))⁻¹ * (g 3 - g M) := by rw [htele]
    have hg3 : g 3 = 1 / 2 := by dsimp [g]; norm_num
    have hgM : 0 ≤ g M := by
      dsimp [g]
      have hM3 : (3 : ℝ) ≤ M := by exact_mod_cast hM
      exact one_div_nonneg.mpr (by linarith)
    calc
      ∑ n ∈ Finset.Ico 3 M, f n ≤ ((3 : ℝ) ^ (m - 2))⁻¹ * (g 3 - g M) := hsum_le
      _ ≤ ((3 : ℝ) ^ (m - 2))⁻¹ * (1 / 2) := by
          refine mul_le_mul_of_nonneg_left (by linarith [hg3, hgM]) (by positivity)
      _ = ((3 : ℝ) ^ (m - 2) * 2)⁻¹ := by rw [one_div, mul_inv]
  linarith [hf0, hf1, hf2, htail]

/-- Elementary lower bound `9 / 8 < (riemannZeta 3).re`. -/
theorem one_add_eighth_lt_riemannZeta_three_re : (9 : ℝ) / 8 < (riemannZeta (3 : ℂ)).re := by
  have h3 : (1 : ℝ) < 3 := by norm_num
  rw [show (3 : ℂ) = (((3 : ℝ) : ℂ)) from rfl, riemannZeta_ofReal_eq_tsum h3]
  let f : ℕ → ℝ := fun n ↦ if n = 0 then 0 else (n : ℝ) ^ (-(3 : ℝ))
  have hf_sum : Summable f := summable_one_div_rpow_of_one_lt h3
  have hf_nonneg : ∀ n : ℕ, 0 ≤ f n := fun n ↦ by
    dsimp [f]
    split_ifs <;> positivity
  have hpart : (∑ n ∈ ({1, 2, 3} : Finset ℕ), f n) ≤ ∑' n : ℕ, f n :=
    hf_sum.sum_le_tsum ({1, 2, 3} : Finset ℕ) fun n _ ↦ hf_nonneg n
  have hval : ∑ n ∈ ({1, 2, 3} : Finset ℕ), f n =
      1 + (2 : ℝ) ^ (-(3 : ℝ)) + (3 : ℝ) ^ (-(3 : ℝ)) := by
    rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    simp only [f, one_ne_zero, ↓reduceIte, Nat.cast_one, Real.one_rpow, Nat.cast_ofNat,
      OfNat.ofNat_ne_zero]
    ring
  have hpow2 : (2 : ℝ) ^ (-(3 : ℝ)) = 1 / 8 := by norm_num
  have hpow3 : 0 < (3 : ℝ) ^ (-(3 : ℝ)) := by positivity
  rw [hpow2] at hval
  change _ ≤ ∑' n : ℕ, if n = 0 then 0 else (n : ℝ) ^ (-(3 : ℝ)) at hpart
  linarith

/-- Elementary upper bound `(riemannZeta 5).re < 27 / 25`. -/
theorem riemannZeta_five_re_lt : (riemannZeta (5 : ℂ)).re < (27 : ℝ) / 25 := by
  have h := riemannZeta_nat_re_le (m := 5) (by decide)
  norm_num at h ⊢
  linarith

/-- Elementary upper bound `(riemannZeta 4).re < 6 / 5`. -/
theorem riemannZeta_four_re_lt : (riemannZeta (4 : ℂ)).re < (6 : ℝ) / 5 := by
  have h := riemannZeta_nat_re_le (m := 4) (by decide)
  norm_num at h ⊢
  linarith

/-- Elementary upper bound `(riemannZeta 6).re < 26 / 25`. -/
theorem riemannZeta_six_re_lt : (riemannZeta (6 : ℂ)).re < (26 : ℝ) / 25 := by
  have h := riemannZeta_nat_re_le (m := 6) (by decide)
  norm_num at h ⊢
  linarith

/-- Counterexample to the prefactor on line 450 of `main.tex`
(`arXiv:2303.09363v1`): at `s = 2, k = 2, n = 1`, `σ_4(1) / 1^4 = 1`, while
`ζ(3) * ∑' r, c_r^2(1^2) / r^6 = ζ(3) / ζ(6) ≠ 1`. -/
theorem erratum_line450_counterexample :
    ((realSigma (2 * 2) 1 / (1 : ℝ) ^ (2 * 2) : ℝ) : ℂ) = 1 ∧
      riemannZeta (2 + 1 : ℂ) *
        (∑' r : ℕ, if r = 0 then (0 : ℂ)
          else Complex.cohenRamanujanSum 2 r (1 ^ 2) / ((r ^ ((2 + 1) * 2) : ℕ) : ℂ)) ≠ 1 := by
  refine ⟨by simp, ?_⟩
  have hexp := sigma_div_pow_eq_tsum_cohenRamanujanSum (s := 2) (k := 2) (n := 1)
    (by decide) (by decide) (by decide)
  have hlhs : (ArithmeticFunction.sigma (2 * 2) 1 : ℂ) / ((1 ^ (2 * 2) : ℕ) : ℂ) = 1 := by
    simp
  rw [hlhs] at hexp
  have hrhs_pull :
      ∑' r : ℕ, (if r = 0 then (0 : ℂ)
        else riemannZeta (((2 + 1) * 2 : ℕ) : ℂ) / ((r : ℂ) ^ (((2 + 1) * 2 : ℕ) : ℂ))) *
          Complex.cohenRamanujanSum 2 r ((1 ^ 2 : ℕ) : ℤ) =
        riemannZeta (6 : ℂ) * ∑' r : ℕ, (if r = 0 then (0 : ℂ)
          else Complex.cohenRamanujanSum 2 r (1 ^ 2) / ((r ^ ((2 + 1) * 2) : ℕ) : ℂ)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun r ↦ ?_
    rcases eq_or_ne r 0 with rfl | hr0
    · simp
    · simp only [hr0, ↓reduceIte]
      have hcast : ((r ^ ((2 + 1) * 2) : ℕ) : ℂ) = (r : ℂ) ^ (((2 + 1) * 2 : ℕ) : ℂ) := by
        rw [Nat.cast_pow, Complex.cpow_natCast]
      have h12 : ((1 ^ 2 : ℕ) : ℤ) = (1 ^ 2 : ℤ) := by norm_num
      rw [hcast, h12]
      norm_num [div_eq_mul_inv]
      ring
  have hzeta6_ne : riemannZeta (6 : ℂ) ≠ 0 :=
    riemannZeta_ne_zero_of_one_lt_re (by norm_num : 1 < (6 : ℂ).re)
  have htsum_val :
      ∑' r : ℕ, (if r = 0 then (0 : ℂ)
        else Complex.cohenRamanujanSum 2 r (1 ^ 2) / ((r ^ ((2 + 1) * 2) : ℕ) : ℂ)) =
        (riemannZeta (6 : ℂ))⁻¹ := by
    have hmul1 : riemannZeta (6 : ℂ) *
        (∑' r : ℕ, if r = 0 then (0 : ℂ)
          else Complex.cohenRamanujanSum 2 r (1 ^ 2) / ((r ^ ((2 + 1) * 2) : ℕ) : ℂ)) = 1 :=
      (hexp.trans hrhs_pull).symm
    exact eq_inv_of_mul_eq_one_right hmul1
  rw [htsum_val, show (2 + 1 : ℂ) = (3 : ℂ) by norm_num]
  intro heq
  have h36 : riemannZeta (3 : ℂ) = riemannZeta (6 : ℂ) := by
    calc
      riemannZeta (3 : ℂ)
        = (riemannZeta (3 : ℂ) * (riemannZeta (6 : ℂ))⁻¹) * riemannZeta (6 : ℂ) := by
          rw [mul_assoc, inv_mul_cancel₀ hzeta6_ne, mul_one]
      _ = 1 * riemannZeta (6 : ℂ) := by rw [heq]
      _ = riemannZeta (6 : ℂ) := one_mul _
  have hre := congrArg Complex.re h36
  linarith [one_add_eighth_lt_riemannZeta_three_re, riemannZeta_six_re_lt]

private lemma card_Icc_dvd_and_add_one_dvd_le {d e N : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) :
    ((Finset.Icc 1 N).filter (fun n ↦ d ∣ n ∧ e ∣ n + 1)).card ≤ N / (d * e) + 1 := by
  let S := (Finset.Icc 1 N).filter (fun n ↦ d ∣ n ∧ e ∣ n + 1)
  have hde_pos : 0 < d * e := Nat.mul_pos hd he
  change S.card ≤ N / (d * e) + 1
  rw [← Finset.card_range (N / (d * e) + 1)]
  refine Finset.card_le_card_of_injOn (fun n ↦ (n - 1) / (d * e)) ?_ ?_
  · intro n hn
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn
    rw [Finset.mem_coe, Finset.mem_range]
    dsimp only
    have hdiv : (n - 1) / (d * e) ≤ N / (d * e) := Nat.div_le_div_right (by omega)
    omega
  · intro n₁ hn₁ n₂ hn₂ heq
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn₁ hn₂
    dsimp only at heq
    have hcop : Nat.Coprime d e := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have hgd : d.gcd e ∣ n₁ := (Nat.gcd_dvd_left d e).trans hn₁.2.1
      have hge : d.gcd e ∣ n₁ + 1 := (Nat.gcd_dvd_right d e).trans hn₁.2.2
      exact Nat.dvd_one.mp ((Nat.dvd_add_right hgd).mp hge)
    have hdiff_le : ∀ a b : ℕ, 1 ≤ a → a ≤ b → d ∣ a → e ∣ a + 1 → d ∣ b → e ∣ b + 1 →
        (a - 1) / (d * e) = (b - 1) / (d * e) → a = b := by
      intro a b ha hab hda hea hdb heb hq
      have hd_sub : d ∣ b - a := Nat.dvd_sub hdb hda
      have he_sub : e ∣ b - a := by
        have h := Nat.dvd_sub heb hea
        rwa [show b + 1 - (a + 1) = b - a by omega] at h
      have hde_sub : d * e ∣ b - a := hcop.mul_dvd_of_dvd_of_dvd hd_sub he_sub
      have hda_mod := Nat.div_add_mod (a - 1) (d * e)
      have hdb_mod := Nat.div_add_mod (b - 1) (d * e)
      rw [hq] at hda_mod
      have hma : (a - 1) % (d * e) < d * e := Nat.mod_lt _ hde_pos
      have hmb : (b - 1) % (d * e) < d * e := Nat.mod_lt _ hde_pos
      have hlt : b - a < d * e := by omega
      have hzero : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hde_sub hlt
      omega
    rcases le_total n₁ n₂ with hle | hle
    · exact hdiff_le n₁ n₂ hn₁.1.1 hle hn₁.2.1 hn₁.2.2 hn₂.2.1 hn₂.2.2 heq
    · exact (hdiff_le n₂ n₁ hn₂.1.1 hle hn₂.2.1 hn₂.2.2 hn₁.2.1 hn₁.2.2 heq.symm).symm

/-- Elementary upper bound for the shifted `σ_4 / n^4` average: for every `N ≥ 1`,
`N⁻¹ * ∑_{n=1}^N (σ_4(n)/n^4) * (σ_4(n+1)/(n+1)^4) ≤ ζ(5)^2 + ζ(4)^2 / N`. -/
theorem mean_sigma_four_shift_le {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
        (realSigma 4 n / (n : ℝ) ^ 4) * (realSigma 4 (n + 1) / ((n + 1 : ℕ) : ℝ) ^ 4) ≤
      (riemannZeta (5 : ℂ)).re ^ 2 + (riemannZeta (4 : ℂ)).re ^ 2 / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hinv_nonneg : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr hN_pos.le
  have hswap :
      ∑ n ∈ Finset.Icc 1 N,
          (realSigma 4 n / (n : ℝ) ^ 4) * (realSigma 4 (n + 1) / ((n + 1 : ℕ) : ℝ) ^ 4) =
        ∑ d ∈ Finset.Icc 1 N, ∑ e ∈ Finset.Icc 1 (N + 1),
          (d : ℝ) ^ (-(4 : ℝ)) * (e : ℝ) ^ (-(4 : ℝ)) *
            (((Finset.Icc 1 N).filter (fun n ↦ d ∣ n ∧ e ∣ n + 1)).card : ℝ) := by
    have hterm : ∀ n ∈ Finset.Icc 1 N,
        (realSigma 4 n / (n : ℝ) ^ 4) * (realSigma 4 (n + 1) / ((n + 1 : ℕ) : ℝ) ^ 4) =
          ∑ d ∈ Finset.Icc 1 N, ∑ e ∈ Finset.Icc 1 (N + 1),
            if d ∣ n ∧ e ∣ n + 1 then (d : ℝ) ^ (-(4 : ℝ)) * (e : ℝ) ^ (-(4 : ℝ)) else 0 := by
      intro n hn
      rw [Finset.mem_Icc] at hn
      have hn1 : 1 ≤ n := hn.1
      have hn1' : 1 ≤ n + 1 := by omega
      have h1 : realSigma 4 n / (n : ℝ) ^ 4 =
          ∑ d ∈ Finset.Icc 1 N, if d ∣ n then (d : ℝ) ^ (-(4 : ℝ)) else 0 := by
        rw [← Real.rpow_natCast (n : ℝ) 4, show ((4 : ℕ) : ℝ) = (4 : ℝ) by norm_num,
          ← realSigma_neg_eq_div 4 hn1, realSigma_apply, ite_eq_right (by omega),
          ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext d
        simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨fun ⟨hd, _⟩ ↦ ⟨⟨Nat.pos_of_dvd_of_pos hd hn1,
          (Nat.le_of_dvd hn1 hd).trans hn.2⟩, hd⟩, fun ⟨_, hd⟩ ↦ ⟨hd, by omega⟩⟩
      have h2 : realSigma 4 (n + 1) / ((n + 1 : ℕ) : ℝ) ^ 4 =
          ∑ e ∈ Finset.Icc 1 (N + 1), if e ∣ n + 1 then (e : ℝ) ^ (-(4 : ℝ)) else 0 := by
        rw [← Real.rpow_natCast ((n + 1 : ℕ) : ℝ) 4, show ((4 : ℕ) : ℝ) = (4 : ℝ) by norm_num,
          ← realSigma_neg_eq_div 4 hn1', realSigma_apply, ite_eq_right (by omega),
          ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext e
        simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨fun ⟨he, _⟩ ↦ ⟨⟨Nat.pos_of_dvd_of_pos he hn1',
          (Nat.le_of_dvd hn1' he).trans (by omega)⟩, he⟩, fun ⟨_, he⟩ ↦ ⟨he, by omega⟩⟩
      rw [h1, h2, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
      by_cases hd : d ∣ n <;> by_cases he : e ∣ n + 1 <;> simp [hd, he]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hle_sum :
      ∑ d ∈ Finset.Icc 1 N, ∑ e ∈ Finset.Icc 1 (N + 1),
          (d : ℝ) ^ (-(4 : ℝ)) * (e : ℝ) ^ (-(4 : ℝ)) *
            (((Finset.Icc 1 N).filter (fun n ↦ d ∣ n ∧ e ∣ n + 1)).card : ℝ) ≤
        (N : ℝ) * (∑ d ∈ Finset.Icc 1 N, (d : ℝ) ^ (-(5 : ℝ))) *
            (∑ e ∈ Finset.Icc 1 (N + 1), (e : ℝ) ^ (-(5 : ℝ))) +
          (∑ d ∈ Finset.Icc 1 N, (d : ℝ) ^ (-(4 : ℝ))) *
            (∑ e ∈ Finset.Icc 1 (N + 1), (e : ℝ) ^ (-(4 : ℝ))) := by
    have hsplit_rhs :
        (N : ℝ) * (∑ d ∈ Finset.Icc 1 N, (d : ℝ) ^ (-(5 : ℝ))) *
            (∑ e ∈ Finset.Icc 1 (N + 1), (e : ℝ) ^ (-(5 : ℝ))) +
          (∑ d ∈ Finset.Icc 1 N, (d : ℝ) ^ (-(4 : ℝ))) *
            (∑ e ∈ Finset.Icc 1 (N + 1), (e : ℝ) ^ (-(4 : ℝ))) =
          ∑ d ∈ Finset.Icc 1 N, ∑ e ∈ Finset.Icc 1 (N + 1),
            ((N : ℝ) * ((d : ℝ) ^ (-(5 : ℝ)) * (e : ℝ) ^ (-(5 : ℝ))) +
              (d : ℝ) ^ (-(4 : ℝ)) * (e : ℝ) ^ (-(4 : ℝ))) := by
      rw [mul_assoc (N : ℝ), Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [hsplit_rhs]
    refine Finset.sum_le_sum fun d hd ↦ Finset.sum_le_sum fun e he ↦ ?_
    rw [Finset.mem_Icc] at hd he
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd.1
    have he_pos : (0 : ℝ) < e := Nat.cast_pos.mpr he.1
    have hcard : (((Finset.Icc 1 N).filter (fun n ↦ d ∣ n ∧ e ∣ n + 1)).card : ℝ) ≤
        (N : ℝ) / ((d : ℝ) * (e : ℝ)) + 1 := by
      have hc := card_Icc_dvd_and_add_one_dvd_le (N := N) hd.1 he.1
      have hcR : (((Finset.Icc 1 N).filter (fun n ↦ d ∣ n ∧ e ∣ n + 1)).card : ℝ) ≤
          ((N / (d * e) : ℕ) : ℝ) + 1 := by
        exact_mod_cast hc
      have hdiv_le : ((N / (d * e) : ℕ) : ℝ) ≤ (N : ℝ) / ((d : ℝ) * (e : ℝ)) := by
        simpa [Nat.cast_mul] using (Nat.cast_div_le (m := N) (n := d * e) : _ ≤ _)
      linarith
    have hmul := mul_le_mul_of_nonneg_left hcard (by positivity :
      0 ≤ (d : ℝ) ^ (-(4 : ℝ)) * (e : ℝ) ^ (-(4 : ℝ)))
    have hpow_d : (d : ℝ) ^ (-(4 : ℝ)) / (d : ℝ) = (d : ℝ) ^ (-(5 : ℝ)) := by
      rw [← Real.rpow_sub_one hd_pos.ne']
      norm_num
    have hpow_e : (e : ℝ) ^ (-(4 : ℝ)) / (e : ℝ) = (e : ℝ) ^ (-(5 : ℝ)) := by
      rw [← Real.rpow_sub_one he_pos.ne']
      norm_num
    have hsimp : (d : ℝ) ^ (-(4 : ℝ)) * (e : ℝ) ^ (-(4 : ℝ)) * ((N : ℝ) / ((d : ℝ) * (e : ℝ)) + 1) =
        (N : ℝ) * ((d : ℝ) ^ (-(5 : ℝ)) * (e : ℝ) ^ (-(5 : ℝ))) +
          (d : ℝ) ^ (-(4 : ℝ)) * (e : ℝ) ^ (-(4 : ℝ)) := by
      rw [← hpow_d, ← hpow_e]
      field_simp [hd_pos.ne', he_pos.ne']
    exact hmul.trans_eq hsimp
  have hpart_le_zeta : ∀ (m : ℕ) (S : Finset ℕ), (1 < m) → (0 ∉ S) →
      ∑ x ∈ S, (x : ℝ) ^ (-(m : ℝ)) ≤ (riemannZeta (m : ℂ)).re := by
    intro m S hm h0S
    have hmR : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    rw [show (m : ℂ) = (((m : ℝ) : ℂ)) from rfl, riemannZeta_ofReal_eq_tsum hmR]
    let g : ℕ → ℝ := fun n ↦ if n = 0 then 0 else (n : ℝ) ^ (-(m : ℝ))
    have hg_sum : Summable g := summable_one_div_rpow_of_one_lt hmR
    have hle_tsum := hg_sum.sum_le_tsum S fun n _ ↦ by
      dsimp [g]; split_ifs <;> positivity
    refine le_trans ?_ hle_tsum
    refine Finset.sum_le_sum fun x hx ↦ ?_
    have hx0 : x ≠ 0 := fun h ↦ h0S (h ▸ hx)
    simp [g, hx0]
  have h5_N : ∑ d ∈ Finset.Icc 1 N, (d : ℝ) ^ (-(5 : ℝ)) ≤ (riemannZeta (5 : ℂ)).re :=
    hpart_le_zeta 5 _ (by decide) (by simp)
  have h5_N1 : ∑ e ∈ Finset.Icc 1 (N + 1), (e : ℝ) ^ (-(5 : ℝ)) ≤ (riemannZeta (5 : ℂ)).re :=
    hpart_le_zeta 5 _ (by decide) (by simp)
  have h4_N : ∑ d ∈ Finset.Icc 1 N, (d : ℝ) ^ (-(4 : ℝ)) ≤ (riemannZeta (4 : ℂ)).re :=
    hpart_le_zeta 4 _ (by decide) (by simp)
  have h4_N1 : ∑ e ∈ Finset.Icc 1 (N + 1), (e : ℝ) ^ (-(4 : ℝ)) ≤ (riemannZeta (4 : ℂ)).re :=
    hpart_le_zeta 4 _ (by decide) (by simp)
  have hprod5 : (∑ d ∈ Finset.Icc 1 N, (d : ℝ) ^ (-(5 : ℝ))) *
      (∑ e ∈ Finset.Icc 1 (N + 1), (e : ℝ) ^ (-(5 : ℝ))) ≤ (riemannZeta (5 : ℂ)).re ^ 2 := by
    rw [sq]
    exact mul_le_mul h5_N h5_N1 (Finset.sum_nonneg fun _ _ ↦ by positivity)
      (riemannZeta_ofReal_re_pos (by norm_num : (1 : ℝ) < 5)).le
  have hprod4 : (∑ d ∈ Finset.Icc 1 N, (d : ℝ) ^ (-(4 : ℝ))) *
      (∑ e ∈ Finset.Icc 1 (N + 1), (e : ℝ) ^ (-(4 : ℝ))) ≤ (riemannZeta (4 : ℂ)).re ^ 2 := by
    rw [sq]
    exact mul_le_mul h4_N h4_N1 (Finset.sum_nonneg fun _ _ ↦ by positivity)
      (riemannZeta_ofReal_re_pos (by norm_num : (1 : ℝ) < 4)).le
  calc
    (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
        (realSigma 4 n / (n : ℝ) ^ 4) * (realSigma 4 (n + 1) / ((n + 1 : ℕ) : ℝ) ^ 4)
      = (N : ℝ)⁻¹ * ∑ d ∈ Finset.Icc 1 N, ∑ e ∈ Finset.Icc 1 (N + 1),
          (d : ℝ) ^ (-(4 : ℝ)) * (e : ℝ) ^ (-(4 : ℝ)) *
            (((Finset.Icc 1 N).filter (fun n ↦ d ∣ n ∧ e ∣ n + 1)).card : ℝ) := by rw [hswap]
    _ ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (∑ d ∈ Finset.Icc 1 N, (d : ℝ) ^ (-(5 : ℝ))) *
            (∑ e ∈ Finset.Icc 1 (N + 1), (e : ℝ) ^ (-(5 : ℝ))) +
          (∑ d ∈ Finset.Icc 1 N, (d : ℝ) ^ (-(4 : ℝ))) *
            (∑ e ∈ Finset.Icc 1 (N + 1), (e : ℝ) ^ (-(4 : ℝ)))) :=
        mul_le_mul_of_nonneg_left hle_sum hinv_nonneg
    _ = (∑ d ∈ Finset.Icc 1 N, (d : ℝ) ^ (-(5 : ℝ))) *
            (∑ e ∈ Finset.Icc 1 (N + 1), (e : ℝ) ^ (-(5 : ℝ))) +
          ((∑ d ∈ Finset.Icc 1 N, (d : ℝ) ^ (-(4 : ℝ))) *
            (∑ e ∈ Finset.Icc 1 (N + 1), (e : ℝ) ^ (-(4 : ℝ)))) / (N : ℝ) := by
        rw [mul_add, mul_assoc, ← mul_assoc (N : ℝ)⁻¹ (N : ℝ), inv_mul_cancel₀ hN_pos.ne',
          one_mul, inv_mul_eq_div]
    _ ≤ (riemannZeta (5 : ℂ)).re ^ 2 + (riemannZeta (4 : ℂ)).re ^ 2 / (N : ℝ) :=
        add_le_add hprod5 (div_le_div_of_nonneg_right hprod4 hN_pos.le)

private lemma not_arithMeanValue_and_not_isEquivalent_of_real_eventually_le {f : ℕ → ℝ}
    {B : ℝ} {L : ℂ} (hB : B < L.re)
    (hbound : ∀ᶠ N : ℕ in atTop, (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f n ≤ B) :
    ¬ ArithMeanValue (fun n ↦ (f n : ℂ)) L ∧
      ¬ ((fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (f n : ℂ)) ~[atTop]
        (fun N : ℕ ↦ (N : ℂ) * L)) := by
  have hnot_mean : ¬ ArithMeanValue (fun n ↦ (f n : ℂ)) L := by
    intro hmean
    rw [arithMeanValue_iff] at hmean
    have hre : Tendsto (fun N : ℕ ↦
        ((N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (f n : ℂ)).re) atTop (𝓝 L.re) :=
      Complex.continuous_re.continuousAt.tendsto.comp hmean
    have hre' : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f n) atTop (𝓝 L.re) := by
      refine hre.congr fun N ↦ ?_
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_sum,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    have hle : L.re ≤ B := le_of_tendsto hre' hbound
    linarith
  refine ⟨hnot_mean, fun heq ↦ hnot_mean ?_⟩
  rw [arithMeanValue_iff_isLittleO]
  have hbigO : (fun N : ℕ ↦ (N : ℂ) * L) =O[atTop] (fun N : ℕ ↦ (N : ℝ)) := by
    refine Asymptotics.isBigO_iff.mpr ⟨‖L‖, Filter.Eventually.of_forall fun N ↦ ?_⟩
    rw [norm_mul, Complex.norm_natCast, Real.norm_natCast, mul_comm (N : ℝ) ‖L‖]
  exact heq.isLittleO.trans_isBigO hbigO

/-- Counterexample to Corollary 3.1 (`arXiv:2303.09363v1`) at `s = 2, a = 2, b = 2, h = 1`
(`m = 1, k = 1`): all hypotheses hold, yet the Cesàro averages are `< 6 / 5` for `N ≥ 45` whereas
the stated limit `ζ(3)^2 / ζ(6) * σ_{-10}(1)` has real part `> 6 / 5`. -/
theorem erratum_cor_sigma_counterexample :
    Nat.IsPowerFree 2 1 ∧
      (∀ N : ℕ, 1 ≤ N →
        (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
            (realSigma 4 n / (n : ℝ) ^ 4) * (realSigma 4 (n + 1) / ((n + 1 : ℕ) : ℝ) ^ 4) ≤
          (riemannZeta (5 : ℂ)).re ^ 2 + (riemannZeta (4 : ℂ)).re ^ 2 / (N : ℝ)) ∧
      (6 : ℝ) / 5 <
        (riemannZeta (3 : ℂ)).re ^ 2 / (riemannZeta (6 : ℂ)).re * realSigma (-10) 1 ∧
      ¬ ArithMeanValue
          (fun n ↦ ((realSigma 4 n / (n : ℝ) ^ 4) *
            (realSigma 4 (n + 1) / ((n + 1 : ℕ) : ℝ) ^ 4) : ℂ))
          (riemannZeta 3 * riemannZeta 3 / riemannZeta 6 * (realSigma (-10) 1 : ℂ)) ∧
      ¬ ((fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, ((realSigma 4 n / (n : ℝ) ^ 4) *
            (realSigma 4 (n + 1) / ((n + 1 : ℕ) : ℝ) ^ 4) : ℂ)) ~[atTop]
          (fun N : ℕ ↦
            (N : ℂ) * (riemannZeta 3 * riemannZeta 3 / riemannZeta 6 *
              (realSigma (-10) 1 : ℂ)))) := by
  have hpf : Nat.IsPowerFree 2 1 := Nat.isPowerFree_one_right (by decide)
  have hbound : ∀ N : ℕ, 1 ≤ N →
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
          (realSigma 4 n / (n : ℝ) ^ 4) * (realSigma 4 (n + 1) / ((n + 1 : ℕ) : ℝ) ^ 4) ≤
        (riemannZeta (5 : ℂ)).re ^ 2 + (riemannZeta (4 : ℂ)).re ^ 2 / (N : ℝ) :=
    fun _ hN ↦ mean_sigma_four_shift_le hN
  have hz3 := one_add_eighth_lt_riemannZeta_three_re
  have hz6 := riemannZeta_six_re_lt
  have hz6_pos : 0 < (riemannZeta (6 : ℂ)).re :=
    riemannZeta_ofReal_re_pos (by norm_num : (1 : ℝ) < 6)
  have hlim_gt : (6 : ℝ) / 5 <
      (riemannZeta (3 : ℂ)).re ^ 2 / (riemannZeta (6 : ℂ)).re * realSigma (-10) 1 := by
    rw [realSigma_one, mul_one, lt_div_iff₀ hz6_pos]
    have hsq : (81 : ℝ) / 64 < (riemannZeta (3 : ℂ)).re ^ 2 := by nlinarith
    have hrhs : (6 : ℝ) / 5 * (riemannZeta (6 : ℂ)).re < (6 : ℝ) / 5 * (26 / 25) := by linarith
    linarith
  have hL_re : (riemannZeta 3 * riemannZeta 3 / riemannZeta 6 * (realSigma (-10) 1 : ℂ)).re =
      (riemannZeta (3 : ℂ)).re ^ 2 / (riemannZeta (6 : ℂ)).re * realSigma (-10) 1 := by
    have hz3_im : (riemannZeta (3 : ℂ)).im = 0 :=
      riemannZeta_ofReal_im_eq_zero (by norm_num : (1 : ℝ) < 3)
    have hz6_im : (riemannZeta (6 : ℂ)).im = 0 :=
      riemannZeta_ofReal_im_eq_zero (by norm_num : (1 : ℝ) < 6)
    have hz3_cast : riemannZeta (3 : ℂ) = (((riemannZeta (3 : ℂ)).re : ℝ) : ℂ) :=
      Complex.ext rfl (by simp [hz3_im])
    have hz6_cast : riemannZeta (6 : ℂ) = (((riemannZeta (6 : ℂ)).re : ℝ) : ℂ) :=
      Complex.ext rfl (by simp [hz6_im])
    conv_lhs => rw [hz3_cast, hz6_cast]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_div, ← Complex.ofReal_mul, Complex.ofReal_re, sq]
  have h_ev : ∀ᶠ N : ℕ in atTop,
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
          (realSigma 4 n / (n : ℝ) ^ 4) * (realSigma 4 (n + 1) / ((n + 1 : ℕ) : ℝ) ^ 4) ≤
        (6 : ℝ) / 5 := by
    refine Filter.eventually_atTop.mpr ⟨45, fun N hN ↦ ?_⟩
    have h1 := hbound N (by omega)
    have hz5 := riemannZeta_five_re_lt
    have hz5_pos : 0 < (riemannZeta (5 : ℂ)).re :=
      riemannZeta_ofReal_re_pos (by norm_num : (1 : ℝ) < 5)
    have hz4 := riemannZeta_four_re_lt
    have hz4_pos : 0 < (riemannZeta (4 : ℂ)).re :=
      riemannZeta_ofReal_re_pos (by norm_num : (1 : ℝ) < 4)
    have hsq5 : (riemannZeta (5 : ℂ)).re ^ 2 < (27 / 25) ^ 2 := by nlinarith
    have hsq4 : (riemannZeta (4 : ℂ)).re ^ 2 < (6 / 5) ^ 2 := by nlinarith
    have h45 : (45 : ℝ) ≤ N := by exact_mod_cast hN
    have hdiv : (riemannZeta (4 : ℂ)).re ^ 2 / (N : ℝ) ≤ (6 / 5) ^ 2 / 45 := by
      calc
        (riemannZeta (4 : ℂ)).re ^ 2 / (N : ℝ) ≤ (6 / 5) ^ 2 / (N : ℝ) :=
          div_le_div_of_nonneg_right hsq4.le (by positivity)
        _ ≤ (6 / 5) ^ 2 / 45 := div_le_div_of_nonneg_left (by positivity) (by norm_num) h45
    linarith
  have hcontra := not_arithMeanValue_and_not_isEquivalent_of_real_eventually_le
    (B := (6 : ℝ) / 5)
    (L := riemannZeta 3 * riemannZeta 3 / riemannZeta 6 * (realSigma (-10) 1 : ℂ))
    (hL_re ▸ hlim_gt) h_ev
  refine ⟨hpf, hbound, hlim_gt, ?_, ?_⟩
  · simpa using hcontra.1
  · simpa using hcontra.2

end Line450AndCorollarySigma

/-! ### 5. Weierstrass Product Bound and Corollary 3.2 -/

section CorollaryJordan

private lemma summable_primes_inv_rpow_five :
    Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-(5 : ℝ))) := by
  have hsum5 : Summable (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(5 : ℝ))) :=
    summable_one_div_rpow_of_one_lt (by norm_num : (1 : ℝ) < 5)
  refine (hsum5.comp_injective Subtype.coe_injective).congr fun p ↦ ?_
  dsimp [Function.comp_def]
  rw [ite_eq_right p.2.ne_zero]

/-- Elementary prime sum bound: `∑' p : Nat.Primes, 2 * p ^ (-5) ≤ 43 / 432`. -/
theorem two_mul_tsum_primes_inv_rpow_five_lt :
    ∑' p : Nat.Primes, (2 : ℝ) * (p : ℝ) ^ (-(5 : ℝ)) ≤ 43 / 432 := by
  have hsum5 : Summable (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(5 : ℝ))) :=
    summable_one_div_rpow_of_one_lt (by norm_num : (1 : ℝ) < 5)
  let g : ℕ → ℝ := fun n ↦ if n < 2 then 0 else (n : ℝ) ^ (-(5 : ℝ))
  have hg_sum : Summable g := by
    refine Summable.of_nonneg_of_le (fun n ↦ by dsimp [g]; split_ifs <;> positivity) ?_ hsum5
    intro n
    dsimp [g]
    split_ifs with h1 h2
    · exact le_rfl
    · positivity
    · omega
    · exact le_rfl
  have hp_sum : Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-(5 : ℝ))) :=
    summable_primes_inv_rpow_five
  have hp_le_g : ∑' p : Nat.Primes, (p : ℝ) ^ (-(5 : ℝ)) ≤ ∑' n : ℕ, g n := by
    refine le_of_tendsto hp_sum.hasSum (Filter.Eventually.of_forall fun s ↦ ?_)
    have himg : ∑ p ∈ s, (p : ℝ) ^ (-(5 : ℝ)) =
        ∑ n ∈ s.image (fun p : Nat.Primes ↦ (p : ℕ)), g n := by
      refine Finset.sum_bij (fun p _ ↦ (p : ℕ))
        (fun p hp ↦ Finset.mem_image_of_mem _ hp)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun n hn ↦ by
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn
          exact ⟨p, hp, rfl⟩)
        (fun p _ ↦ ?_)
      have hp2 : ¬ (p : ℕ) < 2 := by have := p.2.two_le; omega
      dsimp [g]
      rw [ite_eq_right hp2]
    rw [himg]
    exact hg_sum.sum_le_tsum (s.image fun p : Nat.Primes ↦ (p : ℕ)) fun n _ ↦ by
      dsimp [g]; split_ifs <;> positivity
  have hz5 : ∑' n : ℕ, g n = (riemannZeta (5 : ℂ)).re - 1 := by
    have h5 : (1 : ℝ) < 5 := by norm_num
    rw [show (5 : ℂ) = (((5 : ℝ) : ℂ)) from rfl, riemannZeta_ofReal_eq_tsum h5]
    let d : ℕ → ℝ := fun n ↦ if n = 1 then 1 else 0
    have hd_sum : Summable d := summable_of_ne_finset_zero (s := {1}) fun n hn ↦ by
      simp [d, Finset.mem_singleton.not.mp hn]
    have hsplit : (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(5 : ℝ))) =
        fun n : ℕ ↦ g n + d n := by
      ext n
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [g, d]
      · rcases eq_or_ne n 1 with rfl | hn1
        · simp [g, d]
        · have hn2 : ¬ n < 2 := by omega
          dsimp [g, d]
          rw [ite_eq_right hn0, ite_eq_right hn2, ite_eq_right hn1, add_zero]
    have hd_tsum : ∑' n : ℕ, d n = 1 := by
      rw [tsum_eq_single 1]
      · simp [d]
      · intro n hn; simp [d, hn]
    rw [hsplit, hg_sum.tsum_add hd_sum, hd_tsum]
    ring
  have hz5_le : (riemannZeta (5 : ℂ)).re ≤ 1 + (2 : ℝ)⁻¹ ^ 5 + ((3 : ℝ) ^ (5 - 2) * 2)⁻¹ :=
    riemannZeta_nat_re_le (m := 5) (by decide)
  have h5_num : (riemannZeta (5 : ℂ)).re - 1 ≤ 43 / 864 := by
    norm_num at hz5_le
    linarith
  rw [tsum_mul_left]
  linarith

private lemma one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have hx0 : 0 ≤ a x := ha0 x (Finset.mem_insert_self x s)
    have hx1 : a x ≤ 1 := ha1 x (Finset.mem_insert_self x s)
    have hs0 : ∀ i ∈ s, 0 ≤ a i := fun i hi ↦ ha0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∀ i ∈ s, a i ≤ 1 := fun i hi ↦ ha1 i (Finset.mem_insert_of_mem hi)
    have hprod0 : 0 ≤ ∏ i ∈ s, (1 - a i) :=
      Finset.prod_nonneg fun i hi ↦ sub_nonneg.mpr (hs1 i hi)
    have hsum0 : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg hs0
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hih := ih hs0 hs1
    nlinarith [mul_le_mul_of_nonneg_left hih (sub_nonneg.mpr hx1)]

private lemma realJordanTotient_three_div_cube_le_one {n : ℕ} (hn : 1 ≤ n) :
    realJordanTotient 3 n / (n : ℝ) ^ 3 ≤ 1 := by
  have hn3 : (0 : ℝ) < (n : ℝ) ^ 3 := by positivity
  rw [div_le_one hn3, ← Real.rpow_natCast (n : ℝ) 3]
  exact realJordanTotient_le_rpow (by norm_num) hn

private lemma realJordanTotient_three_div_cube_le_of_even {n : ℕ} (hn : 1 ≤ n) (h2 : 2 ∣ n) :
    realJordanTotient 3 n / (n : ℝ) ^ 3 ≤ 7 / 8 := by
  have hn0 : n ≠ 0 := by omega
  have hn3 : (0 : ℝ) < (n : ℝ) ^ 3 := by positivity
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hn0⟩
  have hprod : realJordanTotient 3 n / (n : ℝ) ^ 3 =
      ∏ p ∈ n.primeFactors, (1 - (p : ℝ) ^ (-(3 : ℝ))) := by
    rw [realJordanTotient_apply, ite_eq_right hn0, ← Real.rpow_natCast (n : ℝ) 3,
      show ((3 : ℕ) : ℝ) = (3 : ℝ) by norm_num, mul_div_cancel_left₀ _ (by positivity)]
  rw [hprod, ← Finset.mul_prod_erase n.primeFactors _ h2mem]
  have hfactor2 : 1 - ((2 : ℕ) : ℝ) ^ (-(3 : ℝ)) = 7 / 8 := by norm_num
  have hrest : ∏ p ∈ n.primeFactors.erase 2, (1 - (p : ℝ) ^ (-(3 : ℝ))) ≤ 1 := by
    refine Finset.prod_le_one₀ (fun p hp ↦ ?_) (fun p _ ↦ ?_)
    · have hp1 : (1 : ℝ) ≤ p :=
        Nat.one_le_cast.mpr (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).one_lt.le
      exact sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos hp1 (by norm_num))
    · exact sub_le_self 1 (by positivity)
  rw [hfactor2]
  nlinarith

/-- Counterexample to Corollary 3.2 (`arXiv:2303.09363v1`) at `s = 2, a = 3, b = 3, h = 1`
(`m = 1, k = 1`): all hypotheses hold and the summands are pointwise `≤ 7 / 8`, whereas the
stated Euler product `∏_p ((1 - p^{-5})^2 - p^{-10})` is `≥ 389 / 432 > 7 / 8`. -/
theorem erratum_cor_jordan_counterexample :
    Nat.IsPowerFree 2 1 ∧
      (∀ n : ℕ, 1 ≤ n →
        (realJordanTotient 3 n / (n : ℝ) ^ 3) *
          (realJordanTotient 3 (n + 1) / ((n + 1 : ℕ) : ℝ) ^ 3) ≤ 7 / 8) ∧
      (389 : ℝ) / 432 ≤ 1 - ∑' p : Nat.Primes, (2 : ℝ) * (p : ℝ) ^ (-(5 : ℝ)) ∧
      1 - ∑' p : Nat.Primes, (2 : ℝ) * (p : ℝ) ^ (-(5 : ℝ)) ≤
        ∏' p : Nat.Primes, ((1 - (p : ℝ) ^ (-(5 : ℝ))) ^ 2 - (p : ℝ) ^ (-(10 : ℝ))) ∧
      (7 : ℝ) / 8 <
        ∏' p : Nat.Primes, ((1 - (p : ℝ) ^ (-(5 : ℝ))) ^ 2 - (p : ℝ) ^ (-(10 : ℝ))) ∧
      ¬ ArithMeanValue
          (fun n ↦ ((realJordanTotient 3 n / (n : ℝ) ^ 3) *
            (realJordanTotient 3 (n + 1) / ((n + 1 : ℕ) : ℝ) ^ 3) : ℂ))
          (∏' p : Nat.Primes,
            ((1 - (p : ℂ) ^ (-(5 : ℂ))) * (1 - (p : ℂ) ^ (-(5 : ℂ))) -
              (p : ℂ) ^ (-(10 : ℂ)))) ∧
      ¬ ((fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, ((realJordanTotient 3 n / (n : ℝ) ^ 3) *
            (realJordanTotient 3 (n + 1) / ((n + 1 : ℕ) : ℝ) ^ 3) : ℂ)) ~[atTop]
          (fun N : ℕ ↦ (N : ℂ) * ∏' p : Nat.Primes,
            ((1 - (p : ℂ) ^ (-(5 : ℂ))) * (1 - (p : ℂ) ^ (-(5 : ℂ))) -
              (p : ℂ) ^ (-(10 : ℂ))))) := by
  have hpf : Nat.IsPowerFree 2 1 := Nat.isPowerFree_one_right (by decide)
  have hptwise : ∀ n : ℕ, 1 ≤ n →
      (realJordanTotient 3 n / (n : ℝ) ^ 3) *
        (realJordanTotient 3 (n + 1) / ((n + 1 : ℕ) : ℝ) ^ 3) ≤ 7 / 8 := by
    intro n hn
    have h0_n : 0 ≤ realJordanTotient 3 n / (n : ℝ) ^ 3 := by
      have hn3 : (0 : ℝ) ≤ (n : ℝ) ^ 3 := by positivity
      exact div_nonneg (realJordanTotient_nonneg (by norm_num) n) hn3
    have h0_n1 : 0 ≤ realJordanTotient 3 (n + 1) / ((n + 1 : ℕ) : ℝ) ^ 3 := by
      have hn3 : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 3 := by positivity
      exact div_nonneg (realJordanTotient_nonneg (by norm_num) (n + 1)) hn3
    have h1_n : realJordanTotient 3 n / (n : ℝ) ^ 3 ≤ 1 :=
      realJordanTotient_three_div_cube_le_one hn
    have h1_n1 : realJordanTotient 3 (n + 1) / ((n + 1 : ℕ) : ℝ) ^ 3 ≤ 1 :=
      realJordanTotient_three_div_cube_le_one (by omega)
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · have h2n : 2 ∣ n := ⟨k, by omega⟩
      have h78 := realJordanTotient_three_div_cube_le_of_even hn h2n
      nlinarith
    · have h2n1 : 2 ∣ n + 1 := ⟨k + 1, by omega⟩
      have h78 := realJordanTotient_three_div_cube_le_of_even (by omega) h2n1
      nlinarith
  have h389 : (389 : ℝ) / 432 ≤ 1 - ∑' p : Nat.Primes, (2 : ℝ) * (p : ℝ) ^ (-(5 : ℝ)) := by
    linarith [two_mul_tsum_primes_inv_rpow_five_lt]
  let a : Nat.Primes → ℝ := fun p ↦ (2 : ℝ) * (p : ℝ) ^ (-(5 : ℝ))
  have ha_sum : Summable a := summable_primes_inv_rpow_five.mul_left 2
  have ha_nonneg : ∀ p : Nat.Primes, 0 ≤ a p := fun p ↦ by dsimp [a]; positivity
  have ha_le1 : ∀ p : Nat.Primes, a p ≤ 1 := fun p ↦ by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast p.2.two_le
    have hpow : (p : ℝ) ^ (-(5 : ℝ)) ≤ (2 : ℝ) ^ (-(5 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by norm_num)
    have hmul : (2 : ℝ) * (p : ℝ) ^ (-(5 : ℝ)) ≤ (2 : ℝ) * (2 : ℝ) ^ (-(5 : ℝ)) :=
      mul_le_mul_of_nonneg_left hpow zero_le_two
    exact hmul.trans (by norm_num)
  have ha_norm : Summable (fun p : Nat.Primes ↦ ‖a p‖) :=
    ha_sum.congr fun p ↦ (Real.norm_of_nonneg (ha_nonneg p)).symm
  have hmult_a : Multipliable (fun p : Nat.Primes ↦ 1 - a p) :=
    multipliable_one_sub_of_summable ha_norm
  have hfactor_eq : ∀ p : Nat.Primes,
      (1 - (p : ℝ) ^ (-(5 : ℝ))) ^ 2 - (p : ℝ) ^ (-(10 : ℝ)) = 1 - a p := by
    intro p
    have hp0 : (0 : ℝ) ≤ (p : ℕ) := Nat.cast_nonneg (p : ℕ)
    have hsq : ((p : ℝ) ^ (-(5 : ℝ))) ^ 2 = (p : ℝ) ^ (-(10 : ℝ)) := by
      rw [← Real.rpow_natCast ((p : ℝ) ^ (-(5 : ℝ))) 2, ← Real.rpow_mul hp0]
      norm_num
    rw [sub_sq, one_pow, mul_one, hsq]
    dsimp [a]
    ring
  have hweier : 1 - ∑' p : Nat.Primes, a p ≤
      ∏' p : Nat.Primes, ((1 - (p : ℝ) ^ (-(5 : ℝ))) ^ 2 - (p : ℝ) ^ (-(10 : ℝ))) := by
    have hprod_eq : ∏' p : Nat.Primes, ((1 - (p : ℝ) ^ (-(5 : ℝ))) ^ 2 - (p : ℝ) ^ (-(10 : ℝ))) =
        ∏' p : Nat.Primes, (1 - a p) := tprod_congr fun p ↦ hfactor_eq p
    rw [hprod_eq]
    refine ge_of_tendsto hmult_a.hasProd (Filter.Eventually.of_forall fun s ↦ ?_)
    have hsum_le : ∑ p ∈ s, a p ≤ ∑' p : Nat.Primes, a p :=
      ha_sum.sum_le_tsum s fun p _ ↦ ha_nonneg p
    have hfin := one_sub_sum_le_prod_one_sub s (fun p _ ↦ ha_nonneg p) (fun p _ ↦ ha_le1 p)
    linarith
  have hgt78 : (7 : ℝ) / 8 <
      ∏' p : Nat.Primes, ((1 - (p : ℝ) ^ (-(5 : ℝ))) ^ 2 - (p : ℝ) ^ (-(10 : ℝ))) := by
    linarith
  let P : ℝ := ∏' p : Nat.Primes, ((1 - (p : ℝ) ^ (-(5 : ℝ))) ^ 2 - (p : ℝ) ^ (-(10 : ℝ)))
  have hP_hasProd : HasProd
      (fun p : Nat.Primes ↦ ((1 - (p : ℝ) ^ (-(5 : ℝ))) ^ 2 - (p : ℝ) ^ (-(10 : ℝ)))) P :=
    (hmult_a.congr fun p ↦ (hfactor_eq p).symm).hasProd
  have hC_hasProd : HasProd (fun p : Nat.Primes ↦
      ((1 - (p : ℂ) ^ (-(5 : ℂ))) * (1 - (p : ℂ) ^ (-(5 : ℂ))) - (p : ℂ) ^ (-(10 : ℂ))))
      (P : ℂ) := by
    have hcont : Tendsto (fun s : Finset Nat.Primes ↦
        ((∏ p ∈ s, ((1 - (p : ℝ) ^ (-(5 : ℝ))) ^ 2 - (p : ℝ) ^ (-(10 : ℝ))) : ℝ) : ℂ))
        atTop (𝓝 (P : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp hP_hasProd
    refine hcont.congr fun s ↦ ?_
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    dsimp only
    have hp0 : (0 : ℝ) ≤ (p : ℕ) := Nat.cast_nonneg _
    rw [Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_one, sq]
    congr 2
    · congr 1
      rw [← Complex.ofReal_natCast, show (-(5 : ℂ)) = (-((5 : ℝ) : ℂ)) from by norm_num,
        ← Complex.ofReal_neg, ← Complex.ofReal_cpow hp0]
    · congr 1
      rw [← Complex.ofReal_natCast, show (-(5 : ℂ)) = (-((5 : ℝ) : ℂ)) from by norm_num,
        ← Complex.ofReal_neg, ← Complex.ofReal_cpow hp0]
    · rw [← Complex.ofReal_natCast, show (-(10 : ℂ)) = (-((10 : ℝ) : ℂ)) from by norm_num,
        ← Complex.ofReal_neg, ← Complex.ofReal_cpow hp0]
  have hL_eq : ∏' p : Nat.Primes,
      ((1 - (p : ℂ) ^ (-(5 : ℂ))) * (1 - (p : ℂ) ^ (-(5 : ℂ))) - (p : ℂ) ^ (-(10 : ℂ))) =
      (P : ℂ) :=
    hC_hasProd.tprod_eq
  have hL_re : (∏' p : Nat.Primes,
      ((1 - (p : ℂ) ^ (-(5 : ℂ))) * (1 - (p : ℂ) ^ (-(5 : ℂ))) - (p : ℂ) ^ (-(10 : ℂ)))).re =
      P := by
    rw [hL_eq, Complex.ofReal_re]
  have h_ev : ∀ᶠ N : ℕ in atTop,
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (realJordanTotient 3 n / (n : ℝ) ^ 3) *
          (realJordanTotient 3 (n + 1) / ((n + 1 : ℕ) : ℝ) ^ 3) ≤
        (7 : ℝ) / 8 := by
    refine Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    calc
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (realJordanTotient 3 n / (n : ℝ) ^ 3) *
            (realJordanTotient 3 (n + 1) / ((n + 1 : ℕ) : ℝ) ^ 3)
        ≤ (N : ℝ)⁻¹ * ∑ _n ∈ Finset.Icc 1 N, (7 / 8 : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hN_pos.le)
          exact Finset.sum_le_sum fun n hn ↦ hptwise n (Finset.mem_Icc.mp hn).1
      _ = (N : ℝ)⁻¹ * ((N : ℝ) * (7 / 8 : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
      _ = 7 / 8 := by
          rw [← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]
  have hcontra := not_arithMeanValue_and_not_isEquivalent_of_real_eventually_le
    (B := (7 : ℝ) / 8)
    (L := ∏' p : Nat.Primes,
      ((1 - (p : ℂ) ^ (-(5 : ℂ))) * (1 - (p : ℂ) ^ (-(5 : ℂ))) - (p : ℂ) ^ (-(10 : ℂ))))
    (hL_re ▸ hgt78) h_ev
  refine ⟨hpf, hptwise, h389, hweier, hgt78, ?_, ?_⟩
  · simpa using hcontra.1
  · simpa using hcontra.2

end CorollaryJordan

end Papers.arxiv_2303_09363
