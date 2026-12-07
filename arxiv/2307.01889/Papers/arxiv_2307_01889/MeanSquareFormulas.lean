module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neha Elizabeth Thomas, K Vishnu
   Namboothiri, "A computable formula for evaluating the mean square sum of $L$-functions",
   arXiv:2307.01889, https://arxiv.org/abs/2307.01889v2. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_01889.Defs
public import Papers.arxiv_2307_01889.ChebyshevTrigonometric
public import Papers.arxiv_2307_01889.LValueAndSineRecursion
public import Papers.arxiv_2307_01889.OrthogonalityAndCancellations

/-!
# Mean-Square Formulas for Odd and Even Dirichlet $L$-Functions (Theorems 3.2 and 3.4)

This module formalizes the two main theorems of Neha Elizabeth Thomas and K Vishnu Namboothiri,
*A computable formula for evaluating the mean square sum of $L$-functions* (`arXiv:2307.01889v2`):

- `Papers.arxiv_2307_01889.sum_normSq_dirichletLFunction_odd`: **Theorem 3.2**, evaluating
  $$\sum_{\substack{\chi \pmod{k} \\ \chi \text{ odd}}} |L(2h + 1, \chi)|^2 =
  -\frac{2^{4h} \pi^{4h + 2}}{((2h + 1)!)^2 k^2} \phi(k) \Sigma_2$$
  for $h \ge 1$ and $k \ge 3$.
- `Papers.arxiv_2307_01889.sum_normSq_dirichletLFunction_even`: **Theorem 3.4**, evaluating
  $$\sum_{\substack{\chi \pmod{k} \\ \chi \text{ even}}} |L(2h, \chi)|^2 =
  \frac{2^{4h - 2} \pi^{4h}}{((2h)!)^2 k^2} \phi(k) \Sigma'_2$$
  for $h \ge 2$ and $k \ge 3$.

## Source correspondence (`main.tex`, `arXiv:2307.01889`)

- Section 3.1 (`\label{identity:oddcasefinalformula}`, line 408):
  `sum_normSq_dirichletLFunction_odd`.
- Section 3.2 (`\label{identity:evencasefinalformula}`, line 582):
  `sum_normSq_dirichletLFunction_even`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_01889

open Finset Complex ZMod
open scoped Real

section MainTheorems

/-- Decomposition of `charWeightedMoment p χ` into its `j = k` Gauss-sum term `gaussSumC k χ`
and the coprime-residue double sum over `j ∈ Icc 1 (k - 1)` and `m ∈ coprimeResidues k`. -/
private lemma charWeightedMoment_eq_gaussSumC_add_sum_coprime {k p : ℕ}
    (hk : 3 ≤ k) (χ : DirichletCharacter ℂ k) :
    charWeightedMoment p χ =
      gaussSumC (k : ℂ) χ +
        (1 / (k : ℂ) ^ p) *
          ∑ j ∈ Finset.Icc 1 (k - 1), (j : ℂ) ^ p *
            ∑ m ∈ coprimeResidues k,
              χ (m : ℕ) *
                Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (j : ℂ) / (k : ℂ)) := by
  rw [charWeightedMoment_def]
  have hi : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hi, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have htop : ((k : ℂ) / (k : ℂ)) ^ p * gaussSumC (k : ℂ) χ = gaussSumC (k : ℂ) χ := by
    rw [div_self hk_ne, one_pow, one_mul]
  rw [htop]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [gaussSumC_def, coprimeResidues_def, Finset.sum_filter]
  have hcop_sum :
      (∑ m ∈ Finset.Icc 1 k,
          χ (m : ℕ) * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (j : ℂ) / (k : ℂ))) =
        ∑ m ∈ Finset.Icc 1 k,
          if Nat.Coprime m k then
            χ (m : ℕ) * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (j : ℂ) / (k : ℂ))
          else 0 := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hcop : Nat.Coprime m k
    · rw [ite_eq_left hcop]
    · rw [ite_eq_right hcop]
      have hnot_unit : ¬ IsUnit ((m : ℕ) : ZMod k) := by
        rw [ZMod.isUnit_iff_coprime]
        exact hcop
      rw [χ.map_nonunit hnot_unit, zero_mul]
  rw [hcop_sum, div_pow]
  ring

/-- For `k ≥ 3`, `N ≥ 3`, and any Dirichlet character `χ` modulo `k` (including the principal
character), truncating Alkan's Bernoulli sum to `M = 2 * ((N - 1) / 2)` eliminates both the
`q > M` terms and the `j = k` Gauss-sum term `gaussSumC k χ`
(via `∑_{q=0}^M choose(N,q) B_q = 0`). -/
private lemma sum_bernoulli_charWeightedMoment_eq_sum_coprime {k N : ℕ}
    (hk : 3 ≤ k) (hN : 3 ≤ N) (χ : DirichletCharacter ℂ k) :
    (∑ q ∈ Finset.Icc 0 (2 * (N / 2)),
        (Nat.choose N q : ℂ) * (bernoulli q : ℂ) * charWeightedMoment (N - q) χ) =
      ∑ q ∈ Finset.Icc 0 (2 * ((N - 1) / 2)),
        (Nat.choose N q : ℂ) * (bernoulli q : ℂ) *
          ((1 / (k : ℂ) ^ (N - q)) *
            ∑ j ∈ Finset.Icc 1 (k - 1), (j : ℂ) ^ (N - q) *
              ∑ m ∈ coprimeResidues k,
                χ (m : ℕ) *
                  Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (j : ℂ) / (k : ℂ))) := by
  have htrunc :
      (∑ q ∈ Finset.Icc 0 (2 * (N / 2)),
          (Nat.choose N q : ℂ) * (bernoulli q : ℂ) * charWeightedMoment (N - q) χ) =
        ∑ q ∈ Finset.Icc 0 (2 * ((N - 1) / 2)),
          (Nat.choose N q : ℂ) * (bernoulli q : ℂ) * charWeightedMoment (N - q) χ := by
    rcases Nat.even_or_odd N with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · have hdiv1 : 2 * ((h + h) / 2) = h + h := by omega
      have hdiv2 : 2 * ((h + h - 1) / 2) = h + h - 2 := by omega
      rw [hdiv1, hdiv2]
      have hsplit1 : Finset.Icc 0 (h + h) = insert (h + h) (Finset.Icc 0 (h + h - 1)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hsplit2 : Finset.Icc 0 (h + h - 1) =
          insert (h + h - 1) (Finset.Icc 0 (h + h - 2)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hsplit1, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
        hsplit2, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      have hzero_top : charWeightedMoment (h + h - (h + h)) χ = 0 := by
        rw [Nat.sub_self, charWeightedMoment_zero_eq_zero hk]
      have hbern_odd : bernoulli (h + h - 1) = 0 :=
        bernoulli_eq_zero_of_odd ⟨h - 1, by omega⟩ (by omega : 1 < h + h - 1)
      rw [hzero_top, hbern_odd]
      ring
    · have hdiv : 2 * ((2 * h + 1) / 2) = 2 * ((2 * h + 1 - 1) / 2) := by omega
      rw [hdiv]
  rw [htrunc]
  simp_rw [charWeightedMoment_eq_gaussSumC_add_sum_coprime hk χ, mul_add, Finset.sum_add_distrib]
  have hgauss_zero :
      (∑ q ∈ Finset.Icc 0 (2 * ((N - 1) / 2)),
          (Nat.choose N q : ℂ) * (bernoulli q : ℂ) * gaussSumC (k : ℂ) χ) = 0 := by
    have hpull :
        (∑ q ∈ Finset.Icc 0 (2 * ((N - 1) / 2)),
            (Nat.choose N q : ℂ) * (bernoulli q : ℂ) * gaussSumC (k : ℂ) χ) =
          (((∑ q ∈ Finset.Icc 0 (2 * ((N - 1) / 2)),
              (Nat.choose N q : ℝ) * (bernoulli q : ℝ)) : ℝ) : ℂ) *
            gaussSumC (k : ℂ) χ := by
      push_cast
      rw [Finset.sum_mul]
    rw [hpull, sum_choose_mul_bernoulli_Icc_even_bound hN, Complex.ofReal_zero, zero_mul]
  rw [hgauss_zero, zero_add]

/-- Common sum-of-squares expansion for parity-filtered Dirichlet characters modulo `k ≥ 3`
when `N ≥ 3`, `M = 2 * ((N - 1) / 2)`, `v ∈ {0, 1}` with `Even (N + v)`:
$$\sum_{\chi(-1) = (-1)^v} |L(N, \chi)|^2 =
\frac{2^{2N - 2} \pi^{2N}}{k^2 (N!)^2} \frac{\phi(k)}{2}
\sum_{q_1 = 0}^{M} \sum_{q_2 = 0}^{M} B_{q_1} B_{q_2} \binom{N}{q_1} \binom{N}{q_2}
k^{-(2N - q_1 - q_2)} \left[ \sum_{(m,k)=1} g(N - q_1) f(N - q_2) +
(-1)^v \sum_{(m,k)=1} g(N - q_1) g(N - q_2) \right].$$ -/
private lemma sum_normSq_dirichletLFunction_parity_bridge {k N v : ℕ} [NeZero k] (hk : 3 ≤ k)
    (hN : 3 ≤ N) (hv_parity : Even (N + v)) :
    (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ k ↦ χ (-1) = (-1 : ℂ) ^ v),
        ‖χ.LFunction N‖ ^ 2) =
      ((2 : ℝ) ^ (2 * N - 2) * Real.pi ^ (2 * N) /
          ((k : ℝ) ^ 2 * (N.factorial : ℝ) ^ 2)) *
        ((k.totient : ℝ) / 2) *
        (∑ q₁ ∈ Finset.Icc 0 (2 * ((N - 1) / 2)),
          ∑ q₂ ∈ Finset.Icc 0 (2 * ((N - 1) / 2)),
            (bernoulli q₁ : ℝ) * (bernoulli q₂ : ℝ) *
              (Nat.choose N q₁ : ℝ) * (Nat.choose N q₂ : ℝ) *
              (1 / (k : ℝ) ^ (2 * N - q₁ - q₂)) *
              (∑ m ∈ coprimeResidues k,
                (∑ j ∈ Finset.Icc 1 (k - 1), (j : ℂ) ^ (N - q₁) *
                  Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (j : ℂ) / (k : ℂ))) *
                (∑ s ∈ Finset.Icc 1 (k - 1), (s : ℂ) ^ (N - q₂) *
                  Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (s : ℂ) / (k : ℂ)))) +
              (-1 : ℂ) ^ v * ∑ m ∈ coprimeResidues k,
                (∑ j ∈ Finset.Icc 1 (k - 1), (j : ℂ) ^ (N - q₁) *
                  Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (j : ℂ) / (k : ℂ))) *
                (∑ s ∈ Finset.Icc 1 (k - 1), (s : ℂ) ^ (N - q₂) *
                  Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (s : ℂ) / (k : ℂ)))).re) := by
  classical
  set M := 2 * ((N - 1) / 2)
  have hMN : M < N := by omega
  set C : ℂ := (Complex.I ^ N * (2 : ℂ) ^ (N - 1) * (Real.pi : ℂ) ^ N) /
    ((-1 : ℂ) ^ (v + 1) * (k : ℂ) * (N.factorial : ℂ))
  have hC_normSq :
      C * star C =
        (((2 : ℝ) ^ (2 * N - 2) * Real.pi ^ (2 * N) /
          ((k : ℝ) ^ 2 * (N.factorial : ℝ) ^ 2) : ℝ) : ℂ) := by
    change C * starRingEnd ℂ C = _
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [C, norm_div, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      norm_neg, norm_one, Complex.norm_natCast]
    congr 1
    rw [div_pow, mul_pow, mul_pow]
    have h2pow : ((2 : ℝ) ^ (N - 1)) ^ 2 = (2 : ℝ) ^ (2 * N - 2) := by
      rw [← pow_mul]
      congr 1
      omega
    have hpipow : (Real.pi ^ N) ^ 2 = Real.pi ^ (2 * N) := by
      rw [← pow_mul]
      congr 1
      ring
    rw [h2pow, hpipow]
  have hcomplex_eq :
      ((∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ k ↦ χ (-1) = (-1 : ℂ) ^ v),
          ‖χ.LFunction N‖ ^ 2 : ℝ) : ℂ) =
        (((2 : ℝ) ^ (2 * N - 2) * Real.pi ^ (2 * N) /
            ((k : ℝ) ^ 2 * (N.factorial : ℝ) ^ 2)) *
          ((k.totient : ℝ) / 2) : ℝ) *
        ∑ q₁ ∈ Finset.Icc 0 M,
          ∑ q₂ ∈ Finset.Icc 0 M,
            (((bernoulli q₁ : ℝ) * (bernoulli q₂ : ℝ) *
              (Nat.choose N q₁ : ℝ) * (Nat.choose N q₂ : ℝ) *
              (1 / (k : ℝ) ^ (2 * N - q₁ - q₂)) : ℝ) : ℂ) *
            (∑ m ∈ coprimeResidues k,
              (∑ j ∈ Finset.Icc 1 (k - 1), (j : ℂ) ^ (N - q₁) *
                Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (j : ℂ) / (k : ℂ))) *
              (∑ s ∈ Finset.Icc 1 (k - 1), (s : ℂ) ^ (N - q₂) *
                Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (s : ℂ) / (k : ℂ)))) +
            (-1 : ℂ) ^ v * ∑ m ∈ coprimeResidues k,
              (∑ j ∈ Finset.Icc 1 (k - 1), (j : ℂ) ^ (N - q₁) *
                Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (j : ℂ) / (k : ℂ))) *
              (∑ s ∈ Finset.Icc 1 (k - 1), (s : ℂ) ^ (N - q₂) *
                Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (s : ℂ) / (k : ℂ)))) := by
    push_cast
    have hterm_χ (χ : DirichletCharacter ℂ k)
        (hχ : χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ k ↦ χ (-1) = (-1 : ℂ) ^ v)) :
        ((‖χ.LFunction N‖ : ℂ) ^ 2) =
          (C * star C) *
            ∑ q₁ ∈ Finset.Icc 0 M,
              ∑ q₂ ∈ Finset.Icc 0 M,
                (((bernoulli q₁ : ℝ) * (bernoulli q₂ : ℝ) *
                  (Nat.choose N q₁ : ℝ) * (Nat.choose N q₂ : ℝ) *
                  (1 / (k : ℝ) ^ (2 * N - q₁ - q₂)) : ℝ) : ℂ) *
                ∑ j ∈ Finset.Icc 1 (k - 1),
                  ∑ s ∈ Finset.Icc 1 (k - 1),
                    ∑ m ∈ coprimeResidues k,
                      ∑ n ∈ coprimeResidues k,
                        (j : ℂ) ^ (N - q₁) * (s : ℂ) ^ (N - q₂) *
                          Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (j : ℂ) / (k : ℂ)) *
                          Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * (s : ℂ) / (k : ℂ))) *
                          (χ (m : ℕ) * star (χ (n : ℕ))) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hχ
      have hL := dirichletLFunction_eq_sum_bernoulli hk (by omega : 2 ≤ N) χ hχ hv_parity
      rw [sum_bernoulli_charWeightedMoment_eq_sum_coprime hk hN χ] at hL
      change χ.LFunction N = C * _ at hL
      have hnorm_sq : ((‖χ.LFunction N‖ : ℂ) ^ 2) = χ.LFunction N * star (χ.LFunction N) := by
        change ((‖χ.LFunction N‖ : ℂ) ^ 2) = χ.LFunction N * starRingEnd ℂ (χ.LFunction N)
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast
        rfl
      rw [hnorm_sq, hL, star_mul, star_sum]
      have hstar_term (q₂ : ℕ) :
          star ((Nat.choose N q₂ : ℂ) * (bernoulli q₂ : ℂ) *
              ((1 / (k : ℂ) ^ (N - q₂)) *
                ∑ s ∈ Finset.Icc 1 (k - 1), (s : ℂ) ^ (N - q₂) *
                  ∑ n ∈ coprimeResidues k,
                    χ (n : ℕ) *
                      Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (s : ℂ) / (k : ℂ)))) =
            (Nat.choose N q₂ : ℂ) * (bernoulli q₂ : ℂ) *
              ((1 / (k : ℂ) ^ (N - q₂)) *
                ∑ s ∈ Finset.Icc 1 (k - 1), (s : ℂ) ^ (N - q₂) *
                  ∑ n ∈ coprimeResidues k,
                    star (χ (n : ℕ)) *
                      Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * (s : ℂ) / (k : ℂ)))) := by
        change starRingEnd ℂ _ = _
        simp only [map_mul, map_sum, map_div₀, map_pow, map_one, map_ofNat, map_natCast,
          map_ratCast, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I]
        congr 2
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        congr 1
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        congr 2
        ring
      simp_rw [hstar_term]
      have hassoc : ∀ a b c d : ℂ, (a * b) * (c * d) = (a * d) * (b * c) := fun _ _ _ _ ↦ by ring
      rw [hassoc]
      refine congrArg ((C * star C) * ·) ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun q₁ hq₁ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q₂ hq₂ ↦ ?_
      simp only [Finset.mem_Icc] at hq₁ hq₂
      have hkpow : (1 / (k : ℂ) ^ (N - q₁)) * (1 / (k : ℂ) ^ (N - q₂)) =
          ((1 / (k : ℝ) ^ (2 * N - q₁ - q₂) : ℝ) : ℂ) := by
        have hsub : N - q₁ + (N - q₂) = 2 * N - q₁ - q₂ := by omega
        push_cast
        rw [one_div_mul_one_div, ← pow_add, hsub]
      have hpull :
          ((Nat.choose N q₁ : ℂ) * (bernoulli q₁ : ℂ) *
              ((1 / (k : ℂ) ^ (N - q₁)) *
                ∑ j ∈ Finset.Icc 1 (k - 1), (j : ℂ) ^ (N - q₁) *
                  ∑ m ∈ coprimeResidues k,
                    χ (m : ℕ) *
                      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (j : ℂ) / (k : ℂ)))) *
            ((Nat.choose N q₂ : ℂ) * (bernoulli q₂ : ℂ) *
              ((1 / (k : ℂ) ^ (N - q₂)) *
                ∑ s ∈ Finset.Icc 1 (k - 1), (s : ℂ) ^ (N - q₂) *
                  ∑ n ∈ coprimeResidues k,
                    star (χ (n : ℕ)) *
                      Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * (s : ℂ) / (k : ℂ))))) =
            ((bernoulli q₁ : ℂ) * (bernoulli q₂ : ℂ) *
              (Nat.choose N q₁ : ℂ) * (Nat.choose N q₂ : ℂ) *
              ((1 / (k : ℂ) ^ (N - q₁)) * (1 / (k : ℂ) ^ (N - q₂)))) *
            ((∑ j ∈ Finset.Icc 1 (k - 1), (j : ℂ) ^ (N - q₁) *
                ∑ m ∈ coprimeResidues k,
                  χ (m : ℕ) *
                    Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (j : ℂ) / (k : ℂ))) *
              (∑ s ∈ Finset.Icc 1 (k - 1), (s : ℂ) ^ (N - q₂) *
                ∑ n ∈ coprimeResidues k,
                  star (χ (n : ℕ)) *
                    Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * (s : ℂ) / (k : ℂ))))) := by
        ring
      rw [hpull, hkpow]
      push_cast
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      ring
    rw [Finset.sum_congr rfl hterm_χ, ← Finset.mul_sum, hC_normSq]
    push_cast
    rw [mul_assoc _ ((k.totient : ℂ) / 2)]
    refine congrArg (((2 : ℂ) ^ (2 * N - 2) * (Real.pi : ℂ) ^ (2 * N) /
      ((k : ℂ) ^ 2 * (N.factorial : ℂ) ^ 2)) * ·) ?_
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
    simp_rw [← Finset.mul_sum]
    conv_rhs => rw [mul_left_comm]
    congr 1
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.univ.filter _)]
    have horth (m n : ℕ) (hm : m ∈ coprimeResidues k) (hn : n ∈ coprimeResidues k) :
        (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ k ↦ χ (-1) = (-1 : ℂ) ^ v),
            χ (m : ℕ) * star (χ (n : ℕ))) =
          ((k.totient : ℂ) / 2) *
            ((if m = n then 1 else 0) + (-1 : ℂ) ^ v * (if n = k - m then 1 else 0)) := by
      rw [mem_coprimeResidues_iff] at hm hn
      have hm_lt : m < k := by
        have hne : m ≠ k := by
          rintro rfl
          rw [Nat.coprime_self] at hm
          omega
        omega
      have hn_lt : n < k := by
        have hne : n ≠ k := by
          rintro rfl
          rw [Nat.coprime_self] at hn
          omega
        omega
      have hum : IsUnit ((m : ℕ) : ZMod k) := (ZMod.isUnit_iff_coprime m k).mpr hm.2.2
      have hun : IsUnit ((n : ℕ) : ZMod k) := (ZMod.isUnit_iff_coprime n k).mpr hn.2.2
      have heq_mn : ((m : ℕ) : ZMod k) = ((n : ℕ) : ZMod k) ↔ m = n := by
        constructor
        · intro h
          have hv := congrArg ZMod.val h
          rw [ZMod.val_natCast_of_lt hm_lt, ZMod.val_natCast_of_lt hn_lt] at hv
          exact hv
        · intro h
          rw [h]
      have hneg_mn : ((m : ℕ) : ZMod k) = -((n : ℕ) : ZMod k) ↔ n = k - m := by
        have hcast_km : (((k - m : ℕ) : ZMod k)) = -((m : ℕ) : ZMod k) := by
          rw [Nat.cast_sub hm.2.1, ZMod.natCast_self, zero_sub]
        constructor
        · intro h
          have h' : ((n : ℕ) : ZMod k) = (((k - m : ℕ) : ZMod k)) := by
            rw [hcast_km]
            exact neg_eq_iff_eq_neg.mp h.symm
          have hv := congrArg ZMod.val h'
          rw [ZMod.val_natCast_of_lt hn_lt, ZMod.val_natCast_of_lt (by omega : k - m < k)] at hv
          exact hv
        · intro h
          rw [h, hcast_km, neg_neg]
      have hnot_opp_of_eq (h1 : m = n) : n ≠ k - m := by
        intro h2
        have hdvd : m ∣ k := ⟨2, by omega⟩
        have hm1 : m = 1 := Nat.eq_one_of_dvd_coprimes hm.2.2 (dvd_refl m) hdvd
        omega
      rcases Nat.even_or_odd v with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · have hv_pow : (-1 : ℂ) ^ (t + t) = 1 := Even.neg_one_pow ⟨t, rfl⟩
        have hfilt_eq :
            Finset.univ.filter (fun χ : DirichletCharacter ℂ k ↦ χ (-1) = (-1 : ℂ) ^ (t + t)) =
              Finset.univ.filter (fun χ : DirichletCharacter ℂ k ↦ χ.Even) := by
          ext χ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hv_pow]
          rfl
        rw [hfilt_eq, sum_even_char_mul_star_eq hk hum hun, hv_pow, one_mul]
        by_cases h1 : m = n
        · rw [ite_eq_left (Or.inl (heq_mn.mpr h1)), ite_eq_left h1,
            ite_eq_right (hnot_opp_of_eq h1)]
          ring
        · by_cases h2 : n = k - m
          · rw [ite_eq_left (Or.inr (hneg_mn.mpr h2)), ite_eq_right h1, ite_eq_left h2]
            ring
          · have hnor : ¬ (((m : ℕ) : ZMod k) = ((n : ℕ) : ZMod k) ∨
                ((m : ℕ) : ZMod k) = -((n : ℕ) : ZMod k)) :=
              not_or.mpr ⟨mt heq_mn.mp h1, mt hneg_mn.mp h2⟩
            rw [ite_eq_right hnor, ite_eq_right h1, ite_eq_right h2]
            ring
      · have hv_pow : (-1 : ℂ) ^ (2 * t + 1) = -1 := Odd.neg_one_pow ⟨t, rfl⟩
        have hfilt_eq :
            Finset.univ.filter (fun χ : DirichletCharacter ℂ k ↦ χ (-1) = (-1 : ℂ) ^ (2 * t + 1)) =
              Finset.univ.filter (fun χ : DirichletCharacter ℂ k ↦ χ.Odd) := by
          ext χ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hv_pow]
          rfl
        rw [hfilt_eq, sum_odd_char_mul_star_eq hk hum hun, hv_pow]
        by_cases h1 : m = n
        · rw [ite_eq_left (heq_mn.mpr h1), ite_eq_left h1, ite_eq_right (hnot_opp_of_eq h1)]
          ring
        · rw [ite_eq_right (mt heq_mn.mp h1), ite_eq_right h1]
          by_cases h2 : n = k - m
          · rw [ite_eq_left (hneg_mn.mpr h2), ite_eq_left h2]
            ring
          · rw [ite_eq_right (mt hneg_mn.mp h2), ite_eq_right h2]
            ring
    have hcollapse_mn :
        (∑ j ∈ Finset.Icc 1 (k - 1),
            ∑ s ∈ Finset.Icc 1 (k - 1),
              ∑ m ∈ coprimeResidues k,
                ∑ n ∈ coprimeResidues k,
                  ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ k ↦
                    χ (-1) = (-1 : ℂ) ^ v),
                    (j : ℂ) ^ (N - q₁) * (s : ℂ) ^ (N - q₂) *
                      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (j : ℂ) / (k : ℂ)) *
                      Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * (s : ℂ) / (k : ℂ))) *
                      (χ (m : ℕ) * star (χ (n : ℕ)))) =
          ((k.totient : ℂ) / 2) *
            (∑ m ∈ coprimeResidues k,
              (∑ j ∈ Finset.Icc 1 (k - 1), (j : ℂ) ^ (N - q₁) *
                Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (j : ℂ) / (k : ℂ))) *
              (∑ s ∈ Finset.Icc 1 (k - 1), (s : ℂ) ^ (N - q₂) *
                Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (s : ℂ) / (k : ℂ)))) +
            (-1 : ℂ) ^ v * ∑ m ∈ coprimeResidues k,
              (∑ j ∈ Finset.Icc 1 (k - 1), (j : ℂ) ^ (N - q₁) *
                Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (j : ℂ) / (k : ℂ))) *
              (∑ s ∈ Finset.Icc 1 (k - 1), (s : ℂ) ^ (N - q₂) *
                Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (s : ℂ) / (k : ℂ)))) := by
      have hinner (j s m : ℕ) (hm : m ∈ coprimeResidues k) :
          (∑ n ∈ coprimeResidues k,
              ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ k ↦ χ (-1) = (-1 : ℂ) ^ v),
                (j : ℂ) ^ (N - q₁) * (s : ℂ) ^ (N - q₂) *
                  Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (j : ℂ) / (k : ℂ)) *
                  Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * (s : ℂ) / (k : ℂ))) *
                  (χ (m : ℕ) * star (χ (n : ℕ)))) =
            ((k.totient : ℂ) / 2) *
              ((j : ℂ) ^ (N - q₁) *
                Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (j : ℂ) / (k : ℂ)) *
                ((s : ℂ) ^ (N - q₂) *
                  Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (s : ℂ) / (k : ℂ)))) +
              (-1 : ℂ) ^ v * ((j : ℂ) ^ (N - q₁) *
                Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (j : ℂ) / (k : ℂ)) *
                ((s : ℂ) ^ (N - q₂) *
                  Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (s : ℂ) / (k : ℂ))))) := by
        simp_rw [← Finset.mul_sum]
        have hsum_n :
            (∑ n ∈ coprimeResidues k,
                Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * (s : ℂ) / (k : ℂ))) *
                  ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ k ↦
                    χ (-1) = (-1 : ℂ) ^ v), χ (m : ℕ) * star (χ (n : ℕ))) =
              ((k.totient : ℂ) / 2) *
                (Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (s : ℂ) / (k : ℂ))) +
                  (-1 : ℂ) ^ v *
                    Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (s : ℂ) / (k : ℂ))) := by
          rw [Finset.sum_congr rfl fun n hn ↦ by rw [horth m n hm hn]]
          simp_rw [mul_add, Finset.sum_add_distrib]
          have hkm_mem : k - m ∈ coprimeResidues k := by
            rw [mem_coprimeResidues_iff] at hm ⊢
            have hm_lt : m < k := by
              have hne : m ≠ k := by
                rintro rfl
                rw [Nat.coprime_self] at hm
                omega
              omega
            refine ⟨by omega, by omega, ?_⟩
            have hcop_sub : Nat.Coprime (k - m) k ↔ Nat.Coprime m k := by
              rw [Nat.coprime_self_sub_left hm.2.1, Nat.coprime_comm]
            exact hcop_sub.mpr hm.2.2
          rw [Finset.sum_eq_single m (fun b _ hb ↦ by simp [Ne.symm hb]) (fun h ↦ absurd hm h),
            Finset.sum_eq_single (k - m) (fun b _ hb ↦ by simp [hb]) (fun h ↦ absurd hkm_mem h)]
          simp only [↓reduceIte, mul_one]
          have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hm_le : m ≤ k := by
            rw [mem_coprimeResidues_iff] at hm
            omega
          have hexp_km :
              Complex.exp (-(2 * Real.pi * Complex.I * ((k - m : ℕ) : ℂ) * (s : ℂ) / (k : ℂ))) =
                Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (s : ℂ) / (k : ℂ)) := by
            have harg :
                -(2 * Real.pi * Complex.I * ((k - m : ℕ) : ℂ) * (s : ℂ) / (k : ℂ)) =
                  2 * Real.pi * Complex.I * (m : ℂ) * (s : ℂ) / (k : ℂ) +
                    ((-(s : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
              rw [Nat.cast_sub hm_le]
              push_cast
              field_simp
              ring
            rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
          rw [hexp_km]
          ring
        have hreassoc :
            (∑ n ∈ coprimeResidues k,
                (j : ℂ) ^ (N - q₁) * (s : ℂ) ^ (N - q₂) *
                  Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (j : ℂ) / (k : ℂ)) *
                  Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * (s : ℂ) / (k : ℂ))) *
                  ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ k ↦
                    χ (-1) = (-1 : ℂ) ^ v), χ (m : ℕ) * star (χ (n : ℕ))) =
              ((j : ℂ) ^ (N - q₁) * (s : ℂ) ^ (N - q₂) *
                Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (j : ℂ) / (k : ℂ))) *
              ∑ n ∈ coprimeResidues k,
                Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * (s : ℂ) / (k : ℂ))) *
                  ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ k ↦
                    χ (-1) = (-1 : ℂ) ^ v), χ (m : ℕ) * star (χ (n : ℕ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          ring
        rw [hreassoc, hsum_n]
        ring
      simp_rw [Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun s _ ↦
        Finset.sum_congr rfl fun m hm ↦ hinner j s m hm, ← Finset.mul_sum]
      congr 1
      simp_rw [Finset.sum_add_distrib]
      congr 1
      · conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
      · simp_rw [← Finset.mul_sum]
        congr 1
        conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hcollapse_mn]
  have hre := congrArg Complex.re hcomplex_eq
  simp only [Complex.ofReal_re, Complex.re_ofReal_mul, Complex.re_sum] at hre
  exact hre

/-- Local classical decidability for odd Dirichlet characters modulo `k`. -/
noncomputable local instance instDecidablePredDirichletCharOddMeanSq (k : ℕ) :
    DecidablePred (fun χ : DirichletCharacter ℂ k ↦ χ.Odd) :=
  Classical.decPred _

/-- Local classical decidability for even Dirichlet characters modulo `k`. -/
noncomputable local instance instDecidablePredDirichletCharEvenMeanSq (k : ℕ) :
    DecidablePred (fun χ : DirichletCharacter ℂ k ↦ χ.Even) :=
  Classical.decPred _

/-- **Theorem 3.2** (`\label{identity:oddcasefinalformula}`, line 408 of `arXiv:2307.01889`):
for $h \ge 1$ ($r = 2h + 1 \ge 3$ odd) and $k \ge 3$,
$$\sum_{\substack{\chi \pmod{k} \\ \chi \text{ odd}}} |L(2h + 1, \chi)|^2 =
-\frac{2^{4h} \pi^{4h + 2}}{((2h + 1)!)^2 k^2} \phi(k) \Sigma_2.$$ -/
theorem sum_normSq_dirichletLFunction_odd {k h : ℕ} [NeZero k] (hk : 3 ≤ k) (hh : 1 ≤ h) :
    (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ k ↦ χ.Odd),
        ‖χ.LFunction (2 * h + 1)‖ ^ 2) =
      -((2 : ℝ) ^ (4 * h) * Real.pi ^ (4 * h + 2) /
        (((2 * h + 1).factorial : ℝ) ^ 2 * (k : ℝ) ^ 2)) *
        (k.totient : ℝ) * sigma2Odd k h := by
  classical
  have hfilt :
      Finset.univ.filter (fun χ : DirichletCharacter ℂ k ↦ χ.Odd) =
        Finset.univ.filter (fun χ : DirichletCharacter ℂ k ↦ χ (-1) = (-1 : ℂ) ^ 1) := by
    ext χ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, pow_one]
    rfl
  have hcastN : ((2 * h + 1 : ℕ) : ℂ) = 2 * (h : ℂ) + 1 := by
    push_cast
    ring
  simp_rw [← hcastN]
  rw [hfilt, sum_normSq_dirichletLFunction_parity_bridge hk (N := 2 * h + 1) (v := 1)
    (by omega) ⟨h + 1, by ring⟩]
  have hdiv : 2 * ((2 * h + 1 - 1) / 2) = 2 * h := by omega
  rw [hdiv]
  set g : ℕ → ℕ → ℂ := fun m p ↦
    ∑ j ∈ Finset.Icc 1 (k - 1), (j : ℂ) ^ p *
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (j : ℂ) / (k : ℂ))
  have hreflect (q₁ q₂ : ℕ) (hq₁ : q₁ ∈ Finset.Icc 0 (2 * h)) (hq₂ : q₂ ∈ Finset.Icc 0 (2 * h)) :
      (bernoulli q₁ : ℝ) * (bernoulli q₂ : ℝ) *
        (Nat.choose (2 * h + 1) q₁ : ℝ) * (Nat.choose (2 * h + 1) q₂ : ℝ) *
        (1 / (k : ℝ) ^ (2 * (2 * h + 1) - q₁ - q₂)) *
        (∑ m ∈ coprimeResidues k,
          g m (2 * h + 1 - q₁) *
          (∑ s ∈ Finset.Icc 1 (k - 1), (s : ℂ) ^ (2 * h + 1 - q₂) *
            Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (s : ℂ) / (k : ℂ)))) +
        (-1 : ℂ) ^ 1 * ∑ m ∈ coprimeResidues k,
          g m (2 * h + 1 - q₁) * g m (2 * h + 1 - q₂)).re =
      (-(bernoulli q₁ : ℝ) * (bernoulli q₂ : ℝ) *
        (Nat.choose (2 * h + 1) q₁ : ℝ) * (Nat.choose (2 * h + 1) q₂ : ℝ) *
        (1 / (k : ℝ) ^ (2 * h + 1 - q₁)) *
        (∑ m ∈ coprimeResidues k, g m (2 * h + 1 - q₁)).re) +
      ((bernoulli q₁ : ℝ) * (Nat.choose (2 * h + 1) q₁ : ℝ) *
        (1 / (k : ℝ) ^ (2 * (2 * h + 1) - q₁)) *
        ∑ a ∈ Finset.Icc 0 (2 * h + 1 - 1 - q₂),
          (-1 : ℝ) ^ (q₂ + a + 1) * (Nat.choose (2 * h + 1) q₂ : ℝ) *
            (Nat.choose (2 * h + 1 - q₂) a : ℝ) * (bernoulli q₂ : ℝ) *
            ((k : ℝ) ^ (q₂ + a) *
              (∑ m ∈ coprimeResidues k, g m (2 * h + 1 - q₁) * g m (2 * h + 1 - (q₂ + a))).re)) -
      ((bernoulli q₁ : ℝ) * (Nat.choose (2 * h + 1) q₁ : ℝ) *
        (1 / (k : ℝ) ^ (2 * (2 * h + 1) - q₁)) *
        ((Nat.choose (2 * h + 1) q₂ : ℝ) * (bernoulli q₂ : ℝ) *
          ((k : ℝ) ^ q₂ *
            (∑ m ∈ coprimeResidues k, g m (2 * h + 1 - q₁) * g m (2 * h + 1 - q₂)).re))) := by
    simp only [Finset.mem_Icc] at hq₁ hq₂
    have hp2 : 1 ≤ 2 * h + 1 - q₂ := by omega
    have hsum_f :
        (∑ m ∈ coprimeResidues k,
            g m (2 * h + 1 - q₁) *
            (∑ s ∈ Finset.Icc 1 (k - 1), (s : ℂ) ^ (2 * h + 1 - q₂) *
              Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (s : ℂ) / (k : ℂ))))) =
          -((k : ℂ) ^ (2 * h + 1 - q₂)) * ∑ m ∈ coprimeResidues k, g m (2 * h + 1 - q₁) +
          ∑ a ∈ Finset.Icc 0 (2 * h + 1 - 1 - q₂),
            (-1 : ℂ) ^ (2 * h + 1 - q₂ - a) * (Nat.choose (2 * h + 1 - q₂) a : ℂ) *
              (k : ℂ) ^ a *
              ∑ m ∈ coprimeResidues k, g m (2 * h + 1 - q₁) * g m (2 * h + 1 - (q₂ + a)) := by
      have hterm_m (m : ℕ) (hm : m ∈ coprimeResidues k) :
          g m (2 * h + 1 - q₁) *
            (∑ s ∈ Finset.Icc 1 (k - 1), (s : ℂ) ^ (2 * h + 1 - q₂) *
              Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (s : ℂ) / (k : ℂ)))) =
            (-(k : ℂ) ^ (2 * h + 1 - q₂)) * g m (2 * h + 1 - q₁) +
            ∑ a ∈ Finset.Icc 0 (2 * h + 1 - 1 - q₂),
              (-1 : ℂ) ^ (2 * h + 1 - q₂ - a) * (Nat.choose (2 * h + 1 - q₂) a : ℂ) *
                (k : ℂ) ^ a * (g m (2 * h + 1 - q₁) * g m (2 * h + 1 - (q₂ + a))) := by
        have hbound : 2 * h + 1 - q₂ - 1 = 2 * h + 1 - 1 - q₂ := by omega
        rw [sum_pow_mul_cexp_neg_eq hk hp2 hm, hbound, mul_add, Finset.mul_sum]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun a _ ↦ ?_
          have hsub_a : 2 * h + 1 - q₂ - a = 2 * h + 1 - (q₂ + a) := by omega
          rw [hsub_a]
          ring
      rw [Finset.sum_congr rfl hterm_m, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr (M := ℂ) rfl fun a _ ↦ ?_
      exact (Finset.mul_sum (coprimeResidues k)
        (fun m ↦ g m (2 * h + 1 - q₁) * g m (2 * h + 1 - (q₂ + a)))
        ((-1 : ℂ) ^ (2 * h + 1 - q₂ - a) * (Nat.choose (2 * h + 1 - q₂) a : ℂ) *
          (k : ℂ) ^ a)).symm
    rw [hsum_f]
    have hm1_1 : (-1 : ℂ) ^ 1 = -1 := by norm_num
    rw [hm1_1, Complex.add_re, Complex.add_re]
    have hre0 :
        (-((k : ℂ) ^ (2 * h + 1 - q₂)) * ∑ m ∈ coprimeResidues k, g m (2 * h + 1 - q₁)).re =
          -((k : ℝ) ^ (2 * h + 1 - q₂)) * (∑ m ∈ coprimeResidues k, g m (2 * h + 1 - q₁)).re := by
      have hcast : (-((k : ℂ) ^ (2 * h + 1 - q₂))) =
          (((-((k : ℝ) ^ (2 * h + 1 - q₂))) : ℝ) : ℂ) := by
        push_cast
        rfl
      rw [hcast, Complex.re_ofReal_mul]
    have hre1 :
        (∑ a ∈ Finset.Icc 0 (2 * h + 1 - 1 - q₂),
            (-1 : ℂ) ^ (2 * h + 1 - q₂ - a) * (Nat.choose (2 * h + 1 - q₂) a : ℂ) *
              (k : ℂ) ^ a *
              ∑ m ∈ coprimeResidues k, g m (2 * h + 1 - q₁) * g m (2 * h + 1 - (q₂ + a))).re =
          ∑ a ∈ Finset.Icc 0 (2 * h + 1 - 1 - q₂),
            (-1 : ℝ) ^ (q₂ + a + 1) * (Nat.choose (2 * h + 1 - q₂) a : ℝ) * (k : ℝ) ^ a *
              (∑ m ∈ coprimeResidues k, g m (2 * h + 1 - q₁) * g m (2 * h + 1 - (q₂ + a))).re := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      simp only [Finset.mem_Icc] at ha
      have hsign : (-1 : ℂ) ^ (2 * h + 1 - q₂ - a) = (-1 : ℂ) ^ (q₂ + a + 1) := by
        have hpar : (2 * h + 1 - q₂ - a) + (q₂ + a + 1) = 2 * (h + 1) := by omega
        have hev : (-1 : ℂ) ^ ((2 * h + 1 - q₂ - a) + (q₂ + a + 1)) = 1 :=
          Even.neg_one_pow ⟨h + 1, by omega⟩
        rw [pow_add] at hev
        have hsq : (-1 : ℂ) ^ (q₂ + a + 1) * (-1 : ℂ) ^ (q₂ + a + 1) = 1 := by
          rw [← pow_add, ← two_mul]
          exact Even.neg_one_pow ⟨q₂ + a + 1, by ring⟩
        calc
          (-1 : ℂ) ^ (2 * h + 1 - q₂ - a)
            = (-1 : ℂ) ^ (2 * h + 1 - q₂ - a) *
                ((-1 : ℂ) ^ (q₂ + a + 1) * (-1 : ℂ) ^ (q₂ + a + 1)) := by rw [hsq, mul_one]
          _ = ((-1 : ℂ) ^ (2 * h + 1 - q₂ - a) * (-1 : ℂ) ^ (q₂ + a + 1)) *
                (-1 : ℂ) ^ (q₂ + a + 1) := by ring
          _ = (-1 : ℂ) ^ (q₂ + a + 1) := by rw [hev, one_mul]
      rw [hsign]
      have hcast :
          ((-1 : ℂ) ^ (q₂ + a + 1) * (Nat.choose (2 * h + 1 - q₂) a : ℂ) * (k : ℂ) ^ a) =
            (((-1 : ℝ) ^ (q₂ + a + 1) * (Nat.choose (2 * h + 1 - q₂) a : ℝ) *
              (k : ℝ) ^ a : ℝ) : ℂ) := by
        push_cast
        rfl
      rw [hcast, Complex.re_ofReal_mul]
    have hre2 :
        (-1 * ∑ m ∈ coprimeResidues k, g m (2 * h + 1 - q₁) * g m (2 * h + 1 - q₂)).re =
          -(∑ m ∈ coprimeResidues k, g m (2 * h + 1 - q₁) * g m (2 * h + 1 - q₂)).re := by
      simp
    rw [hre0, hre1, hre2]
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hkpow1 : (k : ℝ) ^ (2 * (2 * h + 1) - q₁ - q₂) =
        (k : ℝ) ^ (2 * h + 1 - q₁) * (k : ℝ) ^ (2 * h + 1 - q₂) := by
      rw [← pow_add]
      congr 1
      omega
    have hkpow2 : (k : ℝ) ^ (2 * (2 * h + 1) - q₁ - q₂) * (k : ℝ) ^ q₂ =
        (k : ℝ) ^ (2 * (2 * h + 1) - q₁) := by
      rw [← pow_add]
      congr 1
      omega
    rw [mul_add, mul_add]
    congr 1
    · congr 1
      · rw [hkpow1]
        field_simp
      · simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        simp only [Finset.mem_Icc] at ha
        rw [← hkpow2]
        field_simp
        rw [pow_add]
        ring
    · rw [← hkpow2]
      field_simp
  have hsum_q12 :
      (∑ q₁ ∈ Finset.Icc 0 (2 * h),
        ∑ q₂ ∈ Finset.Icc 0 (2 * h),
          (bernoulli q₁ : ℝ) * (bernoulli q₂ : ℝ) *
            (Nat.choose (2 * h + 1) q₁ : ℝ) * (Nat.choose (2 * h + 1) q₂ : ℝ) *
            (1 / (k : ℝ) ^ (2 * (2 * h + 1) - q₁ - q₂)) *
            (∑ m ∈ coprimeResidues k,
              g m (2 * h + 1 - q₁) *
              (∑ s ∈ Finset.Icc 1 (k - 1), (s : ℂ) ^ (2 * h + 1 - q₂) *
                Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (s : ℂ) / (k : ℂ)))) +
            (-1 : ℂ) ^ 1 * ∑ m ∈ coprimeResidues k,
              g m (2 * h + 1 - q₁) * g m (2 * h + 1 - q₂)).re) =
      -2 * sigma2Odd k h := by
    rw [Finset.sum_congr rfl fun q₁ hq₁ ↦ Finset.sum_congr rfl fun q₂ hq₂ ↦ hreflect q₁ q₂ hq₁ hq₂]
    have hq1_step (q₁ : ℕ) (hq₁ : q₁ ∈ Finset.Icc 0 (2 * h)) :
        (∑ q₂ ∈ Finset.Icc 0 (2 * h),
          ((-(bernoulli q₁ : ℝ) * (bernoulli q₂ : ℝ) *
              (Nat.choose (2 * h + 1) q₁ : ℝ) * (Nat.choose (2 * h + 1) q₂ : ℝ) *
              (1 / (k : ℝ) ^ (2 * h + 1 - q₁)) *
              (∑ m ∈ coprimeResidues k, g m (2 * h + 1 - q₁)).re) +
            ((bernoulli q₁ : ℝ) * (Nat.choose (2 * h + 1) q₁ : ℝ) *
              (1 / (k : ℝ) ^ (2 * (2 * h + 1) - q₁)) *
              ∑ a ∈ Finset.Icc 0 (2 * h + 1 - 1 - q₂),
                (-1 : ℝ) ^ (q₂ + a + 1) * (Nat.choose (2 * h + 1) q₂ : ℝ) *
                  (Nat.choose (2 * h + 1 - q₂) a : ℝ) * (bernoulli q₂ : ℝ) *
                  ((k : ℝ) ^ (q₂ + a) *
                    (∑ m ∈ coprimeResidues k,
                      g m (2 * h + 1 - q₁) * g m (2 * h + 1 - (q₂ + a))).re)) -
            ((bernoulli q₁ : ℝ) * (Nat.choose (2 * h + 1) q₁ : ℝ) *
              (1 / (k : ℝ) ^ (2 * (2 * h + 1) - q₁)) *
              ((Nat.choose (2 * h + 1) q₂ : ℝ) * (bernoulli q₂ : ℝ) *
                ((k : ℝ) ^ q₂ *
                  (∑ m ∈ coprimeResidues k,
                    g m (2 * h + 1 - q₁) * g m (2 * h + 1 - q₂)).re))))) =
        -2 * ∑ q₂ ∈ Finset.Icc 0 (2 * h),
          (bernoulli q₁ : ℝ) * (bernoulli q₂ : ℝ) *
            (Nat.choose (2 * h + 1) q₁ : ℝ) * (Nat.choose (2 * h + 1) q₂ : ℝ) *
            (1 / (k : ℝ) ^ (2 * (2 * h + 1) - q₁ - q₂)) *
            (∑ m ∈ coprimeResidues k, g m (2 * h + 1 - q₁) * g m (2 * h + 1 - q₂)).re := by
      simp_rw [sub_eq_add_neg, Finset.sum_add_distrib]
      have hsigma0 :
          (∑ q₂ ∈ Finset.Icc 0 (2 * h),
            -(bernoulli q₁ : ℝ) * (bernoulli q₂ : ℝ) *
              (Nat.choose (2 * h + 1) q₁ : ℝ) * (Nat.choose (2 * h + 1) q₂ : ℝ) *
              (1 / (k : ℝ) ^ (2 * h + 1 - q₁)) *
              (∑ m ∈ coprimeResidues k, g m (2 * h + 1 - q₁)).re) = 0 := by
        have hfactor :
            (∑ q₂ ∈ Finset.Icc 0 (2 * h),
              -(bernoulli q₁ : ℝ) * (bernoulli q₂ : ℝ) *
                (Nat.choose (2 * h + 1) q₁ : ℝ) * (Nat.choose (2 * h + 1) q₂ : ℝ) *
                (1 / (k : ℝ) ^ (2 * h + 1 - q₁)) *
                (∑ m ∈ coprimeResidues k, g m (2 * h + 1 - q₁)).re) =
              (-(bernoulli q₁ : ℝ) * (Nat.choose (2 * h + 1) q₁ : ℝ) *
                (1 / (k : ℝ) ^ (2 * h + 1 - q₁)) *
                (∑ m ∈ coprimeResidues k, g m (2 * h + 1 - q₁)).re) *
                ∑ q₂ ∈ Finset.Icc 0 (2 * h),
                  (Nat.choose (2 * h + 1) q₂ : ℝ) * (bernoulli q₂ : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
          ring
        have hbern0 := sum_choose_mul_bernoulli_Icc_even_bound (N := 2 * h + 1) (by omega)
        have hdiv0 : 2 * ((2 * h + 1 - 1) / 2) = 2 * h := by omega
        rw [hdiv0] at hbern0
        rw [hfactor, hbern0, mul_zero]
      have hcancel := bernoulli_binom_alternating_sum_eq_zero (N := 2 * h + 1) (by omega)
        (fun m ↦ (k : ℝ) ^ m *
          (∑ m' ∈ coprimeResidues k, g m' (2 * h + 1 - q₁) * g m' (2 * h + 1 - m)).re)
      have hdiv1 : 2 * ((2 * h + 1 - 1) / 2) = 2 * h := by omega
      rw [hdiv1] at hcancel
      rw [hsigma0, zero_add, Finset.sum_neg_distrib]
      simp_rw [← Finset.mul_sum]
      have hsub_rel :
          (∑ q₂ ∈ Finset.Icc 0 (2 * h),
            ∑ a ∈ Finset.Icc 0 (2 * h + 1 - 1 - q₂),
              (-1 : ℝ) ^ (q₂ + a + 1) * (Nat.choose (2 * h + 1) q₂ : ℝ) *
                (Nat.choose (2 * h + 1 - q₂) a : ℝ) * (bernoulli q₂ : ℝ) *
                ((k : ℝ) ^ (q₂ + a) *
                  (∑ m ∈ coprimeResidues k,
                    g m (2 * h + 1 - q₁) * g m (2 * h + 1 - (q₂ + a))).re)) =
            -(∑ q₂ ∈ Finset.Icc 0 (2 * h),
              (Nat.choose (2 * h + 1) q₂ : ℝ) * (bernoulli q₂ : ℝ) *
                ((k : ℝ) ^ q₂ *
                  (∑ m ∈ coprimeResidues k,
                    g m (2 * h + 1 - q₁) * g m (2 * h + 1 - q₂)).re)) := by
        linarith
      rw [hsub_rel]
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [Finset.mem_Icc] at hq₁
      have hmatch :
          ((bernoulli q₁ : ℝ) * (Nat.choose (2 * h + 1) q₁ : ℝ) *
            (1 / (k : ℝ) ^ (2 * (2 * h + 1) - q₁)) *
            ∑ q₂ ∈ Finset.Icc 0 (2 * h),
              (Nat.choose (2 * h + 1) q₂ : ℝ) * (bernoulli q₂ : ℝ) *
                ((k : ℝ) ^ q₂ *
                  (∑ m ∈ coprimeResidues k,
                    g m (2 * h + 1 - q₁) * g m (2 * h + 1 - q₂)).re)) =
          ∑ q₂ ∈ Finset.Icc 0 (2 * h),
            (bernoulli q₁ : ℝ) * (bernoulli q₂ : ℝ) *
              (Nat.choose (2 * h + 1) q₁ : ℝ) * (Nat.choose (2 * h + 1) q₂ : ℝ) *
              (1 / (k : ℝ) ^ (2 * (2 * h + 1) - q₁ - q₂)) *
              (∑ m ∈ coprimeResidues k,
                g m (2 * h + 1 - q₁) * g m (2 * h + 1 - q₂)).re := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q₂ hq₂ ↦ ?_
        simp only [Finset.mem_Icc] at hq₂
        have hkpow : (k : ℝ) ^ (2 * (2 * h + 1) - q₁ - q₂) * (k : ℝ) ^ q₂ =
            (k : ℝ) ^ (2 * (2 * h + 1) - q₁) := by
          rw [← pow_add]
          congr 1
          omega
        rw [← hkpow]
        field_simp
      linarith
    rw [Finset.sum_congr rfl hq1_step, ← Finset.mul_sum, sigma2Odd_eq_sigma2Gen,
      ← sum_bernoulli_re_exp_prod_eq_sigma2Gen hk (N := 2 * h + 1) (M := 2 * h) (by omega)]
  rw [hsum_q12]
  have h4h : 2 * (2 * h + 1) - 2 = 4 * h := by omega
  have h4h2 : 2 * (2 * h + 1) = 4 * h + 2 := by ring
  rw [h4h, h4h2]
  ring

/-- **Theorem 3.4** (`\label{identity:evencasefinalformula}`, line 582 of `arXiv:2307.01889`):
for $h \ge 2$ ($r = 2h \ge 4$ even) and $k \ge 3$,
$$\sum_{\substack{\chi \pmod{k} \\ \chi \text{ even}}} |L(2h, \chi)|^2 =
\frac{2^{4h - 2} \pi^{4h}}{((2h)!)^2 k^2} \phi(k) \Sigma'_2.$$ -/
theorem sum_normSq_dirichletLFunction_even {k h : ℕ} [NeZero k] (hk : 3 ≤ k) (hh : 2 ≤ h) :
    (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ k ↦ χ.Even),
        ‖χ.LFunction (2 * h)‖ ^ 2) =
      ((2 : ℝ) ^ (4 * h - 2) * Real.pi ^ (4 * h) /
        (((2 * h).factorial : ℝ) ^ 2 * (k : ℝ) ^ 2)) *
        (k.totient : ℝ) * sigma2Even k h := by
  classical
  have hfilt :
      Finset.univ.filter (fun χ : DirichletCharacter ℂ k ↦ χ.Even) =
        Finset.univ.filter (fun χ : DirichletCharacter ℂ k ↦ χ (-1) = (-1 : ℂ) ^ 0) := by
    ext χ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, pow_zero]
    rfl
  have hcastN : ((2 * h : ℕ) : ℂ) = 2 * (h : ℂ) := by
    push_cast
    ring
  simp_rw [← hcastN]
  rw [hfilt, sum_normSq_dirichletLFunction_parity_bridge hk (N := 2 * h) (v := 0)
    (by omega) ⟨h, by ring⟩]
  have hdiv : 2 * ((2 * h - 1) / 2) = 2 * h - 2 := by omega
  rw [hdiv]
  set g : ℕ → ℕ → ℂ := fun m p ↦
    ∑ j ∈ Finset.Icc 1 (k - 1), (j : ℂ) ^ p *
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (j : ℂ) / (k : ℂ))
  have hreflect (q₁ q₂ : ℕ) (hq₁ : q₁ ∈ Finset.Icc 0 (2 * h - 2))
      (hq₂ : q₂ ∈ Finset.Icc 0 (2 * h - 2)) :
      (bernoulli q₁ : ℝ) * (bernoulli q₂ : ℝ) *
        (Nat.choose (2 * h) q₁ : ℝ) * (Nat.choose (2 * h) q₂ : ℝ) *
        (1 / (k : ℝ) ^ (2 * (2 * h) - q₁ - q₂)) *
        (∑ m ∈ coprimeResidues k,
          g m (2 * h - q₁) *
          (∑ s ∈ Finset.Icc 1 (k - 1), (s : ℂ) ^ (2 * h - q₂) *
            Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (s : ℂ) / (k : ℂ)))) +
        (-1 : ℂ) ^ 0 * ∑ m ∈ coprimeResidues k,
          g m (2 * h - q₁) * g m (2 * h - q₂)).re =
      (-(bernoulli q₁ : ℝ) * (bernoulli q₂ : ℝ) *
        (Nat.choose (2 * h) q₁ : ℝ) * (Nat.choose (2 * h) q₂ : ℝ) *
        (1 / (k : ℝ) ^ (2 * h - q₁)) *
        (∑ m ∈ coprimeResidues k, g m (2 * h - q₁)).re) -
      ((bernoulli q₁ : ℝ) * (Nat.choose (2 * h) q₁ : ℝ) *
        (1 / (k : ℝ) ^ (2 * (2 * h) - q₁)) *
        ∑ a ∈ Finset.Icc 0 (2 * h - 1 - q₂),
          (-1 : ℝ) ^ (q₂ + a + 1) * (Nat.choose (2 * h) q₂ : ℝ) *
            (Nat.choose (2 * h - q₂) a : ℝ) * (bernoulli q₂ : ℝ) *
            ((k : ℝ) ^ (q₂ + a) *
              (∑ m ∈ coprimeResidues k, g m (2 * h - q₁) * g m (2 * h - (q₂ + a))).re)) +
      ((bernoulli q₁ : ℝ) * (Nat.choose (2 * h) q₁ : ℝ) *
        (1 / (k : ℝ) ^ (2 * (2 * h) - q₁)) *
        ((Nat.choose (2 * h) q₂ : ℝ) * (bernoulli q₂ : ℝ) *
          ((k : ℝ) ^ q₂ *
            (∑ m ∈ coprimeResidues k, g m (2 * h - q₁) * g m (2 * h - q₂)).re))) := by
    simp only [Finset.mem_Icc] at hq₁ hq₂
    have hp2 : 1 ≤ 2 * h - q₂ := by omega
    have hsum_f :
        (∑ m ∈ coprimeResidues k,
            g m (2 * h - q₁) *
            (∑ s ∈ Finset.Icc 1 (k - 1), (s : ℂ) ^ (2 * h - q₂) *
              Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (s : ℂ) / (k : ℂ))))) =
          -((k : ℂ) ^ (2 * h - q₂)) * ∑ m ∈ coprimeResidues k, g m (2 * h - q₁) +
          ∑ a ∈ Finset.Icc 0 (2 * h - 1 - q₂),
            (-1 : ℂ) ^ (2 * h - q₂ - a) * (Nat.choose (2 * h - q₂) a : ℂ) *
              (k : ℂ) ^ a *
              ∑ m ∈ coprimeResidues k, g m (2 * h - q₁) * g m (2 * h - (q₂ + a)) := by
      have hterm_m (m : ℕ) (hm : m ∈ coprimeResidues k) :
          g m (2 * h - q₁) *
            (∑ s ∈ Finset.Icc 1 (k - 1), (s : ℂ) ^ (2 * h - q₂) *
              Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (s : ℂ) / (k : ℂ)))) =
            (-(k : ℂ) ^ (2 * h - q₂)) * g m (2 * h - q₁) +
            ∑ a ∈ Finset.Icc 0 (2 * h - 1 - q₂),
              (-1 : ℂ) ^ (2 * h - q₂ - a) * (Nat.choose (2 * h - q₂) a : ℂ) *
                (k : ℂ) ^ a * (g m (2 * h - q₁) * g m (2 * h - (q₂ + a))) := by
        have hbound : 2 * h - q₂ - 1 = 2 * h - 1 - q₂ := by omega
        rw [sum_pow_mul_cexp_neg_eq hk hp2 hm, hbound, mul_add, Finset.mul_sum]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun a _ ↦ ?_
          have hsub_a : 2 * h - q₂ - a = 2 * h - (q₂ + a) := by omega
          rw [hsub_a]
          ring
      rw [Finset.sum_congr rfl hterm_m, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr (M := ℂ) rfl fun a _ ↦ ?_
      exact (Finset.mul_sum (coprimeResidues k)
        (fun m ↦ g m (2 * h - q₁) * g m (2 * h - (q₂ + a)))
        ((-1 : ℂ) ^ (2 * h - q₂ - a) * (Nat.choose (2 * h - q₂) a : ℂ) *
          (k : ℂ) ^ a)).symm
    rw [hsum_f, pow_zero, one_mul, Complex.add_re, Complex.add_re]
    have hre0 :
        (-((k : ℂ) ^ (2 * h - q₂)) * ∑ m ∈ coprimeResidues k, g m (2 * h - q₁)).re =
          -((k : ℝ) ^ (2 * h - q₂)) * (∑ m ∈ coprimeResidues k, g m (2 * h - q₁)).re := by
      have hcast : (-((k : ℂ) ^ (2 * h - q₂))) =
          (((-((k : ℝ) ^ (2 * h - q₂))) : ℝ) : ℂ) := by
        push_cast
        rfl
      rw [hcast, Complex.re_ofReal_mul]
    have hre1 :
        (∑ a ∈ Finset.Icc 0 (2 * h - 1 - q₂),
            (-1 : ℂ) ^ (2 * h - q₂ - a) * (Nat.choose (2 * h - q₂) a : ℂ) *
              (k : ℂ) ^ a *
              ∑ m ∈ coprimeResidues k, g m (2 * h - q₁) * g m (2 * h - (q₂ + a))).re =
          ∑ a ∈ Finset.Icc 0 (2 * h - 1 - q₂),
            (-((-1 : ℝ) ^ (q₂ + a + 1))) * (Nat.choose (2 * h - q₂) a : ℝ) * (k : ℝ) ^ a *
              (∑ m ∈ coprimeResidues k, g m (2 * h - q₁) * g m (2 * h - (q₂ + a))).re := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      simp only [Finset.mem_Icc] at ha
      have hsign : (-1 : ℂ) ^ (2 * h - q₂ - a) = -((-1 : ℂ) ^ (q₂ + a + 1)) := by
        have hpar : (2 * h - q₂ - a) + (q₂ + a) = 2 * h := by omega
        have hev : (-1 : ℂ) ^ ((2 * h - q₂ - a) + (q₂ + a)) = 1 :=
          Even.neg_one_pow ⟨h, by omega⟩
        rw [pow_add] at hev
        have hsq : (-1 : ℂ) ^ (q₂ + a) * (-1 : ℂ) ^ (q₂ + a) = 1 := by
          rw [← pow_add, ← two_mul]
          exact Even.neg_one_pow ⟨q₂ + a, by ring⟩
        have hsucc : (-1 : ℂ) ^ (q₂ + a + 1) = -((-1 : ℂ) ^ (q₂ + a)) := by
          rw [pow_succ']
          ring
        rw [hsucc, neg_neg]
        calc
          (-1 : ℂ) ^ (2 * h - q₂ - a)
            = (-1 : ℂ) ^ (2 * h - q₂ - a) *
                ((-1 : ℂ) ^ (q₂ + a) * (-1 : ℂ) ^ (q₂ + a)) := by rw [hsq, mul_one]
          _ = ((-1 : ℂ) ^ (2 * h - q₂ - a) * (-1 : ℂ) ^ (q₂ + a)) *
                (-1 : ℂ) ^ (q₂ + a) := by ring
          _ = (-1 : ℂ) ^ (q₂ + a) := by rw [hev, one_mul]
      rw [hsign]
      have hcast :
          (-((-1 : ℂ) ^ (q₂ + a + 1)) * (Nat.choose (2 * h - q₂) a : ℂ) * (k : ℂ) ^ a) =
            (((-((-1 : ℝ) ^ (q₂ + a + 1))) * (Nat.choose (2 * h - q₂) a : ℝ) *
              (k : ℝ) ^ a : ℝ) : ℂ) := by
        push_cast
        rfl
      rw [hcast, Complex.re_ofReal_mul]
    rw [hre0, hre1]
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hkpow1 : (k : ℝ) ^ (2 * (2 * h) - q₁ - q₂) =
        (k : ℝ) ^ (2 * h - q₁) * (k : ℝ) ^ (2 * h - q₂) := by
      rw [← pow_add]
      congr 1
      omega
    have hkpow2 : (k : ℝ) ^ (2 * (2 * h) - q₁ - q₂) * (k : ℝ) ^ q₂ =
        (k : ℝ) ^ (2 * (2 * h) - q₁) := by
      rw [← pow_add]
      congr 1
      omega
    simp only [sub_eq_add_neg, mul_add]
    congr 1
    · congr 1
      · rw [hkpow1]
        field_simp
      · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        simp only [Finset.mem_Icc] at ha
        rw [← hkpow2]
        field_simp
        rw [pow_add]
        ring
    · rw [← hkpow2]
      field_simp
  have hsum_q12 :
      (∑ q₁ ∈ Finset.Icc 0 (2 * h - 2),
        ∑ q₂ ∈ Finset.Icc 0 (2 * h - 2),
          (bernoulli q₁ : ℝ) * (bernoulli q₂ : ℝ) *
            (Nat.choose (2 * h) q₁ : ℝ) * (Nat.choose (2 * h) q₂ : ℝ) *
            (1 / (k : ℝ) ^ (2 * (2 * h) - q₁ - q₂)) *
            (∑ m ∈ coprimeResidues k,
              g m (2 * h - q₁) *
              (∑ s ∈ Finset.Icc 1 (k - 1), (s : ℂ) ^ (2 * h - q₂) *
                Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (s : ℂ) / (k : ℂ)))) +
            (-1 : ℂ) ^ 0 * ∑ m ∈ coprimeResidues k,
              g m (2 * h - q₁) * g m (2 * h - q₂)).re) =
      2 * sigma2Even k h := by
    rw [Finset.sum_congr rfl fun q₁ hq₁ ↦ Finset.sum_congr rfl fun q₂ hq₂ ↦ hreflect q₁ q₂ hq₁ hq₂]
    have hq1_step (q₁ : ℕ) (hq₁ : q₁ ∈ Finset.Icc 0 (2 * h - 2)) :
        (∑ q₂ ∈ Finset.Icc 0 (2 * h - 2),
          ((-(bernoulli q₁ : ℝ) * (bernoulli q₂ : ℝ) *
              (Nat.choose (2 * h) q₁ : ℝ) * (Nat.choose (2 * h) q₂ : ℝ) *
              (1 / (k : ℝ) ^ (2 * h - q₁)) *
              (∑ m ∈ coprimeResidues k, g m (2 * h - q₁)).re) -
            ((bernoulli q₁ : ℝ) * (Nat.choose (2 * h) q₁ : ℝ) *
              (1 / (k : ℝ) ^ (2 * (2 * h) - q₁)) *
              ∑ a ∈ Finset.Icc 0 (2 * h - 1 - q₂),
                (-1 : ℝ) ^ (q₂ + a + 1) * (Nat.choose (2 * h) q₂ : ℝ) *
                  (Nat.choose (2 * h - q₂) a : ℝ) * (bernoulli q₂ : ℝ) *
                  ((k : ℝ) ^ (q₂ + a) *
                    (∑ m ∈ coprimeResidues k,
                      g m (2 * h - q₁) * g m (2 * h - (q₂ + a))).re)) +
            ((bernoulli q₁ : ℝ) * (Nat.choose (2 * h) q₁ : ℝ) *
              (1 / (k : ℝ) ^ (2 * (2 * h) - q₁)) *
              ((Nat.choose (2 * h) q₂ : ℝ) * (bernoulli q₂ : ℝ) *
                ((k : ℝ) ^ q₂ *
                  (∑ m ∈ coprimeResidues k,
                    g m (2 * h - q₁) * g m (2 * h - q₂)).re))))) =
        2 * ∑ q₂ ∈ Finset.Icc 0 (2 * h - 2),
          (bernoulli q₁ : ℝ) * (bernoulli q₂ : ℝ) *
            (Nat.choose (2 * h) q₁ : ℝ) * (Nat.choose (2 * h) q₂ : ℝ) *
            (1 / (k : ℝ) ^ (2 * (2 * h) - q₁ - q₂)) *
            (∑ m ∈ coprimeResidues k, g m (2 * h - q₁) * g m (2 * h - q₂)).re := by
      simp_rw [sub_eq_add_neg, Finset.sum_add_distrib]
      have hsigma0 :
          (∑ q₂ ∈ Finset.Icc 0 (2 * h - 2),
            -(bernoulli q₁ : ℝ) * (bernoulli q₂ : ℝ) *
              (Nat.choose (2 * h) q₁ : ℝ) * (Nat.choose (2 * h) q₂ : ℝ) *
              (1 / (k : ℝ) ^ (2 * h - q₁)) *
              (∑ m ∈ coprimeResidues k, g m (2 * h - q₁)).re) = 0 := by
        have hfactor :
            (∑ q₂ ∈ Finset.Icc 0 (2 * h - 2),
              -(bernoulli q₁ : ℝ) * (bernoulli q₂ : ℝ) *
                (Nat.choose (2 * h) q₁ : ℝ) * (Nat.choose (2 * h) q₂ : ℝ) *
                (1 / (k : ℝ) ^ (2 * h - q₁)) *
                (∑ m ∈ coprimeResidues k, g m (2 * h - q₁)).re) =
              (-(bernoulli q₁ : ℝ) * (Nat.choose (2 * h) q₁ : ℝ) *
                (1 / (k : ℝ) ^ (2 * h - q₁)) *
                (∑ m ∈ coprimeResidues k, g m (2 * h - q₁)).re) *
                ∑ q₂ ∈ Finset.Icc 0 (2 * h - 2),
                  (Nat.choose (2 * h) q₂ : ℝ) * (bernoulli q₂ : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
          ring
        have hbern0 := sum_choose_mul_bernoulli_Icc_even_bound (N := 2 * h) (by omega)
        have hdiv0 : 2 * ((2 * h - 1) / 2) = 2 * h - 2 := by omega
        rw [hdiv0] at hbern0
        rw [hfactor, hbern0, mul_zero]
      have hcancel := bernoulli_binom_alternating_sum_eq_zero (N := 2 * h) (by omega)
        (fun m ↦ (k : ℝ) ^ m *
          (∑ m' ∈ coprimeResidues k, g m' (2 * h - q₁) * g m' (2 * h - m)).re)
      have hdiv1 : 2 * ((2 * h - 1) / 2) = 2 * h - 2 := by omega
      rw [hdiv1] at hcancel
      rw [hsigma0, zero_add, Finset.sum_neg_distrib]
      simp_rw [← Finset.mul_sum]
      have hsub_rel :
          (∑ q₂ ∈ Finset.Icc 0 (2 * h - 2),
            ∑ a ∈ Finset.Icc 0 (2 * h - 1 - q₂),
              (-1 : ℝ) ^ (q₂ + a + 1) * (Nat.choose (2 * h) q₂ : ℝ) *
                (Nat.choose (2 * h - q₂) a : ℝ) * (bernoulli q₂ : ℝ) *
                ((k : ℝ) ^ (q₂ + a) *
                  (∑ m ∈ coprimeResidues k,
                    g m (2 * h - q₁) * g m (2 * h - (q₂ + a))).re)) =
            -(∑ q₂ ∈ Finset.Icc 0 (2 * h - 2),
              (Nat.choose (2 * h) q₂ : ℝ) * (bernoulli q₂ : ℝ) *
                ((k : ℝ) ^ q₂ *
                  (∑ m ∈ coprimeResidues k,
                    g m (2 * h - q₁) * g m (2 * h - q₂)).re)) := by
        linarith
      rw [hsub_rel]
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [Finset.mem_Icc] at hq₁
      have hmatch :
          ((bernoulli q₁ : ℝ) * (Nat.choose (2 * h) q₁ : ℝ) *
            (1 / (k : ℝ) ^ (2 * (2 * h) - q₁)) *
            ∑ q₂ ∈ Finset.Icc 0 (2 * h - 2),
              (Nat.choose (2 * h) q₂ : ℝ) * (bernoulli q₂ : ℝ) *
                ((k : ℝ) ^ q₂ *
                  (∑ m ∈ coprimeResidues k,
                    g m (2 * h - q₁) * g m (2 * h - q₂)).re)) =
          ∑ q₂ ∈ Finset.Icc 0 (2 * h - 2),
            (bernoulli q₁ : ℝ) * (bernoulli q₂ : ℝ) *
              (Nat.choose (2 * h) q₁ : ℝ) * (Nat.choose (2 * h) q₂ : ℝ) *
              (1 / (k : ℝ) ^ (2 * (2 * h) - q₁ - q₂)) *
              (∑ m ∈ coprimeResidues k,
                g m (2 * h - q₁) * g m (2 * h - q₂)).re := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q₂ hq₂ ↦ ?_
        simp only [Finset.mem_Icc] at hq₂
        have hkpow : (k : ℝ) ^ (2 * (2 * h) - q₁ - q₂) * (k : ℝ) ^ q₂ =
            (k : ℝ) ^ (2 * (2 * h) - q₁) := by
          rw [← pow_add]
          congr 1
          omega
        rw [← hkpow]
        field_simp
      linarith
    rw [Finset.sum_congr rfl hq1_step, ← Finset.mul_sum, sigma2Even_eq_sigma2Gen,
      ← sum_bernoulli_re_exp_prod_eq_sigma2Gen hk (N := 2 * h) (M := 2 * h - 2) (by omega)]
  rw [hsum_q12]
  have h4h2 : 2 * (2 * h) - 2 = 4 * h - 2 := by omega
  have h4h : 2 * (2 * h) = 4 * h := by ring
  rw [h4h2, h4h]
  ring

end MainTheorems

end Papers.arxiv_2307_01889
