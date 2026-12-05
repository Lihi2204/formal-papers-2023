module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: M. M. Chernyavskij, A. V. Lebedev, and
Yu. V. Trubnikov, "Hadamard and Vandermonde determinants and
Bernoulli-Euler-Lagrange-Aitken-Nikiporets type numerical method for roots of polynomials",
arXiv:2303.13142 (v1), https://arxiv.org/abs/2303.13142v1. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2303_13142/README.md.
-/

public import Papers.arxiv_2303_13142.LogDerivSeries
public import Papers.arxiv_2303_13142.Vandermonde

/-!
# Hadamard–Vandermonde Determinant Formulas and Shared Ratio Bounds

This module formalizes the Cauchy–Binet / Sylvester expansions for the Taylor and Laurent
Hadamard determinants of a complex polynomial's logarithmic derivative `P' / P`, the exact top-order
(`r = p`) Hadamard determinant ratios recovering the product of all distinct roots, the
counterexamples showing that the extra `r!` / `p!` factor in the preprint's formulas does not
hold, and shared asymptotic perturbation and subdominant-sum bounds used in the Taylor and
Laurent root-product approximation theorems.

## Main declarations

In `Papers.arxiv_2303_13142`:

* **Distinct-root factorization constructor**:
  - `Papers.arxiv_2303_13142.hasDistinctRootFactorization_of_eq_C_mul_prod`
* **Taylor Hadamard–Vandermonde formulas and top-order exact ratios (Theorem `\ref{t-1}`)**:
  - `Papers.arxiv_2303_13142.HasDistinctRootFactorization.taylorHadamardDet_eq_sum`,
    `Papers.arxiv_2303_13142.HasDistinctRootFactorization.taylorHadamardDet_self`,
    `Papers.arxiv_2303_13142.HasDistinctRootFactorization.taylorHadamardDet_self_ne_zero`,
    `Papers.arxiv_2303_13142.HasDistinctRootFactorization.taylorHadamardDet_eq_zero_of_lt`,
    `Papers.arxiv_2303_13142.HasDistinctRootFactorization.taylorHadamardDet_div_succ_self`
  - `Papers.arxiv_2303_13142.exists_counterexample_taylorHadamardDet_factorial`
* **Laurent Hadamard–Vandermonde formulas and top-order exact ratios (Theorem `\ref{t-4}`)**:
  - `Papers.arxiv_2303_13142.HasDistinctRootFactorization.laurentHadamardDet_eq_sum`,
    `Papers.arxiv_2303_13142.HasDistinctRootFactorization.laurentHadamardDet_self`,
    `Papers.arxiv_2303_13142.HasDistinctRootFactorization.laurentHadamardDet_self_ne_zero`,
    `Papers.arxiv_2303_13142.HasDistinctRootFactorization.laurentHadamardDet_eq_zero_of_lt`,
    `Papers.arxiv_2303_13142.HasDistinctRootFactorization.laurentHadamardDet_succ_div_self`
  - `Papers.arxiv_2303_13142.exists_counterexample_laurentHadamardDet_factorial`
* **Shared perturbation and subdominant-sum bounds**:
  - `Papers.arxiv_2303_13142.orderEmb_add_le`,
    `Papers.arxiv_2303_13142.perturbed_ratio_sub_lt`,
    `Papers.arxiv_2303_13142.eventually_and_hasRatioTendsto_of_threshold`,
    `Papers.arxiv_2303_13142.subdominantTerm_eq_norm_of_im_eq_zero`,
    `Papers.arxiv_2303_13142.subdominantSum_one_eq_erase`,
    `Papers.arxiv_2303_13142.sum_erase_mult_div_le_natDegree_sub_one`,
    `Papers.arxiv_2303_13142.singleRoot_ratio_sub_lt`,
    `Papers.arxiv_2303_13142.subdominantTerm_norm_pos_of_ne`

## Source correspondence

From Chernyavskij–Lebedev–Trubnikov, *Hadamard and Vandermonde determinants and
Bernoulli-Euler-Lagrange-Aitken-Nikiporets type numerical method for roots of polynomials*,
`arXiv:2303.13142v1` (`main.tex`):

* Theorem `\ref{t-1}` (`\eqref{e-8}`, `\eqref{e-9}`, `r > p`, and `\eqref{e-10}` at
  `main.tex:209-227, 342-345`): `taylorHadamardDet_eq_sum`, `taylorHadamardDet_self`,
  `taylorHadamardDet_self_ne_zero`, `taylorHadamardDet_eq_zero_of_lt`,
  `taylorHadamardDet_div_succ_self`.
* Theorem `\ref{t-4}` (`\eqref{e-8'}`, `\eqref{e-10}`, `r > p`, and `\eqref{e-10'}` at
  `main.tex:641-656, 691-694`): `laurentHadamardDet_eq_sum`, `laurentHadamardDet_self`,
  `laurentHadamardDet_self_ne_zero`, `laurentHadamardDet_eq_zero_of_lt`,
  `laurentHadamardDet_succ_div_self`.

## Formalization notes

* **Extra `r!` / `p!` factor in `\eqref{e-8}`, `\eqref{e-9}`, `\eqref{e-8'}`, and `\eqref{e-10}`
  (`arXiv:2303.13142v1`, `main.tex:212-224, 312-318, 644-654`)**:
  Grouping ordered `r`-tuples by strictly increasing `r`-tuples in `\eqref{e-0-7}` introduces an
  extra `r!` factor after `\eqref{e-0-4}` already summed over all `r!` permutations.
  Omitting `r!` gives the exact formulas; on `(X - 1)(X - 2)`, `H_{0,2} = 1/8 ≠ 1/4` and
  `\mathbf{H}_{0,2} = 1 ≠ 2` (`exists_counterexample_taylorHadamardDet_factorial`,
  `exists_counterexample_laurentHadamardDet_factorial`).
-/

public section

namespace Papers.arxiv_2303_13142

open Filter Polynomial
open scoped Topology

/-! ### 1. Distinct-root factorization constructor and private algebraic helpers -/

/-- Construct a `HasDistinctRootFactorization` from an explicit leading-coefficient product
representation `P = C a * ∏ j, (X - C (z j)) ^ m j` with `a ≠ 0`, injective `z`, nonvanishing
`z j ≠ 0`, and positive multiplicities `0 < m j`. -/
theorem hasDistinctRootFactorization_of_eq_C_mul_prod {P : ℂ[X]} {p : ℕ}
    {z : Fin p → ℂ} {m : Fin p → ℕ} {a : ℂ} (ha : a ≠ 0) (hinj : Function.Injective z)
    (hz0 : ∀ j, z j ≠ 0) (hm : ∀ j, 0 < m j)
    (hP : P = C a * ∏ j : Fin p, (X - C (z j)) ^ m j) :
    HasDistinctRootFactorization P z m := by
  have hmonic : (∏ j : Fin p, (X - C (z j)) ^ m j).Monic :=
    monic_prod_of_monic _ _ fun j _ ↦ (monic_X_sub_C (z j)).pow (m j)
  have hlead : P.leadingCoeff = a := by
    rw [hP, leadingCoeff_mul, leadingCoeff_C, hmonic.leadingCoeff, mul_one]
  rw [hasDistinctRootFactorization_iff, hlead]
  exact ⟨ha, hinj, hz0, hm, hP⟩

private theorem hasDistinctRootFactorization_two_ex {P : ℂ[X]} {a : ℂ}
    {z : Fin 2 → ℂ} {m : Fin 2 → ℕ} (ha : a ≠ 0) (hz01 : z 0 ≠ z 1)
    (hz0 : ∀ j, z j ≠ 0) (hm : ∀ j, 0 < m j)
    (hP : P = C a * ((X - C (z 0)) ^ m 0 * (X - C (z 1)) ^ m 1)) :
    HasDistinctRootFactorization P z m :=
  hasDistinctRootFactorization_of_eq_C_mul_prod ha
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)
    hz0 hm (by rw [hP, Fin.prod_univ_two])

private theorem two_root_fac_witness :
    let P : ℂ[X] := (X - 1) * (X - 2)
    let z : Fin 2 → ℂ := ![1, 2]
    let m : Fin 2 → ℕ := ![1, 1]
    HasDistinctRootFactorization P z m ∧ vandermondeDet z ^ 2 = 1 ∧
      (∏ j : Fin 2, (m j : ℂ)) = 1 ∧ (∏ j : Fin 2, z j) = 2 := by
  refine ⟨hasDistinctRootFactorization_two_ex (a := 1) one_ne_zero (by norm_num)
    (fun j ↦ by fin_cases j <;> norm_num) (fun j ↦ by fin_cases j <;> decide)
    (by simp [map_ofNat]), ?_, ?_, ?_⟩
  · rw [vandermondeDet_two]; norm_num
  · rw [Fin.prod_univ_two]; norm_num
  · rw [Fin.prod_univ_two]; norm_num

private theorem logDerivTaylorCoeff_eq_sum_mul_pow {P : ℂ[X]} {p : ℕ} {z : Fin p → ℂ}
    {m : Fin p → ℕ} (h : HasDistinctRootFactorization P z m) :
    logDerivTaylorCoeff P = fun n ↦ ∑ j : Fin p, (-(m j : ℂ) * (z j)⁻¹) * ((z j)⁻¹) ^ n := by
  ext n
  rw [h.logDerivTaylorCoeff_eq n, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inv_pow, pow_succ', div_eq_mul_inv]; ring

private theorem neg_mul_inv_prod {r : ℕ} (m : Fin r → ℕ) (α : Fin r → ℂ) :
    (∏ i : Fin r, (-(m i : ℂ) * (α i)⁻¹)) =
      (-1 : ℂ) ^ r * (∏ i : Fin r, (m i : ℂ)) * (∏ i : Fin r, α i)⁻¹ := by
  have hrew : (∏ i : Fin r, (-(m i : ℂ) * (α i)⁻¹)) =
      ∏ i : Fin r, ((-1 : ℂ) * ((m i : ℂ) * (α i)⁻¹)) :=
    Finset.prod_congr rfl fun _ _ ↦ by ring
  rw [hrew, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Finset.prod_inv_distrib, mul_assoc]

private theorem taylorTerm_simplify {r : ℕ} (M : ℂ) (α : Fin r → ℂ) (hα : ∀ i, α i ≠ 0)
    (k : ℕ) :
    ((-1 : ℂ) ^ r * M * (∏ i : Fin r, α i)⁻¹) * ((∏ i : Fin r, (α i)⁻¹) ^ k) *
        vandermondeDet (fun i ↦ (α i)⁻¹) ^ 2 =
      (-1 : ℂ) ^ r * ((M / (∏ i : Fin r, α i) ^ (k + 2 * r - 1)) *
        vandermondeDet α ^ 2) := by
  rw [Finset.prod_inv_distrib, inv_pow, vandermondeDet_inv_sq α hα]
  set Z : ℂ := ∏ i : Fin r, α i
  have hpow : Z⁻¹ * (Z ^ k)⁻¹ * (Z ^ (2 * (r - 1)))⁻¹ = (Z ^ (k + 2 * r - 1))⁻¹ := by
    rw [← mul_inv, ← mul_inv]
    congr 1
    rw [show Z * Z ^ k * Z ^ (2 * (r - 1)) = Z ^ (1 + k + 2 * (r - 1)) by
      rw [pow_add, pow_add, pow_one]]
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp [Z]
    · congr 1; omega
  calc
    ((-1 : ℂ) ^ r * M * Z⁻¹) * (Z ^ k)⁻¹ * ((Z ^ (2 * (r - 1)))⁻¹ * vandermondeDet α ^ 2)
        = (-1 : ℂ) ^ r * (M * (Z⁻¹ * (Z ^ k)⁻¹ * (Z ^ (2 * (r - 1)))⁻¹) *
            vandermondeDet α ^ 2) := by ring
    _ = (-1 : ℂ) ^ r * ((M / Z ^ (k + 2 * r - 1)) * vandermondeDet α ^ 2) := by
          rw [hpow, div_eq_mul_inv]

private def orderEmbFinOneEquiv (p : ℕ) : (Fin 1 ↪o Fin p) ≃ Fin p where
  toFun J := J 0
  invFun j := OrderEmbedding.ofStrictMono (fun _ : Fin 1 ↦ j) (fun a b hab ↦ absurd hab (by omega))
  left_inv J := by ext i; fin_cases i; rfl
  right_inv _ := rfl

/-! ### 2. Taylor Hadamard–Vandermonde formulas and top-order exact ratios -/

/-- Exact Cauchy–Binet / Sylvester expansion of the Taylor Hadamard determinant
`taylorHadamardDet P k r` over strictly increasing `r`-tuples `J : Fin r ↪o Fin p` of distinct
roots of `P` (without the extra `r!` factor written in the preprint). -/
theorem HasDistinctRootFactorization.taylorHadamardDet_eq_sum {P : ℂ[X]} {p : ℕ}
    {z : Fin p → ℂ} {m : Fin p → ℕ} (h : HasDistinctRootFactorization P z m) (k r : ℕ) :
    taylorHadamardDet P k r =
      (-1 : ℂ) ^ r *
        ∑ J : Fin r ↪o Fin p,
          ((∏ i : Fin r, (m (J i) : ℂ)) / (∏ i : Fin r, z (J i)) ^ (k + 2 * r - 1)) *
            vandermondeDet (z ∘ J) ^ 2 := by
  rw [taylorHadamardDet_def, logDerivTaylorCoeff_eq_sum_mul_pow h, hankelDet_sum_mul_pow,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  have hw := neg_mul_inv_prod (m ∘ J) (z ∘ J)
  simp only [Function.comp_apply] at hw
  rw [hw]
  exact taylorTerm_simplify (∏ i : Fin r, (m (J i) : ℂ)) (z ∘ J)
    (fun i ↦ h.root_ne_zero (J i)) k

/-- Top-order (`r = p`) closed form for the Taylor Hadamard determinant `taylorHadamardDet P k p`
in terms of `vandermondeDet z ^ 2` (without the extra `p!` factor written in the preprint). -/
theorem HasDistinctRootFactorization.taylorHadamardDet_self {P : ℂ[X]} {p : ℕ}
    {z : Fin p → ℂ} {m : Fin p → ℕ} (h : HasDistinctRootFactorization P z m) (k : ℕ) :
    taylorHadamardDet P k p =
      (-1 : ℂ) ^ p *
        ((∏ j : Fin p, (m j : ℂ)) / (∏ j : Fin p, z j) ^ (k + 2 * p - 1)) *
          vandermondeDet z ^ 2 := by
  rw [taylorHadamardDet_def, logDerivTaylorCoeff_eq_sum_mul_pow h,
    hankelDet_sum_mul_pow_self, neg_mul_inv_prod m z,
    taylorTerm_simplify (∏ j : Fin p, (m j : ℂ)) z h.root_ne_zero k, mul_assoc]

/-- Nonvanishing of the top-order Taylor Hadamard determinant `taylorHadamardDet P k p` at every
index `k : ℕ`. -/
theorem HasDistinctRootFactorization.taylorHadamardDet_self_ne_zero {P : ℂ[X]} {p : ℕ}
    {z : Fin p → ℂ} {m : Fin p → ℕ} (h : HasDistinctRootFactorization P z m) (k : ℕ) :
    taylorHadamardDet P k p ≠ 0 := by
  rw [h.taylorHadamardDet_self k]
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (div_ne_zero ?_ ?_)) ?_
  · exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (h.mult_pos j).ne'
  · exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun j _ ↦ h.root_ne_zero j)
  · exact pow_ne_zero 2 (vandermondeDet_ne_zero_iff.mpr h.injective)

/-- Vanishing of the Taylor Hadamard determinant `taylorHadamardDet P k r` whenever the order `r`
exceeds the number `p` of distinct roots of `P`. -/
theorem HasDistinctRootFactorization.taylorHadamardDet_eq_zero_of_lt {P : ℂ[X]} {p : ℕ}
    {z : Fin p → ℂ} {m : Fin p → ℕ} (h : HasDistinctRootFactorization P z m) (k : ℕ)
    {r : ℕ} (hr : p < r) :
    taylorHadamardDet P k r = 0 := by
  rw [taylorHadamardDet_def, logDerivTaylorCoeff_eq_sum_mul_pow h,
    hankelDet_sum_mul_pow_eq_zero_of_lt _ _ k hr]

/-- Exact quotient identity at `r = p`: for every `k : ℕ`, the ratio
`taylorHadamardDet P k p / taylorHadamardDet P (k + 1) p` equals the product `∏ j, z j` of all
distinct roots of `P`. -/
theorem HasDistinctRootFactorization.taylorHadamardDet_div_succ_self {P : ℂ[X]} {p : ℕ}
    {z : Fin p → ℂ} {m : Fin p → ℕ} (h : HasDistinctRootFactorization P z m) (k : ℕ) :
    taylorHadamardDet P k p / taylorHadamardDet P (k + 1) p = ∏ j : Fin p, z j := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · have hZ_ne : (∏ j : Fin p, z j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ h.root_ne_zero j
    have hmul : taylorHadamardDet P k p =
        taylorHadamardDet P (k + 1) p * ∏ j : Fin p, z j := by
      rw [h.taylorHadamardDet_self k, h.taylorHadamardDet_self (k + 1),
        show k + 1 + 2 * p - 1 = (k + 2 * p - 1) + 1 by omega, pow_succ]
      field_simp [hZ_ne]
      ring
    rw [hmul, mul_div_cancel_left₀ _ (h.taylorHadamardDet_self_ne_zero (k + 1))]

/-- Counterexample showing that on `P(X) = (X - 1)(X - 2)` (`p = 2`, `z = ![1, 2]`, `m = ![1, 1]`),
`taylorHadamardDet P 0 2 = 1 / 8`, whereas including the extra `2!` factor gives `1 / 4`. -/
theorem exists_counterexample_taylorHadamardDet_factorial :
    ∃ (P : ℂ[X]) (z : Fin 2 → ℂ) (m : Fin 2 → ℕ),
      HasDistinctRootFactorization P z m ∧
      taylorHadamardDet P 0 2 = (1 / 8 : ℂ) ∧
      (-1 : ℂ) ^ 2 * (Nat.factorial 2 : ℂ) *
          ((∏ j : Fin 2, (m j : ℂ)) / (∏ j : Fin 2, z j) ^ (0 + 2 * 2 - 1)) *
          vandermondeDet z ^ 2 = (1 / 4 : ℂ) ∧
      taylorHadamardDet P 0 2 ≠
        (-1 : ℂ) ^ 2 * (Nat.factorial 2 : ℂ) *
          ((∏ j : Fin 2, (m j : ℂ)) / (∏ j : Fin 2, z j) ^ (0 + 2 * 2 - 1)) *
          vandermondeDet z ^ 2 := by
  obtain ⟨hfac, hV, hM, hZ⟩ := two_root_fac_witness
  have hdet : taylorHadamardDet ((X - 1) * (X - 2) : ℂ[X]) 0 2 = (1 / 8 : ℂ) := by
    rw [hfac.taylorHadamardDet_self 0, hV, hM, hZ]; norm_num
  have hrhs : (-1 : ℂ) ^ 2 * (Nat.factorial 2 : ℂ) *
      ((∏ j : Fin 2, ((![1, 1] : Fin 2 → ℕ) j : ℂ)) /
        (∏ j : Fin 2, (![1, 2] : Fin 2 → ℂ) j) ^ (0 + 2 * 2 - 1)) *
      vandermondeDet (![1, 2] : Fin 2 → ℂ) ^ 2 = (1 / 4 : ℂ) := by
    rw [hV, hM, hZ]; norm_num [Nat.factorial]
  refine ⟨_, _, _, hfac, hdet, hrhs, ?_⟩
  rw [hdet, hrhs]; norm_num

/-! ### 3. Laurent Hadamard–Vandermonde formulas and top-order exact ratios -/

/-- Exact Cauchy–Binet / Sylvester expansion of the Laurent Hadamard determinant
`laurentHadamardDet P k r` over strictly increasing `r`-tuples `J : Fin r ↪o Fin p` of distinct
roots of `P` (without the extra `r!` factor written in the preprint). -/
theorem HasDistinctRootFactorization.laurentHadamardDet_eq_sum {P : ℂ[X]} {p : ℕ}
    {z : Fin p → ℂ} {m : Fin p → ℕ} (h : HasDistinctRootFactorization P z m) (k r : ℕ) :
    laurentHadamardDet P k r =
      ∑ J : Fin r ↪o Fin p,
        (∏ i : Fin r, (m (J i) : ℂ)) * (∏ i : Fin r, z (J i)) ^ k *
          vandermondeDet (z ∘ J) ^ 2 := by
  have hb : logDerivLaurentCoeff P = fun n ↦ ∑ j : Fin p, (m j : ℂ) * z j ^ n := by
    ext n; exact h.logDerivLaurentCoeff_eq n
  rw [laurentHadamardDet_def, hb, hankelDet_sum_mul_pow]

/-- Top-order (`r = p`) closed form for the Laurent Hadamard determinant
`laurentHadamardDet P k p` in terms of `vandermondeDet z ^ 2` (without the extra `p!` factor
written in the preprint). -/
theorem HasDistinctRootFactorization.laurentHadamardDet_self {P : ℂ[X]} {p : ℕ}
    {z : Fin p → ℂ} {m : Fin p → ℕ} (h : HasDistinctRootFactorization P z m) (k : ℕ) :
    laurentHadamardDet P k p =
      (∏ j : Fin p, (m j : ℂ)) * (∏ j : Fin p, z j) ^ k * vandermondeDet z ^ 2 := by
  have hb : logDerivLaurentCoeff P = fun n ↦ ∑ j : Fin p, (m j : ℂ) * z j ^ n := by
    ext n; exact h.logDerivLaurentCoeff_eq n
  rw [laurentHadamardDet_def, hb, hankelDet_sum_mul_pow_self]

/-- Nonvanishing of the top-order Laurent Hadamard determinant `laurentHadamardDet P k p` at
every index `k : ℕ`. -/
theorem HasDistinctRootFactorization.laurentHadamardDet_self_ne_zero {P : ℂ[X]} {p : ℕ}
    {z : Fin p → ℂ} {m : Fin p → ℕ} (h : HasDistinctRootFactorization P z m) (k : ℕ) :
    laurentHadamardDet P k p ≠ 0 := by
  rw [h.laurentHadamardDet_self k]
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
  · exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (h.mult_pos j).ne'
  · exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun j _ ↦ h.root_ne_zero j)
  · exact pow_ne_zero 2 (vandermondeDet_ne_zero_iff.mpr h.injective)

/-- Vanishing of the Laurent Hadamard determinant `laurentHadamardDet P k r` whenever the order
`r` exceeds the number `p` of distinct roots of `P`. -/
theorem HasDistinctRootFactorization.laurentHadamardDet_eq_zero_of_lt {P : ℂ[X]} {p : ℕ}
    {z : Fin p → ℂ} {m : Fin p → ℕ} (h : HasDistinctRootFactorization P z m) (k : ℕ)
    {r : ℕ} (hr : p < r) :
    laurentHadamardDet P k r = 0 := by
  have hb : logDerivLaurentCoeff P = fun n ↦ ∑ j : Fin p, (m j : ℂ) * z j ^ n := by
    ext n; exact h.logDerivLaurentCoeff_eq n
  rw [laurentHadamardDet_def, hb, hankelDet_sum_mul_pow_eq_zero_of_lt _ _ k hr]

/-- Exact quotient identity at `r = p`: for every `k : ℕ`, the ratio
`laurentHadamardDet P (k + 1) p / laurentHadamardDet P k p` equals the product `∏ j, z j` of all
distinct roots of `P`. -/
theorem HasDistinctRootFactorization.laurentHadamardDet_succ_div_self {P : ℂ[X]} {p : ℕ}
    {z : Fin p → ℂ} {m : Fin p → ℕ} (h : HasDistinctRootFactorization P z m) (k : ℕ) :
    laurentHadamardDet P (k + 1) p / laurentHadamardDet P k p = ∏ j : Fin p, z j := by
  have hmul : laurentHadamardDet P (k + 1) p =
      laurentHadamardDet P k p * ∏ j : Fin p, z j := by
    rw [h.laurentHadamardDet_self (k + 1), h.laurentHadamardDet_self k, pow_succ]; ring
  rw [hmul, mul_div_cancel_left₀ _ (h.laurentHadamardDet_self_ne_zero k)]

/-- Counterexample showing that on `P(X) = (X - 1)(X - 2)` (`p = 2`, `z = ![1, 2]`, `m = ![1, 1]`),
`laurentHadamardDet P 0 2 = 1`, whereas including the extra `2!` factor gives `2`. -/
theorem exists_counterexample_laurentHadamardDet_factorial :
    ∃ (P : ℂ[X]) (z : Fin 2 → ℂ) (m : Fin 2 → ℕ),
      HasDistinctRootFactorization P z m ∧
      laurentHadamardDet P 0 2 = 1 ∧
      (Nat.factorial 2 : ℂ) * (∏ j : Fin 2, (m j : ℂ)) * (∏ j : Fin 2, z j) ^ 0 *
          vandermondeDet z ^ 2 = 2 ∧
      laurentHadamardDet P 0 2 ≠
        (Nat.factorial 2 : ℂ) * (∏ j : Fin 2, (m j : ℂ)) * (∏ j : Fin 2, z j) ^ 0 *
          vandermondeDet z ^ 2 := by
  obtain ⟨hfac, hV, hM, hZ⟩ := two_root_fac_witness
  have hdet : laurentHadamardDet ((X - 1) * (X - 2) : ℂ[X]) 0 2 = 1 := by
    rw [hfac.laurentHadamardDet_self 0, hV, hM, hZ]; norm_num
  have hrhs : (Nat.factorial 2 : ℂ) * (∏ j : Fin 2, ((![1, 1] : Fin 2 → ℕ) j : ℂ)) *
      (∏ j : Fin 2, (![1, 2] : Fin 2 → ℂ) j) ^ 0 *
      vandermondeDet (![1, 2] : Fin 2 → ℂ) ^ 2 = 2 := by
    rw [hV, hM, hZ]; norm_num [Nat.factorial]
  refine ⟨_, _, _, hfac, hdet, hrhs, ?_⟩
  rw [hdet, hrhs]; norm_num

/-! ### 4. Shared perturbation and subdominant-sum bounds -/

/-- Monotonicity spacing inequality for an order embedding `J : Fin r ↪o Fin p`: if `a ≤ b`, then
`J a + (b - a) ≤ J b`. -/
theorem orderEmb_add_le {r p : ℕ} (J : Fin r ↪o Fin p) {a b : Fin r} (hab : a ≤ b) :
    (J a : ℕ) + ((b : ℕ) - (a : ℕ)) ≤ (J b : ℕ) := by
  have haux : ∀ (d : ℕ) (x : Fin r) (hx : (x : ℕ) + d < r),
      (J x : ℕ) + d ≤ (J ⟨(x : ℕ) + d, hx⟩ : ℕ) := by
    intro d
    induction d with
    | zero => intro x hx; simp
    | succ d ih =>
      intro x hx
      have hxd : (x : ℕ) + d < r := by omega
      have hstep := ih x hxd
      have hJlt : (J ⟨(x : ℕ) + d, hxd⟩ : ℕ) < (J ⟨(x : ℕ) + (d + 1), hx⟩ : ℕ) :=
        J.strictMono (Fin.mk_lt_mk.mpr (by omega))
      omega
  have hb_eq : (⟨(a : ℕ) + ((b : ℕ) - (a : ℕ)), by omega⟩ : Fin r) = b :=
    Fin.ext (Nat.add_sub_of_le hab)
  simpa only [hb_eq] using haux ((b : ℕ) - (a : ℕ)) a (by omega)

/-- Quantitative quotient perturbation bound for `u / v` when `u = A * (1 + ∑ d_s ρ_s ^ a)` and
`v = B * (1 + ∑ d_s ρ_s ^ b)` with `{a, b} = {M, M + 1}` and `‖ρ_s‖ ≤ q < 1`. -/
theorem perturbed_ratio_sub_lt {ι : Type*} (S : Finset ι) (d ρ : ι → ℂ)
    {A B L u v : ℂ} {q ε : ℝ} {M a b : ℕ}
    (hB : B ≠ 0) (hL : L ≠ 0) (hAB : A / B = L)
    (hu : u = A * (1 + ∑ s ∈ S, d s * ρ s ^ a)) (hv : v = B * (1 + ∑ s ∈ S, d s * ρ s ^ b))
    (hab : (a = M ∧ b = M + 1) ∨ (a = M + 1 ∧ b = M))
    (hq0 : 0 < q) (hq1 : q < 1) (hρ : ∀ s ∈ S, ‖ρ s‖ ≤ q) (hD_pos : 0 < ∑ s ∈ S, ‖d s‖)
    (hthresh : q ^ b * (∑ s ∈ S, ‖d s‖) < ε) (hε : ε < 1 / 2) :
    v ≠ 0 ∧ ‖u / v - L‖ < (‖L‖ * 2 * (∑ s ∈ S, ‖d s‖) * (1 + 2 * ε)) * q ^ M := by
  set D : ℝ := ∑ s ∈ S, ‖d s‖
  have hε_pos : 0 < ε := lt_of_le_of_lt (by positivity) hthresh
  have hden_ub : ‖∑ s ∈ S, d s * ρ s ^ b‖ ≤ q ^ b * D := by
    calc
      ‖∑ s ∈ S, d s * ρ s ^ b‖ ≤ ∑ s ∈ S, ‖d s‖ * ‖ρ s‖ ^ b :=
        (norm_sum_le S _).trans_eq (by simp_rw [norm_mul, norm_pow])
      _ ≤ ∑ s ∈ S, ‖d s‖ * q ^ b := Finset.sum_le_sum fun s hs ↦
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hρ s hs) b) (norm_nonneg _)
      _ = q ^ b * D := by rw [← Finset.sum_mul, mul_comm]
  have h1x : 1 - ‖∑ s ∈ S, d s * ρ s ^ b‖ ≤ ‖1 + ∑ s ∈ S, d s * ρ s ^ b‖ := by
    have htri := norm_sub_le (1 + ∑ s ∈ S, d s * ρ s ^ b) (∑ s ∈ S, d s * ρ s ^ b)
    rw [add_sub_cancel_right, norm_one] at htri; linarith
  have hden_lb : 1 - q ^ b * D ≤ ‖1 + ∑ s ∈ S, d s * ρ s ^ b‖ := by linarith
  have hden_pos : 0 < 1 - q ^ b * D := by linarith
  have h1sum_pos : 0 < ‖1 + ∑ s ∈ S, d s * ρ s ^ b‖ := lt_of_lt_of_le hden_pos hden_lb
  have h1sum_ne : 1 + ∑ s ∈ S, d s * ρ s ^ b ≠ 0 := norm_pos_iff.mp h1sum_pos
  refine ⟨by rw [hv]; exact mul_ne_zero hB h1sum_ne, ?_⟩
  have hdiff_eq : u / v - L =
      L * ((∑ s ∈ S, d s * (ρ s ^ a - ρ s ^ b)) / (1 + ∑ s ∈ S, d s * ρ s ^ b)) := by
    have hsub : ∑ s ∈ S, d s * (ρ s ^ a - ρ s ^ b) =
        (∑ s ∈ S, d s * ρ s ^ a) - (∑ s ∈ S, d s * ρ s ^ b) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hu, hv, ← hAB, hsub]; field_simp [hB, h1sum_ne]; ring
  have hpow_diff : ∀ s ∈ S, ‖ρ s ^ a - ρ s ^ b‖ ≤ 2 * q ^ M := by
    intro s hs
    have hρq : ‖ρ s‖ ≤ q := hρ s hs
    have hM : ‖ρ s‖ ^ M ≤ q ^ M := pow_le_pow_left₀ (norm_nonneg _) hρq M
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h2 : ‖1 - ρ s‖ ≤ 2 := by
        have htri := norm_sub_le (1 : ℂ) (ρ s); rw [norm_one] at htri; linarith [hρq.trans hq1.le]
      rw [show ρ s ^ a - ρ s ^ (a + 1) = ρ s ^ a * (1 - ρ s) by rw [pow_succ]; ring,
        norm_mul, norm_pow, mul_comm (2 : ℝ)]
      exact mul_le_mul hM h2 (norm_nonneg _) (by positivity)
    · have h2 : ‖ρ s - 1‖ ≤ 2 := by
        have htri := norm_sub_le (ρ s) (1 : ℂ); rw [norm_one] at htri; linarith [hρq.trans hq1.le]
      rw [show ρ s ^ (b + 1) - ρ s ^ b = ρ s ^ b * (ρ s - 1) by rw [pow_succ]; ring,
        norm_mul, norm_pow, mul_comm (2 : ℝ)]
      exact mul_le_mul hM h2 (norm_nonneg _) (by positivity)
  have hnum_ub : ‖∑ s ∈ S, d s * (ρ s ^ a - ρ s ^ b)‖ ≤ 2 * D * q ^ M := by
    calc
      ‖∑ s ∈ S, d s * (ρ s ^ a - ρ s ^ b)‖ ≤ ∑ s ∈ S, ‖d s‖ * ‖ρ s ^ a - ρ s ^ b‖ :=
        (norm_sum_le S _).trans_eq (by simp_rw [norm_mul])
      _ ≤ ∑ s ∈ S, ‖d s‖ * (2 * q ^ M) := Finset.sum_le_sum fun s hs ↦
          mul_le_mul_of_nonneg_left (hpow_diff s hs) (norm_nonneg _)
      _ = 2 * D * q ^ M := by rw [← Finset.sum_mul]; ring
  have hquot_le : ‖∑ s ∈ S, d s * (ρ s ^ a - ρ s ^ b)‖ / ‖1 + ∑ s ∈ S, d s * ρ s ^ b‖ ≤
      (2 * D * q ^ M) / (1 - q ^ b * D) :=
    (div_le_div_of_nonneg_right hnum_ub h1sum_pos.le).trans
      (div_le_div_of_nonneg_left (by positivity) hden_pos hden_lb)
  have hrec_lt : (2 * D * q ^ M) / (1 - q ^ b * D) < 2 * D * (1 + 2 * ε) * q ^ M := by
    rw [div_lt_iff₀ hden_pos]
    have h1 : 1 < (1 - ε) * (1 + 2 * ε) := by nlinarith
    have h2 : (1 - ε) * (1 + 2 * ε) < (1 - q ^ b * D) * (1 + 2 * ε) :=
      mul_lt_mul_of_pos_right (by linarith) (by linarith)
    have : 0 < 2 * D * q ^ M := by positivity
    nlinarith
  rw [hdiff_eq, norm_mul, norm_div]
  exact (mul_lt_mul_of_pos_left (lt_of_le_of_lt hquot_le hrec_lt) (norm_pos_iff.mpr hL)).trans_eq
    (by ring)

/-- Upgrade an explicit threshold ratio bound into eventual geometric convergence and
`HasRatioTendsto u v L` along `atTop`. -/
theorem eventually_and_hasRatioTendsto_of_threshold {u v : ℕ → ℂ} {L : ℂ} {q D : ℝ}
    (s c : ℕ) (hL : L ≠ 0) (hq0 : 0 < q) (hq1 : q < 1) (hD : 0 < D)
    (hbound : ∀ (k : ℕ) (ε : ℝ), q ^ (k + s) * D < ε → ε < 1 / 2 →
      v k ≠ 0 ∧ ‖u k / v k - L‖ < (‖L‖ * 2 * D * (1 + 2 * ε)) * q ^ (k + c)) :
    (∃ C > 0, ∀ᶠ k in atTop, v k ≠ 0 ∧ ‖u k / v k - L‖ < C * q ^ (k + c)) ∧
      HasRatioTendsto u v L := by
  have hpow0 := tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1
  have hmul : ∀ a : ℝ, Tendsto (fun k : ℕ ↦ a * q ^ k) atTop (𝓝 0) := fun a ↦ by
    simpa using tendsto_const_nhds.mul hpow0
  have hev_thresh : ∀ᶠ k in atTop, q ^ (k + s) * D < (1 / 4 : ℝ) := by
    have hrew : (fun k : ℕ ↦ q ^ (k + s) * D) = fun k : ℕ ↦ (q ^ s * D) * q ^ k := by
      ext k; rw [pow_add]; ring
    exact (hrew ▸ hmul (q ^ s * D)).eventually (gt_mem_nhds (by norm_num))
  let C : ℝ := ‖L‖ * 2 * D * (1 + 2 * (1 / 4 : ℝ))
  have hC_pos : 0 < C := by have : 0 < ‖L‖ := norm_pos_iff.mpr hL; positivity
  have hev : ∀ᶠ k in atTop, v k ≠ 0 ∧ ‖u k / v k - L‖ < C * q ^ (k + c) :=
    hev_thresh.mono fun k hk ↦ hbound k (1 / 4) hk (by norm_num)
  refine ⟨⟨C, hC_pos, hev⟩, ?_⟩
  rw [hasRatioTendsto_iff]
  refine ⟨hev.mono fun _ hk ↦ hk.1, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hrew : (fun k : ℕ ↦ C * q ^ (k + c)) = fun k : ℕ ↦ (C * q ^ c) * q ^ k := by
    ext k; rw [pow_add]; ring
  exact squeeze_zero_norm' (hev.mono fun _ hk ↦ by
    simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hk.2.le) (hrew ▸ hmul (C * q ^ c))

/-- When all roots `z j` have zero imaginary part, each subdominant ratio term equals its
nonnegative real modulus cast back to `ℂ`. -/
theorem subdominantTerm_eq_norm_of_im_eq_zero {p r : ℕ} (z : Fin p → ℂ) (m : Fin p → ℕ)
    (hz : ∀ j : Fin p, (z j).im = 0) (J₀ J : Fin r ↪o Fin p) :
    (((∏ i : Fin r, (m (J i) : ℂ)) / (∏ i : Fin r, (m (J₀ i) : ℂ))) *
        (vandermondeDet (z ∘ J) / vandermondeDet (z ∘ J₀)) ^ 2) =
      (‖((∏ i : Fin r, (m (J i) : ℂ)) / (∏ i : Fin r, (m (J₀ i) : ℂ))) *
          (vandermondeDet (z ∘ J) / vandermondeDet (z ∘ J₀)) ^ 2‖ : ℂ) := by
  let x : Fin p → ℝ := fun j ↦ (z j).re
  have hzx : ∀ j : Fin p, z j = ((x j : ℝ) : ℂ) := fun j ↦
    Complex.ext (by simp [x]) (by simp [hz j])
  have hvand : ∀ K : Fin r ↪o Fin p,
      vandermondeDet (z ∘ K) = ((vandermondeDet (x ∘ K) : ℝ) : ℂ) := fun K ↦ by
    rw [vandermondeDet_eq_prod, vandermondeDet_eq_prod]
    simp only [Complex.ofReal_prod, Complex.ofReal_sub, Function.comp_apply, ← hzx]
  let u : ℝ := (∏ i : Fin r, (m (J i) : ℝ)) / (∏ i : Fin r, (m (J₀ i) : ℝ))
  let v : ℝ := vandermondeDet (x ∘ J) / vandermondeDet (x ∘ J₀)
  have hcast :
      (((∏ i : Fin r, (m (J i) : ℂ)) / (∏ i : Fin r, (m (J₀ i) : ℂ))) *
          (vandermondeDet (z ∘ J) / vandermondeDet (z ∘ J₀)) ^ 2) =
        ((u * v ^ 2 : ℝ) : ℂ) := by
    rw [hvand J, hvand J₀]; dsimp [u, v]; push_cast; rfl
  rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- For `r = 1`, the sum of subdominant ratio terms over `J ≠ J₀` equals its modulus sum and
simplifies to `∑ j ≠ J₀ 0, (m j : ℝ) / (m (J₀ 0) : ℝ)`. -/
theorem subdominantSum_one_eq_erase {p : ℕ} (z : Fin p → ℂ) (m : Fin p → ℕ)
    (J₀ : Fin 1 ↪o Fin p) [DecidablePred fun J : Fin 1 ↪o Fin p ↦ J ≠ J₀] :
    (∑ J : Fin 1 ↪o Fin p with J ≠ J₀,
        (((∏ i : Fin 1, (m (J i) : ℂ)) / (∏ i : Fin 1, (m (J₀ i) : ℂ))) *
          (vandermondeDet (z ∘ J) / vandermondeDet (z ∘ J₀)) ^ 2) =
      ∑ J : Fin 1 ↪o Fin p with J ≠ J₀,
        (‖((∏ i : Fin 1, (m (J i) : ℂ)) / (∏ i : Fin 1, (m (J₀ i) : ℂ))) *
          (vandermondeDet (z ∘ J) / vandermondeDet (z ∘ J₀)) ^ 2‖ : ℂ)) ∧
    (∑ J : Fin 1 ↪o Fin p with J ≠ J₀,
        ‖((∏ i : Fin 1, (m (J i) : ℂ)) / (∏ i : Fin 1, (m (J₀ i) : ℂ))) *
          (vandermondeDet (z ∘ J) / vandermondeDet (z ∘ J₀)) ^ 2‖ =
      ∑ j ∈ (Finset.univ : Finset (Fin p)).erase (J₀ 0), (m j : ℝ) / (m (J₀ 0) : ℝ)) := by
  classical
  have hterm : ∀ J : Fin 1 ↪o Fin p,
      (((∏ i : Fin 1, (m (J i) : ℂ)) / (∏ i : Fin 1, (m (J₀ i) : ℂ))) *
          (vandermondeDet (z ∘ J) / vandermondeDet (z ∘ J₀)) ^ 2) =
        (((m (J 0) : ℝ) / (m (J₀ 0) : ℝ) : ℝ) : ℂ) := fun J ↦ by
    rw [Fin.prod_univ_one, Fin.prod_univ_one, vandermondeDet_one, vandermondeDet_one]
    push_cast; simp
  have hnorm : ∀ J : Fin 1 ↪o Fin p,
      ‖((∏ i : Fin 1, (m (J i) : ℂ)) / (∏ i : Fin 1, (m (J₀ i) : ℂ))) *
          (vandermondeDet (z ∘ J) / vandermondeDet (z ∘ J₀)) ^ 2‖ =
        (m (J 0) : ℝ) / (m (J₀ 0) : ℝ) := fun J ↦ by
    rw [hterm J, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine ⟨?_, ?_⟩
  · refine Finset.sum_congr rfl fun J _ ↦ ?_
    exact (hterm J).trans (congrArg ((↑) : ℝ → ℂ) (hnorm J).symm)
  · simp_rw [hnorm]
    refine Finset.sum_bij (fun J _ ↦ J 0) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro J hJ
      refine Finset.mem_erase.mpr ⟨fun h0 ↦ ?_, Finset.mem_univ _⟩
      exact (Finset.mem_filter.mp hJ).2 ((orderEmbFinOneEquiv p).injective h0)
    · intro _ _ _ _ h0
      exact (orderEmbFinOneEquiv p).injective h0
    · intro j hj
      refine ⟨(orderEmbFinOneEquiv p).symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      intro heq
      exact (Finset.mem_erase.mp hj).1 (congrArg (fun E : Fin 1 ↪o Fin p ↦ E 0) heq)

/-- Bound on the single-root multiplicity ratio sum `∑ j ≠ j₀, m j / m j₀ ≤ P.natDegree - 1`. -/
theorem sum_erase_mult_div_le_natDegree_sub_one {P : ℂ[X]} {p : ℕ} {z : Fin p → ℂ}
    {m : Fin p → ℕ} (h : HasDistinctRootFactorization P z m) (j₀ : Fin p) :
    ∑ j ∈ (Finset.univ : Finset (Fin p)).erase j₀, (m j : ℝ) / (m j₀ : ℝ) ≤
      (P.natDegree : ℝ) - 1 := by
  classical
  have hm0_ge : (1 : ℝ) ≤ (m j₀ : ℝ) := by exact_mod_cast h.mult_pos j₀
  have hdeg : (P.natDegree : ℝ) =
      (m j₀ : ℝ) + ∑ j ∈ (Finset.univ : Finset (Fin p)).erase j₀, (m j : ℝ) := by
    rw [h.natDegree_eq_sum, Nat.cast_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
  have hsum_nn : 0 ≤ ∑ j ∈ (Finset.univ : Finset (Fin p)).erase j₀, (m j : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  rw [← Finset.sum_div]
  calc
    (∑ j ∈ (Finset.univ : Finset (Fin p)).erase j₀, (m j : ℝ)) / (m j₀ : ℝ)
        ≤ (∑ j ∈ (Finset.univ : Finset (Fin p)).erase j₀, (m j : ℝ)) / 1 :=
          div_le_div_of_nonneg_left hsum_nn zero_lt_one hm0_ge
    _ = (P.natDegree : ℝ) - (m j₀ : ℝ) := by linarith
    _ ≤ (P.natDegree : ℝ) - 1 := by linarith

/-- Specialize an `ε`-parameterized ratio bound with subdominant constant `D ≤ degSubOne` to the
explicit degree-dependent constant `‖L‖ * 4 * degSubOne` under `q ^ s * degSubOne < 1 / 2`. -/
theorem singleRoot_ratio_sub_lt {u v : ℕ → ℂ} {L : ℂ} {q D degSubOne : ℝ}
    {s c : ℕ} (hq0 : 0 ≤ q) (hD_nn : 0 ≤ D) (hD_le : D ≤ degSubOne)
    (hthresh : q ^ s * degSubOne < 1 / 2)
    (hstep : ∀ ε : ℝ, q ^ s * D < ε → ε < 1 / 2 →
      v c ≠ 0 ∧ ‖u c / v c - L‖ < (‖L‖ * 2 * D * (1 + 2 * ε)) * q ^ c) :
    v c ≠ 0 ∧ ‖u c / v c - L‖ < (‖L‖ * 4 * degSubOne) * q ^ c := by
  let ε : ℝ := (q ^ s * degSubOne + 1 / 2) / 2
  have hε_lt : ε < 1 / 2 := by dsimp [ε]; linarith
  have hthresh_D : q ^ s * D < ε :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hD_le (pow_nonneg hq0 _)) (by dsimp [ε]; linarith)
  have hthm := hstep ε hthresh_D hε_lt
  refine ⟨hthm.1, lt_of_lt_of_le hthm.2 ?_⟩
  have h12ε : 1 + 2 * ε ≤ 2 := by linarith
  have hconst_le : ‖L‖ * 2 * D * (1 + 2 * ε) ≤ ‖L‖ * 4 * degSubOne := by
    have hnn : 0 ≤ ‖L‖ * 2 * D := by positivity
    nlinarith [norm_nonneg L]
  exact mul_le_mul_of_nonneg_right hconst_le (pow_nonneg hq0 _)

/-- Strict positivity of the norm of each individual subdominant ratio term for a distinct
nonzero root factorization. -/
theorem subdominantTerm_norm_pos_of_ne {P : ℂ[X]} {p r : ℕ}
    {z : Fin p → ℂ} {m : Fin p → ℕ} (h : HasDistinctRootFactorization P z m)
    (J₀ J₁ : Fin r ↪o Fin p) :
    0 < ‖((∏ i : Fin r, (m (J₁ i) : ℂ)) / (∏ i : Fin r, (m (J₀ i) : ℂ))) *
        (vandermondeDet (z ∘ J₁) / vandermondeDet (z ∘ J₀)) ^ 2‖ := by
  rw [norm_pos_iff]
  refine mul_ne_zero (div_ne_zero ?_ ?_) (pow_ne_zero 2 (div_ne_zero ?_ ?_))
  · exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (h.mult_pos (J₁ i)).ne'
  · exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (h.mult_pos (J₀ i)).ne'
  · exact vandermondeDet_ne_zero_iff.mpr (h.injective.comp J₁.injective)
  · exact vandermondeDet_ne_zero_iff.mpr (h.injective.comp J₀.injective)

end Papers.arxiv_2303_13142
