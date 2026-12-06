module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashwin K Seshadri, "Convergent estimators
   of variance of a spatial mean in the presence of missing observations", arXiv:2304.04249 (v1),
   https://arxiv.org/abs/2304.04249v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04249.UniformStirling

/-!
# Exact Low-Order Uniform-Weight Moments and Multi-Site Witnesses

Formalization of Section 3 (Table 2 and Eqs. (22)–(24)) of Ashwin K
Seshadri, *"Convergent estimators of variance of a spatial mean in the presence of missing
observations"* (`arXiv:2304.04249v1`), together with explicit Bernoulli product-space witnesses and
a standing-assumption-compliant counterexample to the unmerged expectation-factoring steps in
Section 3.1.

## Main declarations

- **Table 2 low-order moments under uniform weights**:
  `integral_uniform_weightedDenominator`, `integral_uniform_weightedDenominator_sq`,
  `integral_uniform_weightedDenominator_pow_three`,
  `integral_uniform_weightedDenominator_pow_four`, `integral_uniform_weightedNumerator`,
  `integral_uniform_weightedNumerator_mul_weightedDenominator`,
  `integral_uniform_weightedNumerator_mul_weightedDenominator_sq`,
  `integral_uniform_weightedNumerator_mul_weightedDenominator_pow_three`,
  `integral_uniform_weightedNumerator_sq`,
  `integral_uniform_weightedNumerator_sq_mul_weightedDenominator`,
  `integral_uniform_weightedNumerator_sq_mul_weightedDenominator_triple_sum`, and
  `integral_uniform_weightedNumerator_sq_mul_weightedDenominator_sq`.
- **Counterexamples and multi-site witnesses**:
  `literal_eq_p25_p26_p29_p30_counterexample` and `uniform_stirling_four_site_witness`.

## Source correspondence

- `manuscript_arXiv.tex` (`arXiv:2304.04249v1`, lines 398–457):
  Section 3 (Eqs. (22)–(24) and Table 2). General Stirling moment formulas and
  Tables 3–7 (Section 3.1, lines 461–937) live in `Papers.arxiv_2304_04249.UniformStirling`.

## Formalization Notes

- Equations (30)–(31) (lines 604–609) and
  Equations (34)–(35) (lines 704–711) in `arXiv:2304.04249v1` pull $\mathbf{E} s_i$
  (resp. $\mathbf{E} s_i^2$ and $\mathbf{E} s_i \mathbf{E} s_j$) outside
  $\mathbf{E}[s_1^{l_1} \cdots s_N^{l_N} s_i]$ (resp.
  $\mathbf{E}[s_1^{l_1} \cdots s_N^{l_N} s_i^2]$ and
  $\mathbf{E}[s_1^{l_1} \cdots s_N^{l_N} s_i s_j]$), undercounting when $l \ge 1$. On the
  homogeneous Bernoulli product space over `Fin 2` with $\alpha = 1/2$, $r_i \equiv 1$, and
  $l = 1$, `literal_eq_p25_p26_p29_p30_counterexample` proves $\mathbf{E}[R S] = 3/8 \ne 1/4$
  and $\mathbf{E}[R^2 S] = 5/16 \ne 3/16$.
-/

public section

namespace Papers.arxiv_2304_04249

open MeasureTheory ProbabilityTheory
open scoped ENNReal Finset unitInterval

section Helpers

private lemma descFactorial_cast_eq_prod (n k : ℕ) :
    (n.descFactorial k : ℝ) = ∏ j ∈ Finset.range k, ((n : ℝ) - j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Finset.prod_range_succ, Nat.cast_mul, ih]
    by_cases hkn : k ≤ n
    · rw [Nat.cast_sub hkn]; ring
    · have hlt : n < k := Nat.lt_of_not_le hkn
      rw [Nat.sub_eq_zero_of_le hlt.le,
        Finset.prod_eq_zero (Finset.mem_range.mpr hlt) (sub_self _)]; simp

private lemma descFactorial_one_cast (n : ℕ) : (n.descFactorial 1 : ℝ) = (n : ℝ) := by simp

private lemma descFactorial_two_cast (n : ℕ) :
    (n.descFactorial 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
  rw [descFactorial_cast_eq_prod, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_zero]; norm_num

private lemma descFactorial_three_cast (n : ℕ) :
    (n.descFactorial 3 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
  rw [descFactorial_cast_eq_prod, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_succ, Finset.prod_range_zero]; norm_num

private lemma descFactorial_four_cast (n : ℕ) :
    (n.descFactorial 4 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) := by
  rw [descFactorial_cast_eq_prod, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero]; norm_num

private lemma sum_split_diag_offDiag {α : Type*} (u : Finset α) (f : α → α → ℝ) :
    ∑ i ∈ u, ∑ j ∈ u, f i j = (∑ i ∈ u, f i i) + ∑ p ∈ u.offDiag, f p.1 p.2 := by
  classical
  rw [← Finset.sum_product' u u f, ← Finset.diag_union_offDiag,
    Finset.sum_union (Finset.disjoint_diag_offDiag u), Finset.diag, Finset.sum_map]; rfl

private lemma offDiag_eq_empty_of_card_lt_two {ι : Type*} [Fintype ι] (h : Fintype.card ι < 2) :
    (Finset.univ : Finset ι).offDiag = ∅ := by
  have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  ext p; simp only [Finset.mem_offDiag, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  exact fun hne ↦ hne (Subsingleton.elim p.1 p.2)

end Helpers

/-! ### Exact low-order uniform-weight moments -/

section UniformMomentTables

variable {ι Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω] {μ : Measure Ω}
variable [IsProbabilityMeasure μ] {α : ℝ} {s r : ι → Ω → ℝ}

private lemma sum_Icc_min_expand {f : ℕ → ℝ} (a k N : ℕ) (hf0 : ∀ m, N < m → f m = 0) :
    ∑ m ∈ Finset.Icc a (min k N), f m = ∑ m ∈ Finset.Icc a k, f m :=
  Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_left _ _)) fun m hm hnot ↦ by
    rw [Finset.mem_Icc] at hm hnot; push Not at hnot
    exact hf0 m (by have : min k N < m := hnot hm.1; omega)

/-- Exact formula $\mathbf{E}[S] = \alpha$ under uniform weights. -/
theorem integral_uniform_weightedDenominator (hs : ∀ i, IsBernoulliIndicator μ α (s i)) :
    ∫ ω, weightedDenominator (uniformWeight ι) s ω ∂μ = α :=
  integral_weightedDenominator_eq_alpha (sum_uniformWeight ι) hs

/-- Exact formula $\mathbf{E}[S^2] = \alpha \frac{1}{N} + \alpha^2 \frac{N - 1}{N}$ under uniform
weights, with the intermediate diagonal/off-diagonal sum decomposition. -/
theorem integral_uniform_weightedDenominator_sq (hs_indep : iIndepFun s μ)
    (hs : ∀ i, IsBernoulliIndicator μ α (s i)) :
    ∫ ω, weightedDenominator (uniformWeight ι) s ω ^ 2 ∂μ =
      α * (∑ _i : ι, (1 / (Fintype.card ι : ℝ) ^ 2)) +
        α ^ 2 * (∑ _p ∈ (Finset.univ : Finset ι).offDiag, (1 / (Fintype.card ι : ℝ) ^ 2)) ∧
      ∫ ω, weightedDenominator (uniformWeight ι) s ω ^ 2 ∂μ =
        α * (1 / (Fintype.card ι : ℝ)) +
          α ^ 2 * (((Fintype.card ι : ℝ) - 1) / (Fintype.card ι : ℝ)) := by
  have hN0 : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hmain : ∫ ω, weightedDenominator (uniformWeight ι) s ω ^ 2 ∂μ =
      α * (1 / (Fintype.card ι : ℝ)) +
        α ^ 2 * (((Fintype.card ι : ℝ) - 1) / (Fintype.card ι : ℝ)) := by
    rw [integral_uniform_weightedDenominator_pow_eq_stirling_descFactorial hs_indep hs
        (by norm_num),
      sum_Icc_min_expand 1 2 (Fintype.card ι) fun m hm ↦ by simp [Nat.descFactorial_of_lt hm],
      show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by norm_num)]
    have hS := stirlingSecond_table_seven
    simp only [hS.2.1.1, hS.2.1.2.1, descFactorial_one_cast, descFactorial_two_cast]
    field_simp [hN0]; ring
  refine ⟨?_, hmain⟩
  rw [hmain, Finset.sum_const, Finset.card_univ, Finset.sum_const, Finset.offDiag_card,
    Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]
  field_simp [hN0]

/-- Exact formula $\mathbf{E}[S^3] = \alpha \frac{1}{N^2} + 3 \alpha^2 \frac{N - 1}{N^2} +
\alpha^3 \frac{(N - 1)(N - 2)}{N^2}$ under uniform weights. -/
theorem integral_uniform_weightedDenominator_pow_three (hs_indep : iIndepFun s μ)
    (hs : ∀ i, IsBernoulliIndicator μ α (s i)) :
    ∫ ω, weightedDenominator (uniformWeight ι) s ω ^ 3 ∂μ =
      α * (1 / (Fintype.card ι : ℝ) ^ 2) +
        3 * α ^ 2 * (((Fintype.card ι : ℝ) - 1) / (Fintype.card ι : ℝ) ^ 2) +
        α ^ 3 * ((((Fintype.card ι : ℝ) - 1) * ((Fintype.card ι : ℝ) - 2)) /
          (Fintype.card ι : ℝ) ^ 2) := by
  have hN0 : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [integral_uniform_weightedDenominator_pow_eq_stirling_descFactorial hs_indep hs (by norm_num),
    sum_Icc_min_expand 1 3 (Fintype.card ι) fun m hm ↦ by simp [Nat.descFactorial_of_lt hm],
    show Finset.Icc 1 3 = {1, 2, 3} by decide, Finset.sum_insert (by norm_num),
    Finset.sum_pair (by norm_num)]
  have hS := stirlingSecond_table_seven
  simp only [hS.2.2.1.1, hS.2.2.1.2.1, hS.2.2.1.2.2.1, descFactorial_one_cast,
    descFactorial_two_cast, descFactorial_three_cast]; field_simp [hN0]; ring

/-- Exact formula $\mathbf{E}[S^4] = \alpha \frac{1}{N^3} + 7 \alpha^2 \frac{N - 1}{N^3} +
6 \alpha^3 \frac{(N - 1)(N - 2)}{N^3} + \alpha^4 \frac{(N - 1)(N - 2)(N - 3)}{N^3}$ under
uniform weights. -/
theorem integral_uniform_weightedDenominator_pow_four (hs_indep : iIndepFun s μ)
    (hs : ∀ i, IsBernoulliIndicator μ α (s i)) :
    ∫ ω, weightedDenominator (uniformWeight ι) s ω ^ 4 ∂μ =
      α * (1 / (Fintype.card ι : ℝ) ^ 3) +
        7 * α ^ 2 * (((Fintype.card ι : ℝ) - 1) / (Fintype.card ι : ℝ) ^ 3) +
        6 * α ^ 3 * ((((Fintype.card ι : ℝ) - 1) * ((Fintype.card ι : ℝ) - 2)) /
          (Fintype.card ι : ℝ) ^ 3) +
        α ^ 4 * ((((Fintype.card ι : ℝ) - 1) * ((Fintype.card ι : ℝ) - 2) *
          ((Fintype.card ι : ℝ) - 3)) / (Fintype.card ι : ℝ) ^ 3) := by
  have hN0 : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [integral_uniform_weightedDenominator_pow_eq_stirling_descFactorial hs_indep hs (by norm_num),
    sum_Icc_min_expand 1 4 (Fintype.card ι) fun m hm ↦ by simp [Nat.descFactorial_of_lt hm],
    show Finset.Icc 1 4 = {1, 2, 3, 4} by decide, Finset.sum_insert (by norm_num),
    Finset.sum_insert (by norm_num), Finset.sum_pair (by norm_num)]
  have hS := stirlingSecond_table_seven
  simp only [hS.2.2.2.1, hS.2.2.2.2.1, hS.2.2.2.2.2.1, hS.2.2.2.2.2.2, descFactorial_one_cast,
    descFactorial_two_cast, descFactorial_three_cast, descFactorial_four_cast]
  field_simp [hN0]; ring

/-- Exact formula $\mathbf{E}[R] = \alpha \frac{1}{N} \sum_i \mathbf{E}[r_i]$ under uniform
weights. -/
theorem integral_uniform_weightedNumerator (hs_indep : iIndepFun s μ)
    (hs : ∀ i, IsBernoulliIndicator μ α (s i)) (hr : ∀ i, Integrable (r i) μ)
    (hrs : IndepFun (fun ω i ↦ r i ω) (fun ω i ↦ s i ω) μ) :
    ∫ ω, weightedNumerator (uniformWeight ι) s r ω ∂μ =
      α * (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, ∫ ω, r i ω ∂μ := by
  have h := integral_uniform_weightedNumerator_mul_pow_eq_mean_mul hs_indep hs hr hrs 0
  simp only [pow_zero, mul_one, zero_add, pow_one] at h
  rw [h, integral_uniform_weightedDenominator hs]; ring

/-- Exact formula $\mathbf{E}[R S] = \bigl(\alpha \frac{1}{N^2} + \alpha^2 \frac{N - 1}{N^2}\bigr)
\sum_i \mathbf{E}[r_i]$ under uniform weights. -/
theorem integral_uniform_weightedNumerator_mul_weightedDenominator (hs_indep : iIndepFun s μ)
    (hs : ∀ i, IsBernoulliIndicator μ α (s i)) (hr : ∀ i, Integrable (r i) μ)
    (hrs : IndepFun (fun ω i ↦ r i ω) (fun ω i ↦ s i ω) μ) :
    ∫ ω, weightedNumerator (uniformWeight ι) s r ω *
        weightedDenominator (uniformWeight ι) s ω ∂μ =
      (α * (1 / (Fintype.card ι : ℝ) ^ 2) +
        α ^ 2 * (((Fintype.card ι : ℝ) - 1) / (Fintype.card ι : ℝ) ^ 2)) *
        ∑ i : ι, ∫ ω, r i ω ∂μ := by
  have h := integral_uniform_weightedNumerator_mul_pow_eq_mean_mul hs_indep hs hr hrs 1
  simp only [pow_one] at h; rw [h, (integral_uniform_weightedDenominator_sq hs_indep hs).2]
  field_simp [Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := ι))]

/-- Exact formula $\mathbf{E}[R S^2] = \bigl(\alpha \frac{1}{N^3} + 3 \alpha^2 \frac{N - 1}{N^3} +
\alpha^3 \frac{(N - 1)(N - 2)}{N^3}\bigr) \sum_i \mathbf{E}[r_i]$ under uniform weights. -/
theorem integral_uniform_weightedNumerator_mul_weightedDenominator_sq (hs_indep : iIndepFun s μ)
    (hs : ∀ i, IsBernoulliIndicator μ α (s i)) (hr : ∀ i, Integrable (r i) μ)
    (hrs : IndepFun (fun ω i ↦ r i ω) (fun ω i ↦ s i ω) μ) :
    ∫ ω, weightedNumerator (uniformWeight ι) s r ω *
        weightedDenominator (uniformWeight ι) s ω ^ 2 ∂μ =
      (α * (1 / (Fintype.card ι : ℝ) ^ 3) +
        3 * α ^ 2 * (((Fintype.card ι : ℝ) - 1) / (Fintype.card ι : ℝ) ^ 3) +
        α ^ 3 * ((((Fintype.card ι : ℝ) - 1) * ((Fintype.card ι : ℝ) - 2)) /
          (Fintype.card ι : ℝ) ^ 3)) * ∑ i : ι, ∫ ω, r i ω ∂μ := by
  rw [integral_uniform_weightedNumerator_mul_pow_eq_mean_mul hs_indep hs hr hrs 2,
    integral_uniform_weightedDenominator_pow_three hs_indep hs]
  field_simp [Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := ι))]

/-- Exact formula for $\mathbf{E}[R S^3]$ under uniform weights. -/
theorem integral_uniform_weightedNumerator_mul_weightedDenominator_pow_three
    (hs_indep : iIndepFun s μ) (hs : ∀ i, IsBernoulliIndicator μ α (s i))
    (hr : ∀ i, Integrable (r i) μ) (hrs : IndepFun (fun ω i ↦ r i ω) (fun ω i ↦ s i ω) μ) :
    ∫ ω, weightedNumerator (uniformWeight ι) s r ω *
        weightedDenominator (uniformWeight ι) s ω ^ 3 ∂μ =
      (α * (1 / (Fintype.card ι : ℝ) ^ 4) +
        7 * α ^ 2 * (((Fintype.card ι : ℝ) - 1) / (Fintype.card ι : ℝ) ^ 4) +
        6 * α ^ 3 * ((((Fintype.card ι : ℝ) - 1) * ((Fintype.card ι : ℝ) - 2)) /
          (Fintype.card ι : ℝ) ^ 4) +
        α ^ 4 * ((((Fintype.card ι : ℝ) - 1) * ((Fintype.card ι : ℝ) - 2) *
          ((Fintype.card ι : ℝ) - 3)) / (Fintype.card ι : ℝ) ^ 4)) *
        ∑ i : ι, ∫ ω, r i ω ∂μ := by
  rw [integral_uniform_weightedNumerator_mul_pow_eq_mean_mul hs_indep hs hr hrs 3,
    integral_uniform_weightedDenominator_pow_four hs_indep hs]
  field_simp [Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := ι))]

/-- Exact formula $\mathbf{E}[R^2] = \frac{\alpha}{N^2} \sum_i \mathbf{E}[r_i^2] +
\frac{\alpha^2}{N^2} \sum_{i \ne j} \mathbf{E}[r_i r_j]$ under uniform weights. -/
theorem integral_uniform_weightedNumerator_sq (hs_indep : iIndepFun s μ)
    (hs : ∀ i, IsBernoulliIndicator μ α (s i)) (hr : ∀ i, MemLp (r i) 2 μ)
    (hrs : IndepFun (fun ω i ↦ r i ω) (fun ω i ↦ s i ω) μ) :
    ∫ ω, weightedNumerator (uniformWeight ι) s r ω ^ 2 ∂μ =
      α * (1 / (Fintype.card ι : ℝ) ^ 2) * (∑ i : ι, ∫ ω, r i ω ^ 2 ∂μ) +
        α ^ 2 * (1 / (Fintype.card ι : ℝ) ^ 2) *
          (∑ p ∈ (Finset.univ : Finset ι).offDiag, ∫ ω, r p.1 ω * r p.2 ω ∂μ) := by
  have h := integral_uniform_weightedNumerator_sq_mul_pow_eq_stirling_descFactorial
    hs_indep hs hr hrs 0
  simp only [pow_zero, mul_one, zero_add] at h
  have hmin1 : min 1 (Fintype.card ι) = 1 := by have := Fintype.card_pos (α := ι); omega
  rw [h, hmin1, Finset.Icc_self, Finset.sum_singleton]
  simp only [stirlingSecond_table_seven.1.1, Nat.cast_one, one_mul, Nat.sub_self,
    Nat.descFactorial_zero, pow_one]
  rcases lt_or_ge (Fintype.card ι) 2 with hcard1 | hcard2
  · simp [offDiag_eq_empty_of_card_lt_two hcard1]; ring
  · have hmin2 : min 2 (Fintype.card ι) = 2 := by omega
    rw [hmin2, Finset.Icc_self, Finset.sum_singleton]
    have hS := stirlingSecond_table_seven
    simp only [hS.2.1.2.1, hS.1.2.1, Nat.cast_one, Nat.cast_zero, sub_zero, Nat.sub_self,
      Nat.descFactorial_zero, one_mul]; ring

/-- Exact formula $\mathbf{E}[R^2 S] = \bigl(\alpha \frac{1}{N^3} + \alpha^2 \frac{N - 1}{N^3}\bigr)
\sum_i \mathbf{E}[r_i^2] + \bigl(2 \alpha^2 \frac{1}{N^3} + \alpha^3 \frac{N - 2}{N^3}\bigr)
\sum_{i \ne j} \mathbf{E}[r_i r_j]$ under uniform weights. -/
theorem integral_uniform_weightedNumerator_sq_mul_weightedDenominator (hs_indep : iIndepFun s μ)
    (hs : ∀ i, IsBernoulliIndicator μ α (s i)) (hr : ∀ i, MemLp (r i) 2 μ)
    (hrs : IndepFun (fun ω i ↦ r i ω) (fun ω i ↦ s i ω) μ) :
    ∫ ω, weightedNumerator (uniformWeight ι) s r ω ^ 2 *
        weightedDenominator (uniformWeight ι) s ω ∂μ =
      (α * (1 / (Fintype.card ι : ℝ) ^ 3) +
        α ^ 2 * (((Fintype.card ι : ℝ) - 1) / (Fintype.card ι : ℝ) ^ 3)) *
          (∑ i : ι, ∫ ω, r i ω ^ 2 ∂μ) +
      (2 * α ^ 2 * (1 / (Fintype.card ι : ℝ) ^ 3) +
        α ^ 3 * (((Fintype.card ι : ℝ) - 2) / (Fintype.card ι : ℝ) ^ 3)) *
          (∑ p ∈ (Finset.univ : Finset ι).offDiag, ∫ ω, r p.1 ω * r p.2 ω ∂μ) := by
  have h := integral_uniform_weightedNumerator_sq_mul_pow_eq_stirling_descFactorial
    hs_indep hs hr hrs 1
  simp only [pow_one] at h
  have hpos : 0 < Fintype.card ι := Fintype.card_pos
  have hcast1 : ((Fintype.card ι - 1 : ℕ) : ℝ) = (Fintype.card ι : ℝ) - 1 := by
    simp [Nat.cast_sub hpos]
  rw [h, sum_Icc_min_expand 1 2 (Fintype.card ι) fun m hm ↦ by
    simp [Nat.descFactorial_of_lt (by omega : Fintype.card ι - 1 < m - 1)],
    show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by norm_num)]
  have hS := stirlingSecond_table_seven
  simp only [hS.2.1.1, hS.2.1.2.1, Nat.sub_self, Nat.descFactorial_zero,
    show 2 - 1 = 1 by rfl, descFactorial_one_cast, hcast1]
  rcases lt_or_ge (Fintype.card ι) 2 with hcard1 | hcard2
  · simp [offDiag_eq_empty_of_card_lt_two hcard1]; ring
  · rw [sum_Icc_min_expand 2 3 (Fintype.card ι) fun m hm ↦ by
      simp [Nat.descFactorial_of_lt (by omega : Fintype.card ι - 2 < m - 2)],
      show Finset.Icc 2 3 = {2, 3} by decide, Finset.sum_pair (by norm_num)]
    have hcast2 : ((Fintype.card ι - 2 : ℕ) : ℝ) = (Fintype.card ι : ℝ) - 2 := by
      simp [Nat.cast_sub hcard2]
    simp only [hS.2.2.1.2.1, hS.2.1.2.1, hS.2.2.1.2.2.1, hS.2.1.2.2.1, Nat.sub_self,
      Nat.descFactorial_zero, show 3 - 2 = 1 by rfl, descFactorial_one_cast, hcast2]; ring

/-- Explicit triple-sum and off-diagonal decomposition for $\mathbf{E}[R^2 S]$ over distinct
pairs and distinct triples of sites. -/
theorem integral_uniform_weightedNumerator_sq_mul_weightedDenominator_triple_sum [DecidableEq ι]
    (hs_indep : iIndepFun s μ) (hs : ∀ i, IsBernoulliIndicator μ α (s i))
    (hr : ∀ i, MemLp (r i) 2 μ) (hrs : IndepFun (fun ω i ↦ r i ω) (fun ω i ↦ s i ω) μ) :
    ∫ ω, weightedNumerator (uniformWeight ι) s r ω ^ 2 *
        weightedDenominator (uniformWeight ι) s ω ∂μ =
      α * (∑ i : ι, (1 / (Fintype.card ι : ℝ) ^ 3) * ∫ ω, r i ω ^ 2 ∂μ) +
        α ^ 2 * ((∑ p ∈ (Finset.univ : Finset ι).offDiag,
            (1 / (Fintype.card ι : ℝ) ^ 3) * ∫ ω, r p.1 ω ^ 2 ∂μ) +
          ∑ p ∈ (Finset.univ : Finset ι).offDiag,
            (2 / (Fintype.card ι : ℝ) ^ 3) * ∫ ω, r p.1 ω * r p.2 ω ∂μ) +
        α ^ 3 * ∑ t ∈ (Finset.univ : Finset (ι × ι × ι)).filter
            (fun t ↦ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2),
            (1 / (Fintype.card ι : ℝ) ^ 3) * ∫ ω, r t.1 ω * r t.2.1 ω ∂μ := by
  rw [integral_uniform_weightedNumerator_sq_mul_weightedDenominator hs_indep hs hr hrs]
  have hoff_diag_r2 :
      ∑ p ∈ (Finset.univ : Finset ι).offDiag,
          (1 / (Fintype.card ι : ℝ) ^ 3) * ∫ ω, r p.1 ω ^ 2 ∂μ =
        (((Fintype.card ι : ℝ) - 1) / (Fintype.card ι : ℝ) ^ 3) *
          ∑ i : ι, ∫ ω, r i ω ^ 2 ∂μ := by
    have hsplit := sum_split_diag_offDiag (Finset.univ : Finset ι)
      (fun i _ ↦ (1 / (Fintype.card ι : ℝ) ^ 3) * ∫ ω, r i ω ^ 2 ∂μ)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum] at hsplit
    rw [← Finset.mul_sum]; exact (eq_sub_of_add_eq' hsplit.symm).trans (by ring)
  have htriple :
      ∑ t ∈ (Finset.univ : Finset (ι × ι × ι)).filter
          (fun t ↦ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2),
          (1 / (Fintype.card ι : ℝ) ^ 3) * ∫ ω, r t.1 ω * r t.2.1 ω ∂μ =
        (((Fintype.card ι : ℝ) - 2) / (Fintype.card ι : ℝ) ^ 3) *
          ∑ p ∈ (Finset.univ : Finset ι).offDiag, ∫ ω, r p.1 ω * r p.2 ω ∂μ := by
    have hbij :
        ∑ t ∈ (Finset.univ : Finset (ι × ι × ι)).filter
            (fun t ↦ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2),
            (1 / (Fintype.card ι : ℝ) ^ 3) * ∫ ω, r t.1 ω * r t.2.1 ω ∂μ =
          ∑ p ∈ (Finset.univ : Finset ι).offDiag,
            ∑ _k ∈ ((Finset.univ : Finset ι).erase p.1).erase p.2,
              (1 / (Fintype.card ι : ℝ) ^ 3) * ∫ ω, r p.1 ω * r p.2 ω ∂μ := by
      conv_rhs => rw [Finset.sum_sigma' (Finset.univ : Finset ι).offDiag
        (fun p ↦ ((Finset.univ : Finset ι).erase p.1).erase p.2)
        (fun p _ ↦ (1 / (Fintype.card ι : ℝ) ^ 3) * ∫ ω, r p.1 ω * r p.2 ω ∂μ)]
      refine Finset.sum_bij (fun t _ ↦ ⟨(t.1, t.2.1), t.2.2⟩) (fun t ht ↦ ?_)
        (fun t₁ _ t₂ _ h ↦ ?_) (fun q hq ↦ ?_) (fun _ _ ↦ rfl)
      · obtain ⟨h12, h13, h23⟩ := (Finset.mem_filter.mp ht).2
        exact Finset.mem_sigma.mpr ⟨Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _,
          h12⟩, Finset.mem_erase.mpr ⟨h23.symm, Finset.mem_erase.mpr ⟨h13.symm, Finset.mem_univ _⟩⟩⟩
      · have hfst : (t₁.1, t₁.2.1) = (t₂.1, t₂.2.1) := congrArg Sigma.fst h
        have hsnd : t₁.2.2 = t₂.2.2 := by simpa only [heq_eq_eq] using congrArg Sigma.snd h
        exact Prod.ext (Prod.ext_iff.mp hfst).1 (Prod.ext (Prod.ext_iff.mp hfst).2 hsnd)
      · refine ⟨(q.1.1, q.1.2, q.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_offDiag.mp (Finset.mem_sigma.mp hq).1).2.2, ?_, ?_⟩, rfl⟩
        · exact (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_sigma.mp hq).2).2).1.symm
        · exact (Finset.mem_erase.mp (Finset.mem_sigma.mp hq).2).1.symm
    rw [hbij]
    have hinner : ∀ p ∈ (Finset.univ : Finset ι).offDiag,
        ∑ _k ∈ ((Finset.univ : Finset ι).erase p.1).erase p.2,
            (1 / (Fintype.card ι : ℝ) ^ 3) * ∫ ω, r p.1 ω * r p.2 ω ∂μ =
          (((Fintype.card ι : ℝ) - 2) / (Fintype.card ι : ℝ) ^ 3) *
            ∫ ω, r p.1 ω * r p.2 ω ∂μ := by
      intro p hp; have hpne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
      have h2c : 2 ≤ Fintype.card ι :=
        (Finset.card_pair hpne) ▸ Finset.card_le_card (Finset.subset_univ {p.1, p.2})
      rw [Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpne.symm, Finset.mem_univ p.2⟩),
        Finset.card_erase_of_mem (Finset.mem_univ p.1), Finset.card_univ, nsmul_eq_mul,
        show Fintype.card ι - 1 - 1 = Fintype.card ι - 2 by omega, Nat.cast_sub h2c]
      simp only [Nat.cast_ofNat]; ring
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  rw [hoff_diag_r2, htriple, ← Finset.mul_sum, ← Finset.mul_sum]; ring

/-- Exact formula $\mathbf{E}[R^2 S^2]$ under uniform weights. -/
theorem integral_uniform_weightedNumerator_sq_mul_weightedDenominator_sq
    (hs_indep : iIndepFun s μ) (hs : ∀ i, IsBernoulliIndicator μ α (s i))
    (hr : ∀ i, MemLp (r i) 2 μ) (hrs : IndepFun (fun ω i ↦ r i ω) (fun ω i ↦ s i ω) μ) :
    ∫ ω, weightedNumerator (uniformWeight ι) s r ω ^ 2 *
        weightedDenominator (uniformWeight ι) s ω ^ 2 ∂μ =
      (α * (1 / (Fintype.card ι : ℝ) ^ 4) +
        3 * α ^ 2 * (((Fintype.card ι : ℝ) - 1) / (Fintype.card ι : ℝ) ^ 4) +
        α ^ 3 * ((((Fintype.card ι : ℝ) - 1) * ((Fintype.card ι : ℝ) - 2)) /
          (Fintype.card ι : ℝ) ^ 4)) * (∑ i : ι, ∫ ω, r i ω ^ 2 ∂μ) +
      (4 * α ^ 2 * (1 / (Fintype.card ι : ℝ) ^ 4) +
        5 * α ^ 3 * (((Fintype.card ι : ℝ) - 2) / (Fintype.card ι : ℝ) ^ 4) +
        α ^ 4 * ((((Fintype.card ι : ℝ) - 2) * ((Fintype.card ι : ℝ) - 3)) /
          (Fintype.card ι : ℝ) ^ 4)) *
        (∑ p ∈ (Finset.univ : Finset ι).offDiag, ∫ ω, r p.1 ω * r p.2 ω ∂μ) := by
  have h := integral_uniform_weightedNumerator_sq_mul_pow_eq_stirling_descFactorial
    hs_indep hs hr hrs 2
  have hpos : 0 < Fintype.card ι := Fintype.card_pos
  have hcast1 : ((Fintype.card ι - 1 : ℕ) : ℝ) = (Fintype.card ι : ℝ) - 1 := by
    simp [Nat.cast_sub hpos]
  rw [h, sum_Icc_min_expand 1 3 (Fintype.card ι) fun m hm ↦ by
    simp [Nat.descFactorial_of_lt (by omega : Fintype.card ι - 1 < m - 1)],
    show Finset.Icc 1 3 = {1, 2, 3} by decide, Finset.sum_insert (by norm_num),
    Finset.sum_pair (by norm_num)]
  have hS := stirlingSecond_table_seven
  simp only [hS.2.2.1.1, hS.2.2.1.2.1, hS.2.2.1.2.2.1, Nat.sub_self, Nat.descFactorial_zero,
    show 2 - 1 = 1 by rfl, show 3 - 1 = 2 by rfl,
    descFactorial_one_cast, descFactorial_two_cast, hcast1]
  rcases lt_or_ge (Fintype.card ι) 2 with hcard1 | hcard2
  · simp [offDiag_eq_empty_of_card_lt_two hcard1]; ring
  · rw [sum_Icc_min_expand 2 4 (Fintype.card ι) fun m hm ↦ by
      simp [Nat.descFactorial_of_lt (by omega : Fintype.card ι - 2 < m - 2)],
      show Finset.Icc 2 4 = {2, 3, 4} by decide, Finset.sum_insert (by norm_num),
      Finset.sum_pair (by norm_num)]
    have hcast2 : ((Fintype.card ι - 2 : ℕ) : ℝ) = (Fintype.card ι : ℝ) - 2 := by
      simp [Nat.cast_sub hcard2]
    simp only [hS.2.2.2.2.1, hS.2.2.1.2.1, hS.2.2.2.2.2.1, hS.2.2.1.2.2.1,
      hS.2.2.2.2.2.2, hS.2.2.1.2.2.2, Nat.sub_self, Nat.descFactorial_zero,
      show 3 - 2 = 1 by rfl, show 4 - 2 = 2 by rfl,
      descFactorial_one_cast, descFactorial_two_cast, hcast2]; ring

end UniformMomentTables

/-! ### Counterexample to literal multinomial expectation-factoring and multi-site witness -/

section Witnesses

/-- Counterexample on the homogeneous Bernoulli product space over `Fin 2` with $\alpha = 1/2$,
$r_i \equiv 1$, and $l = 1$ showing that pulling $\mathbf{E} s_i$ (respectively $\mathbf{E} s_i^2$
and $\mathbf{E} s_i \mathbf{E} s_j$) outside the multinomial expectation undercounts
$\mathbf{E}[R S]$ ($1/4 \ne 3/8$) and $\mathbf{E}[R^2 S]$ ($3/16 \ne 5/16$). -/
theorem literal_eq_p25_p26_p29_p30_counterexample :
    let p : unitInterval := ⟨1 / 2, by norm_num⟩
    let μ := bernoulliHomMeasure (Fin 2) p
    let s : Fin 2 → (Fin 2 → Bool) → ℝ := fun i ↦ boolIndicator i
    let r : Fin 2 → (Fin 2 → Bool) → ℝ := fun _ _ ↦ 1
    IsProbabilityMeasure μ ∧ iIndepFun s μ ∧
      (∀ i, IsBernoulliIndicator μ (1 / 2) (s i)) ∧ (∀ i, MemLp (r i) 2 μ) ∧
      IndepFun (fun ω i ↦ r i ω) (fun ω i ↦ s i ω) μ ∧
      ∫ ω, weightedNumerator (uniformWeight (Fin 2)) s r ω *
          weightedDenominator (uniformWeight (Fin 2)) s ω ^ 1 ∂μ = 3 / 8 ∧
      ((1 / (Fintype.card (Fin 2) : ℝ) ^ (1 + 1)) *
        ∑ i : Fin 2, (∫ ω, r i ω ∂μ) * ∑ k ∈ Finset.univ.piAntidiag 1,
          (Nat.multinomial Finset.univ k : ℝ) *
            (∏ j : Fin 2, ∫ ω, s j ω ^ k j ∂μ) * ∫ ω, s i ω ∂μ) = 1 / 4 ∧
      (1 / 4 : ℝ) ≠ 3 / 8 ∧
      ∫ ω, weightedNumerator (uniformWeight (Fin 2)) s r ω ^ 2 *
          weightedDenominator (uniformWeight (Fin 2)) s ω ^ 1 ∂μ = 5 / 16 ∧
      ((1 / (Fintype.card (Fin 2) : ℝ) ^ (1 + 2)) *
        (∑ i : Fin 2, (∫ ω, r i ω ^ 2 ∂μ) * ∑ k ∈ Finset.univ.piAntidiag 1,
          (Nat.multinomial Finset.univ k : ℝ) *
            (∏ j : Fin 2, ∫ ω, s j ω ^ k j ∂μ) * ∫ ω, s i ω ^ 2 ∂μ) +
        (1 / (Fintype.card (Fin 2) : ℝ) ^ (1 + 2)) *
        (∑ q ∈ (Finset.univ : Finset (Fin 2)).offDiag,
          (∫ ω, r q.1 ω * r q.2 ω ∂μ) * ∑ k ∈ Finset.univ.piAntidiag 1,
            (Nat.multinomial Finset.univ k : ℝ) *
              (∏ j : Fin 2, ∫ ω, s j ω ^ k j ∂μ) *
                (∫ ω, s q.1 ω ∂μ) * ∫ ω, s q.2 ω ∂μ)) = 3 / 16 ∧
      (3 / 16 : ℝ) ≠ 5 / 16 := by
  intro p μ s r
  have hp : (p : ℝ) = 1 / 2 := rfl
  have hs_ind : iIndepFun s μ := iIndepFun_boolIndicator (Fin 2) p
  have hs_bern : ∀ i, IsBernoulliIndicator μ (1 / 2) (s i) := fun i ↦
    hp ▸ isBernoulliIndicator_boolIndicator (Fin 2) p i
  have hr_memLp : ∀ i, MemLp (r i) 2 μ := fun _ ↦ memLp_const 1
  have hrs : IndepFun (fun ω i ↦ r i ω) (fun ω i ↦ s i ω) μ :=
    indepFun_const_left (fun _ : Fin 2 ↦ (1 : ℝ)) _
  have hsum_pi : ∑ k ∈ (Finset.univ : Finset (Fin 2)).piAntidiag 1,
      (Nat.multinomial Finset.univ k : ℝ) * ∏ j : Fin 2, ∫ ω, s j ω ^ k j ∂μ = 1 := by
    have heq : (Finset.univ : Finset (Fin 2)).piAntidiag 1 = {![1, 0], ![0, 1]} := by
      ext k; simp only [Finset.mem_piAntidiag, Finset.mem_univ, implies_true, and_true,
        Fin.sum_univ_two, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ by
        rcases (by omega : (k 0 = 1 ∧ k 1 = 0) ∨ (k 0 = 0 ∧ k 1 = 1)) with ⟨h0, h1⟩ | ⟨h0, h1⟩
        · exact Or.inl (by ext i; fin_cases i <;> simp [h0, h1])
        · exact Or.inr (by ext i; fin_cases i <;> simp [h0, h1]),
        by rintro (rfl | rfl) <;> norm_num⟩
    rw [heq, Finset.sum_pair (fun h ↦ absurd (congrFun h 0) (by decide))]
    simp only [Nat.multinomial, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.sum_univ_two,
      Fin.prod_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Nat.factorial_one, Nat.factorial_zero, mul_one,
      Nat.div_one, Nat.cast_one, pow_one, pow_zero, integral_const, probReal_univ,
      smul_eq_mul, one_mul]
    rw [(hs_bern 0).integral_eq, (hs_bern 1).integral_eq]; norm_num
  have htrue1 : ∫ ω, weightedNumerator (uniformWeight (Fin 2)) s r ω *
      weightedDenominator (uniformWeight (Fin 2)) s ω ^ 1 ∂μ = 3 / 8 := by
    simp only [pow_one]
    rw [integral_uniform_weightedNumerator_mul_weightedDenominator hs_ind hs_bern
      (fun i ↦ (hr_memLp i).integrable one_le_two) hrs]; simp [r]; norm_num
  have hlit1 : (1 / (Fintype.card (Fin 2) : ℝ) ^ (1 + 1)) *
      ∑ i : Fin 2, (∫ ω, r i ω ∂μ) * ∑ k ∈ Finset.univ.piAntidiag 1,
        (Nat.multinomial Finset.univ k : ℝ) *
          (∏ j : Fin 2, ∫ ω, s j ω ^ k j ∂μ) * ∫ ω, s i ω ∂μ = 1 / 4 := by
    have hinner : ∀ i : Fin 2, ∑ k ∈ Finset.univ.piAntidiag 1, (Nat.multinomial Finset.univ k : ℝ) *
        (∏ j : Fin 2, ∫ ω, s j ω ^ k j ∂μ) * ∫ ω, s i ω ∂μ = 1 / 2 := fun i ↦ by
      rw [← Finset.sum_mul, hsum_pi, (hs_bern i).integral_eq]; norm_num
    simp_rw [hinner]; simp [r]; norm_num
  have htrue2 : ∫ ω, weightedNumerator (uniformWeight (Fin 2)) s r ω ^ 2 *
      weightedDenominator (uniformWeight (Fin 2)) s ω ^ 1 ∂μ = 5 / 16 := by
    simp only [pow_one]
    rw [integral_uniform_weightedNumerator_sq_mul_weightedDenominator hs_ind hs_bern hr_memLp hrs]
    simp [r]; norm_num
  have hlit2 : (1 / (Fintype.card (Fin 2) : ℝ) ^ (1 + 2)) *
      (∑ i : Fin 2, (∫ ω, r i ω ^ 2 ∂μ) * ∑ k ∈ Finset.univ.piAntidiag 1,
        (Nat.multinomial Finset.univ k : ℝ) *
          (∏ j : Fin 2, ∫ ω, s j ω ^ k j ∂μ) * ∫ ω, s i ω ^ 2 ∂μ) +
      (1 / (Fintype.card (Fin 2) : ℝ) ^ (1 + 2)) *
      (∑ q ∈ (Finset.univ : Finset (Fin 2)).offDiag,
        (∫ ω, r q.1 ω * r q.2 ω ∂μ) * ∑ k ∈ Finset.univ.piAntidiag 1,
          (Nat.multinomial Finset.univ k : ℝ) * (∏ j : Fin 2, ∫ ω, s j ω ^ k j ∂μ) *
            (∫ ω, s q.1 ω ∂μ) * ∫ ω, s q.2 ω ∂μ) = 3 / 16 := by
    have hdiag : ∀ i : Fin 2, ∑ k ∈ Finset.univ.piAntidiag 1, (Nat.multinomial Finset.univ k : ℝ) *
        (∏ j : Fin 2, ∫ ω, s j ω ^ k j ∂μ) * ∫ ω, s i ω ^ 2 ∂μ = 1 / 2 := fun i ↦ by
      rw [← Finset.sum_mul, hsum_pi, (hs_bern i).integral_sq]; norm_num
    have hoff : ∀ q : Fin 2 × Fin 2, ∑ k ∈ Finset.univ.piAntidiag 1,
        (Nat.multinomial Finset.univ k : ℝ) * (∏ j : Fin 2, ∫ ω, s j ω ^ k j ∂μ) *
          (∫ ω, s q.1 ω ∂μ) * ∫ ω, s q.2 ω ∂μ = 1 / 4 := fun q ↦ by
      have hrw : ∀ k : Fin 2 → ℕ, (Nat.multinomial Finset.univ k : ℝ) *
          (∏ j : Fin 2, ∫ ω, s j ω ^ k j ∂μ) * (∫ ω, s q.1 ω ∂μ) * ∫ ω, s q.2 ω ∂μ =
          ((Nat.multinomial Finset.univ k : ℝ) * ∏ j : Fin 2, ∫ ω, s j ω ^ k j ∂μ) *
            ((∫ ω, s q.1 ω ∂μ) * ∫ ω, s q.2 ω ∂μ) := fun k ↦ by ring
      simp_rw [hrw, ← Finset.sum_mul, hsum_pi, (hs_bern q.1).integral_eq,
        (hs_bern q.2).integral_eq]; norm_num
    simp_rw [hdiag, hoff]; simp [r]; norm_num
  exact ⟨inferInstance, hs_ind, hs_bern, hr_memLp, hrs, htrue1, hlit1, by norm_num, htrue2, hlit2,
    by norm_num⟩

/-- Non-degenerate 4-site Bernoulli witness verifying joint satisfiability of all uniform-weight
hypotheses with $\alpha = 1/2$ and a non-constant deterministic spatial field $r_i = i + 1$. -/
theorem uniform_stirling_four_site_witness :
    let p : unitInterval := ⟨1 / 2, by norm_num⟩
    let μ := bernoulliHomMeasure (Fin 4) p
    let s : Fin 4 → (Fin 4 → Bool) → ℝ := fun i ↦ boolIndicator i
    let r : Fin 4 → (Fin 4 → Bool) → ℝ := fun i _ ↦ (i : ℝ) + 1
    Nontrivial (Fin 4) ∧ IsProbabilityMeasure μ ∧ iIndepFun s μ ∧
      (∀ i, IsBernoulliIndicator μ (1 / 2) (s i)) ∧ (∀ i, MemLp (r i) 2 μ) ∧
      IndepFun (fun ω i ↦ r i ω) (fun ω i ↦ s i ω) μ ∧
      ∫ ω, weightedDenominator (uniformWeight (Fin 4)) s ω ^ 4 ∂μ = 85 / 512 ∧
      ∫ ω, weightedNumerator (uniformWeight (Fin 4)) s r ω *
          weightedDenominator (uniformWeight (Fin 4)) s ω ^ 2 ∂μ = 35 / 64 ∧
      ∫ ω, weightedNumerator (uniformWeight (Fin 4)) s r ω ^ 2 *
          weightedDenominator (uniformWeight (Fin 4)) s ω ^ 2 ∂μ = 1085 / 1024 := by
  intro p μ s r
  have hp : (p : ℝ) = 1 / 2 := rfl
  have hs_ind : iIndepFun s μ := iIndepFun_boolIndicator (Fin 4) p
  have hs_bern : ∀ i, IsBernoulliIndicator μ (1 / 2) (s i) := fun i ↦
    hp ▸ isBernoulliIndicator_boolIndicator (Fin 4) p i
  have hr_memLp : ∀ i, MemLp (r i) 2 μ := fun i ↦ memLp_const _
  have hrs : IndepFun (fun ω i ↦ r i ω) (fun ω i ↦ s i ω) μ :=
    indepFun_const_left (fun i : Fin 4 ↦ (i : ℝ) + 1) _
  have hsum_r : ∑ i : Fin 4, ∫ ω, r i ω ∂μ = 10 := by simp [r, Fin.sum_univ_four]; norm_num
  have hsum_r2 : ∑ i : Fin 4, ∫ ω, r i ω ^ 2 ∂μ = 30 := by simp [r, Fin.sum_univ_four]; norm_num
  have hsum_rr : ∑ q ∈ (Finset.univ : Finset (Fin 4)).offDiag, ∫ ω, r q.1 ω * r q.2 ω ∂μ = 70 := by
    have hsplit : ∑ i : Fin 4, ∑ j : Fin 4, ∫ ω, r i ω * r j ω ∂μ =
        (∑ i : Fin 4, ∫ ω, r i ω ^ 2 ∂μ) +
          ∑ q ∈ (Finset.univ : Finset (Fin 4)).offDiag, ∫ ω, r q.1 ω * r q.2 ω ∂μ := by
      rw [sum_split_diag_offDiag Finset.univ (fun i j ↦ ∫ ω, r i ω * r j ω ∂μ)]; simp_rw [← sq]
    have hfull : ∑ i : Fin 4, ∑ j : Fin 4, ∫ ω, r i ω * r j ω ∂μ = 100 := by
      simp [r, Fin.sum_univ_four]; norm_num
    linarith
  have hS4 : ∫ ω, weightedDenominator (uniformWeight (Fin 4)) s ω ^ 4 ∂μ = 85 / 512 := by
    rw [integral_uniform_weightedDenominator_pow_four hs_ind hs_bern]
    simp only [Fintype.card_fin, Nat.cast_ofNat]; norm_num
  have hRS2 : ∫ ω, weightedNumerator (uniformWeight (Fin 4)) s r ω *
      weightedDenominator (uniformWeight (Fin 4)) s ω ^ 2 ∂μ = 35 / 64 := by
    rw [integral_uniform_weightedNumerator_mul_weightedDenominator_sq hs_ind hs_bern
      (fun i ↦ (hr_memLp i).integrable one_le_two) hrs, hsum_r]
    simp only [Fintype.card_fin, Nat.cast_ofNat]; norm_num
  have hR2S2 : ∫ ω, weightedNumerator (uniformWeight (Fin 4)) s r ω ^ 2 *
      weightedDenominator (uniformWeight (Fin 4)) s ω ^ 2 ∂μ = 1085 / 1024 := by
    rw [integral_uniform_weightedNumerator_sq_mul_weightedDenominator_sq
      hs_ind hs_bern hr_memLp hrs, hsum_r2, hsum_rr]
    simp only [Fintype.card_fin, Nat.cast_ofNat]; norm_num
  exact ⟨inferInstance, inferInstance, hs_ind, hs_bern, hr_memLp, hrs, hS4, hRS2, hR2S2⟩

end Witnesses

end Papers.arxiv_2304_04249
