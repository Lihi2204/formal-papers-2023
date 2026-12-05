module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ryu Sasaki,
"Multivariate Hahn polynomials and difference equations", arXiv:2305.09170 (v3),
https://arxiv.org/abs/2305.09170. Original paper copyright (c) 2023-2025 Ryu Sasaki,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2305_09170.OrthogonalityMeasure
public import Papers.arxiv_2305_09170.TypeOneEigenpoly
public import Papers.arxiv_2305_09170.MultivariateTypeTwo

/-!
# Weighted Orthogonality of Type-One and Type-Two Hahn Eigenpolynomials

This module formalizes the weighted orthogonality theorems of Sections 3.2, 3.3, and 3.4 of
Ryu Sasaki, "Multivariate Hahn polynomials and difference equations", `arXiv:2305.09170v3`,
with respect to `hahnWeightedInner a b N` under standard Lean axioms:

1. **Distinct-degree orthogonality of type-one Hahn eigenpolynomials
   (`Proposition \ref{prop:single}`)**:
   for `a_i > 0`, `b > 0`, nonempty coordinate subsets `J, J'`, and `m, m' ≤ N` with `m ≠ m'`,
   `typeOneHahnPoly a b N J m` and `typeOneHahnPoly a b N J' m'` have distinct eigenvalues
   `m(m + |a| + b - 1) ≠ m'(m' + |a| + b - 1)` for the symmetric total difference operator
   `hahnTotalDiffOp a b N`, so they are orthogonal (`hahnWeightedInner_typeOneHahnPoly_eq_zero`),
   including the single-coordinate (`J = {i}`) and total radial (`J = Finset.univ`) cases.
2. **Orthogonality of degree-one type-two eigenpolynomials (`Proposition \ref{prop:tdef}`)**:
for `a_r > 0`, `b > 0`, and `i ≠ j`, the degree-one type-two
   eigenpolynomials `t_i = typeTwoDegOnePoly a i` and `t_j = typeTwoDegOnePoly a j` are
   mutually orthogonal (`hahnWeightedInner_typeTwoDegOnePoly_eq_zero`) via symmetry of the
   nested exchange operators `hahnMinorDiffOp`.
3. **Orthogonality of distinct-index type-two Hahn eigenpolynomials (`Theorem
\ref{theo:Pishape}`)**: for `a_r > 0`, `b > 0`, `i ≠ j`, and `1 ≤ m`, the multivariate type-two
   Hahn eigenpolynomials `typeTwoHahnPoly a i m` and `typeTwoHahnPoly a j m'` are mutually
   orthogonal (`hahnWeightedInner_typeTwoHahnPoly_eq_zero`).

## Main declarations

* Type-one distinct-degree orthogonality:
  `Papers.arxiv_2305_09170.hahnWeightedInner_typeOneHahnPoly_eq_zero`,
  `Papers.arxiv_2305_09170.hahnWeightedInner_typeOneHahnPoly_singleton_eq_zero`,
  `Papers.arxiv_2305_09170.hahnWeightedInner_typeOneHahnPoly_univ_eq_zero`,
  `Papers.arxiv_2305_09170.hahnWeightedInner_one_typeOneHahnPoly_eq_zero`.
* Degree-one type-two orthogonality:
  `Papers.arxiv_2305_09170.hahnWeightedInner_typeTwoDegOnePoly_eq_zero`,
  `Papers.arxiv_2305_09170.hahnWeightedInner_one_typeTwoDegOnePoly_eq_zero`.
* Higher-degree type-two distinct-index orthogonality:
  `Papers.arxiv_2305_09170.hahnWeightedInner_typeTwoHahnPoly_eq_zero`,
  `Papers.arxiv_2305_09170.hahnWeightedInner_typeTwoDegOnePoly_typeTwoHahnPoly_eq_zero`,
  `Papers.arxiv_2305_09170.hahnWeightedInner_one_typeTwoHahnPoly_eq_zero`.

## Source correspondence

* Ryu Sasaki, "Multivariate Hahn polynomials and difference equations", arXiv:2305.09170v3:
  * `Proposition \ref{prop:single}`, `\label{HxJ}`:
    `Papers.arxiv_2305_09170.hahnWeightedInner_typeOneHahnPoly_eq_zero`,
    `Papers.arxiv_2305_09170.hahnWeightedInner_typeOneHahnPoly_singleton_eq_zero`,
    `Papers.arxiv_2305_09170.hahnWeightedInner_typeOneHahnPoly_univ_eq_zero`,
    `Papers.arxiv_2305_09170.hahnWeightedInner_one_typeOneHahnPoly_eq_zero`
  * `Proposition \ref{prop:tdef}`, `\label{ti2}`:
    `Papers.arxiv_2305_09170.hahnWeightedInner_typeTwoDegOnePoly_eq_zero`,
    `Papers.arxiv_2305_09170.hahnWeightedInner_one_typeTwoDegOnePoly_eq_zero`
  * `Theorem \ref{theo:Pishape}`, `\label{Pmortho}`:
    `Papers.arxiv_2305_09170.hahnWeightedInner_typeTwoHahnPoly_eq_zero`,
    `Papers.arxiv_2305_09170.hahnWeightedInner_typeTwoDegOnePoly_typeTwoHahnPoly_eq_zero`,
    `Papers.arxiv_2305_09170.hahnWeightedInner_one_typeTwoHahnPoly_eq_zero`.
-/

@[expose] public section

namespace Papers.arxiv_2305_09170

open MvPolynomial Finset

section Helpers

private lemma hahnWeightedInner_smul_left {n : ℕ} (a : Fin n → ℝ) (b : ℝ) (N : ℕ) (c : ℝ)
    (p q : MvPolynomial (Fin n) ℝ) :
    hahnWeightedInner a b N (c • p) q = c * hahnWeightedInner a b N p q := by
  simp only [hahnWeightedInner_def, Algebra.smul_def, algebraMap_eq, eval_mul, eval_C,
    mul_assoc, mul_sum]

private lemma hahnWeightedInner_smul_right {n : ℕ} (a : Fin n → ℝ) (b : ℝ) (N : ℕ) (c : ℝ)
    (p q : MvPolynomial (Fin n) ℝ) :
    hahnWeightedInner a b N p (c • q) = c * hahnWeightedInner a b N p q := by
  rw [hahnWeightedInner_comm, hahnWeightedInner_smul_left, hahnWeightedInner_comm]

private lemma hahnWeightedInner_zero_left {n : ℕ} (a : Fin n → ℝ) (b : ℝ) (N : ℕ)
    (q : MvPolynomial (Fin n) ℝ) :
    hahnWeightedInner a b N 0 q = 0 := by
  simp [hahnWeightedInner_def]

private lemma hahnWeightedInner_zero_right {n : ℕ} (a : Fin n → ℝ) (b : ℝ) (N : ℕ)
    (p : MvPolynomial (Fin n) ℝ) :
    hahnWeightedInner a b N p 0 = 0 := by
  simp [hahnWeightedInner_def]

private lemma hahnEigenvalue_ne_of_ne {c : ℝ} (hc : 0 < c) {m m' : ℕ} (hne : m ≠ m') :
    (m : ℝ) * ((m : ℝ) + c - 1) ≠ (m' : ℝ) * ((m' : ℝ) + c - 1) := by
  have hdiff_ne : (m : ℝ) - (m' : ℝ) ≠ 0 :=
    sub_ne_zero.mpr (Nat.cast_injective.ne hne)
  have hsum_pos : 0 < (m : ℝ) + (m' : ℝ) + c - 1 := by
    have hge1 : (1 : ℝ) ≤ (m : ℝ) + (m' : ℝ) := by
      have hm_or : 1 ≤ m ∨ 1 ≤ m' := by omega
      rcases hm_or with hm1 | hm'1
      · have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        have : (0 : ℝ) ≤ (m' : ℝ) := Nat.cast_nonneg m'
        linarith
      · have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        have : (1 : ℝ) ≤ (m' : ℝ) := by exact_mod_cast hm'1
        linarith
    linarith
  have hprod : ((m : ℝ) - (m' : ℝ)) * ((m : ℝ) + (m' : ℝ) + c - 1) ≠ 0 :=
    mul_ne_zero hdiff_ne hsum_pos.ne'
  intro heq
  apply hprod
  linear_combination heq

private lemma typeTwoEigenvalue_pos {n : ℕ} {a : Fin n → ℝ} (ha : ∀ r, 0 < a r) (i : Fin n)
    {m : ℕ} (hm : 1 ≤ m) :
    0 < (m : ℝ) * ((m : ℝ) + a i + tailParamSum a i - 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have htail_nonneg : 0 ≤ tailParamSum a i := by
    rw [tailParamSum_def]
    exact sum_nonneg fun r _ ↦ (ha r).le
  have hai_pos : 0 < a i := ha i
  exact mul_pos hm_pos (by linarith)

private lemma hahnWeightedInner_typeTwoHahnPoly_of_lt {n : ℕ} {a : Fin n → ℝ} (b : ℝ) (N : ℕ)
    (ha : ∀ r, 0 < a r) {i j : Fin n} (hij : i < j) (m : ℕ) {m' : ℕ} (hm' : 1 ≤ m') :
    hahnWeightedInner a b N (typeTwoHahnPoly a i m) (typeTwoHahnPoly a j m') = 0 := by
  have hsym := hahnWeightedInner_hahnMinorDiffOp_symm a b N j.1
    (typeTwoHahnPoly a i m) (typeTwoHahnPoly a j m')
  rw [hahnMinorDiffOp_typeTwoHahnPoly_of_gt a (Fin.lt_def.mp hij) m,
    hahnWeightedInner_zero_left, hahnMinorDiffOp_typeTwoHahnPoly_self,
    hahnWeightedInner_smul_right] at hsym
  have heig_pos : 0 < (m' : ℝ) * ((m' : ℝ) + a j + tailParamSum a j - 1) :=
    typeTwoEigenvalue_pos ha j hm'
  exact (mul_eq_zero.mp hsym.symm).resolve_left heig_pos.ne'

end Helpers

/-! ### 1. Distinct-Degree Orthogonality of Type-One Hahn Eigenpolynomials -/

section TypeOneOrthogonality

/-- **Proposition `prop:single` (`\label{HxJ}`, orthogonality)**: for `a_i > 0`, `b > 0`, nonempty
coordinate subsets `J, J' : Finset (Fin n)`, and distinct degrees `m ≠ m'` with `m, m' ≤ N`, the
type-one multivariate Hahn eigenpolynomials `typeOneHahnPoly a b N J m` and
`typeOneHahnPoly a b N J' m'` are orthogonal with respect to `hahnWeightedInner a b N`. -/
theorem hahnWeightedInner_typeOneHahnPoly_eq_zero {n : ℕ} {a : Fin n → ℝ} {b : ℝ}
    {J J' : Finset (Fin n)} (ha : ∀ i, 0 < a i) (hb : 0 < b) {N m m' : ℕ}
    (hJ : J.Nonempty) (hJ' : J'.Nonempty) (hm : m ≤ N) (hm' : m' ≤ N) (hne : m ≠ m') :
    hahnWeightedInner a b N (typeOneHahnPoly a b (N : ℝ) J m)
      (typeOneHahnPoly a b (N : ℝ) J' m') = 0 := by
  have hsym := hahnWeightedInner_hahnTotalDiffOp_symm a b N
    (typeOneHahnPoly a b (N : ℝ) J m) (typeOneHahnPoly a b (N : ℝ) J' m')
  rw [hahnTotalDiffOp_typeOneHahnPoly_of_pos ha hJ hm,
    hahnTotalDiffOp_typeOneHahnPoly_of_pos ha hJ' hm',
    hahnWeightedInner_smul_left, hahnWeightedInner_smul_right] at hsym
  have hc : 0 < ∑ i : Fin n, a i + b := by
    have ha_nonneg : 0 ≤ ∑ i : Fin n, a i := sum_nonneg fun i _ ↦ (ha i).le
    linarith
  have heig_ne :
      (m : ℝ) * ((m : ℝ) + ∑ i : Fin n, a i + b - 1) ≠
        (m' : ℝ) * ((m' : ℝ) + ∑ i : Fin n, a i + b - 1) := by
    simpa only [add_assoc] using hahnEigenvalue_ne_of_ne hc hne
  have hprod :
      ((m : ℝ) * ((m : ℝ) + ∑ i : Fin n, a i + b - 1) -
          (m' : ℝ) * ((m' : ℝ) + ∑ i : Fin n, a i + b - 1)) *
        hahnWeightedInner a b N (typeOneHahnPoly a b (N : ℝ) J m)
          (typeOneHahnPoly a b (N : ℝ) J' m') = 0 := by
    linear_combination hsym
  exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr heig_ne)

/-- Single-coordinate specialization `J = {i}`, `J' = {j}` of
`hahnWeightedInner_typeOneHahnPoly_eq_zero`: distinct-degree single-variable Hahn polynomials in
coordinates `x_i` and `x_j` are orthogonal for `m ≠ m'`. -/
theorem hahnWeightedInner_typeOneHahnPoly_singleton_eq_zero {n : ℕ} {a : Fin n → ℝ} {b : ℝ}
    (ha : ∀ r, 0 < a r) (hb : 0 < b) (i j : Fin n) {N m m' : ℕ}
    (hm : m ≤ N) (hm' : m' ≤ N) (hne : m ≠ m') :
    hahnWeightedInner a b N (typeOneHahnPoly a b (N : ℝ) {i} m)
      (typeOneHahnPoly a b (N : ℝ) {j} m') = 0 :=
  hahnWeightedInner_typeOneHahnPoly_eq_zero ha hb (singleton_nonempty i) (singleton_nonempty j)
    hm hm' hne

/-- Total-radial specialization `J = Finset.univ`, `J' = Finset.univ` of
`hahnWeightedInner_typeOneHahnPoly_eq_zero`: distinct-degree radial Hahn polynomials
`H_m(|x|; |a|, b, N)` and `H_{m'}(|x|; |a|, b, N)` are orthogonal for `m ≠ m'`. -/
theorem hahnWeightedInner_typeOneHahnPoly_univ_eq_zero {n : ℕ} {a : Fin n → ℝ} {b : ℝ}
    (ha : ∀ r, 0 < a r) (hb : 0 < b) [NeZero n] {N m m' : ℕ}
    (hm : m ≤ N) (hm' : m' ≤ N) (hne : m ≠ m') :
    hahnWeightedInner a b N (typeOneHahnPoly a b (N : ℝ) univ m)
      (typeOneHahnPoly a b (N : ℝ) univ m') = 0 :=
  hahnWeightedInner_typeOneHahnPoly_eq_zero ha hb univ_nonempty univ_nonempty hm hm' hne

/-- Every positive-degree type-one Hahn eigenpolynomial (`1 ≤ m ≤ N`) is orthogonal to `1`
(has zero mean under `hypergeomMultinomialWeight a b N`). -/
theorem hahnWeightedInner_one_typeOneHahnPoly_eq_zero {n : ℕ} {a : Fin n → ℝ} {b : ℝ}
    {J : Finset (Fin n)} (ha : ∀ r, 0 < a r) (hb : 0 < b) {N m : ℕ}
    (hJ : J.Nonempty) (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    hahnWeightedInner a b N 1 (typeOneHahnPoly a b (N : ℝ) J m) = 0 := by
  rw [← typeOneHahnPoly_zero a b (N : ℝ) J]
  exact hahnWeightedInner_typeOneHahnPoly_eq_zero ha hb hJ hJ (Nat.zero_le N) hmN (by omega)

end TypeOneOrthogonality

/-! ### 2. Orthogonality of Degree-One Type-Two Eigenpolynomials -/

section TypeTwoDegOneOrthogonality

private lemma hahnWeightedInner_typeTwoDegOnePoly_of_lt {n : ℕ} {a : Fin n → ℝ} (b : ℝ) (N : ℕ)
    (ha : ∀ r, 0 < a r) {i j : Fin n} (hij : i < j) :
    hahnWeightedInner a b N (typeTwoDegOnePoly a i) (typeTwoDegOnePoly a j) = 0 := by
  have hsym := hahnWeightedInner_hahnMinorDiffOp_symm a b N j.1
    (typeTwoDegOnePoly a j) (typeTwoDegOnePoly a i)
  rw [hahnMinorDiffOp_typeTwoDegOnePoly_self, hahnWeightedInner_smul_left,
    hahnMinorDiffOp_typeTwoDegOnePoly_of_gt a (Fin.lt_def.mp hij),
    hahnWeightedInner_zero_right] at hsym
  have heig_pos : 0 < a j + tailParamSum a j := by
    have htail_nonneg : 0 ≤ tailParamSum a j := by
      rw [tailParamSum_def]
      exact sum_nonneg fun r _ ↦ (ha r).le
    linarith [ha j]
  rw [hahnWeightedInner_comm]
  exact (mul_eq_zero.mp hsym).resolve_left heig_pos.ne'

/-- **Proposition `prop:tdef`**: for `a_r > 0` and distinct coordinate
indices `i ≠ j`, the degree-one type-two eigenpolynomials `t_i = typeTwoDegOnePoly a i` and
`t_j = typeTwoDegOnePoly a j` are orthogonal with respect to `hahnWeightedInner a b N`. -/
theorem hahnWeightedInner_typeTwoDegOnePoly_eq_zero {n : ℕ} {a : Fin n → ℝ} {b : ℝ}
    (ha : ∀ r, 0 < a r) (N : ℕ) {i j : Fin n} (hij : i ≠ j) :
    hahnWeightedInner a b N (typeTwoDegOnePoly a i) (typeTwoDegOnePoly a j) = 0 := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hahnWeightedInner_typeTwoDegOnePoly_of_lt b N ha hlt
  · rw [hahnWeightedInner_comm]
    exact hahnWeightedInner_typeTwoDegOnePoly_of_lt b N ha hgt

/-- Every degree-one type-two eigenpolynomial `t_i = typeTwoDegOnePoly a i` is orthogonal to `1`
when `a_r > 0`. -/
theorem hahnWeightedInner_one_typeTwoDegOnePoly_eq_zero {n : ℕ} {a : Fin n → ℝ} {b : ℝ}
    (ha : ∀ r, 0 < a r) (N : ℕ) (i : Fin n) :
    hahnWeightedInner a b N 1 (typeTwoDegOnePoly a i) = 0 := by
  have hsym := hahnWeightedInner_hahnMinorDiffOp_symm a b N i.1
    (1 : MvPolynomial (Fin n) ℝ) (typeTwoDegOnePoly a i)
  rw [hahnMinorDiffOp_typeTwoDegOnePoly_self, hahnWeightedInner_smul_right,
    hahnMinorDiffOp_one, hahnWeightedInner_zero_left] at hsym
  have heig_pos : 0 < a i + tailParamSum a i := by
    have htail_nonneg : 0 ≤ tailParamSum a i := by
      rw [tailParamSum_def]
      exact sum_nonneg fun r _ ↦ (ha r).le
    linarith [ha i]
  exact (mul_eq_zero.mp hsym.symm).resolve_left heig_pos.ne'

end TypeTwoDegOneOrthogonality

/-! ### 3. Orthogonality of Distinct-Index Type-Two Hahn Eigenpolynomials -/

section TypeTwoOrthogonality

/-- **Theorem `theo:Pishape`**: for `a_r > 0`, distinct coordinate
indices `i ≠ j`, and `1 ≤ m`, the multivariate type-two Hahn eigenpolynomials
`typeTwoHahnPoly a i m` and `typeTwoHahnPoly a j m'` are orthogonal with respect to
`hahnWeightedInner a b N`. -/
theorem hahnWeightedInner_typeTwoHahnPoly_eq_zero {n : ℕ} {a : Fin n → ℝ} {b : ℝ}
    (ha : ∀ r, 0 < a r) (N : ℕ) {i j : Fin n} (hij : i ≠ j) {m m' : ℕ}
    (hm : 1 ≤ m) :
    hahnWeightedInner a b N (typeTwoHahnPoly a i m) (typeTwoHahnPoly a j m') = 0 := by
  cases m' with
  | zero =>
    have hsym := hahnWeightedInner_hahnMinorDiffOp_symm a b N i.1
      (typeTwoHahnPoly a i m) (typeTwoHahnPoly a j 0)
    rw [hahnMinorDiffOp_typeTwoHahnPoly_self, hahnWeightedInner_smul_left,
      typeTwoHahnPoly_zero, hahnMinorDiffOp_one, hahnWeightedInner_zero_right] at hsym
    rw [typeTwoHahnPoly_zero]
    exact (mul_eq_zero.mp hsym).resolve_left (typeTwoEigenvalue_pos ha i hm).ne'
  | succ k' =>
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hahnWeightedInner_typeTwoHahnPoly_of_lt b N ha hlt m (Nat.succ_pos k')
    · rw [hahnWeightedInner_comm]
      exact hahnWeightedInner_typeTwoHahnPoly_of_lt b N ha hgt (k' + 1) hm

/-- Orthogonality between a degree-one type-two eigenpolynomial `t_i = typeTwoDegOnePoly a i`
and any type-two Hahn eigenpolynomial `typeTwoHahnPoly a j m'` with `i ≠ j`. -/
theorem hahnWeightedInner_typeTwoDegOnePoly_typeTwoHahnPoly_eq_zero {n : ℕ} {a : Fin n → ℝ}
    {b : ℝ} (ha : ∀ r, 0 < a r) (N : ℕ) {i j : Fin n} (hij : i ≠ j) (m' : ℕ) :
    hahnWeightedInner a b N (typeTwoDegOnePoly a i) (typeTwoHahnPoly a j m') = 0 := by
  rw [typeTwoDegOnePoly_eq_neg_typeTwoHahnPoly_one, ← neg_one_smul ℝ,
    hahnWeightedInner_smul_left, hahnWeightedInner_typeTwoHahnPoly_eq_zero ha N hij le_rfl,
    mul_zero]

/-- Every positive-degree type-two Hahn eigenpolynomial `typeTwoHahnPoly a i m` (`1 ≤ m`) is
orthogonal to `1` when `a_r > 0`. -/
theorem hahnWeightedInner_one_typeTwoHahnPoly_eq_zero {n : ℕ} {a : Fin n → ℝ} {b : ℝ}
    (ha : ∀ r, 0 < a r) (N : ℕ) (i : Fin n) {m : ℕ} (hm : 1 ≤ m) :
    hahnWeightedInner a b N 1 (typeTwoHahnPoly a i m) = 0 := by
  have hsym := hahnWeightedInner_hahnMinorDiffOp_symm a b N i.1
    (1 : MvPolynomial (Fin n) ℝ) (typeTwoHahnPoly a i m)
  rw [hahnMinorDiffOp_typeTwoHahnPoly_self, hahnWeightedInner_smul_right,
    hahnMinorDiffOp_one, hahnWeightedInner_zero_left] at hsym
  exact (mul_eq_zero.mp hsym.symm).resolve_left (typeTwoEigenvalue_pos ha i hm).ne'

end TypeTwoOrthogonality

end Papers.arxiv_2305_09170
