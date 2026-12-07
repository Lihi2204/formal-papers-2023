module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hasan Arslan, Alnour Altoum, and Hilal Karakus
Arslan, "An Inversion Statistic on the Hyperoctahedral Group", arXiv:2307.05198 (v2),
https://arxiv.org/abs/2307.05198. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.SignedPermutation.CoxeterSystem
public import Papers.arxiv_2307_05198.InversionTable
public import Papers.arxiv_2307_05198.SignedInsertion

/-!
# Poincaré Polynomial, Mahonian Equidistribution, and Flag-Major Bijection on $B_n$

This module formalizes the Coxeter word-length tie-ins, the inversion-table proof of the type-$B_n$
Poincaré polynomial, the signed-insertion formulas and generating-function recurrences for the
slice-inversion statistic $\mathrm{inv}(w)$, the Mahonian equidistribution of $\mathrm{inv}$ and
the Adin–Roichman flag-major index $\mathrm{fmaj}$, the explicit statistic-preserving bijection
$\phi : B_n \to B_n$, and the complete $48$-element $B_3$ enumeration and bijection table from
Sections 2 and 3 of Hasan Arslan, Alnour Altoum, and Hilal Karakus Arslan, *"An Inversion Statistic
on the Hyperoctahedral Group"* (`arXiv:2307.05198v2`).

## Main declarations

- `invSum_eq_coxeterLength`, `invSum_one`, `invSum_longestElem`,
  `invSum_le_sq`, `invSum_eq_sq_iff`,
  `wordProd_exampleWord507185`, `isReduced_exampleWord507185`,
  `coxeterLength_examplePerm507185`: equality between `invSum` and Coxeter word length
  `(coxeterSystemB n).length`, longest-element specialization, and reduced-word verification in
  $B_8$.
- `sum_pow_invSum_eq_prod_qNumber`, `sum_pow_coxeterLength_eq_prod_qNumber`,
  `sum_pow_invSum_eq_prod_div`: Poincaré polynomial
  $\sum_{w \in B_n} q^{\mathrm{inv}(w)} = \prod_{i=1}^n [2i]_q$ proved directly via
  `invTableEquiv`, Coxeter-length form, and rational form
  $\prod_{i=1}^n (1 - q^{2i}) / (1 - q)$ for $q \ne 1$.
- `invSum_insertPosMax`, `invSum_insertPosMax_eq_sub_one`,
  `invSum_insertNegMax`, `invSum_insertMaxSigned`,
  `invTableBigEndian_example38Perm`,
  `invTableBigEndian_insertPosMax_example38Perm`,
  `invTableBigEndian_insertNegMax_example38Perm`,
  `sum_pow_invSum_insertPosMax`, `sum_pow_invSum_insertNegMax`,
  `sum_pow_invSum_insertPosMax_add_insertNegMax`,
  `sum_pow_invSum_insert_eq_qNumber_two_mul`, `sum_pow_invSum_succ`:
  signed maximum-insertion laws on `invSum`, worked $B_5 \to B_6$ inversion tables, and $q$-integer
  insertion recurrences over arbitrary semirings.
- `sum_pow_flagMajorIndex_eq_prod_qNumber`,
  `sum_pow_flagMajorIndex_eq_sum_pow_rootLength`,
  `sum_pow_invSum_eq_sum_pow_flagMajorIndex`, `flag2_rhs_prod_counterexample`,
  `invToFlag`, `invToFlag_eq_listProd`, `invToFlagEquiv`,
  `invToFlag_bijective`, `flagMajorIndex_invToFlag`,
  `invSum_eq_flagMajorIndex_invToFlag`,
  `rootLength_eq_flagMajorIndex_invToFlag`,
  `coxeterLength_eq_flagMajorIndex_invToFlag`: Mahonian equidistribution, explicit
  bijection $\phi(w) = \sigma_{n-1}^{a_{n-1}} \cdots \sigma_0^{a_0}$, and exact statistic
  preservation $\mathrm{inv}(w) = \mathrm{fmaj}(\phi(w))$.
- `signedVal_fromRank`, `invTable_fromRank`,
  `invTableBigEndian_fromRank`, `invToFlag_fromRank`,
  `b3Table1Data`, `b3_table1_complete`: computable rank-to-bijection bridges
  and complete verification of all $48$ ranked elements, inversion tables, and $\phi$-images in
  `SignedPerm 3`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2307.05198v2`):
- Coxeter reduced-word length and Example 3.2 (Section 2, lines 102–115; Section 3, lines
  265–272): `invSum_eq_coxeterLength`, `invSum_longestElem`,
  `invSum_le_sq`, `invSum_eq_sq_iff`,
  `wordProd_exampleWord507185`, `isReduced_exampleWord507185`,
  `coxeterLength_examplePerm507185`.
- Flag-major Mahonian identity (`\label{flag2}`, Section 2, lines 137–141; Section 3, lines
  514–520): `sum_pow_flagMajorIndex_eq_prod_qNumber`,
  `sum_pow_flagMajorIndex_eq_sum_pow_rootLength`,
  `flag2_rhs_prod_counterexample`.
- Theorem 3.6 (`\label{stanley}`, lines 465–481): `sum_pow_invSum_eq_prod_qNumber`,
  `sum_pow_coxeterLength_eq_prod_qNumber`, `sum_pow_invSum_eq_prod_div`.
- Lemma 3.7 (`\label{insertion}`, lines 485–491), Example 3.8 (lines 493–495), Corollary 3.9
  (`\label{suminsertions1}`, lines 498–504), and Equations (`\label{suminsertions2}`, lines
  506–512): `invSum_insertPosMax`, `invSum_insertPosMax_eq_sub_one`,
  `invSum_insertNegMax`, `invSum_insertMaxSigned`,
  `invTableBigEndian_example38Perm`, `invSum_example38Perm`,
  `invTableBigEndian_insertPosMax_example38Perm`,
  `invSum_insertPosMax_example38Perm`,
  `invTableBigEndian_insertNegMax_example38Perm`,
  `invSum_insertNegMax_example38Perm`, `sum_pow_invSum_insertPosMax`,
  `sum_pow_invSum_insertNegMax`,
  `sum_pow_invSum_insertPosMax_add_insertNegMax`,
  `sum_pow_invSum_insert_eq_qNumber_two_mul`, `sum_pow_invSum_succ`.
- Statistic-preserving bijection $\phi : B_n \to B_n$ (Section 1, line 76; Section 3, lines
  521–524): `sum_pow_invSum_eq_sum_pow_flagMajorIndex`, `invToFlag`,
  `invToFlag_eq_listProd`, `invToFlagEquiv`,
  `invToFlag_bijective`, `flagMajorIndex_invToFlag`,
  `invSum_eq_flagMajorIndex_invToFlag`,
  `rootLength_eq_flagMajorIndex_invToFlag`,
  `coxeterLength_eq_flagMajorIndex_invToFlag`.
- Example 3.10 and Table 1 (`\label{tab:table1}`, lines 525–573): `b3Table1Data`,
  `b3_table1_complete`.

## Formalization Notes

On the far right of Equation (`\label{flag2}`, line 139), $\prod_{i=1}^n q^{L(w)}$ appears as a
typographical slip for $\sum_{w \in B_n} q^{L(w)}$ (cf. line 476), leaving $w$ unbound and
indexing a product over $i \in \{1, \dots, n\}$; at $n = 1$ and $q = 2$, $\prod_{i=1}^1 2^{L(w)}
\in \{1, 2\} \ne 3 = [2]_2$, whereas $\sum_{w \in B_1} 2^{L(w)} = 3$ (see
`flag2_rhs_prod_counterexample` and
`sum_pow_flagMajorIndex_eq_sum_pow_rootLength`).
-/

@[expose] public section

namespace Papers.arxiv_2307_05198

open SignedPerm

/-! ### Coxeter word-length tie-ins and reduced-word benchmark in $B_8$ -/

section CoxeterWordLength

/-- The total slice-inversion count `invSum w` coincides with the canonical type-$B_n$ Coxeter word
length `(coxeterSystemB n).length w`. -/
theorem invSum_eq_coxeterLength {n : ℕ} (w : SignedPerm n) :
    invSum w = (coxeterSystemB n).length w := by
  rw [invSum_eq_rootLength, coxeterSystemB_length_eq_rootLength]

/-- The identity signed permutation has total slice-inversion count `0`. -/
@[simp]
theorem invSum_one (n : ℕ) : invSum (1 : SignedPerm n) = 0 := by
  rw [invSum_eq_rootLength, rootLength_one]

/-- The central longest element `longestElem n` has total slice-inversion count `n ^ 2`. -/
@[simp]
theorem invSum_longestElem (n : ℕ) : invSum (longestElem n) = n ^ 2 := by
  rw [invSum_eq_rootLength, rootLength_longestElem]

/-- Sharp upper bound `invSum w ≤ n ^ 2` for every `w : SignedPerm n`. -/
theorem invSum_le_sq {n : ℕ} (w : SignedPerm n) : invSum w ≤ n ^ 2 := by
  rw [invSum_eq_rootLength]
  exact rootLength_le_sq w

/-- A signed permutation `w : SignedPerm n` attains `invSum w = n ^ 2` if and only if
`w = longestElem n`. -/
theorem invSum_eq_sq_iff {n : ℕ} {w : SignedPerm n} :
    invSum w = n ^ 2 ↔ w = longestElem n := by
  rw [invSum_eq_rootLength, rootLength_eq_sq_iff]

/-- In the canonical type-$B_8$ Coxeter system `coxeterSystemB 8`, the word product of
`exampleWord507185` equals `examplePerm507185` ($[2, 4, 1, -3, 6, 7, -5, 8] \in B_8$). -/
theorem wordProd_exampleWord507185 :
    (coxeterSystemB 8).wordProd exampleWord507185 = examplePerm507185 := by
  rw [coxeterSystemB_wordProd, prod_map_simpleGen_exampleWord507185]

/-- The $19$-letter canonical generator word `exampleWord507185` is a reduced word in
`coxeterSystemB 8`. -/
theorem isReduced_exampleWord507185 : (coxeterSystemB 8).IsReduced exampleWord507185 := by
  rw [coxeterSystemB_isReduced_iff]
  exact rootLength_prod_exampleWord507185

/-- The Coxeter word length of `examplePerm507185` in `coxeterSystemB 8` equals `19`. -/
theorem coxeterLength_examplePerm507185 :
    (coxeterSystemB 8).length examplePerm507185 = 19 := by
  rw [coxeterSystemB_length_eq_rootLength, rootLength_examplePerm507185]

end CoxeterWordLength

/-! ### Poincaré polynomial of $B_n$ via the inversion-table bijection -/

section PoincarePolynomial

private lemma prod_range_qNumber_eq_prod_Icc {R : Type*} [CommSemiring R] (n : ℕ) (q : R) :
    (∏ i ∈ Finset.range n, qNumber (2 * (i + 1)) q) =
      ∏ i ∈ Finset.Icc 1 n, qNumber (2 * i) q := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, Finset.prod_Icc_succ_top (Nat.le_add_left 1 m)]

/-- Poincaré polynomial of the hyperoctahedral group `SignedPerm n` over any commutative semiring
`R`, proved directly by transporting `invSum` across the inversion-table bijection `invTableEquiv`
onto bounded $B_n$-type digit tuples:
$$\sum_{w \in B_n} q^{\mathrm{inv}(w)} = \prod_{i=1}^n [2i]_q.$$ -/
theorem sum_pow_invSum_eq_prod_qNumber {R : Type*} [CommSemiring R] (n : ℕ) (q : R) :
    (∑ w : SignedPerm n, q ^ invSum w) =
      ∏ i ∈ Finset.Icc 1 n, qNumber (2 * i) q := by
  have hsum :
      (∑ w : SignedPerm n, q ^ invSum w) =
        ∑ w : SignedPerm n, q ^ (∑ k : Fin n, (invTableEquiv n w k).val) := by
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [invTableEquiv_apply, sum_invTable_eq_invSum]
  rw [hsum, Equiv.sum_comp (invTableEquiv n) (fun d ↦ q ^ (∑ k : Fin n, (d k).val)),
    sum_pow_digitSum_eq_prod_qNumber, prod_range_qNumber_eq_prod_Icc]

/-- Poincaré polynomial of the Coxeter word length `(coxeterSystemB n).length` on `SignedPerm n`
over any commutative semiring `R`:
$$\sum_{w \in B_n} q^{\ell_S(w)} = \prod_{i=1}^n [2i]_q.$$ -/
theorem sum_pow_coxeterLength_eq_prod_qNumber {R : Type*} [CommSemiring R] (n : ℕ) (q : R) :
    (∑ w : SignedPerm n, q ^ (coxeterSystemB n).length w) =
      ∏ i ∈ Finset.Icc 1 n, qNumber (2 * i) q := by
  simp_rw [← invSum_eq_coxeterLength]
  exact sum_pow_invSum_eq_prod_qNumber n q

/-- Rational closed form of the Poincaré polynomial of `invSum` on `SignedPerm n` over a field `K`
for $q \ne 1$:
$$\sum_{w \in B_n} q^{\mathrm{inv}(w)} = \prod_{i=1}^n \frac{1 - q^{2i}}{1 - q}.$$ -/
theorem sum_pow_invSum_eq_prod_div {K : Type*} [Field K] (n : ℕ) {q : K} (hq : q ≠ 1) :
    (∑ w : SignedPerm n, q ^ invSum w) =
      ∏ i ∈ Finset.Icc 1 n, (1 - q ^ (2 * i)) / (1 - q) := by
  rw [sum_pow_invSum_eq_prod_qNumber]
  exact Finset.prod_congr rfl fun i _ ↦ qNumber_eq_div (2 * i) hq

end PoincarePolynomial

/-! ### Signed maximum insertion laws, $B_5 \to B_6$ inversion tables, and $q$-recurrences -/

section InversionInsertion

/-- Inserting $+(m + 1)$ into `π : SignedPerm m` at space `i : Fin (m + 1)` increases `invSum` by
`m - i.val`:
$$\mathrm{inv}(\pi_{m+1, i}) = m - i + \mathrm{inv}(\pi).$$ -/
theorem invSum_insertPosMax {m : ℕ} (π : SignedPerm m) (i : Fin (m + 1)) :
    invSum (insertPosMax π i) = m - i.val + invSum π := by
  rw [invSum_eq_rootLength, invSum_eq_rootLength, rootLength_insertPosMax]

/-- Equivalent $(m + 1) - i - 1$ formulation of `invSum_insertPosMax`:
$$\mathrm{inv}(\pi_{m+1, i}) = (m + 1) - i - 1 + \mathrm{inv}(\pi).$$ -/
theorem invSum_insertPosMax_eq_sub_one {m : ℕ} (π : SignedPerm m) (i : Fin (m + 1)) :
    invSum (insertPosMax π i) = (m + 1) - i.val - 1 + invSum π := by
  rw [invSum_eq_rootLength, invSum_eq_rootLength, rootLength_insertPosMax_eq_sub_one]

/-- Inserting $-(m + 1)$ into `π : SignedPerm m` at space `i : Fin (m + 1)` increases `invSum` by
`(m + 1) + i.val`:
$$\mathrm{inv}(\pi_{-(m+1), i}) = (m + 1) + i + \mathrm{inv}(\pi).$$ -/
theorem invSum_insertNegMax {m : ℕ} (π : SignedPerm m) (i : Fin (m + 1)) :
    invSum (insertNegMax π i) = (m + 1) + i.val + invSum π := by
  rw [invSum_eq_rootLength, invSum_eq_rootLength, rootLength_insertNegMax]

/-- Unified signed maximum-insertion formula for `invSum` on `insertMaxSigned π neg i`. -/
theorem invSum_insertMaxSigned {m : ℕ} (π : SignedPerm m) (neg : Bool) (i : Fin (m + 1)) :
    invSum (insertMaxSigned π neg i) =
      (if neg then (m + 1) + i.val else m - i.val) + invSum π := by
  rw [invSum_eq_rootLength, invSum_eq_rootLength, rootLength_insertMaxSigned]

/-- The big-endian inversion table of `example38Perm` ($[-3, 1, 2, -4, -5] \in B_5$) is
`(9 : 7 : 1 : 1 : 1)`. -/
theorem invTableBigEndian_example38Perm :
    invTableBigEndian example38Perm = ![9, 7, 1, 1, 1] := by
  ext i
  rw [invTableBigEndian_apply, invAt_eq_combinatorial]
  fin_cases i <;> decide

/-- The total slice-inversion count `invSum` of `example38Perm` ($[-3, 1, 2, -4, -5] \in B_5$)
equals `19`. -/
theorem invSum_example38Perm : invSum example38Perm = 19 := by
  rw [invSum_eq_rootLength, rootLength_example38Perm]

/-- Inserting `+6` at space `2` into `example38Perm` yields big-endian inversion table
`(10 : 8 : 2 : 0 : 1 : 1)` on $[-3, 1, 6, 2, -4, -5] \in B_6$. -/
theorem invTableBigEndian_insertPosMax_example38Perm :
    invTableBigEndian (insertPosMax example38Perm 2) = ![10, 8, 2, 0, 1, 1] := by
  ext i
  rw [invTableBigEndian_apply, invAt_eq_combinatorial]
  fin_cases i <;> decide

/-- Inserting `+6` at space `2` into `example38Perm` yields total slice-inversion count `22`. -/
theorem invSum_insertPosMax_example38Perm :
    invSum (insertPosMax example38Perm 2) = 22 := by
  rw [invSum_insertPosMax, invSum_example38Perm]
  rfl

/-- Inserting `-6` at space `2` into `example38Perm` yields big-endian inversion table
`(10 : 8 : 2 : 5 : 1 : 1)` on $[-3, 1, -6, 2, -4, -5] \in B_6$. -/
theorem invTableBigEndian_insertNegMax_example38Perm :
    invTableBigEndian (insertNegMax example38Perm 2) = ![10, 8, 2, 5, 1, 1] := by
  ext i
  rw [invTableBigEndian_apply, invAt_eq_combinatorial]
  fin_cases i <;> decide

/-- Inserting `-6` at space `2` into `example38Perm` yields total slice-inversion count `27`. -/
theorem invSum_insertNegMax_example38Perm :
    invSum (insertNegMax example38Perm 2) = 27 := by
  rw [invSum_insertNegMax, invSum_example38Perm]
  rfl

end InversionInsertion

section InversionInsertionSumSemiring

variable {R : Type*} [Semiring R]

/-- Summing $q^{\mathrm{inv}(\pi_{m+1, i})}$ over all insertion spaces `i : Fin (m + 1)` yields
$[m + 1]_q \, q^{\mathrm{inv}(\pi)}$ in any semiring `R`. -/
theorem sum_pow_invSum_insertPosMax {m : ℕ} (π : SignedPerm m) (q : R) :
    (∑ i : Fin (m + 1), q ^ invSum (insertPosMax π i)) =
      qNumber (m + 1) q * q ^ invSum π := by
  simp_rw [invSum_eq_rootLength]
  exact sum_pow_rootLength_insertPosMax π q

/-- Summing $q^{\mathrm{inv}(\pi_{-(m+1), i})}$ over all insertion spaces `i : Fin (m + 1)` yields
$q^{m+1} [m + 1]_q \, q^{\mathrm{inv}(\pi)}$ in any semiring `R`. -/
theorem sum_pow_invSum_insertNegMax {m : ℕ} (π : SignedPerm m) (q : R) :
    (∑ i : Fin (m + 1), q ^ invSum (insertNegMax π i)) =
      q ^ (m + 1) * qNumber (m + 1) q * q ^ invSum π := by
  simp_rw [invSum_eq_rootLength]
  exact sum_pow_rootLength_insertNegMax π q

/-- Combined positive and negative insertion sum
$\sum_{i=0}^m (q^{\mathrm{inv}(\pi_{m+1, i})} + q^{\mathrm{inv}(\pi_{-(m+1), i})}) =
([m + 1]_q + q^{m+1}[m + 1]_q) q^{\mathrm{inv}(\pi)}$ in any semiring `R`. -/
theorem sum_pow_invSum_insertPosMax_add_insertNegMax {m : ℕ} (π : SignedPerm m) (q : R) :
    (∑ i : Fin (m + 1),
        (q ^ invSum (insertPosMax π i) + q ^ invSum (insertNegMax π i))) =
      (qNumber (m + 1) q + q ^ (m + 1) * qNumber (m + 1) q) * q ^ invSum π := by
  rw [Finset.sum_add_distrib, sum_pow_invSum_insertPosMax, sum_pow_invSum_insertNegMax, ← add_mul]

/-- Combined positive and negative insertion sum simplified via
$[m + 1]_q + q^{m+1}[m + 1]_q = [2(m + 1)]_q$ in any semiring `R`. -/
theorem sum_pow_invSum_insert_eq_qNumber_two_mul {m : ℕ} (π : SignedPerm m) (q : R) :
    (∑ i : Fin (m + 1),
        (q ^ invSum (insertPosMax π i) + q ^ invSum (insertNegMax π i))) =
      qNumber (2 * (m + 1)) q * q ^ invSum π := by
  rw [sum_pow_invSum_insertPosMax_add_insertNegMax, qNumber_add_pow_mul, ← two_mul]

/-- Recursive generating-function identity
$\sum_{w \in B_{m+1}} q^{\mathrm{inv}(w)} = [2(m + 1)]_q \sum_{\tau \in B_m} q^{\mathrm{inv}(\tau)}$
over any semiring `R`. -/
theorem sum_pow_invSum_succ (m : ℕ) (q : R) :
    (∑ w : SignedPerm (m + 1), q ^ invSum w) =
      qNumber (2 * (m + 1)) q * ∑ τ : SignedPerm m, q ^ invSum τ := by
  simp_rw [invSum_eq_rootLength]
  exact sum_pow_rootLength_succ m q

end InversionInsertionSumSemiring

/-! ### Mahonian equidistribution and explicit bijection $\phi : B_n \to B_n$ -/

section MahonianEquidistribution

/-- Generating-function product formula for the Adin–Roichman flag-major index on `SignedPerm n`
in $q$-integer form over any commutative semiring `R`:
$$\sum_{w \in B_n} q^{\mathrm{fmaj}(w)} = \prod_{i=1}^n [2i]_q.$$ -/
theorem sum_pow_flagMajorIndex_eq_prod_qNumber {R : Type*} [CommSemiring R] (n : ℕ) (q : R) :
    (∑ w : SignedPerm n, q ^ flagMajorIndex w) =
      ∏ i ∈ Finset.Icc 1 n, qNumber (2 * i) q := by
  rw [sum_pow_flagMajorIndex]
  exact Finset.prod_congr rfl fun i _ ↦ (qNumber_def (2 * i) q).symm

/-- Mahonian equidistribution of the Adin–Roichman flag-major index `flagMajorIndex` and the
type-$B_n$ root-inversion length `rootLength` over any commutative semiring `R`:
$$\sum_{w \in B_n} q^{\mathrm{fmaj}(w)} = \sum_{w \in B_n} q^{L(w)}.$$ -/
theorem sum_pow_flagMajorIndex_eq_sum_pow_rootLength {R : Type*} [CommSemiring R]
    (n : ℕ) (q : R) :
    (∑ w : SignedPerm n, q ^ flagMajorIndex w) = ∑ w : SignedPerm n, q ^ rootLength w := by
  rw [sum_pow_flagMajorIndex_eq_prod_qNumber, sum_pow_rootLength_eq_prod_qNumber]

/-- Equidistribution of the total slice-inversion statistic `invSum` and the Adin–Roichman
flag-major index `flagMajorIndex` over any commutative semiring `R`:
$$\sum_{w \in B_n} q^{\mathrm{inv}(w)} = \sum_{w \in B_n} q^{\mathrm{fmaj}(w)}.$$ -/
theorem sum_pow_invSum_eq_sum_pow_flagMajorIndex {R : Type*} [CommSemiring R]
    (n : ℕ) (q : R) :
    (∑ w : SignedPerm n, q ^ invSum w) = ∑ w : SignedPerm n, q ^ flagMajorIndex w := by
  rw [sum_pow_invSum_eq_prod_qNumber, sum_pow_flagMajorIndex_eq_prod_qNumber]

/-- Counterexample showing that at $n = 1$ and $q = 2$, the product $\prod_{i=1}^1 2^{L(w)}$ never
equals $\prod_{i=1}^1 [2i]_2 = 3$ for any $w \in B_1$ (since $2^{L(w)} \in \{1, 2\}$), whereas
$\sum_{w \in B_1} 2^{L(w)} = 3$. -/
theorem flag2_rhs_prod_counterexample :
    ∀ w : SignedPerm 1,
      (∏ _i ∈ Finset.Icc 1 1, (2 : ℕ) ^ rootLength w) ≠
        ∏ i ∈ Finset.Icc 1 1, qNumber (2 * i) (2 : ℕ) := by
  intro w
  have hle : rootLength w ≤ 1 := by simpa using rootLength_le_sq w
  have hrhs : (∏ i ∈ Finset.Icc 1 1, qNumber (2 * i) (2 : ℕ)) = 3 := by decide
  rw [hrhs, Finset.Icc_self, Finset.prod_singleton]
  interval_cases rootLength w <;> decide

end MahonianEquidistribution

section InvToFlagBijection

/-- Explicit statistic-preserving map $\phi : B_n \to B_n$ sending `w : SignedPerm n` with
little-endian inversion table $I(w) = (a_{n-1} : \dots : a_1 : a_0)$ (`invTable w`) to the flag
generator product $\sigma_{n-1}^{a_{n-1}} \cdots \sigma_1^{a_1} \sigma_0^{a_0}$. -/
noncomputable def invToFlag {n : ℕ} (w : SignedPerm n) : SignedPerm n :=
  ofFlagExponents (invTable w)

lemma invToFlag_def {n : ℕ} (w : SignedPerm n) :
    invToFlag w = ofFlagExponents (invTable w) := rfl

/-- Explicit descending flag-generator product expansion
$\phi(w) = \sigma_{n-1}^{a_{n-1}} \cdots \sigma_1^{a_1} \sigma_0^{a_0}$ of `invToFlag w`. -/
theorem invToFlag_eq_listProd {n : ℕ} (w : SignedPerm n) :
    invToFlag w = ((List.finRange n).reverse.map fun k ↦ flagGen k ^ (invTable w k).val).prod := by
  rw [invToFlag_def, ofFlagExponents_eq_listProd]

/-- Two-sided equivalence `SignedPerm n ≃ SignedPerm n` realizing $\phi = \mathrm{invToFlag}$ by
composing `invTableEquiv n` with `(flagExponentsEquiv n).symm`. -/
noncomputable def invToFlagEquiv (n : ℕ) : SignedPerm n ≃ SignedPerm n :=
  (invTableEquiv n).trans (flagExponentsEquiv n).symm

lemma invToFlagEquiv_def (n : ℕ) :
    invToFlagEquiv n = (invTableEquiv n).trans (flagExponentsEquiv n).symm := rfl

@[simp, grind =]
lemma invToFlagEquiv_apply {n : ℕ} (w : SignedPerm n) :
    invToFlagEquiv n w = invToFlag w := rfl

@[simp, grind =]
lemma invToFlagEquiv_symm_apply {n : ℕ} (u : SignedPerm n) :
    (invToFlagEquiv n).symm u = fromInvTable (flagExponentsEquiv n u) := rfl

/-- The map `invToFlag : SignedPerm n → SignedPerm n` is a bijection. -/
theorem invToFlag_bijective (n : ℕ) : Function.Bijective (invToFlag (n := n)) :=
  (invToFlagEquiv n).bijective

/-- Extracting the flag exponents of `invToFlag w` recovers the little-endian inversion table
`invTable w`. -/
@[simp]
theorem flagExponentsEquiv_invToFlag {n : ℕ} (w : SignedPerm n) :
    flagExponentsEquiv n (invToFlag w) = invTable w := by
  rw [invToFlag_def, flagExponentsEquiv_ofFlagExponents]

/-- `invToFlag` fixes the identity signed permutation `1 : SignedPerm n`. -/
@[simp]
theorem invToFlag_one (n : ℕ) : invToFlag (1 : SignedPerm n) = 1 := by
  have hsum : ∑ i : Fin n, invAt (1 : SignedPerm n) i = 0 := by
    rw [← invSum_def, invSum_one]
  have hzero : ∀ i : Fin n, invAt (1 : SignedPerm n) i = 0 := fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Nat.zero_le _).mp hsum i (Finset.mem_univ i)
  rw [invToFlag_eq_listProd]
  have hones :
      ((List.finRange n).reverse.map fun k : Fin n ↦
          flagGen k ^ (invTable (1 : SignedPerm n) k).val) =
        (List.finRange n).reverse.map fun _ ↦ (1 : SignedPerm n) := by
    refine List.map_congr_left fun k _ ↦ ?_
    rw [val_invTable, hzero, pow_zero]
  rw [hones]
  simp

/-- The bijection `invToFlag` transports the slice-inversion statistic `invSum` to the
Adin–Roichman flag-major index: $\mathrm{fmaj}(\phi(w)) = \mathrm{inv}(w)$. -/
@[simp]
theorem flagMajorIndex_invToFlag {n : ℕ} (w : SignedPerm n) :
    flagMajorIndex (invToFlag w) = invSum w := by
  rw [invToFlag_def, flagMajorIndex_ofFlagExponents, sum_invTable_eq_invSum]

/-- Symmetric form $\mathrm{inv}(w) = \mathrm{fmaj}(\phi(w))$ of statistic preservation under
`invToFlag`. -/
theorem invSum_eq_flagMajorIndex_invToFlag {n : ℕ} (w : SignedPerm n) :
    invSum w = flagMajorIndex (invToFlag w) :=
  (flagMajorIndex_invToFlag w).symm

/-- For every `w : SignedPerm n`, the root-inversion length `rootLength w` equals
`flagMajorIndex (invToFlag w)`. -/
theorem rootLength_eq_flagMajorIndex_invToFlag {n : ℕ} (w : SignedPerm n) :
    rootLength w = flagMajorIndex (invToFlag w) := by
  rw [flagMajorIndex_invToFlag, invSum_eq_rootLength]

/-- For every `w : SignedPerm n`, the Coxeter word length `(coxeterSystemB n).length w` equals
`flagMajorIndex (invToFlag w)`. -/
theorem coxeterLength_eq_flagMajorIndex_invToFlag {n : ℕ} (w : SignedPerm n) :
    (coxeterSystemB n).length w = flagMajorIndex (invToFlag w) := by
  rw [flagMajorIndex_invToFlag, invSum_eq_coxeterLength]

end InvToFlagBijection

/-! ### Computable rank bridges and complete $48$-element $B_3$ enumeration table -/

section RankBridgesAndB3Table

/-- Computable formula for the signed values of `fromRank n k` via `reconstructEntry` and
`radixDigits n (k - 1)`. -/
theorem signedVal_fromRank (n k : ℕ) (m : Fin n) :
    (fromRank n k).signedVal m = reconstructEntry (radixDigits n (k - 1)) m := by
  rw [fromRank_def, signedVal_fromInvTable]

/-- The little-endian inversion table of `fromRank n k` equals `radixDigits n (k - 1)`. -/
@[simp]
theorem invTable_fromRank (n k : ℕ) :
    invTable (fromRank n k) = radixDigits n (k - 1) := by
  rw [fromRank_def, invTable_fromInvTable]

/-- Computable formula for the big-endian inversion table of `fromRank n k` via `radixToBigEndian`
and `radixDigits n (k - 1)`. -/
theorem invTableBigEndian_fromRank (n k : ℕ) :
    invTableBigEndian (fromRank n k) = radixToBigEndian (radixDigits n (k - 1)) := by
  rw [← radixToBigEndian_invTable, invTable_fromRank]

/-- Computable formula for `invToFlag (fromRank n k)` as `ofFlagExponents (radixDigits n (k - 1))`.
-/
theorem invToFlag_fromRank (n k : ℕ) :
    invToFlag (fromRank n k) = ofFlagExponents (radixDigits n (k - 1)) := by
  rw [invToFlag_def, invTable_fromRank]

/-- Complete enumeration dataset of all `48` elements of `SignedPerm 3` ordered by 1-based rank
`r.val + 1` (`r : Fin 48`), recording at each row `(w_vals, I_vals, phi_vals)` the one-line signed
values of `w = fromRank 3 (r.val + 1)`, its big-endian inversion table `invTableBigEndian w`, and
the one-line signed values of `invToFlag w`. -/
def b3Table1Data (r : Fin 48) : (Fin 3 → ℤ) × (Fin 3 → ℕ) × (Fin 3 → ℤ) :=
  match r.val with
  | 0 => (![1, 2, 3], ![0, 0, 0], ![1, 2, 3])
  | 1 => (![-1, 2, 3], ![0, 0, 1], ![-1, 2, 3])
  | 2 => (![2, 1, 3], ![0, 1, 0], ![-2, 1, 3])
  | 3 => (![-2, 1, 3], ![0, 1, 1], ![2, 1, 3])
  | 4 => (![2, -1, 3], ![0, 2, 0], ![-1, -2, 3])
  | 5 => (![-2, -1, 3], ![0, 2, 1], ![1, -2, 3])
  | 6 => (![1, -2, 3], ![0, 3, 0], ![2, -1, 3])
  | 7 => (![-1, -2, 3], ![0, 3, 1], ![-2, -1, 3])
  | 8 => (![1, 3, 2], ![1, 0, 0], ![-3, 1, 2])
  | 9 => (![-1, 3, 2], ![1, 0, 1], ![3, 1, 2])
  | 10 => (![3, 1, 2], ![1, 1, 0], ![-1, -3, 2])
  | 11 => (![-3, 1, 2], ![1, 1, 1], ![1, -3, 2])
  | 12 => (![3, -1, 2], ![1, 2, 0], ![3, -1, 2])
  | 13 => (![-3, -1, 2], ![1, 2, 1], ![-3, -1, 2])
  | 14 => (![1, -3, 2], ![1, 3, 0], ![1, 3, 2])
  | 15 => (![-1, -3, 2], ![1, 3, 1], ![-1, 3, 2])
  | 16 => (![2, 3, 1], ![2, 0, 0], ![-2, -3, 1])
  | 17 => (![-2, 3, 1], ![2, 0, 1], ![2, -3, 1])
  | 18 => (![3, 2, 1], ![2, 1, 0], ![3, -2, 1])
  | 19 => (![-3, 2, 1], ![2, 1, 1], ![-3, -2, 1])
  | 20 => (![3, -2, 1], ![2, 2, 0], ![2, 3, 1])
  | 21 => (![-3, -2, 1], ![2, 2, 1], ![-2, 3, 1])
  | 22 => (![2, -3, 1], ![2, 3, 0], ![-3, 2, 1])
  | 23 => (![-2, -3, 1], ![2, 3, 1], ![3, 2, 1])
  | 24 => (![2, 3, -1], ![3, 0, 0], ![-1, -2, -3])
  | 25 => (![-2, 3, -1], ![3, 0, 1], ![1, -2, -3])
  | 26 => (![3, 2, -1], ![3, 1, 0], ![2, -1, -3])
  | 27 => (![-3, 2, -1], ![3, 1, 1], ![-2, -1, -3])
  | 28 => (![3, -2, -1], ![3, 2, 0], ![1, 2, -3])
  | 29 => (![-3, -2, -1], ![3, 2, 1], ![-1, 2, -3])
  | 30 => (![2, -3, -1], ![3, 3, 0], ![-2, 1, -3])
  | 31 => (![-2, -3, -1], ![3, 3, 1], ![2, 1, -3])
  | 32 => (![1, 3, -2], ![4, 0, 0], ![3, -1, -2])
  | 33 => (![-1, 3, -2], ![4, 0, 1], ![-3, -1, -2])
  | 34 => (![3, 1, -2], ![4, 1, 0], ![1, 3, -2])
  | 35 => (![-3, 1, -2], ![4, 1, 1], ![-1, 3, -2])
  | 36 => (![3, -1, -2], ![4, 2, 0], ![-3, 1, -2])
  | 37 => (![-3, -1, -2], ![4, 2, 1], ![3, 1, -2])
  | 38 => (![1, -3, -2], ![4, 3, 0], ![-1, -3, -2])
  | 39 => (![-1, -3, -2], ![4, 3, 1], ![1, -3, -2])
  | 40 => (![1, 2, -3], ![5, 0, 0], ![2, 3, -1])
  | 41 => (![-1, 2, -3], ![5, 0, 1], ![-2, 3, -1])
  | 42 => (![2, 1, -3], ![5, 1, 0], ![-3, 2, -1])
  | 43 => (![-2, 1, -3], ![5, 1, 1], ![3, 2, -1])
  | 44 => (![2, -1, -3], ![5, 2, 0], ![-2, -3, -1])
  | 45 => (![-2, -1, -3], ![5, 2, 1], ![2, -3, -1])
  | 46 => (![1, -2, -3], ![5, 3, 0], ![3, -2, -1])
  | _ => (![-1, -2, -3], ![5, 3, 1], ![-3, -2, -1])

/-- Complete verification of all `48` ranked elements `w = fromRank 3 (r.val + 1)` of
`SignedPerm 3`: each row's one-line signed values, big-endian inversion table, `invToFlag` image,
and statistic equality `invSum w = flagMajorIndex (invToFlag w)` match `b3Table1Data r`. -/
theorem b3_table1_complete :
    ∀ r : Fin 48,
      let w := fromRank 3 (r.val + 1)
      w.signedVal = (b3Table1Data r).1 ∧
        invTableBigEndian w = (b3Table1Data r).2.1 ∧
        (invToFlag w).signedVal = (b3Table1Data r).2.2 ∧
        invSum w = flagMajorIndex (invToFlag w) := by
  have hw : ∀ r : Fin 48,
      (fun m : Fin 3 ↦ reconstructEntry (radixDigits 3 r.val) m) = (b3Table1Data r).1 := by
    decide
  have hI : ∀ r : Fin 48, radixToBigEndian (radixDigits 3 r.val) = (b3Table1Data r).2.1 := by
    decide
  have hphi : ∀ r : Fin 48,
      (ofFlagExponents (radixDigits 3 r.val)).signedVal = (b3Table1Data r).2.2 := by
    decide
  intro r
  refine ⟨?_, ?_, ?_, invSum_eq_flagMajorIndex_invToFlag _⟩
  · ext m
    rw [signedVal_fromRank, Nat.add_sub_cancel, congrFun (hw r) m]
  · rw [invTableBigEndian_fromRank, Nat.add_sub_cancel, hI r]
  · rw [invToFlag_fromRank, Nat.add_sub_cancel, hphi r]

end RankBridgesAndB3Table

end Papers.arxiv_2307_05198
