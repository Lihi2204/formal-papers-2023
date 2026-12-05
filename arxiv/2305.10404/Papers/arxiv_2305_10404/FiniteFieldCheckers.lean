module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Om Prakash, Shikha Patel, Habibul Islam,
   "$\mathbb{F}_q\mathcal{R}$-skew cyclic codes and their application to quantum codes",
   arXiv:2305.10404 (v1), https://arxiv.org/abs/2305.10404. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Data.Fintype.Prod
public import Papers.arxiv_2305_10404.SkewDualContaining

import Mathlib.Tactic.FinCases

/-!
# Polynomial Checkers, Exact Gray/CSS Parameter Lemmas, and $\mathbb{F}_{25}, \mathbb{F}_{49}$

Reusable computational infrastructure for Section 5 Example 2 and Table 1 of Om Prakash, Shikha
Patel, and Habibul Islam, *"$\mathbb{F}_q\mathcal{R}$-skew cyclic codes and their application to
quantum codes"* (`arXiv:2305.10404v1`), under standard Lean axioms:

1. **Polynomial coefficient-table checkers and algebraic reductions**:
   `polyOfCoeff`, `skewPolyOfCoeff`, `commPoly_mul_eq_X_pow_sub_C`,
   `commPoly_mul_eq_X_pow_sub_one`, `X_pow_sub_one_dvd_of_dvd`,
   `X_pow_sub_one_pow_char_pow`, `X_pow_sub_four_mul_sub_two_mul_sub_one_char_seven`,
   `reverse_X_pow_sub_four_char_seven`, `skewPoly_mul_eq_X_pow_sub_one`,
   `skewDagger_mul_eq_mul_X_pow_sub_one_add`, `skewDagger_mul_eq_mul_X_pow_sub_one`, and
   refutation helpers `not_exists_mul_X_pow_sub_one_of_eq_mul_add` and
   `not_exists_mul_eq_X_pow_sub_one_of_coeff_zero_eq_zero`.
2. **Exact classical and quantum CSS parameter lemmas**:
   `finrank_mixedGrayCode_cyclic_skew`, `two_le_hammingNorm_mixedGrayCode_cyclic_skew`,
   `weightTwo_grayCodeword_props`, `hasCodeParameters_mixedGrayCode_cyclic_skew_of_weightTwo`,
   `hasQuantumParameters_cssCode_cyclic_skew_of_weightTwo`.
3. **Concrete finite fields $\mathbb{F}_{25}$ and $\mathbb{F}_{49}$**:
   `F25` (`QuadraticAlgebra (ZMod 5) 3 1`, Conway polynomial $w^2 + 4w + 2 = 0$) and
   `F49` (`QuadraticAlgebra (ZMod 7) 4 1`, Conway polynomial $w^2 + 6w + 3 = 0$), with Frobenius
   automorphisms `frobF25` ($a \mapsto a^5$) and `frobF49` ($a \mapsto a^7$) and primitive
   elements `F25.w` (order $24$) and `F49.w` (order $48$).

## Main declarations

* `Papers.arxiv_2305_10404.polyOfCoeff`,
  `Papers.arxiv_2305_10404.skewPolyOfCoeff`,
  `Papers.arxiv_2305_10404.commPoly_mul_eq_X_pow_sub_C`,
  `Papers.arxiv_2305_10404.skewPoly_mul_eq_X_pow_sub_one`,
  `Papers.arxiv_2305_10404.skewDagger_mul_eq_mul_X_pow_sub_one`,
  `Papers.arxiv_2305_10404.skewDagger_mul_eq_mul_X_pow_sub_one_add`,
  `Papers.arxiv_2305_10404.not_exists_mul_X_pow_sub_one_of_eq_mul_add`.
* `Papers.arxiv_2305_10404.hasCodeParameters_mixedGrayCode_cyclic_skew_of_weightTwo`,
  `Papers.arxiv_2305_10404.hasQuantumParameters_cssCode_cyclic_skew_of_weightTwo`.
* `Papers.arxiv_2305_10404.F25`, `Papers.arxiv_2305_10404.F25.w`,
  `Papers.arxiv_2305_10404.frobF25`, `Papers.arxiv_2305_10404.card_F25`,
  `Papers.arxiv_2305_10404.F25.w_order`.
* `Papers.arxiv_2305_10404.F49`, `Papers.arxiv_2305_10404.F49.w`,
  `Papers.arxiv_2305_10404.frobF49`, `Papers.arxiv_2305_10404.card_F49`,
  `Papers.arxiv_2305_10404.F49.w_order`.

## Source correspondence & formalization notes

* `Quantum_codes_from_FqR-skew_cyclic_codes.tex`:
  supporting checkers and field constructions for Section 5 Example 2 (lines 413–471) and
  Table 1 (`\label{tab2}`, lines 476–528). Note that `arXiv:2305.10404v1` omits the defining
  minimal polynomials for $\mathbb{F}_{25}$ and $\mathbb{F}_{49}$ in Table 1; we instantiate
  them using the standard Conway primitive polynomials $w^2 + 4w + 2$ ($\mathbb{F}_{25}$) and
  $w^2 + 6w + 3$ ($\mathbb{F}_{49}$, uniquely forced by Table 1 Row 7).
* Note: Concrete refutations appear in `Section5Example2.lean`, `Table1Ternary.lean`, and
  `Table1HigherFields.lean`.
-/

public section

open Matrix TauCeti TauCeti.OreExtension
open scoped Polynomial

namespace Papers.arxiv_2305_10404

/-! ### 1. Commutative and skew polynomial coefficient-table checkers -/

section CommPolyCheckers

variable {F : Type*} [Field F]

/-- Commutative polynomial of degree at most `D` built from a coefficient table `c : ℕ → F`. -/
@[expose] noncomputable def polyOfCoeff (D : ℕ) (c : ℕ → F) : F[X] :=
  ∑ k ∈ Finset.range (D + 1), Polynomial.monomial k (c k)

/-- Definitional expansion of `polyOfCoeff`. -/
theorem polyOfCoeff_def (D : ℕ) (c : ℕ → F) :
    polyOfCoeff D c = ∑ k ∈ Finset.range (D + 1), Polynomial.monomial k (c k) := rfl

private lemma poly_data_from_sum {p : F[X]} {D : ℕ} {c : ℕ → F}
    (hp : p = polyOfCoeff D c) (hc : ∀ k, D + 1 ≤ k → c k = 0) :
    (∀ k, p.coeff k = c k) ∧ p.natDegree ≤ D := by
  have hcoeff : ∀ k, p.coeff k = c k := fun k ↦ by
    rw [hp, polyOfCoeff_def, Polynomial.finsetSum_coeff]; simp_rw [Polynomial.coeff_monomial]
    by_cases hk : k < D + 1
    · exact (Finset.sum_eq_single k (fun i _ hi ↦ by simp [hi])
        (fun hm ↦ absurd (Finset.mem_range.mpr hk) hm)).trans (by simp)
    · rw [Finset.sum_eq_zero fun i hi ↦ by
        have := Finset.mem_range.mp hi; simp [show i ≠ k by omega]]
      exact (hc k (by omega)).symm
  exact ⟨hcoeff, Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    fun k hk ↦ (hcoeff k).trans (hc k hk)⟩

/-- Exact degree of a commutative polynomial matching `polyOfCoeff D c` with `c D ≠ 0`. -/
theorem natDegree_polyOfCoeff_eq {p : F[X]} {D : ℕ} {c : ℕ → F}
    (hp : p = polyOfCoeff D c) (hc : ∀ k, D + 1 ≤ k → c k = 0) (hcD : c D ≠ 0) :
    p.natDegree = D := by
  obtain ⟨hcoeff, hle⟩ := poly_data_from_sum hp hc
  exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero (by rwa [hcoeff D]))

private lemma coeff_X_pow_sub_C {n : ℕ} [NeZero n] (a : F) (k : ℕ) :
    (Polynomial.X ^ n - Polynomial.C a : F[X]).coeff k =
      if k = n then 1 else if k = 0 then -a else 0 := by
  have hn0 : n ≠ 0 := NeZero.ne n
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
  split_ifs with h1 h2
  · exact absurd (h1.symm.trans h2) hn0
  · simp
  · simp
  · simp

/-- Verifies `p * q = X ^ M - C a` in `F[X]` by checking `M + 1` convolution equations on
`Fin (M + 1)`. -/
theorem commPoly_mul_eq_X_pow_sub_C
    {p q : F[X]} {M Dp Dq : ℕ} [NeZero M] {a : F} {pc qc : ℕ → F}
    (hp_sum : p = polyOfCoeff Dp pc) (hp_zero : ∀ k, Dp + 1 ≤ k → pc k = 0)
    (hq_sum : q = polyOfCoeff Dq qc) (hq_zero : ∀ k, Dq + 1 ≤ k → qc k = 0)
    (hdeg_sum : Dp + Dq < M + 1)
    (hcheck : ∀ k : Fin (M + 1),
      (∑ j ∈ Finset.range (Dq + 1), if j ≤ (k : ℕ) then pc ((k : ℕ) - j) * qc j else 0) =
        if (k : ℕ) = M then 1 else if (k : ℕ) = 0 then -a else 0) :
    p * q = Polynomial.X ^ M - Polynomial.C a := by
  obtain ⟨hp_c, hp_deg⟩ := poly_data_from_sum hp_sum hp_zero
  obtain ⟨hq_c, hq_deg⟩ := poly_data_from_sum hq_sum hq_zero
  ext k
  by_cases hk : k < M + 1
  · rw [Polynomial.coeff_mul, coeff_X_pow_sub_C,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ p.coeff i * q.coeff j) k,
      ← Finset.sum_range_reflect (fun i ↦ p.coeff i * q.coeff (k - i)) (k + 1)]
    have hrefl :
        (∑ j ∈ Finset.range (k + 1),
            p.coeff (k + 1 - 1 - j) * q.coeff (k - (k + 1 - 1 - j))) =
          ∑ j ∈ Finset.range (Dq + 1),
            if j ≤ k then pc (k - j) * qc j else 0 := by
      have h1 :
          (∑ j ∈ Finset.range (k + 1),
              p.coeff (k + 1 - 1 - j) * q.coeff (k - (k + 1 - 1 - j))) =
            ∑ j ∈ Finset.range (max (k + 1) (Dq + 1)),
              if j ≤ k then pc (k - j) * qc j else 0 := by
        rw [← Finset.sum_subset (Finset.range_mono (le_max_left (k + 1) (Dq + 1)))
          (fun j _ hnot ↦ ite_eq_right_iff.mpr fun hjk ↦
            absurd (Finset.mem_range.mpr (by omega)) hnot)]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hjk hn),
          show k + 1 - 1 - j = k - j by omega, Nat.sub_sub_self hjk, hp_c, hq_c]
      have h2 :
          (∑ j ∈ Finset.range (Dq + 1), if j ≤ k then pc (k - j) * qc j else 0) =
            ∑ j ∈ Finset.range (max (k + 1) (Dq + 1)),
              if j ≤ k then pc (k - j) * qc j else 0 := by
        refine Finset.sum_subset (Finset.range_mono (le_max_right (k + 1) (Dq + 1)))
          fun j _ hnot ↦ ?_
        by_cases hjk : j ≤ k
        · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hjk hn),
            hq_zero j (by have := mt Finset.mem_range.mpr hnot; omega), mul_zero]
        · exact ite_eq_right_iff.mpr (fun h ↦ absurd h hjk)
      exact h1.trans h2.symm
    exact hrefl.trans (hcheck ⟨k, hk⟩)
  · have hdeg : (p * q).natDegree < k := Polynomial.natDegree_mul_le.trans_lt (by omega)
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, coeff_X_pow_sub_C,
      ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega)]

/-- Verifies `p * q = X ^ M - 1` in `F[X]` by checking `M + 1` convolution equations on
`Fin (M + 1)`. -/
theorem commPoly_mul_eq_X_pow_sub_one
    {p q : F[X]} {M Dp Dq : ℕ} [NeZero M] {pc qc : ℕ → F}
    (hp_sum : p = polyOfCoeff Dp pc) (hp_zero : ∀ k, Dp + 1 ≤ k → pc k = 0)
    (hq_sum : q = polyOfCoeff Dq qc) (hq_zero : ∀ k, Dq + 1 ≤ k → qc k = 0)
    (hdeg_sum : Dp + Dq < M + 1)
    (hcheck : ∀ k : Fin (M + 1),
      (∑ j ∈ Finset.range (Dq + 1), if j ≤ (k : ℕ) then pc ((k : ℕ) - j) * qc j else 0) =
        if (k : ℕ) = M then 1 else if (k : ℕ) = 0 then -1 else 0) :
    p * q = Polynomial.X ^ M - 1 := by
  simpa only [map_one] using commPoly_mul_eq_X_pow_sub_C (a := (1 : F))
    hp_sum hp_zero hq_sum hq_zero hdeg_sum hcheck

/-- If `d ∣ n`, then `X ^ d - 1 ∣ X ^ n - 1` in `R[X]`. -/
theorem X_pow_sub_one_dvd_of_dvd {R : Type*} [CommRing R] {d n : ℕ} (hd : d ∣ n) :
    (Polynomial.X ^ d - 1 : R[X]) ∣ Polynomial.X ^ n - 1 := by
  rcases hd with ⟨k, rfl⟩
  simpa only [pow_mul, one_pow] using sub_dvd_pow_sub_pow (Polynomial.X ^ d : R[X]) 1 k

/-- In an algebra over `ZMod p` (`p` prime), `(X ^ d - 1) ^ (p ^ k) = X ^ (d * p ^ k) - 1`. -/
theorem X_pow_sub_one_pow_char_pow {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] (d k : ℕ) :
    (Polynomial.X ^ d - 1 : F[X]) ^ (p ^ k) = Polynomial.X ^ (d * p ^ k) - 1 := by
  have _ : CharP F p := ⟨fun n ↦ by
    rw [← map_natCast (algebraMap (ZMod p) F), map_eq_zero, ZMod.natCast_eq_zero_iff]⟩
  have _ : CharP F[X] p := Polynomial.charP
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ih, sub_pow_char, one_pow, ← pow_mul, mul_assoc]

/-- Over a `ZMod 7`-algebra `F`, `(X ^ m - C 4) * (X ^ m - C 2) * (X ^ m - 1) = X ^ (3 * m) - 1`.
-/
theorem X_pow_sub_four_mul_sub_two_mul_sub_one_char_seven [Algebra (ZMod 7) F] (m : ℕ) :
    (Polynomial.X ^ m - Polynomial.C (4 : F)) * (Polynomial.X ^ m - Polynomial.C (2 : F)) *
      (Polynomial.X ^ m - 1) = Polynomial.X ^ (3 * m) - 1 := by
  have h7 : (7 : F) = 0 := by
    calc (7 : F) = algebraMap (ZMod 7) F 7 := (map_ofNat _ 7).symm
      _ = algebraMap (ZMod 7) F 0 := by rw [show (7 : ZMod 7) = 0 by decide]
      _ = 0 := map_zero _
  have h3m : (Polynomial.X : F[X]) ^ (3 * m) = (Polynomial.X ^ m) ^ 3 := by
    rw [mul_comm, pow_mul]
  rw [h3m]
  have hcalc :
      (Polynomial.X ^ m - Polynomial.C (4 : F)) * (Polynomial.X ^ m - Polynomial.C (2 : F)) *
        (Polynomial.X ^ m - 1) - ((Polynomial.X ^ m) ^ 3 - 1) =
      Polynomial.C (7 : F) * (-(Polynomial.X ^ m) ^ 2 + Polynomial.C 2 * Polynomial.X ^ m - 1) := by
    simp only [map_ofNat]
    ring
  rw [show Polynomial.C (7 : F) = 0 by rw [h7, map_zero], zero_mul] at hcalc
  exact sub_eq_zero.mp hcalc

/-- Over a `ZMod 7`-algebra `F` with `m ≠ 0`,
`(X ^ m - C 4).reverse = C 3 * (X ^ m - C 2)`. -/
theorem reverse_X_pow_sub_four_char_seven [Algebra (ZMod 7) F] (m : ℕ) [NeZero m] :
    (Polynomial.X ^ m - Polynomial.C (4 : F)).reverse =
      Polynomial.C (3 : F) * (Polynomial.X ^ m - Polynomial.C (2 : F)) := by
  have h7 : (7 : F) = 0 := by
    calc (7 : F) = algebraMap (ZMod 7) F 7 := (map_ofNat _ 7).symm
      _ = algebraMap (ZMod 7) F 0 := by rw [show (7 : ZMod 7) = 0 by decide]
      _ = 0 := map_zero _
  have hm0 : m ≠ 0 := NeZero.ne m
  have hdeg : (Polynomial.X ^ m - Polynomial.C (4 : F) : F[X]).natDegree = m := by
    simpa [Polynomial.C_ofNat] using
      Polynomial.natDegree_X_pow_sub_C (R := F) (n := m) (a := (4 : F))
  ext k
  rw [Polynomial.coeff_reverse, hdeg, Polynomial.coeff_C_mul, coeff_X_pow_sub_C,
    coeff_X_pow_sub_C]
  by_cases hkm : k = m
  · subst k
    simp only [Polynomial.revAt_le (le_refl m), Nat.sub_self, hm0.symm, ↓reduceIte]
    have h43 : (-4 : F) = 3 := by linear_combination -h7
    rw [h43, mul_one]
  · by_cases hk0 : k = 0
    · subst k
      simp only [Polynomial.revAt_zero, ↓reduceIte, hm0.symm]
      have h321 : (3 : F) * (-2) = 1 := by linear_combination -h7
      rw [h321]
    · by_cases hlt : k ≤ m
      · rw [Polynomial.revAt_le hlt]
        have hmk0 : m - k ≠ 0 := by omega
        have hmkm : m - k ≠ m := by omega
        simp [hmkm, hmk0, hkm, hk0]
      · rw [Polynomial.revAt_eq_self_of_lt (by omega)]
        simp [hkm, hk0]

end CommPolyCheckers

section SkewPolyCheckers

variable {S : Type*} [Semiring S]

/-- Skew polynomial of degree at most `D` built from a coefficient table `c : ℕ → S`. -/
@[expose] noncomputable def skewPolyOfCoeff (Θ : S →+* S) (D : ℕ) (c : ℕ → S) : SkewPoly S Θ :=
  ∑ k ∈ Finset.range (D + 1), OreExtension.monomial k (c k)

/-- Definitional expansion of `skewPolyOfCoeff`. -/
theorem skewPolyOfCoeff_def (Θ : S →+* S) (D : ℕ) (c : ℕ → S) :
    skewPolyOfCoeff Θ D c = ∑ k ∈ Finset.range (D + 1), OreExtension.monomial k (c k) := rfl

private lemma skew_data_from_sum {Θ : S →+* S} {p : SkewPoly S Θ} {D : ℕ} {c : ℕ → S}
    (hp : p = skewPolyOfCoeff Θ D c) (hc : ∀ k, D + 1 ≤ k → c k = 0) :
    (∀ k, p.coeff k = c k) ∧ p.natDegree ≤ D := by
  have hcoeff : ∀ k, p.coeff k = c k := fun k ↦ by
    rw [hp, skewPolyOfCoeff_def, OreExtension.finsetSum_coeff]; simp_rw [coeff_monomial]
    by_cases hk : k < D + 1
    · exact (Finset.sum_eq_single k (fun i _ hi ↦ by simp [hi])
        (fun hm ↦ absurd (Finset.mem_range.mpr hk) hm)).trans (by simp)
    · rw [Finset.sum_eq_zero fun i hi ↦ by
        have := Finset.mem_range.mp hi; simp [show i ≠ k by omega]]
      exact (hc k (by omega)).symm
  exact ⟨hcoeff, natDegree_le_iff.mpr fun k hk ↦ (hcoeff k).trans (hc k (by omega))⟩

/-- Exact degree of a skew polynomial matching `skewPolyOfCoeff Θ D c` with `c D ≠ 0`. -/
theorem natDegree_skewPolyOfCoeff_eq {Θ : S →+* S} {p : SkewPoly S Θ} {D : ℕ} {c : ℕ → S}
    (hp : p = skewPolyOfCoeff Θ D c) (hc : ∀ k, D + 1 ≤ k → c k = 0) (hcD : c D ≠ 0) :
    p.natDegree = D := by
  obtain ⟨hcoeff, hle⟩ := skew_data_from_sum hp hc
  exact le_antisymm hle (le_natDegree_of_ne_zero (by rwa [hcoeff D]))

private lemma coeff_X_pow_sub_one_skew_gen {R : Type*} [Ring R] (Θ : R →+* R)
    {n : ℕ} [NeZero n] (k : ℕ) :
    (OreExtension.X ^ n - 1 : SkewPoly R Θ).coeff k =
      if k = n then 1 else if k = 0 then -1 else 0 := by
  have hn0 : n ≠ 0 := NeZero.ne n
  rw [OreExtension.coeff_sub, X_pow_eq_monomial, coeff_monomial, ← C_one, coeff_C]
  split_ifs <;> subst_vars <;> simp_all

/-- Verifies `p * q = X ^ M - 1` in `SkewPoly F Θ` (for `Θ` of order dividing `2`) by checking
`M + 1` convolution equations on `Fin (M + 1)`. -/
theorem skewPoly_mul_eq_X_pow_sub_one {F : Type*} [Field F]
    {Θ : F →+* F} {θ : F → F} (hΘ : ∀ m a, Θ^[m] a = if m % 2 = 0 then a else θ a)
    {p q : SkewPoly F Θ} {M Dp Dq : ℕ} [NeZero M] {pc qc : ℕ → F}
    (hp_sum : p = skewPolyOfCoeff Θ Dp pc) (hp_zero : ∀ k, Dp + 1 ≤ k → pc k = 0)
    (hq_sum : q = skewPolyOfCoeff Θ Dq qc) (hq_zero : ∀ k, Dq + 1 ≤ k → qc k = 0)
    (hdeg_sum : Dp + Dq < M + 1)
    (hcheck : ∀ k : Fin (M + 1),
      (∑ j ∈ Finset.range (Dq + 1),
          if j ≤ (k : ℕ) then
            pc ((k : ℕ) - j) * (if ((k : ℕ) - j) % 2 = 0 then qc j else θ (qc j))
          else 0) =
        if (k : ℕ) = M then 1 else if (k : ℕ) = 0 then -1 else 0) :
    p * q = OreExtension.X ^ M - 1 := by
  obtain ⟨hp_c, _⟩ := skew_data_from_sum hp_sum hp_zero
  obtain ⟨hq_c, hq_deg⟩ := skew_data_from_sum hq_sum hq_zero
  apply OreExtension.ext; intro k
  by_cases hk : k < M + 1
  · rw [coeff_mul_right_eq_sum_deg_le Θ p hq_deg k, coeff_X_pow_sub_one_skew_gen]
    simp_rw [hp_c, hq_c, hΘ]; exact hcheck ⟨k, hk⟩
  · have hdeg : (p * q).natDegree < k := (natDegree_mul_le p q).trans_lt (by omega)
    rw [coeff_eq_zero_of_natDegree_lt hdeg, coeff_X_pow_sub_one_skew_gen,
      ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega)]

/-- Verifies `skewDagger Θ h * h = qDagger * (X ^ M - 1) + r` in `SkewPoly F Θ` (for `Θ` of order
dividing `2`) by checking coefficients on `Fin K`. -/
theorem skewDagger_mul_eq_mul_X_pow_sub_one_add {F : Type*} [Field F]
    {Θ : F →+* F} {θ : F → F} (hΘ : ∀ m a, Θ^[m] a = if m % 2 = 0 then a else θ a)
    {h qDagger r : SkewPoly F Θ} {M Dh Dq Dr K : ℕ} [NeZero M] {hc qc rc : ℕ → F}
    (hh_sum : h = skewPolyOfCoeff Θ Dh hc) (hh_zero : ∀ k, Dh + 1 ≤ k → hc k = 0)
    (hh_deg : h.natDegree = Dh)
    (hq_sum : qDagger = skewPolyOfCoeff Θ Dq qc) (hq_zero : ∀ k, Dq + 1 ≤ k → qc k = 0)
    (hr_sum : r = skewPolyOfCoeff Θ Dr rc) (hr_zero : ∀ k, Dr + 1 ≤ k → rc k = 0)
    (hdeg_bounds : 2 * Dh < K ∧ Dq + M < K ∧ Dr < K)
    (hcheck : ∀ k : Fin K,
      (∑ j ∈ Finset.range (Dh + 1),
          if j ≤ (k : ℕ) ∧ (k : ℕ) - j ≤ Dh then
            (if ((k : ℕ) - j) % 2 = 0 then hc (Dh - ((k : ℕ) - j))
              else θ (hc (Dh - ((k : ℕ) - j)))) *
              (if ((k : ℕ) - j) % 2 = 0 then hc j else θ (hc j))
          else 0) =
        (if M ≤ (k : ℕ) then qc ((k : ℕ) - M) else 0) -
          (if (k : ℕ) ≤ Dq then qc (k : ℕ) else 0) +
          (if (k : ℕ) ≤ Dr then rc (k : ℕ) else 0)) :
    skewDagger Θ h * h = qDagger * (OreExtension.X ^ M - 1) + r := by
  obtain ⟨hh_c, hh_le⟩ := skew_data_from_sum hh_sum hh_zero
  obtain ⟨hq_c, _⟩ := skew_data_from_sum hq_sum hq_zero
  obtain ⟨hr_c, hr_le⟩ := skew_data_from_sum hr_sum hr_zero
  have hXn_deg : (OreExtension.X ^ M - 1 : SkewPoly F Θ).natDegree ≤ M :=
    natDegree_le_iff.mpr fun k hk ↦ by
      rw [coeff_X_pow_sub_one_skew_gen, ite_eq_right_iff.mpr (fun h ↦ by omega),
        ite_eq_right_iff.mpr (fun h ↦ by omega)]
  apply OreExtension.ext; intro k
  by_cases hk : k < K
  · rw [OreExtension.coeff_add, coeff_mul_right_eq_sum_deg_le Θ (skewDagger Θ h) hh_le k,
      coeff_mul_right_eq_sum_deg_le Θ qDagger hXn_deg k]
    have hlhs :
        (∑ j ∈ Finset.range (Dh + 1),
          if j ≤ k then (skewDagger Θ h).coeff (k - j) * Θ^[k - j] (h.coeff j) else 0) =
        ∑ j ∈ Finset.range (Dh + 1),
          if j ≤ k ∧ k - j ≤ Dh then
            (if (k - j) % 2 = 0 then hc (Dh - (k - j)) else θ (hc (Dh - (k - j)))) *
              (if (k - j) % 2 = 0 then hc j else θ (hc j))
          else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hjk : j ≤ k
      · rw [coeff_skewDagger, hh_deg, hh_c, hh_c, hΘ, hΘ]
        by_cases hkj : k - j ≤ Dh <;> simp [hjk, hkj]
      · simp [hjk]
    have hrhs_mul :
        (∑ j ∈ Finset.range (M + 1),
          if j ≤ k then
            qDagger.coeff (k - j) * Θ^[k - j] ((OreExtension.X ^ M - 1 : SkewPoly F Θ).coeff j)
          else 0) =
        (if M ≤ k then qc (k - M) else 0) - (if k ≤ Dq then qc k else 0) := by
      have hM_mem : M ∈ Finset.range (M + 1) := Finset.mem_range.mpr (Nat.lt_succ_self M)
      have h0_mem : 0 ∈ (Finset.range (M + 1)).erase M :=
        Finset.mem_erase.mpr ⟨(NeZero.ne M).symm, Finset.mem_range.mpr (Nat.zero_lt_succ M)⟩
      rw [← Finset.add_sum_erase (Finset.range (M + 1)) _ hM_mem,
        ← Finset.add_sum_erase ((Finset.range (M + 1)).erase M) _ h0_mem]
      have hrest :
          (∑ x ∈ ((Finset.range (M + 1)).erase M).erase 0,
            if x ≤ k then
              qDagger.coeff (k - x) * Θ^[k - x] ((OreExtension.X ^ M - 1 : SkewPoly F Θ).coeff x)
            else 0) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hx1 := Finset.mem_erase.mp hx
        have hx2 := Finset.mem_erase.mp hx1.2
        rw [coeff_X_pow_sub_one_skew_gen, ite_eq_right_iff.mpr (fun h ↦ absurd h hx2.1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hx1.1), iterate_map_zero, mul_zero, ite_self]
      rw [hrest, add_zero, coeff_X_pow_sub_one_skew_gen,
        ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn), iterate_map_one, mul_one,
        coeff_X_pow_sub_one_skew_gen, ite_eq_right_iff.mpr (fun h ↦ absurd h (NeZero.ne M).symm),
        ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn), iterate_map_neg, iterate_map_one,
        mul_neg, mul_one, ite_eq_left_iff.mpr (fun hn ↦ absurd (Nat.zero_le k) hn),
        Nat.sub_zero, hq_c, hq_c, ← sub_eq_add_neg]
      congr 1
      by_cases hkDq : k ≤ Dq
      · simp [hkDq]
      · simp [hkDq, hq_zero k (by omega)]
    have hrhs_rem : r.coeff k = if k ≤ Dr then rc k else 0 := by
      rw [hr_c]
      by_cases hkDr : k ≤ Dr
      · simp [hkDr]
      · simp [hkDr, hr_zero k (by omega)]
    rw [hlhs, hrhs_mul, hrhs_rem]; exact hcheck ⟨k, hk⟩
  · have hdeg1 : (skewDagger Θ h * h).natDegree < k :=
      (natDegree_mul_le _ _).trans_lt (by have := natDegree_skewDagger_le Θ h; omega)
    have hdeg2 : (qDagger * (OreExtension.X ^ M - 1)).natDegree < k :=
      (natDegree_mul_le _ _).trans_lt (by omega)
    have hdeg3 : r.natDegree < k := lt_of_le_of_lt hr_le (by omega)
    rw [OreExtension.coeff_add, coeff_eq_zero_of_natDegree_lt hdeg1,
      coeff_eq_zero_of_natDegree_lt hdeg2, coeff_eq_zero_of_natDegree_lt hdeg3, add_zero]

/-- Verifies `skewDagger Θ h * h = qDagger * (X ^ M - 1)` in `SkewPoly F Θ` (for `Θ` of order
dividing `2`) by checking `2 * M + 1` equations on `Fin (2 * M + 1)`. -/
theorem skewDagger_mul_eq_mul_X_pow_sub_one {F : Type*} [Field F]
    {Θ : F →+* F} {θ : F → F} (hΘ : ∀ m a, Θ^[m] a = if m % 2 = 0 then a else θ a)
    {h qDagger : SkewPoly F Θ} {M Dh Dq : ℕ} [NeZero M] {hc qc : ℕ → F}
    (hh_sum : h = skewPolyOfCoeff Θ Dh hc) (hh_zero : ∀ k, Dh + 1 ≤ k → hc k = 0)
    (hh_deg : h.natDegree = Dh)
    (hq_sum : qDagger = skewPolyOfCoeff Θ Dq qc) (hq_zero : ∀ k, Dq + 1 ≤ k → qc k = 0)
    (hdeg_bounds : 2 * Dh ≤ Dq + M ∧ Dq + M < 2 * M + 1)
    (hcheck : ∀ k : Fin (2 * M + 1),
      (∑ j ∈ Finset.range (Dh + 1),
          if j ≤ (k : ℕ) ∧ (k : ℕ) - j ≤ Dh then
            (if ((k : ℕ) - j) % 2 = 0 then hc (Dh - ((k : ℕ) - j))
              else θ (hc (Dh - ((k : ℕ) - j)))) *
              (if ((k : ℕ) - j) % 2 = 0 then hc j else θ (hc j))
          else 0) =
        (if M ≤ (k : ℕ) then qc ((k : ℕ) - M) else 0) -
          (if (k : ℕ) ≤ Dq then qc (k : ℕ) else 0)) :
    skewDagger Θ h * h = qDagger * (OreExtension.X ^ M - 1) := by
  have hr_sum : (0 : SkewPoly F Θ) = skewPolyOfCoeff Θ 0 (fun _ ↦ 0) := by
    rw [skewPolyOfCoeff_def, Finset.range_one, Finset.sum_singleton, monomial_zero_left, map_zero]
  have hdeg_k : 2 * Dh < 2 * M + 1 ∧ Dq + M < 2 * M + 1 ∧ 0 < 2 * M + 1 :=
    ⟨by omega, hdeg_bounds.2, by omega⟩
  have hmain := skewDagger_mul_eq_mul_X_pow_sub_one_add hΘ hh_sum hh_zero hh_deg hq_sum hq_zero
    hr_sum (fun _ _ ↦ rfl) (K := 2 * M + 1) hdeg_k fun k ↦ by
      simpa only [ite_self, add_zero] using hcheck k
  simpa only [add_zero] using hmain

/-- Non-right-divisibility criterion: if `p = qd * (X ^ M - 1) + r` with `r ≠ 0` and
`r.natDegree < M`, then `X ^ M - 1` does not right-divide `p` in `SkewPoly F Θ`. -/
theorem not_exists_mul_X_pow_sub_one_of_eq_mul_add {F : Type*} [Field F] {Θ : F →+* F}
    {M : ℕ} [NeZero M] {p qd r : SkewPoly F Θ}
    (hp : p = qd * (OreExtension.X ^ M - 1) + r) (hr0 : r ≠ 0) (hrdeg : r.natDegree < M) :
    ¬ ∃ q : SkewPoly F Θ, q * (OreExtension.X ^ M - 1) = p := by
  rintro ⟨q, hq⟩
  have hsub : (q - qd) * (OreExtension.X ^ M - 1) = r := by
    rw [sub_mul, hq, hp, add_sub_cancel_left]
  have hXn_ne : (OreExtension.X ^ M - 1 : SkewPoly F Θ) ≠ 0 := by
    intro h0
    have hc := congrArg (fun x : SkewPoly F Θ ↦ x.coeff M) h0
    rw [coeff_X_pow_sub_one_skew_gen, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), coeff_zero] at hc
    exact one_ne_zero hc
  have hXn_deg : (OreExtension.X ^ M - 1 : SkewPoly F Θ).natDegree = M := by
    refine le_antisymm (natDegree_le_iff.mpr fun k hk ↦ ?_) (le_natDegree_of_ne_zero ?_)
    · rw [coeff_X_pow_sub_one_skew_gen, ite_eq_right_iff.mpr (fun h ↦ by omega),
        ite_eq_right_iff.mpr (fun h ↦ by omega)]
    · rw [coeff_X_pow_sub_one_skew_gen, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      exact one_ne_zero
  by_cases hqqd : q - qd = 0
  · rw [hqqd, zero_mul] at hsub; exact hr0 hsub.symm
  · have hdeg_eq := natDegree_mul (δ := 0) Θ.injective hqqd hXn_ne
    rw [hsub, hXn_deg] at hdeg_eq; omega

/-- A skew polynomial `g` with `g.coeff 0 = 0` cannot right-divide `X ^ β - 1` (`β ≠ 0`). -/
theorem not_exists_mul_eq_X_pow_sub_one_of_coeff_zero_eq_zero {F : Type*} [Field F]
    {Θ : F →+* F} {β : ℕ} [NeZero β] {g : SkewPoly F Θ} (hg0 : g.coeff 0 = 0) :
    ¬ ∃ h : SkewPoly F Θ, h * g = OreExtension.X ^ β - 1 := by
  rintro ⟨h, hh⟩
  have hc := congrArg (fun p : SkewPoly F Θ ↦ p.coeff 0) hh
  rw [coeff_mul_zero_skew, hg0, mul_zero, coeff_X_pow_sub_one_skew_gen,
    ite_eq_right_iff.mpr (fun h0 ↦ absurd h0.symm (NeZero.ne β)),
    ite_eq_left_iff.mpr (fun h0 ↦ absurd rfl h0)] at hc
  exact one_ne_zero (neg_eq_zero.mp hc.symm)

end SkewPolyCheckers

/-! ### 2. General exact classical and quantum CSS parameter lemmas -/

section MixedCyclicSkewExact

/-- Exact dimension of `mixedGrayCode (benchmarkMatrix F) C` when `C` is a separable mixed code
with cyclic `F`-component `f ∣ X ^ α - 1` and skew-cyclic components `g₁, g₂ ∣_R X ^ β - 1`. -/
theorem finrank_mixedGrayCode_cyclic_skew {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {Θ : F →+* F} {α β : ℕ} [NeZero α] [NeZero β]
    {f : F[X]} (hf : f ∣ Polynomial.X ^ α - 1)
    {g₁ g₂ : SkewPoly F Θ} (hg₁ : ∃ h₁, h₁ * g₁ = OreExtension.X ^ β - 1)
    (hg₂ : ∃ h₂, h₂ * g₂ = OreExtension.X ^ β - 1) :
    Module.finrank F (mixedGrayCode (benchmarkMatrix F)
      (mixedCodeProd (TauCeti.cyclicCodeOfGenPoly α f)
        (ringCodeFromComps (skewCyclicCodeOfGenPoly Θ β g₁)
          (skewCyclicCodeOfGenPoly Θ β g₂)))) =
      (α - f.natDegree) + (β - g₁.natDegree) + (β - g₂.natDegree) := by
  have hdet : IsUnit (benchmarkMatrix F).det := isUnit_det_benchmarkMatrix h2.isUnit
  have hsep : IsSeparableMixedCode (mixedCodeProd (TauCeti.cyclicCodeOfGenPoly α f)
      (ringCodeFromComps (skewCyclicCodeOfGenPoly Θ β g₁)
        (skewCyclicCodeOfGenPoly Θ β g₂))) := isSeparableMixedCode_mixedCodeProd _ _
  rw [finrank_mixedGrayCode_of_isSeparable hdet hsep, mixedProjAlpha_mixedCodeProd,
    mixedProjBeta_mixedCodeProd, ringCodeComp1_ringCodeFromComps, ringCodeComp2_ringCodeFromComps,
    TauCeti.finrank_cyclicCodeOfGenPoly hf, finrank_skewCyclicCodeOfGenPoly Θ hg₁,
    finrank_skewCyclicCodeOfGenPoly Θ hg₂]

private lemma two_le_hammingNorm_of_mem_cyclicCodeOfGenPoly {F : Type*} [Field F] [DecidableEq F]
    {α : ℕ} [NeZero α] {f : F[X]} (hf : f ∣ Polynomial.X ^ α - 1) (hfdeg : 1 ≤ f.natDegree)
    {c : Fin α → F} (hc : c ∈ TauCeti.cyclicCodeOfGenPoly α f) (hc0 : c ≠ 0) :
    2 ≤ hammingNorm c := by
  have hfc0 : f.eval 0 ≠ 0 := TauCeti.eval_zero_ne_zero_of_dvd_X_pow_sub_one hf
  have hf0 : f ≠ 0 := TauCeti.ne_zero_of_dvd_X_pow_sub_one hf
  by_contra hlt
  have hpos : 0 < hammingNorm c := hammingNorm_pos_iff.mpr hc0
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (show hammingNorm c = 1 by omega)
  have hjmem : j ∈ ({i : Fin α | c i ≠ 0} : Finset (Fin α)) := by
    rw [hj]; exact Finset.mem_singleton_self j
  have hcj : c j ≠ 0 := (Finset.mem_filter.mp hjmem).2
  have hci_zero : ∀ i : Fin α, i ≠ j → c i = 0 := fun i hij ↦ by
    by_contra hne
    have himem : i ∈ ({k : Fin α | c k ≠ 0} : Finset (Fin α)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
    rw [hj] at himem; exact hij (Finset.mem_singleton.mp himem)
  have hc_mono : TauCeti.codewordToPoly c = Polynomial.monomial (j : ℕ) (c j) := by
    ext m
    simp only [Polynomial.coeff_monomial]
    by_cases hm : m < α
    · rw [TauCeti.coeff_codewordToPoly c ⟨m, hm⟩]
      by_cases hmj : (j : ℕ) = m
      · have hj_eq : j = ⟨m, hm⟩ := Fin.ext hmj; subst hj_eq; simp
      · simp [hmj, hci_zero ⟨m, hm⟩ (fun h ↦ hmj (congrArg Fin.val h).symm)]
    · rw [TauCeti.coeff_codewordToPoly_of_ge c (by omega)]
      simp [show (j : ℕ) ≠ m from fun h ↦ hm (h ▸ j.2)]
  obtain ⟨q, hq⟩ := (TauCeti.mem_cyclicCodeOfGenPoly).mp hc
  rw [hc_mono] at hq
  have hq0 : q ≠ 0 := fun hq0' ↦ hcj (by
    have hcoeff := congrArg (fun p : F[X] ↦ p.coeff (j : ℕ)) hq
    rw [hq0', mul_zero, Polynomial.coeff_zero, Polynomial.coeff_monomial] at hcoeff
    simpa using hcoeff)
  have hnat_eq : (Polynomial.monomial (j : ℕ) (c j) : F[X]).natDegree = (f * q).natDegree :=
    congrArg Polynomial.natDegree hq
  rw [Polynomial.natDegree_monomial, ite_eq_right_iff.mpr (fun h ↦ absurd h hcj),
    Polynomial.natDegree_mul hf0 hq0] at hnat_eq
  have htra_eq := congrArg Polynomial.natTrailingDegree hq
  have htra_mono : (Polynomial.monomial (j : ℕ) (c j) : F[X]).natTrailingDegree = (j : ℕ) :=
    Polynomial.natTrailingDegree_monomial hcj
  have htra_f : f.natTrailingDegree = 0 :=
    Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr (by rwa [Polynomial.coeff_zero_eq_eval_zero]))
  rw [htra_mono, Polynomial.natTrailingDegree_mul hf0 hq0, htra_f, zero_add] at htra_eq
  have hq_le : q.natTrailingDegree ≤ q.natDegree := Polynomial.natTrailingDegree_le_natDegree q
  omega

/-- Lower bound `2 ≤ hammingNorm y` for every nonzero codeword `y` in the benchmark Gray image of a
separable mixed cyclic-skew code whose three component generators all have degree at least `1`. -/
theorem two_le_hammingNorm_mixedGrayCode_cyclic_skew {F : Type*} [Field F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) {Θ : F →+* F} {α β : ℕ} [NeZero α] [NeZero β]
    {f : F[X]} (hf : f ∣ Polynomial.X ^ α - 1) (hfdeg : 1 ≤ f.natDegree)
    {g₁ g₂ : SkewPoly F Θ}
    (hg₁ : ∃ h₁, h₁ * g₁ = OreExtension.X ^ β - 1) (hg₁deg : 1 ≤ g₁.natDegree)
    (hg₂ : ∃ h₂, h₂ * g₂ = OreExtension.X ^ β - 1) (hg₂deg : 1 ≤ g₂.natDegree)
    {y : Fin (α + 2 * β) → F}
    (hy : y ∈ mixedGrayCode (benchmarkMatrix F)
      (mixedCodeProd (TauCeti.cyclicCodeOfGenPoly α f)
        (ringCodeFromComps (skewCyclicCodeOfGenPoly Θ β g₁)
          (skewCyclicCodeOfGenPoly Θ β g₂))))
    (hy0 : y ≠ 0) :
    2 ≤ hammingNorm y :=
  two_le_hammingNorm_mixedGrayCode_benchmarkMatrix h2
    (fun _ hx hx0 ↦ two_le_hammingNorm_of_mem_cyclicCodeOfGenPoly hf hfdeg hx hx0)
    (fun _ hy₁ hy10 ↦ two_le_hammingNorm_of_mem_skewCyclicCodeOfGenPoly hg₁ hg₁deg hy₁ hy10)
    (fun _ hy₂ hy20 ↦ two_le_hammingNorm_of_mem_skewCyclicCodeOfGenPoly hg₂ hg₂deg hy₂ hy20)
    hy hy0

/-- Witness package for a weight-`2` Gray codeword `φ_M(w, 0)` built from `f ∣ X ^ m - C c`
(`0 < m < α`, `c ≠ 0`) with `f.coeff m - c * f.coeff 0 ≠ 0`: it belongs to `φ(C) \ φ(C)⊥`, has
Hamming weight `2`, and bounds both `hammingMinDist` and `cssMinDist` above by `2`. -/
theorem weightTwo_grayCodeword_props {F : Type*} [Field F] [DecidableEq F]
    {Θ : F →+* F} {α β : ℕ} [NeZero α]
    {f : F[X]} (hfdeg_lt : f.natDegree < α)
    {g₁ g₂ : SkewPoly F Θ}
    {m : ℕ} (hm0 : 0 < m) (hmα : m < α) {c : F} (hc0 : c ≠ 0)
    (hfdvd : f ∣ Polynomial.X ^ m - Polynomial.C c)
    (hdot_ne : f.coeff m - c * f.coeff 0 ≠ 0) :
    let code := mixedCodeProd (TauCeti.cyclicCodeOfGenPoly α f)
      (ringCodeFromComps (skewCyclicCodeOfGenPoly Θ β g₁) (skewCyclicCodeOfGenPoly Θ β g₂))
    let y := mixedGrayMap (benchmarkMatrix F)
      (TauCeti.polyToCodeword α (Polynomial.X ^ m - Polynomial.C c), 0)
    y ∈ mixedGrayCode (benchmarkMatrix F) code ∧
      y ∉ (mixedGrayCode (benchmarkMatrix F) code).euclideanDual ∧
      hammingNorm y = 2 ∧
      (mixedGrayCode (benchmarkMatrix F) code : Set (Fin (α + 2 * β) → F)).hammingMinDist ≤ 2 ∧
      cssMinDist (mixedGrayCode (benchmarkMatrix F) code)
        (mixedGrayCode (benchmarkMatrix F) code) ≤ 2 := by
  intro code y
  let w : Fin α → F := TauCeti.polyToCodeword α (Polynomial.X ^ m - Polynomial.C c)
  have hw_deg : (Polynomial.X ^ m - Polynomial.C c : F[X]).natDegree < α := by
    refine (Polynomial.natDegree_sub_le _ _).trans_lt ?_
    rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_C]
    exact max_lt hmα (NeZero.pos α)
  have hw_mem : w ∈ TauCeti.cyclicCodeOfGenPoly α f := by
    rw [TauCeti.mem_cyclicCodeOfGenPoly,
      TauCeti.codewordToPoly_polyToCodeword_of_natDegree_lt hw_deg]
    exact hfdvd
  have hw_apply : ∀ i : Fin α, w i = if (i : ℕ) = m then 1 else if (i : ℕ) = 0 then -c else 0 := by
    intro i; simp only [w, TauCeti.polyToCodeword_apply, Polynomial.coeff_sub,
      Polynomial.coeff_X_pow, Polynomial.coeff_C]
    split_ifs with h1 h2
    · omega
    · simp
    · simp
    · simp
  have hw_norm : hammingNorm w = 2 := by
    have hfilter :
        ({i : Fin α | w i ≠ 0} : Finset (Fin α)) = {⟨0, NeZero.pos α⟩, ⟨m, hmα⟩} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, hw_apply, Fin.ext_iff]
      by_cases him : (i : ℕ) = m
      · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd him hn)]
        exact ⟨fun _ ↦ Or.inr him, fun _ ↦ one_ne_zero⟩
      · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp him)]
        by_cases hi0 : (i : ℕ) = 0
        · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hi0 hn)]
          exact ⟨fun _ ↦ Or.inl hi0, fun _ ↦ neg_ne_zero.mpr hc0⟩
        · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hi0)]
          exact ⟨fun h ↦ absurd rfl h, by rintro (h | h) <;> contradiction⟩
    rw [hammingNorm, hfilter, Finset.card_pair
      (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
  have hy_mem : y ∈ mixedGrayCode (benchmarkMatrix F) code :=
    mem_mixedGrayCode_iff.mpr ⟨(w, 0), ⟨hw_mem, (ringCodeFromComps _ _).zero_mem⟩, rfl⟩
  have hy_norm : hammingNorm y = 2 := by
    rw [show y = mixedGrayMap (benchmarkMatrix F) (w, 0) from rfl,
      ← mixedLeeWeight_eq_hammingNorm_mixedGrayMap, mixedLeeWeight_def, ringWordLeeWeight_def]
    have hzero :
        (∑ j : Fin β, ringLeeWeight (benchmarkMatrix F) ((0 : Fin β → IdempRing F) j)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rw [Pi.zero_apply, ringLeeWeight_def, ringGrayMap_zero, hammingNorm_zero]
    rw [hzero, add_zero, hw_norm]
  have hy0 : y ≠ 0 := hammingNorm_pos_iff.mp (by rw [hy_norm]; decide)
  let u : Fin α → F := TauCeti.polyToCodeword α f
  have hu_mem : u ∈ TauCeti.cyclicCodeOfGenPoly α f := by
    rw [TauCeti.mem_cyclicCodeOfGenPoly,
      TauCeti.codewordToPoly_polyToCodeword_of_natDegree_lt hfdeg_lt]
  let yu : Fin (α + 2 * β) → F :=
    mixedGrayMap (benchmarkMatrix F) (u, (0 : Fin β → IdempRing F))
  have hyu_mem : yu ∈ mixedGrayCode (benchmarkMatrix F) code :=
    mem_mixedGrayCode_iff.mpr ⟨(u, 0), ⟨hu_mem, (ringCodeFromComps _ _).zero_mem⟩, rfl⟩
  have hdot_y_yu : y ⬝ᵥ yu ≠ 0 := by
    have hM2 : benchmarkMatrix F * (benchmarkMatrix F)ᵀ =
        (2 : F) • (1 : Matrix (Fin 2) (Fin 2) F) := benchmarkMatrix_mul_transpose
    rw [dotProduct_mixedGrayMap_of_mul_transpose hM2]
    have h0dot :
        (2 : F) * (((fun j : Fin β ↦ ((0 : Fin β → IdempRing F) j).fst) ⬝ᵥ
            (fun j : Fin β ↦ ((0 : Fin β → IdempRing F) j).fst)) +
          ((fun j : Fin β ↦ ((0 : Fin β → IdempRing F) j).idempSnd) ⬝ᵥ
            (fun j : Fin β ↦ ((0 : Fin β → IdempRing F) j).idempSnd))) = 0 := by simp
    rw [h0dot, add_zero, dotProduct]
    have h0_mem : (⟨0, NeZero.pos α⟩ : Fin α) ∈ Finset.univ := Finset.mem_univ _
    have hm_mem : (⟨m, hmα⟩ : Fin α) ∈ (Finset.univ : Finset (Fin α)).erase ⟨0, NeZero.pos α⟩ :=
      Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega,
        Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase Finset.univ _ h0_mem,
      ← Finset.add_sum_erase _ _ hm_mem]
    have hrest :
        (∑ x ∈ ((Finset.univ : Finset (Fin α)).erase ⟨0, NeZero.pos α⟩).erase ⟨m, hmα⟩,
          w x * u x) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hx1 := Finset.mem_erase.mp hx
      have hx2 := Finset.mem_erase.mp hx1.2
      have hxm : (x : ℕ) ≠ m := fun h ↦ hx1.1 (Fin.ext h)
      have hx0 : (x : ℕ) ≠ 0 := fun h ↦ hx2.1 (Fin.ext h)
      rw [hw_apply, ite_eq_right_iff.mpr (fun hp ↦ absurd hp hxm),
        ite_eq_right_iff.mpr (fun hp ↦ absurd hp hx0), zero_mul]
    rw [hrest, add_zero]
    change w ⟨0, NeZero.pos α⟩ * u ⟨0, NeZero.pos α⟩ + w ⟨m, hmα⟩ * u ⟨m, hmα⟩ ≠ 0
    rw [hw_apply, ite_eq_right_iff.mpr (fun hp ↦ absurd hp (Ne.symm (Nat.ne_of_gt hm0))),
      ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn), hw_apply,
      ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn)]
    dsimp only [u]
    rw [TauCeti.polyToCodeword_apply, TauCeti.polyToCodeword_apply]
    intro hz; apply hdot_ne; linear_combination hz
  have hy_not_dual : y ∉ (mixedGrayCode (benchmarkMatrix F) code).euclideanDual := by
    rw [Submodule.mem_euclideanDual]; intro hdual
    exact hdot_y_yu (by rw [dotProduct_comm]; exact hdual yu hyu_mem)
  have hmin_le :
      (mixedGrayCode (benchmarkMatrix F) code : Set (Fin (α + 2 * β) → F)).hammingMinDist ≤ 2 :=
    (Set.hammingMinDist_le_hammingNorm (mixedGrayCode (benchmarkMatrix F) code).zero_mem
      hy_mem hy0).trans_eq hy_norm
  have hcss_le : cssMinDist (mixedGrayCode (benchmarkMatrix F) code)
      (mixedGrayCode (benchmarkMatrix F) code) ≤ 2 := by
    rw [cssMinDist_self]
    have hmem_set : hammingNorm y ∈ {w : ℕ | ∃ v : Fin (α + 2 * β) → F,
        v ∈ mixedGrayCode (benchmarkMatrix F) code ∧
          v ∉ (mixedGrayCode (benchmarkMatrix F) code).euclideanDual ∧ hammingNorm v = w} :=
      ⟨y, hy_mem, hy_not_dual, rfl⟩
    exact (Nat.sInf_le hmem_set).trans_eq hy_norm
  exact ⟨hy_mem, hy_not_dual, hy_norm, hmin_le, hcss_le⟩

/-- Exact classical linear-code parameters
`[(α + 2β), (α - deg f) + (β - deg g₁) + (β - deg g₂), 2]`
for a separable mixed cyclic-skew code admitting a weight-`2` Gray codeword from `X ^ m - C c`. -/
theorem hasCodeParameters_mixedGrayCode_cyclic_skew_of_weightTwo {F : Type*} [Field F]
    [DecidableEq F] (h2 : (2 : F) ≠ 0) {Θ : F →+* F} {α β : ℕ} [NeZero α] [NeZero β]
    {f : F[X]} (hf : f ∣ Polynomial.X ^ α - 1) (hfdeg : 1 ≤ f.natDegree)
    (hfdeg_lt : f.natDegree < α)
    {g₁ g₂ : SkewPoly F Θ}
    (hg₁ : ∃ h₁, h₁ * g₁ = OreExtension.X ^ β - 1) (hg₁deg : 1 ≤ g₁.natDegree)
    (hg₂ : ∃ h₂, h₂ * g₂ = OreExtension.X ^ β - 1) (hg₂deg : 1 ≤ g₂.natDegree)
    {m : ℕ} (hm0 : 0 < m) (hmα : m < α) {c : F} (hc0 : c ≠ 0)
    (hfdvd : f ∣ Polynomial.X ^ m - Polynomial.C c)
    (hdot_ne : f.coeff m - c * f.coeff 0 ≠ 0) :
    let φC := mixedGrayCode (benchmarkMatrix F)
      (mixedCodeProd (TauCeti.cyclicCodeOfGenPoly α f)
        (ringCodeFromComps (skewCyclicCodeOfGenPoly Θ β g₁) (skewCyclicCodeOfGenPoly Θ β g₂)))
    HasCodeParameters φC ((α - f.natDegree) + (β - g₁.natDegree) + (β - g₂.natDegree)) 2 := by
  intro φC
  have hfin : Module.finrank F φC = (α - f.natDegree) + (β - g₁.natDegree) + (β - g₂.natDegree) :=
    finrank_mixedGrayCode_cyclic_skew h2 hf hg₁ hg₂
  obtain ⟨hy_mem, _, hy_norm, hmin_le, _⟩ :=
    weightTwo_grayCodeword_props (Θ := Θ) (α := α) (β := β) (g₁ := g₁) (g₂ := g₂)
      hfdeg_lt hm0 hmα hc0 hfdvd hdot_ne
  have hy0 : mixedGrayMap (benchmarkMatrix F)
      (TauCeti.polyToCodeword α (Polynomial.X ^ m - Polynomial.C c), 0) ≠ 0 :=
    hammingNorm_pos_iff.mp (by rw [hy_norm]; decide)
  have hneAdd : φC.toAddSubgroup ≠ ⊥ := by
    intro hbot; apply hy0
    have hmem : mixedGrayMap (benchmarkMatrix F)
        (TauCeti.polyToCodeword α (Polynomial.X ^ m - Polynomial.C c), 0) ∈ φC.toAddSubgroup :=
      hy_mem
    rw [hbot] at hmem; exact hmem
  have hmin_ge : 2 ≤ (φC : Set (Fin (α + 2 * β) → F)).hammingMinDist :=
    (Set.le_hammingMinDist_iff_hammingNorm hneAdd).mpr fun y hy hy0' ↦
      two_le_hammingNorm_mixedGrayCode_cyclic_skew h2 hf hfdeg hg₁ hg₁deg hg₂ hg₂deg hy hy0'
  exact ⟨hfin, le_antisymm hmin_le hmin_ge⟩

/-- Exact CSS quantum-code parameters `[[α + 2β, 2k - (α + 2β), 2]]_q` for the CSS code built
from a dual-containing separable mixed cyclic-skew code admitting a weight-`2` Gray codeword from
`X ^ m - C c`. -/
theorem hasQuantumParameters_cssCode_cyclic_skew_of_weightTwo {p : ℕ} [Fact p.Prime]
    {F I : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod p) F] [Fintype I]
    [DecidableEq I] {α_b β_b : Module.Basis I (ZMod p) F}
    (hαβ : FiniteField.IsTraceDualBasis p α_b β_b) (h2 : (2 : F) ≠ 0)
    (Θ : F ≃+* F) {α β : ℕ} [NeZero α] [NeZero β]
    (hΘβ : Θ.toRingHom^[β] = RingHom.id F)
    {f : F[X]} (hf : f ∣ Polynomial.X ^ α - 1) (hfdeg : 1 ≤ f.natDegree)
    (hfdeg_lt : f.natDegree < α) (hfrev : f * f.reverse ∣ Polynomial.X ^ α - 1)
    {g₁ g₂ h₁ h₂ : SkewPoly F Θ.toRingHom}
    (hh₁g₁ : h₁ * g₁ = OreExtension.X ^ β - 1) (hg₁deg : 1 ≤ g₁.natDegree)
    (hh₂g₂ : h₂ * g₂ = OreExtension.X ^ β - 1) (hg₂deg : 1 ≤ g₂.natDegree)
    (hdvd₁ : ∃ q₁ : SkewPoly F Θ.toRingHom,
      q₁ * (OreExtension.X ^ β - 1) = skewDagger Θ.toRingHom h₁ * h₁)
    (hdvd₂ : ∃ q₂ : SkewPoly F Θ.toRingHom,
      q₂ * (OreExtension.X ^ β - 1) = skewDagger Θ.toRingHom h₂ * h₂)
    {m : ℕ} (hm0 : 0 < m) (hmα : m < α) {c : F} (hc0 : c ≠ 0)
    (hfdvd : f ∣ Polynomial.X ^ m - Polynomial.C c)
    (hdot_ne : f.coeff m - c * f.coeff 0 ≠ 0)
    (hlt : α + 2 * β < 2 * ((α - f.natDegree) + (β - g₁.natDegree) + (β - g₂.natDegree))) :
    let φC := mixedGrayCode (benchmarkMatrix F)
      (mixedCodeProd (TauCeti.cyclicCodeOfGenPoly α f)
        (ringCodeFromComps (skewCyclicCodeOfGenPoly Θ.toRingHom β g₁)
          (skewCyclicCodeOfGenPoly Θ.toRingHom β g₂)))
    cssMinDist φC φC = 2 ∧
      HasQuantumParameters (cssCode α_b φC φC) α_b β_b
        (2 * ((α - f.natDegree) + (β - g₁.natDegree) + (β - g₂.natDegree)) - (α + 2 * β)) 2 := by
  intro φC
  have hcode := hasCodeParameters_mixedGrayCode_cyclic_skew_of_weightTwo h2 hf hfdeg hfdeg_lt
    ⟨h₁, hh₁g₁⟩ hg₁deg ⟨h₂, hh₂g₂⟩ hg₂deg hm0 hmα hc0 hfdvd hdot_ne
  obtain ⟨_, _, _, _, hcss_le⟩ := weightTwo_grayCodeword_props (Θ := Θ.toRingHom)
    (α := α) (β := β) (g₁ := g₁) (g₂ := g₂) hfdeg_lt hm0 hmα hc0 hfdvd hdot_ne
  have hM2 : benchmarkMatrix F * (benchmarkMatrix F)ᵀ =
      (2 : F) • (1 : Matrix (Fin 2) (Fin 2) F) := benchmarkMatrix_mul_transpose
  have hC_dual : mixedDual (mixedCodeProd (TauCeti.cyclicCodeOfGenPoly α f)
      (ringCodeFromComps (skewCyclicCodeOfGenPoly Θ.toRingHom β g₁)
        (skewCyclicCodeOfGenPoly Θ.toRingHom β g₂))) ≤
      mixedCodeProd (TauCeti.cyclicCodeOfGenPoly α f)
        (ringCodeFromComps (skewCyclicCodeOfGenPoly Θ.toRingHom β g₁)
          (skewCyclicCodeOfGenPoly Θ.toRingHom β g₂)) := by
    rw [← mixedDual_le_mixedCodeProd_iff, euclideanDual_ringCodeFromComps,
      ringCodeFromComps_le_ringCodeFromComps_iff, cyclicCodeOfGenPoly_dual_le_iff hf,
      skewCyclicCodeOfGenPoly_dual_le_iff Θ hΘβ hh₁g₁,
      skewCyclicCodeOfGenPoly_dual_le_iff Θ hΘβ hh₂g₂]
    exact ⟨hfrev, hdvd₁, hdvd₂⟩
  have hCSS : φC.euclideanDual ≤ φC :=
    (isMixedDualContaining_iff_euclideanDual_le_mixedGrayCode h2 hM2
      (isSeparableMixedCode_mixedCodeProd _ _)).mp hC_dual
  have hcss_ge : 2 ≤ cssMinDist φC φC := by
    have h1 := le_cssMinDist_self_of_lt hCSS (by rw [hcode.1]; exact hlt)
    rw [hcode.2] at h1; exact h1
  have hcss_eq : cssMinDist φC φC = 2 := le_antisymm hcss_le hcss_ge
  have hq := hasQuantumParameters_cssCode hαβ hCSS
  rw [← two_mul, hcode.1, hcss_eq] at hq
  exact ⟨hcss_eq, hq⟩

end MixedCyclicSkewExact

/-! ### 3. Concrete finite fields $\mathbb{F}_{25}$ and $\mathbb{F}_{49}$ -/

section FieldF25

/-- The finite field $\mathbb{F}_{25} = \mathbb{F}_5[w]/\langle w^2 + 4w + 2\rangle$
(Conway primitive polynomial). -/
abbrev F25 : Type := QuadraticAlgebra (ZMod 5) 3 1

/-- Irreducibility witness for $X^2 - X - 3$ over $\mathbb{F}_5$. -/
scoped instance instFactF25Irr : Fact (∀ r : ZMod 5, r ^ 2 ≠ 3 + 1 * r) := ⟨by decide⟩

/-- Finite type instance on $\mathbb{F}_{25}$ transported from $\mathbb{F}_5 \times \mathbb{F}_5$.
-/
scoped instance instFintypeF25 : Fintype F25 :=
  Fintype.ofEquiv (ZMod 5 × ZMod 5) (QuadraticAlgebra.equivProd 3 1).symm

/-- The canonical primitive generator $w \in \mathbb{F}_{25}$ satisfying $w^2 + 4w + 2 = 0$. -/
@[expose] def F25.w : F25 := QuadraticAlgebra.omega

/-- The Frobenius automorphism $\Theta : \mathbb{F}_{25} \simeq+* \mathbb{F}_{25}$, $a \mapsto a^5$,
realized as conjugation in `QuadraticAlgebra (ZMod 5) 3 1`. -/
@[expose] def frobF25 : F25 ≃+* F25 := QuadraticAlgebra.starAlgEquiv.toRingEquiv

/-- The field $\mathbb{F}_{25}$ has $25$ elements. -/
theorem card_F25 : Fintype.card F25 = 25 := by
  rw [Fintype.card_congr (QuadraticAlgebra.equivProd (3 : ZMod 5) 1),
    Fintype.card_prod, ZMod.card]

/-- The Frobenius automorphism `frobF25` acts by $z \mapsto z^5$. -/
theorem frobF25_apply (z : F25) : frobF25 z = z ^ 5 := by
  have h : ∀ x : F25, frobF25 x = x ^ 5 := by decide
  exact h z

/-- The Frobenius automorphism `frobF25` has order dividing $2$. -/
theorem frobF25_sq : (frobF25.toRingHom : F25 →+* F25)^[2] = RingHom.id F25 := by
  ext z : 1; exact star_involutive z

/-- Explicit closed form for the $m$-th iterate of `frobF25`. -/
theorem frobF25_iterate (m : ℕ) (a : F25) :
    frobF25.toRingHom^[m] a = if m % 2 = 0 then a else frobF25 a := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm
    · have hm1 : (m + 1) % 2 = 1 := by omega
      simp [hm, hm1]
    · have hm1 : (m + 1) % 2 = 0 := by omega
      simp only [hm, hm1, one_ne_zero, ↓reduceIte]; exact star_involutive a

/-- The generator `F25.w` satisfies $w^2 + 4w + 2 = 0$ in $\mathbb{F}_{25}$. -/
theorem F25.w_minPoly : F25.w ^ 2 + 4 * F25.w + 2 = 0 := by decide

private lemma F25.w_pow_two : F25.w ^ 2 = 3 + F25.w := by decide

private lemma F25.w_pow_four : F25.w ^ 4 = 2 + 2 * F25.w := by
  have hsq : F25.w ^ 4 = (F25.w ^ 2) ^ 2 := by ring
  rw [hsq, F25.w_pow_two]; decide

private lemma F25.w_pow_six : F25.w ^ 6 = 2 := by
  have hmul : F25.w ^ 6 = F25.w ^ 4 * F25.w ^ 2 := by ring
  rw [hmul, F25.w_pow_four, F25.w_pow_two]; decide

private lemma F25.w_pow_eight : F25.w ^ 8 = 1 + 2 * F25.w := by
  have hsq : F25.w ^ 8 = (F25.w ^ 4) ^ 2 := by ring
  rw [hsq, F25.w_pow_four]; decide

private lemma F25.w_pow_twelve : F25.w ^ 12 = 4 := by
  have hsq : F25.w ^ 12 = (F25.w ^ 6) ^ 2 := by ring
  rw [hsq, F25.w_pow_six]; decide

/-- The generator `F25.w` satisfies $w^{24} = 1$ in $\mathbb{F}_{25}$. -/
theorem F25.w_pow_24 : F25.w ^ 24 = 1 := by
  have hsq : F25.w ^ 24 = (F25.w ^ 12) ^ 2 := by ring
  rw [hsq, F25.w_pow_twelve]; decide

/-- The generator `F25.w` is a primitive $24$-th root of unity in $\mathbb{F}_{25}^\times$. -/
theorem F25.w_order : orderOf F25.w = 24 := by
  have hdvd : orderOf F25.w ∣ 24 := orderOf_dvd_iff_pow_eq_one.mpr F25.w_pow_24
  have hle : orderOf F25.w ≤ 24 := Nat.le_of_dvd (by decide) hdvd
  by_contra hne
  have hlt : orderOf F25.w < 24 := lt_of_le_of_ne hle hne
  have hdiv : ∀ d : Fin 24, d.1 ∣ 24 → d.1 ∣ 12 ∨ d.1 ∣ 8 := by decide
  rcases hdiv ⟨orderOf F25.w, hlt⟩ hdvd with h12 | h8
  · exact (show (4 : F25) ≠ 1 by decide)
      (F25.w_pow_twelve.symm.trans (orderOf_dvd_iff_pow_eq_one.mp h12))
  · exact (show (1 + 2 * F25.w : F25) ≠ 1 by decide)
      (F25.w_pow_eight.symm.trans (orderOf_dvd_iff_pow_eq_one.mp h8))

/-- In $\mathbb{F}_{25}$ (characteristic $5$), $2 \ne 0$. -/
theorem two_ne_zero_F25 : (2 : F25) ≠ 0 := by decide

end FieldF25

section FieldF49

/-- The finite field $\mathbb{F}_{49} = \mathbb{F}_7[w]/\langle w^2 + 6w + 3\rangle$
(Conway primitive polynomial). -/
abbrev F49 : Type := QuadraticAlgebra (ZMod 7) 4 1

/-- Irreducibility witness for $X^2 - X - 4$ over $\mathbb{F}_7$. -/
scoped instance instFactF49Irr : Fact (∀ r : ZMod 7, r ^ 2 ≠ 4 + 1 * r) := ⟨by decide⟩

/-- Finite type instance on $\mathbb{F}_{49}$ transported from $\mathbb{F}_7 \times \mathbb{F}_7$.
-/
scoped instance instFintypeF49 : Fintype F49 :=
  Fintype.ofEquiv (ZMod 7 × ZMod 7) (QuadraticAlgebra.equivProd 4 1).symm

/-- The canonical primitive generator $w \in \mathbb{F}_{49}$ satisfying $w^2 + 6w + 3 = 0$. -/
@[expose] def F49.w : F49 := QuadraticAlgebra.omega

/-- The Frobenius automorphism $\Theta : \mathbb{F}_{49} \simeq+* \mathbb{F}_{49}$, $a \mapsto a^7$,
realized as conjugation in `QuadraticAlgebra (ZMod 7) 4 1`. -/
@[expose] def frobF49 : F49 ≃+* F49 := QuadraticAlgebra.starAlgEquiv.toRingEquiv

/-- The field $\mathbb{F}_{49}$ has $49$ elements. -/
theorem card_F49 : Fintype.card F49 = 49 := by
  rw [Fintype.card_congr (QuadraticAlgebra.equivProd (4 : ZMod 7) 1),
    Fintype.card_prod, ZMod.card]

/-- The Frobenius automorphism `frobF49` acts by $z \mapsto z^7$. -/
theorem frobF49_apply (z : F49) : frobF49 z = z ^ 7 := by
  have h : ∀ x : F49, frobF49 x = x ^ 7 := by decide
  exact h z

/-- The Frobenius automorphism `frobF49` has order dividing $2$. -/
theorem frobF49_sq : (frobF49.toRingHom : F49 →+* F49)^[2] = RingHom.id F49 := by
  ext z : 1; exact star_involutive z

/-- Explicit closed form for the $m$-th iterate of `frobF49`. -/
theorem frobF49_iterate (m : ℕ) (a : F49) :
    frobF49.toRingHom^[m] a = if m % 2 = 0 then a else frobF49 a := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm
    · have hm1 : (m + 1) % 2 = 1 := by omega
      simp [hm, hm1]
    · have hm1 : (m + 1) % 2 = 0 := by omega
      simp only [hm, hm1, one_ne_zero, ↓reduceIte]; exact star_involutive a

/-- The generator `F49.w` satisfies $w^2 + 6w + 3 = 0$ in $\mathbb{F}_{49}$. -/
theorem F49.w_minPoly : F49.w ^ 2 + 6 * F49.w + 3 = 0 := by decide

private lemma F49.w_pow_two : F49.w ^ 2 = 4 + F49.w := by decide

private lemma F49.w_pow_four : F49.w ^ 4 = 6 + 2 * F49.w := by
  have hsq : F49.w ^ 4 = (F49.w ^ 2) ^ 2 := by ring
  rw [hsq, F49.w_pow_two]; decide

private lemma F49.w_pow_eight : F49.w ^ 8 = 3 := by
  have hsq : F49.w ^ 8 = (F49.w ^ 4) ^ 2 := by ring
  rw [hsq, F49.w_pow_four]; decide

private lemma F49.w_pow_sixteen : F49.w ^ 16 = 2 := by
  have hsq : F49.w ^ 16 = (F49.w ^ 8) ^ 2 := by ring
  rw [hsq, F49.w_pow_eight]; decide

private lemma F49.w_pow_twentyFour : F49.w ^ 24 = 6 := by
  have hmul : F49.w ^ 24 = F49.w ^ 16 * F49.w ^ 8 := by ring
  rw [hmul, F49.w_pow_sixteen, F49.w_pow_eight]; decide

/-- The generator `F49.w` satisfies $w^{48} = 1$ in $\mathbb{F}_{49}$. -/
theorem F49.w_pow_48 : F49.w ^ 48 = 1 := by
  have hsq : F49.w ^ 48 = (F49.w ^ 24) ^ 2 := by ring
  rw [hsq, F49.w_pow_twentyFour]; decide

/-- The generator `F49.w` is a primitive $48$-th root of unity in $\mathbb{F}_{49}^\times$. -/
theorem F49.w_order : orderOf F49.w = 48 := by
  have hdvd : orderOf F49.w ∣ 48 := orderOf_dvd_iff_pow_eq_one.mpr F49.w_pow_48
  have hle : orderOf F49.w ≤ 48 := Nat.le_of_dvd (by decide) hdvd
  by_contra hne
  have hlt : orderOf F49.w < 48 := lt_of_le_of_ne hle hne
  have hdiv : ∀ d : Fin 48, d.1 ∣ 48 → d.1 ∣ 24 ∨ d.1 ∣ 16 := by decide
  rcases hdiv ⟨orderOf F49.w, hlt⟩ hdvd with h24 | h16
  · exact (show (6 : F49) ≠ 1 by decide)
      (F49.w_pow_twentyFour.symm.trans (orderOf_dvd_iff_pow_eq_one.mp h24))
  · exact (show (2 : F49) ≠ 1 by decide)
      (F49.w_pow_sixteen.symm.trans (orderOf_dvd_iff_pow_eq_one.mp h16))

/-- In $\mathbb{F}_{49}$ (characteristic $7$), $2 \ne 0$. -/
theorem two_ne_zero_F49 : (2 : F49) ≠ 0 := by decide

end FieldF49

end Papers.arxiv_2305_10404
