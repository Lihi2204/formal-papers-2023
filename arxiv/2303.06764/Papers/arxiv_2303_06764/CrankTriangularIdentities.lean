module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina Ballantine, "Combinatorial proofs
   of theorems of Merca on the sum of different parts congruent to $r$ modulo $m$ in all
   partitions of $n$", arXiv:2303.06764v2 (arXiv:2303.06764), https://arxiv.org/abs/2303.06764v2.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06764.CrankPartialFractions
public import PaperLib.Combinatorics.Enumerative.Partition

import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries

/-!
# Minimal Excludant Bijection, Nonnegative Crank Recurrence, and Merca Corollaries 7.2–7.3

Formalization under standard Lean axioms of Ballantine's minimal excludant staircase bijection,
the alternating triangular recurrences for nonnegative crank counts $C(n)$, negative crank counts,
and positive crank counts $D(n)$, and Merca's Corollaries 7.2 and 7.3 of `arXiv:2303.06764v2`
(`arXiv:2303.06764`).

## Main declarations

- **Nonnegative Laurent exponent projection**: `nonnegLaurentSum`, `nonnegLaurentSumSeries`,
  `nonnegLaurentSumSeries_add`, `nonnegLaurentSumSeries_sub`, `nonnegLaurentSumSeries_sum`,
  `nonnegLaurentSumSeries_map_C`, `coeff_nonnegLaurentSumSeries_crankSeries`, and
  `nonnegCrankCount_eq_sum_triangular`, extracting $C(n) = \sum_{j \ge 0} (-1)^j p(n - j(j+1)/2)$
  from the Andrews–Garvan partial-fraction congruence.
- **Ballantine's minimal excludant staircase bijection**: `mexGtEquiv`,
  `card_filter_lt_mex`, `card_filter_mex_eq_succ`, `oddMexCount`,
  `oddMexCount_eq_sum_triangular`, `nonnegCrankCount_eq_oddMexCount`,
  `negCrankCount_eq_sum_triangular`, `posCrankCount_add_ite_eq_sum_triangular`, and
  `posCrankCount_eq_sum_triangular_of_ne_one`.
- **Merca's Corollaries 7.2 and 7.3**: `merc_cor_7_2_i`, `merc_cor_7_2_ii`,
  `merc_cor_7_2_ii_of_not_modEq`, `merc_cor_7_2_ii_negCrank`, `merc_cor_7_2`, `merc_cor_7_3_i`,
  `merc_cor_7_3_ii`, `merc_cor_7_3_ii_of_not_dvd`, `merc_cor_7_3_ii_negCrank`, and `merc_cor_7_3`,
  together with compiled-source discrepancy counterexamples `erratum_cor_7_2_ii` and
  `erratum_cor_7_3_ii` for the $k = 1$ crank-symmetry exception $D(1) = 0 \neq 1$.

## Source correspondence

Corresponds to Section 2 of
`main.tex` (`arXiv:2303.06764v2`, `arXiv:2303.06764`).

## Formalization Notes

1. **Corollary 7.2(ii) $k = 1$ crank-symmetry exception**: Berkovich–Garvan
   crank symmetry $D(k) = |\{\lambda \vdash k \mid cr(\lambda) < 0\}|$ holds for $k \neq 1$,
   whereas at $k = 1$ the unique partition `(1)` has $cr(1) = -1$, so $D(1) = 0$ while
   $\mathrm{negCrankCount}(1) = 1$. Consequently, when $1 \le n$ and $n - 1 \equiv r \pmod m$,
   the right-hand side of Corollary 7.2(ii) in terms of $D(n - mj - r)$ omits the $k = 1$ term
   $n - 1$ (`erratum_cor_7_2_ii` at $m = 2, r = 1, n = 2$, where $1 \neq 0$). Repaired both via
   `negCrankCount` (`merc_cor_7_2_ii_negCrank`) and explicitly in terms of `posCrankCount` with
   the `n - 1` boundary term (`merc_cor_7_2_ii`).
2. **Corollary 7.3(ii) $k = 1$ crank-symmetry exception**: similarly, when
   $1 \le n$ and $m \mid (n - 1)$, the right-hand side in terms of $D(n - mj)$ omits $(n - 1)/m$
   (`erratum_cor_7_3_ii` at $m = 2, n = 3$, where $1 \neq 0$). Repaired in
   `merc_cor_7_3_ii_negCrank` and `merc_cor_7_3_ii`.
-/

public section

open scoped BigOperators Finset PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2303_06764

/-! ### Nonnegative Laurent Exponent Projection -/

/-- Additive homomorphism $\mathbb{Q}[T; T^{-1}] \to \mathbb{Q}$ summing the coefficients of
$T^z$ over all nonnegative integer exponents $z \ge 0$, defined by truncating negative powers and
evaluating at $1$. -/
noncomputable def nonnegLaurentSum : LaurentPolynomial ℚ →+ ℚ :=
  (Polynomial.evalRingHom (1 : ℚ)).toAddMonoidHom.comp LaurentPolynomial.trunc

theorem nonnegLaurentSum_def :
    nonnegLaurentSum =
      (Polynomial.evalRingHom (1 : ℚ)).toAddMonoidHom.comp LaurentPolynomial.trunc := by
  rfl

@[simp]
theorem nonnegLaurentSum_C_mul_T (r : ℚ) (z : ℤ) :
    nonnegLaurentSum (LaurentPolynomial.C r * LaurentPolynomial.T z) =
      if 0 ≤ z then r else 0 := by
  change (LaurentPolynomial.trunc (LaurentPolynomial.C r * LaurentPolynomial.T z)).eval 1 = _
  rw [LaurentPolynomial.trunc_C_mul_T]
  split_ifs <;> simp

@[simp]
theorem nonnegLaurentSum_T (z : ℤ) :
    nonnegLaurentSum (LaurentPolynomial.T z) = if 0 ≤ z then 1 else 0 := by
  simpa using nonnegLaurentSum_C_mul_T 1 z

@[simp]
theorem nonnegLaurentSum_C (c : ℚ) : nonnegLaurentSum (LaurentPolynomial.C c) = c := by
  simpa using nonnegLaurentSum_C_mul_T c 0

@[simp]
theorem nonnegLaurentSum_one : nonnegLaurentSum 1 = 1 :=
  nonnegLaurentSum_C 1

/-- Scalar-linearity of `nonnegLaurentSum` with respect to `LaurentPolynomial.C`. -/
theorem nonnegLaurentSum_C_mul (c : ℚ) (f : LaurentPolynomial ℚ) :
    nonnegLaurentSum (LaurentPolynomial.C c * f) = c * nonnegLaurentSum f := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [mul_add, map_add, map_add, hp, hq, mul_add]
  | C_mul_T z r =>
    rw [← mul_assoc, ← map_mul, nonnegLaurentSum_C_mul_T, nonnegLaurentSum_C_mul_T]
    split_ifs <;> ring

/-- Coefficientwise application of `nonnegLaurentSum` to formal power series in
`(LaurentPolynomial ℚ)⟦X⟧`. -/
noncomputable def nonnegLaurentSumSeries (F : (LaurentPolynomial ℚ)⟦X⟧) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n ↦ nonnegLaurentSum (PowerSeries.coeff n F)

theorem nonnegLaurentSumSeries_def (F : (LaurentPolynomial ℚ)⟦X⟧) :
    nonnegLaurentSumSeries F =
      PowerSeries.mk fun n ↦ nonnegLaurentSum (PowerSeries.coeff n F) := by
  rfl

@[simp, grind =]
theorem coeff_nonnegLaurentSumSeries (F : (LaurentPolynomial ℚ)⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (nonnegLaurentSumSeries F) = nonnegLaurentSum (PowerSeries.coeff n F) :=
  PowerSeries.coeff_mk n _

@[simp]
theorem nonnegLaurentSumSeries_zero : nonnegLaurentSumSeries 0 = 0 :=
  PowerSeries.ext fun n ↦ by simp

@[simp]
theorem nonnegLaurentSumSeries_one : nonnegLaurentSumSeries 1 = 1 :=
  PowerSeries.ext fun n ↦ by
    rw [coeff_nonnegLaurentSumSeries, PowerSeries.coeff_one, PowerSeries.coeff_one]
    split_ifs <;> simp

/-- `nonnegLaurentSumSeries` preserves addition of formal power series. -/
theorem nonnegLaurentSumSeries_add (F G : (LaurentPolynomial ℚ)⟦X⟧) :
    nonnegLaurentSumSeries (F + G) = nonnegLaurentSumSeries F + nonnegLaurentSumSeries G :=
  PowerSeries.ext fun n ↦ by simp

/-- `nonnegLaurentSumSeries` preserves subtraction of formal power series. -/
theorem nonnegLaurentSumSeries_sub (F G : (LaurentPolynomial ℚ)⟦X⟧) :
    nonnegLaurentSumSeries (F - G) = nonnegLaurentSumSeries F - nonnegLaurentSumSeries G :=
  PowerSeries.ext fun n ↦ by simp

/-- `nonnegLaurentSumSeries` commutes with finite sums of formal power series. -/
theorem nonnegLaurentSumSeries_sum {ι : Type*} (s : Finset ι)
    (f : ι → (LaurentPolynomial ℚ)⟦X⟧) :
    nonnegLaurentSumSeries (∑ i ∈ s, f i) = ∑ i ∈ s, nonnegLaurentSumSeries (f i) :=
  PowerSeries.ext fun n ↦ by simp [map_sum]

/-- Series over `ℚ` embedded via `LaurentPolynomial.C` commute with `nonnegLaurentSumSeries`
under multiplication on the left. -/
theorem nonnegLaurentSumSeries_map_C_mul (f : ℚ⟦X⟧) (G : (LaurentPolynomial ℚ)⟦X⟧) :
    nonnegLaurentSumSeries (PowerSeries.map LaurentPolynomial.C f * G) =
      f * nonnegLaurentSumSeries G := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [coeff_nonnegLaurentSumSeries, PowerSeries.coeff_mul, PowerSeries.coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [PowerSeries.coeff_map, nonnegLaurentSum_C_mul, coeff_nonnegLaurentSumSeries]

/-- `nonnegLaurentSumSeries` is a left inverse to embedding `ℚ⟦X⟧` via `LaurentPolynomial.C`. -/
theorem nonnegLaurentSumSeries_map_C (f : ℚ⟦X⟧) :
    nonnegLaurentSumSeries (PowerSeries.map LaurentPolynomial.C f) = f := by
  rw [← mul_one (PowerSeries.map LaurentPolynomial.C f), nonnegLaurentSumSeries_map_C_mul,
    nonnegLaurentSumSeries_one, mul_one]

/-- Divisibility by `X ^ M` is preserved under `nonnegLaurentSumSeries`. -/
theorem X_pow_dvd_nonnegLaurentSumSeries {F : (LaurentPolynomial ℚ)⟦X⟧} {M : ℕ}
    (h : (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ M ∣ F) :
    (PowerSeries.X : ℚ⟦X⟧) ^ M ∣ nonnegLaurentSumSeries F := by
  rw [PowerSeries.X_pow_dvd_iff] at h ⊢
  intro d hd
  rw [coeff_nonnegLaurentSumSeries, h d hd, map_zero]

/-- Applying `nonnegLaurentSumSeries` to `crankSeries` extracts the nonnegative crank counts
$C(n)$ as rational coefficients. -/
theorem coeff_nonnegLaurentSumSeries_crankSeries (n : ℕ) :
    PowerSeries.coeff n (nonnegLaurentSumSeries crankSeries) = (nonnegCrankCount n : ℚ) := by
  rw [coeff_nonnegLaurentSumSeries, coeff_crankSeries, map_sum, nonnegCrankCount_def,
    Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [nonnegLaurentSum_T]
  split_ifs <;> simp

/-! ### Evaluating `nonnegLaurentSumSeries` on the Partial-Fraction Poles -/

private lemma nonnegLaurentSumSeries_C_mul_X_pow (a : LaurentPolynomial ℚ) (m : ℕ) :
    nonnegLaurentSumSeries
      (PowerSeries.C a * (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ m) =
      PowerSeries.C (nonnegLaurentSum a) * (PowerSeries.X : ℚ⟦X⟧) ^ m := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [coeff_nonnegLaurentSumSeries, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
  split_ifs <;> simp

private lemma one_sub_mul_geom_sum {A : Type*} [CommRing A] (u : A) (M : ℕ) :
    (1 - u) * (∑ r ∈ Finset.range M, u ^ r) = 1 - u ^ M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

private lemma X_pow_dvd_invOfUnit_one_sub_sub_geom {A : Type*} [CommRing A] {u : A⟦X⟧}
    (hu : (PowerSeries.X : A⟦X⟧) ∣ u) (M : ℕ) :
    (PowerSeries.X : A⟦X⟧) ^ M ∣
      PowerSeries.invOfUnit (1 - u) 1 - ∑ r ∈ Finset.range M, u ^ r := by
  have hu0 : PowerSeries.constantCoeff u = 0 := PowerSeries.X_dvd_iff.mp hu
  have hcc : PowerSeries.constantCoeff (1 - u) = 1 := by simp [hu0]
  have heq : PowerSeries.invOfUnit (1 - u) 1 - ∑ r ∈ Finset.range M, u ^ r =
      PowerSeries.invOfUnit (1 - u) 1 * u ^ M := by
    calc PowerSeries.invOfUnit (1 - u) 1 - ∑ r ∈ Finset.range M, u ^ r
        = PowerSeries.invOfUnit (1 - u) 1 -
            (PowerSeries.invOfUnit (1 - u) 1 * (1 - u)) * ∑ r ∈ Finset.range M, u ^ r := by
            rw [PowerSeries.invOfUnit_mul _ 1 hcc, one_mul]
      _ = PowerSeries.invOfUnit (1 - u) 1 *
            (1 - (1 - u) * ∑ r ∈ Finset.range M, u ^ r) := by ring
      _ = PowerSeries.invOfUnit (1 - u) 1 * u ^ M := by
            rw [one_sub_mul_geom_sum, sub_sub_cancel]
  rw [heq]
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hu M) _

private lemma nonnegLaurentSumSeries_pos_pole {k : ℕ} (hk : 1 ≤ k) :
    nonnegLaurentSumSeries
      (PowerSeries.C (1 - LaurentPolynomial.T 1) *
        PowerSeries.invOfUnit (1 - PowerSeries.C (LaurentPolynomial.T 1) *
          (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ k) 1) = 0 := by
  let R := (LaurentPolynomial ℚ)⟦X⟧
  let u : R := PowerSeries.C (LaurentPolynomial.T 1) * (PowerSeries.X : R) ^ k
  have hu : (PowerSeries.X : R) ∣ u :=
    dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
  refine eq_of_forall_X_pow_dvd_sub fun N ↦ ?_
  rw [sub_zero]
  have hdvd : (PowerSeries.X : R) ^ (N + 1) ∣
      PowerSeries.C (1 - LaurentPolynomial.T 1) * PowerSeries.invOfUnit (1 - u) 1 -
        PowerSeries.C (1 - LaurentPolynomial.T 1) * ∑ r ∈ Finset.range (N + 1), u ^ r := by
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (X_pow_dvd_invOfUnit_one_sub_sub_geom hu (N + 1)) _
  have hsum_zero : nonnegLaurentSumSeries
      (PowerSeries.C (1 - LaurentPolynomial.T 1) * ∑ r ∈ Finset.range (N + 1), u ^ r) = 0 := by
    rw [Finset.mul_sum, nonnegLaurentSumSeries_sum]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hpow : PowerSeries.C (1 - LaurentPolynomial.T 1) * u ^ r =
        PowerSeries.C (LaurentPolynomial.T (r : ℤ) - LaurentPolynomial.T ((r : ℤ) + 1)) *
          (PowerSeries.X : R) ^ (k * r) := by
      dsimp [u]
      rw [mul_pow, ← pow_mul, ← mul_assoc, ← map_pow, ← map_mul, LaurentPolynomial.T_pow,
        mul_one, sub_mul, one_mul, ← LaurentPolynomial.T_add, add_comm 1 (r : ℤ)]
    rw [hpow, nonnegLaurentSumSeries_C_mul_X_pow, map_sub, nonnegLaurentSum_T, nonnegLaurentSum_T,
      ite_eq_left (Int.natCast_nonneg r), ite_eq_left (by omega), sub_self, map_zero, zero_mul]
  have hproj := X_pow_dvd_nonnegLaurentSumSeries hdvd
  rwa [nonnegLaurentSumSeries_sub, hsum_zero, sub_zero] at hproj

private lemma nonnegLaurentSumSeries_neg_pole {k : ℕ} (hk : 1 ≤ k) :
    nonnegLaurentSumSeries
      (PowerSeries.C ((1 - LaurentPolynomial.T 1) * LaurentPolynomial.T (-1)) *
        (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ k *
        PowerSeries.invOfUnit (1 - PowerSeries.C (LaurentPolynomial.T (-1)) *
          (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ k) 1) =
      -(PowerSeries.X : ℚ⟦X⟧) ^ k := by
  let R := (LaurentPolynomial ℚ)⟦X⟧
  let v : R := PowerSeries.C (LaurentPolynomial.T (-1)) * (PowerSeries.X : R) ^ k
  have hv : (PowerSeries.X : R) ∣ v :=
    dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
  refine eq_of_forall_X_pow_dvd_sub fun N ↦ ?_
  have hdvd : (PowerSeries.X : R) ^ (N + 1) ∣
      PowerSeries.C ((1 - LaurentPolynomial.T 1) * LaurentPolynomial.T (-1)) *
        (PowerSeries.X : R) ^ k * PowerSeries.invOfUnit (1 - v) 1 -
      PowerSeries.C ((1 - LaurentPolynomial.T 1) * LaurentPolynomial.T (-1)) *
        (PowerSeries.X : R) ^ k * ∑ r ∈ Finset.range (N + 1), v ^ r := by
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (X_pow_dvd_invOfUnit_one_sub_sub_geom hv (N + 1)) _
  have hsum_eval : nonnegLaurentSumSeries
      (PowerSeries.C ((1 - LaurentPolynomial.T 1) * LaurentPolynomial.T (-1)) *
        (PowerSeries.X : R) ^ k * ∑ r ∈ Finset.range (N + 1), v ^ r) =
      -(PowerSeries.X : ℚ⟦X⟧) ^ k := by
    rw [Finset.mul_sum, nonnegLaurentSumSeries_sum, Finset.sum_range_succ']
    have h0 : nonnegLaurentSumSeries
        (PowerSeries.C ((1 - LaurentPolynomial.T 1) * LaurentPolynomial.T (-1)) *
          (PowerSeries.X : R) ^ k * v ^ 0) = -(PowerSeries.X : ℚ⟦X⟧) ^ k := by
      have hc : (1 - LaurentPolynomial.T 1 : LaurentPolynomial ℚ) * LaurentPolynomial.T (-1) =
          LaurentPolynomial.T (-1) - 1 := by
        rw [sub_mul, one_mul, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
      rw [pow_zero, mul_one, hc, nonnegLaurentSumSeries_C_mul_X_pow, map_sub, nonnegLaurentSum_T,
        nonnegLaurentSum_one, ite_eq_right (by omega), zero_sub, map_neg, map_one, neg_one_mul]
    have htail : ∑ m ∈ Finset.range N, nonnegLaurentSumSeries
        (PowerSeries.C ((1 - LaurentPolynomial.T 1) * LaurentPolynomial.T (-1)) *
          (PowerSeries.X : R) ^ k * v ^ (m + 1)) = 0 := by
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      have hpow : PowerSeries.C ((1 - LaurentPolynomial.T 1) * LaurentPolynomial.T (-1)) *
          (PowerSeries.X : R) ^ k * v ^ (m + 1) =
          PowerSeries.C (LaurentPolynomial.T (-((m : ℤ) + 2)) -
            LaurentPolynomial.T (-((m : ℤ) + 1))) *
            (PowerSeries.X : R) ^ (k + k * (m + 1)) := by
        dsimp [v]
        have hc : ((1 - LaurentPolynomial.T 1 : LaurentPolynomial ℚ) *
            LaurentPolynomial.T (-1)) * LaurentPolynomial.T (-1) ^ (m + 1) =
            LaurentPolynomial.T (-((m : ℤ) + 2)) - LaurentPolynomial.T (-((m : ℤ) + 1)) := by
          rw [LaurentPolynomial.T_pow, sub_mul, one_mul, ← LaurentPolynomial.T_add,
            add_neg_cancel, LaurentPolynomial.T_zero, sub_mul, one_mul, ← LaurentPolynomial.T_add]
          congr 1
          · exact congrArg LaurentPolynomial.T (by omega)
          · exact congrArg LaurentPolynomial.T (by omega)
        rw [mul_pow, ← pow_mul,
          show PowerSeries.C ((1 - LaurentPolynomial.T 1) * LaurentPolynomial.T (-1)) *
              (PowerSeries.X : R) ^ k *
              (PowerSeries.C (LaurentPolynomial.T (-1)) ^ (m + 1) *
                (PowerSeries.X : R) ^ (k * (m + 1))) =
            (PowerSeries.C ((1 - LaurentPolynomial.T 1) * LaurentPolynomial.T (-1)) *
              PowerSeries.C (LaurentPolynomial.T (-1)) ^ (m + 1)) *
              ((PowerSeries.X : R) ^ k * (PowerSeries.X : R) ^ (k * (m + 1))) by ring,
          ← map_pow, ← map_mul, hc, ← pow_add]
      rw [hpow, nonnegLaurentSumSeries_C_mul_X_pow, map_sub, nonnegLaurentSum_T, nonnegLaurentSum_T,
        ite_eq_right (by omega), ite_eq_right (by omega), sub_self, map_zero, zero_mul]
    rw [htail, h0, zero_add]
  have hproj := X_pow_dvd_nonnegLaurentSumSeries hdvd
  rwa [nonnegLaurentSumSeries_sub, hsum_eval] at hproj

private lemma map_C_qBinom (m k : ℕ) :
    PowerSeries.map LaurentPolynomial.C (QAnalogue.qBinom (PowerSeries.X : ℚ⟦X⟧) m k) =
      QAnalogue.qBinom (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) m k := by
  induction m generalizing k with
  | zero =>
    cases k <;> simp
  | succ m ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [QAnalogue.qBinom_succ_succ, QAnalogue.qBinom_succ_succ, map_add, map_mul, map_pow,
        PowerSeries.map_X, ih, ih]

private lemma X_pow_dvd_nonnegLaurentSumSeries_crankSeries_sub (N : ℕ) :
    (PowerSeries.X : ℚ⟦X⟧) ^ (N + 1) ∣
      nonnegLaurentSumSeries crankSeries -
        ∑ k ∈ Finset.range (N + 1),
          (-1 : ℚ⟦X⟧) ^ k * (PowerSeries.X : ℚ⟦X⟧) ^ (k * (k + 1) / 2) *
            QAnalogue.qBinom (PowerSeries.X : ℚ⟦X⟧) (2 * N) (N - k) := by
  have hdvd0 := X_pow_dvd_crankSeries_sub_partial_fractions N
  set L1 : (LaurentPolynomial ℚ)⟦X⟧ :=
    PowerSeries.C (LaurentPolynomial.T 1 - 1) * PowerSeries.X
  set A0 : (LaurentPolynomial ℚ)⟦X⟧ :=
    QAnalogue.qBinom (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) (2 * N) N
  set S1 : (LaurentPolynomial ℚ)⟦X⟧ :=
    ∑ k ∈ Finset.Icc 1 N,
      (-1 : (LaurentPolynomial ℚ)⟦X⟧) ^ k * PowerSeries.X ^ (k * (k + 1) / 2) *
        QAnalogue.qBinom PowerSeries.X (2 * N) (N - k) *
        PowerSeries.C (1 - LaurentPolynomial.T 1) *
        PowerSeries.invOfUnit (1 - PowerSeries.C (LaurentPolynomial.T 1) *
          (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ k) 1
  set S2 : (LaurentPolynomial ℚ)⟦X⟧ :=
    ∑ k ∈ Finset.Icc 1 N,
      (-1 : (LaurentPolynomial ℚ)⟦X⟧) ^ (k - 1) * PowerSeries.X ^ (k * (k - 1) / 2) *
        QAnalogue.qBinom PowerSeries.X (2 * N) (N - k) *
        PowerSeries.C ((1 - LaurentPolynomial.T 1) * LaurentPolynomial.T (-1)) *
        PowerSeries.X ^ k *
        PowerSeries.invOfUnit (1 - PowerSeries.C (LaurentPolynomial.T (-1)) *
          (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ k) 1
  change (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ (N + 1) ∣
    (crankSeries + L1) - (A0 + S1 + S2) at hdvd0
  have hdvd := X_pow_dvd_nonnegLaurentSumSeries hdvd0
  rw [nonnegLaurentSumSeries_sub, nonnegLaurentSumSeries_add crankSeries L1,
    nonnegLaurentSumSeries_add (A0 + S1) S2, nonnegLaurentSumSeries_add A0 S1] at hdvd
  have hcorr : nonnegLaurentSumSeries L1 = 0 := by
    have h := nonnegLaurentSumSeries_C_mul_X_pow (LaurentPolynomial.T 1 - 1) 1
    rw [pow_one, map_sub nonnegLaurentSum, nonnegLaurentSum_T, nonnegLaurentSum_one,
      ite_eq_left (by omega : (0 : ℤ) ≤ 1), sub_self, map_zero, zero_mul] at h
    exact h
  have h0 : nonnegLaurentSumSeries A0 =
      QAnalogue.qBinom (PowerSeries.X : ℚ⟦X⟧) (2 * N) N := by
    dsimp only [A0]
    rw [← map_C_qBinom, nonnegLaurentSumSeries_map_C]
  have hpos : nonnegLaurentSumSeries S1 = 0 := by
    dsimp only [S1]
    rw [nonnegLaurentSumSeries_sum]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hmap : (-1 : (LaurentPolynomial ℚ)⟦X⟧) ^ k * PowerSeries.X ^ (k * (k + 1) / 2) *
        QAnalogue.qBinom PowerSeries.X (2 * N) (N - k) =
        PowerSeries.map LaurentPolynomial.C
          ((-1 : ℚ⟦X⟧) ^ k * (PowerSeries.X : ℚ⟦X⟧) ^ (k * (k + 1) / 2) *
            QAnalogue.qBinom (PowerSeries.X : ℚ⟦X⟧) (2 * N) (N - k)) := by
      rw [map_mul, map_mul, map_pow, map_neg, map_one, map_pow, PowerSeries.map_X, map_C_qBinom]
    rw [mul_assoc (_ * _ * _), hmap, nonnegLaurentSumSeries_map_C_mul,
      nonnegLaurentSumSeries_pos_pole (Finset.mem_Icc.mp hk).1, mul_zero]
  have hneg : nonnegLaurentSumSeries S2 =
      ∑ k ∈ Finset.Icc 1 N,
        (-1 : ℚ⟦X⟧) ^ k * (PowerSeries.X : ℚ⟦X⟧) ^ (k * (k + 1) / 2) *
          QAnalogue.qBinom (PowerSeries.X : ℚ⟦X⟧) (2 * N) (N - k) := by
    dsimp only [S2]
    rw [nonnegLaurentSumSeries_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hmap : (-1 : (LaurentPolynomial ℚ)⟦X⟧) ^ (k - 1) * PowerSeries.X ^ (k * (k - 1) / 2) *
        QAnalogue.qBinom PowerSeries.X (2 * N) (N - k) =
        PowerSeries.map LaurentPolynomial.C
          ((-1 : ℚ⟦X⟧) ^ (k - 1) * (PowerSeries.X : ℚ⟦X⟧) ^ (k * (k - 1) / 2) *
            QAnalogue.qBinom (PowerSeries.X : ℚ⟦X⟧) (2 * N) (N - k)) := by
      rw [map_mul, map_mul, map_pow, map_neg, map_one, map_pow, PowerSeries.map_X, map_C_qBinom]
    have htri : k * (k - 1) / 2 + k = k * (k + 1) / 2 := by
      rcases k with _ | m
      · omega
      · simp only [Nat.add_sub_cancel]
        refine Nat.eq_of_mul_eq_mul_left Nat.two_pos ?_
        have h1 : 2 * ((m + 1) * m / 2) = (m + 1) * m := by
          rw [mul_comm (m + 1) m]
          exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self m))
        have h2 : 2 * ((m + 1) * (m + 1 + 1) / 2) = (m + 1) * (m + 1 + 1) :=
          Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (m + 1)))
        rw [mul_add, h1, h2]
        ring
    have hsign : (-1 : ℚ⟦X⟧) ^ (k - 1) * (-1) = (-1 : ℚ⟦X⟧) ^ k := by
      rw [← pow_succ, show k - 1 + 1 = k by omega]
    have hassoc :
        (-1 : (LaurentPolynomial ℚ)⟦X⟧) ^ (k - 1) * PowerSeries.X ^ (k * (k - 1) / 2) *
          QAnalogue.qBinom PowerSeries.X (2 * N) (N - k) *
          PowerSeries.C ((1 - LaurentPolynomial.T 1) * LaurentPolynomial.T (-1)) *
          PowerSeries.X ^ k *
          PowerSeries.invOfUnit (1 - PowerSeries.C (LaurentPolynomial.T (-1)) *
            (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ k) 1 =
        ((-1 : (LaurentPolynomial ℚ)⟦X⟧) ^ (k - 1) * PowerSeries.X ^ (k * (k - 1) / 2) *
          QAnalogue.qBinom PowerSeries.X (2 * N) (N - k)) *
          (PowerSeries.C ((1 - LaurentPolynomial.T 1) * LaurentPolynomial.T (-1)) *
            PowerSeries.X ^ k *
            PowerSeries.invOfUnit (1 - PowerSeries.C (LaurentPolynomial.T (-1)) *
              (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ k) 1) := by ring
    rw [hassoc, hmap, nonnegLaurentSumSeries_map_C_mul, nonnegLaurentSumSeries_neg_pole hk1]
    calc ((-1 : ℚ⟦X⟧) ^ (k - 1) * (PowerSeries.X : ℚ⟦X⟧) ^ (k * (k - 1) / 2) *
            QAnalogue.qBinom (PowerSeries.X : ℚ⟦X⟧) (2 * N) (N - k)) *
            (-(PowerSeries.X : ℚ⟦X⟧) ^ k)
        = ((-1 : ℚ⟦X⟧) ^ (k - 1) * (-1)) *
            ((PowerSeries.X : ℚ⟦X⟧) ^ (k * (k - 1) / 2) * (PowerSeries.X : ℚ⟦X⟧) ^ k) *
            QAnalogue.qBinom (PowerSeries.X : ℚ⟦X⟧) (2 * N) (N - k) := by ring
      _ = (-1 : ℚ⟦X⟧) ^ k * (PowerSeries.X : ℚ⟦X⟧) ^ (k * (k + 1) / 2) *
            QAnalogue.qBinom (PowerSeries.X : ℚ⟦X⟧) (2 * N) (N - k) := by
            rw [hsign, ← pow_add, htri]
  have hrange : QAnalogue.qBinom (PowerSeries.X : ℚ⟦X⟧) (2 * N) N +
      (∑ k ∈ Finset.Icc 1 N,
        (-1 : ℚ⟦X⟧) ^ k * (PowerSeries.X : ℚ⟦X⟧) ^ (k * (k + 1) / 2) *
          QAnalogue.qBinom (PowerSeries.X : ℚ⟦X⟧) (2 * N) (N - k)) =
      ∑ k ∈ Finset.range (N + 1),
        (-1 : ℚ⟦X⟧) ^ k * (PowerSeries.X : ℚ⟦X⟧) ^ (k * (k + 1) / 2) *
          QAnalogue.qBinom (PowerSeries.X : ℚ⟦X⟧) (2 * N) (N - k) := by
    rw [Finset.sum_range_succ', pow_zero, Nat.zero_mul, Nat.zero_div, pow_zero, one_mul, one_mul,
      Nat.sub_zero, add_comm]
    congr 1
    rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Order.succ_eq_add_one,
      Nat.add_sub_cancel]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [add_comm 1 j]
  rw [hcorr, add_zero, h0, hpos, add_zero, hneg, hrange] at hdvd
  exact hdvd

private lemma X_pow_dvd_prod_one_sub_sub_one_rat {s : Finset ℕ} (g : ℕ → ℚ⟦X⟧) {M : ℕ}
    (hg : ∀ i ∈ s, (PowerSeries.X : ℚ⟦X⟧) ^ M ∣ g i) :
    (PowerSeries.X : ℚ⟦X⟧) ^ M ∣ (∏ i ∈ s, (1 - g i)) - 1 := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have haM := hg a (Finset.mem_insert_self a s)
    have hsM := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    rw [show (1 - g a) * (∏ i ∈ s, (1 - g i)) - 1 =
        (1 - g a) * ((∏ i ∈ s, (1 - g i)) - 1) - g a by ring]
    exact dvd_sub (dvd_mul_of_dvd_right hsM _) haM

private lemma X_pow_dvd_pentagonalSeries_sub_qPochhammer (M : ℕ) :
    (PowerSeries.X : ℚ⟦X⟧) ^ (M + 1) ∣
      PowerSeries.pentagonalSeries ℚ -
        QAnalogue.qPochhammer (PowerSeries.X : ℚ⟦X⟧) PowerSeries.X M := by
  let _ : TopologicalSpace ℚ := ⊥
  have _ : DiscreteTopology ℚ := ⟨rfl⟩
  rw [← PowerSeries.WithPiTopology.tprod_one_sub_X_pow]
  have hp := (PowerSeries.hasProd_one_sub_mul_pow
    (PowerSeries.X : ℚ⟦X⟧) PowerSeries.constantCoeff_X).tprod_eq
  have hfn : (fun n : ℕ ↦ 1 - (PowerSeries.X : ℚ⟦X⟧) * (PowerSeries.X : ℚ⟦X⟧) ^ n) =
      fun n : ℕ ↦ 1 - (PowerSeries.X : ℚ⟦X⟧) ^ (n + 1) :=
    funext fun n ↦ by rw [← pow_succ']
  rw [hfn] at hp
  rw [hp, QAnalogue.qPochhammer_self_eq_prod_range, PowerSeries.X_pow_dvd_iff]
  intro d hd
  rw [map_sub, PowerSeries.coeff_mk, sub_eq_zero]
  symm
  refine coeff_eq_of_X_pow_dvd_sub ?_
  have hd_tail : ∀ K : ℕ, d ≤ K → (PowerSeries.X : ℚ⟦X⟧) ^ (d + 1) ∣
      (∏ m ∈ Finset.range K, (1 - (PowerSeries.X : ℚ⟦X⟧) ^ (m + 1))) -
      (∏ m ∈ Finset.range d, (1 - (PowerSeries.X : ℚ⟦X⟧) ^ (m + 1))) := by
    intro K hK
    have hdvd : (PowerSeries.X : ℚ⟦X⟧) ^ (d + 1) ∣
        (∏ m ∈ Finset.Ico d K, (1 - (PowerSeries.X : ℚ⟦X⟧) ^ (m + 1))) - 1 :=
      X_pow_dvd_prod_one_sub_sub_one_rat _ fun m hm ↦
        pow_dvd_pow PowerSeries.X (by rw [Finset.mem_Ico] at hm; omega)
    rw [show (∏ m ∈ Finset.range K, (1 - (PowerSeries.X : ℚ⟦X⟧) ^ (m + 1))) -
          (∏ m ∈ Finset.range d, (1 - (PowerSeries.X : ℚ⟦X⟧) ^ (m + 1))) =
        (∏ m ∈ Finset.range d, (1 - (PowerSeries.X : ℚ⟦X⟧) ^ (m + 1))) *
          ((∏ m ∈ Finset.Ico d K, (1 - (PowerSeries.X : ℚ⟦X⟧) ^ (m + 1))) - 1) by
        rw [← Finset.prod_range_mul_prod_Ico _ hK]; ring]
    exact dvd_mul_of_dvd_right hdvd _
  rw [show (∏ m ∈ Finset.range M, (1 - (PowerSeries.X : ℚ⟦X⟧) ^ (m + 1))) -
        (∏ m ∈ Finset.range (d + 1), (1 - (PowerSeries.X : ℚ⟦X⟧) ^ (m + 1))) =
      ((∏ m ∈ Finset.range M, (1 - (PowerSeries.X : ℚ⟦X⟧) ^ (m + 1))) -
        (∏ m ∈ Finset.range d, (1 - (PowerSeries.X : ℚ⟦X⟧) ^ (m + 1)))) -
      ((∏ m ∈ Finset.range (d + 1), (1 - (PowerSeries.X : ℚ⟦X⟧) ^ (m + 1))) -
        (∏ m ∈ Finset.range d, (1 - (PowerSeries.X : ℚ⟦X⟧) ^ (m + 1)))) by ring]
  exact dvd_sub (hd_tail M (by omega)) (hd_tail (d + 1) (Nat.le_succ d))

private lemma X_pow_dvd_qBinom_sub_partitionSeries {N k : ℕ} (hk : k ≤ N) :
    (PowerSeries.X : ℚ⟦X⟧) ^ (N - k + 1) ∣
      QAnalogue.qBinom (PowerSeries.X : ℚ⟦X⟧) (2 * N) (N - k) -
        Nat.Partition.partitionSeries ℚ := by
  set B : ℚ⟦X⟧ := QAnalogue.qBinom PowerSeries.X (2 * N) (N - k)
  set Q1 : ℚ⟦X⟧ := QAnalogue.qPochhammer PowerSeries.X PowerSeries.X (N - k)
  set Q2 : ℚ⟦X⟧ := QAnalogue.qPochhammer PowerSeries.X PowerSeries.X (N + k)
  have hprod : B * Q1 * Q2 =
      QAnalogue.qPochhammer (PowerSeries.X : ℚ⟦X⟧) PowerSeries.X (2 * N) := by
    have h := QAnalogue.qBinom_mul_qFactorial_mul_qFactorial (PowerSeries.X : ℚ⟦X⟧)
      (show N - k ≤ 2 * N by omega)
    rw [show 2 * N - (N - k) = N + k by omega] at h
    dsimp [B, Q1, Q2]
    rw [QAnalogue.qPochhammer_self_eq_one_sub_pow_mul_qFactorial _ (N - k),
      QAnalogue.qPochhammer_self_eq_one_sub_pow_mul_qFactorial _ (N + k),
      QAnalogue.qPochhammer_self_eq_one_sub_pow_mul_qFactorial _ (2 * N)]
    calc QAnalogue.qBinom (PowerSeries.X : ℚ⟦X⟧) (2 * N) (N - k) *
            ((1 - PowerSeries.X) ^ (N - k) * QAnalogue.qFactorial PowerSeries.X (N - k)) *
            ((1 - PowerSeries.X) ^ (N + k) * QAnalogue.qFactorial PowerSeries.X (N + k))
        = ((1 - (PowerSeries.X : ℚ⟦X⟧)) ^ (N - k) * (1 - PowerSeries.X) ^ (N + k)) *
            (QAnalogue.qBinom PowerSeries.X (2 * N) (N - k) *
              QAnalogue.qFactorial PowerSeries.X (N - k) *
              QAnalogue.qFactorial PowerSeries.X (N + k)) := by ring
      _ = (1 - (PowerSeries.X : ℚ⟦X⟧)) ^ (2 * N) *
            QAnalogue.qFactorial PowerSeries.X (2 * N) := by
            rw [← pow_add, show N - k + (N + k) = 2 * N by omega, h]
  have hQ2_unit : IsUnit Q2 := by
    rw [PowerSeries.isUnit_iff_constantCoeff, cc_qPochhammer_self]
    exact isUnit_one
  have hBQ1 : B * Q1 =
      ∏ i ∈ Finset.Ico (N + k) (2 * N), (1 - (PowerSeries.X : ℚ⟦X⟧) ^ (i + 1)) := by
    refine hQ2_unit.mul_right_cancel ?_
    rw [hprod]
    dsimp [Q2]
    rw [QAnalogue.qPochhammer_self_eq_prod_range, QAnalogue.qPochhammer_self_eq_prod_range,
      ← Finset.prod_range_mul_prod_Ico _ (show N + k ≤ 2 * N by omega), mul_comm]
  have hdvd1 : (PowerSeries.X : ℚ⟦X⟧) ^ (N - k + 1) ∣ B * Q1 - 1 := by
    rw [hBQ1]
    exact X_pow_dvd_prod_one_sub_sub_one_rat _ fun i hi ↦
      pow_dvd_pow PowerSeries.X (by rw [Finset.mem_Ico] at hi; omega)
  have hdvd2 : (PowerSeries.X : ℚ⟦X⟧) ^ (N - k + 1) ∣
      PowerSeries.pentagonalSeries ℚ - Q1 :=
    X_pow_dvd_pentagonalSeries_sub_qPochhammer (N - k)
  have hdvd_BE : (PowerSeries.X : ℚ⟦X⟧) ^ (N - k + 1) ∣
      B * PowerSeries.pentagonalSeries ℚ - 1 := by
    rw [show B * PowerSeries.pentagonalSeries ℚ - 1 =
        B * (PowerSeries.pentagonalSeries ℚ - Q1) + (B * Q1 - 1) by ring]
    exact dvd_add (dvd_mul_of_dvd_right hdvd2 _) hdvd1
  have heq : B - Nat.Partition.partitionSeries ℚ =
      (B * PowerSeries.pentagonalSeries ℚ - 1) * Nat.Partition.partitionSeries ℚ := by
    calc B - Nat.Partition.partitionSeries ℚ
        = B * (PowerSeries.pentagonalSeries ℚ * Nat.Partition.partitionSeries ℚ) -
            Nat.Partition.partitionSeries ℚ := by
            rw [Nat.Partition.pentagonalSeries_mul_partitionSeries, mul_one]
      _ = (B * PowerSeries.pentagonalSeries ℚ - 1) * Nat.Partition.partitionSeries ℚ := by ring
  rw [heq]
  exact dvd_mul_of_dvd_left hdvd_BE _

private lemma self_le_tri (k : ℕ) : k ≤ k * (k + 1) / 2 := by
  rcases k with _ | m
  · simp
  · have h2 : 2 * ((m + 1) * (m + 1 + 1) / 2) = (m + 1) * (m + 2) :=
      Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (m + 1)))
    have hle : 2 * (m + 1) ≤ (m + 1) * (m + 2) := by nlinarith
    omega

/-- **Alternating triangular recurrence for nonnegative crank counts**:
$C(n) = \sum_{j=0}^\infty (-1)^j p(n - j(j+1)/2)$ for every $n \in \mathbb{N}$. -/
theorem nonnegCrankCount_eq_sum_triangular (n : ℕ) :
    (nonnegCrankCount n : ℤ) =
      ∑ᶠ j : ℕ, (-1 : ℤ) ^ j *
        Int.extendZero (fun k ↦ (Fintype.card k.Partition : ℤ))
          ((n : ℤ) - ((j * (j + 1) / 2 : ℕ) : ℤ)) := by
  have hdvd1 := X_pow_dvd_nonnegLaurentSumSeries_crankSeries_sub n
  have hdvd2 : (PowerSeries.X : ℚ⟦X⟧) ^ (n + 1) ∣
      (∑ k ∈ Finset.range (n + 1),
        (-1 : ℚ⟦X⟧) ^ k * (PowerSeries.X : ℚ⟦X⟧) ^ (k * (k + 1) / 2) *
          QAnalogue.qBinom (PowerSeries.X : ℚ⟦X⟧) (2 * n) (n - k)) -
      (∑ k ∈ Finset.range (n + 1),
        (-1 : ℚ⟦X⟧) ^ k * (PowerSeries.X : ℚ⟦X⟧) ^ (k * (k + 1) / 2) *
          Nat.Partition.partitionSeries ℚ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← mul_sub, mul_assoc]
    refine dvd_mul_of_dvd_right ?_ _
    have hpow : (PowerSeries.X : ℚ⟦X⟧) ^ (n + 1) ∣
        (PowerSeries.X : ℚ⟦X⟧) ^ (k * (k + 1) / 2) * (PowerSeries.X : ℚ⟦X⟧) ^ (n - k + 1) := by
      rw [← pow_add]
      exact pow_dvd_pow PowerSeries.X (by have := self_le_tri k; omega)
    exact hpow.trans (mul_dvd_mul_left _ (X_pow_dvd_qBinom_sub_partitionSeries hkn))
  have hdvd : (PowerSeries.X : ℚ⟦X⟧) ^ (n + 1) ∣
      nonnegLaurentSumSeries crankSeries -
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℚ⟦X⟧) ^ k * (PowerSeries.X : ℚ⟦X⟧) ^ (k * (k + 1) / 2) *
            Nat.Partition.partitionSeries ℚ := by
    have hsub : nonnegLaurentSumSeries crankSeries -
        (∑ k ∈ Finset.range (n + 1),
          (-1 : ℚ⟦X⟧) ^ k * (PowerSeries.X : ℚ⟦X⟧) ^ (k * (k + 1) / 2) *
            Nat.Partition.partitionSeries ℚ) =
        (nonnegLaurentSumSeries crankSeries -
          ∑ k ∈ Finset.range (n + 1),
            (-1 : ℚ⟦X⟧) ^ k * (PowerSeries.X : ℚ⟦X⟧) ^ (k * (k + 1) / 2) *
              QAnalogue.qBinom (PowerSeries.X : ℚ⟦X⟧) (2 * n) (n - k)) +
        ((∑ k ∈ Finset.range (n + 1),
            (-1 : ℚ⟦X⟧) ^ k * (PowerSeries.X : ℚ⟦X⟧) ^ (k * (k + 1) / 2) *
              QAnalogue.qBinom (PowerSeries.X : ℚ⟦X⟧) (2 * n) (n - k)) -
          ∑ k ∈ Finset.range (n + 1),
            (-1 : ℚ⟦X⟧) ^ k * (PowerSeries.X : ℚ⟦X⟧) ^ (k * (k + 1) / 2) *
              Nat.Partition.partitionSeries ℚ) := by ring
    rw [hsub]
    exact dvd_add hdvd1 hdvd2
  have hcoeff := coeff_eq_of_X_pow_dvd_sub hdvd
  rw [coeff_nonnegLaurentSumSeries_crankSeries, map_sum] at hcoeff
  have hterm : ∀ k : ℕ,
      PowerSeries.coeff n
        ((-1 : ℚ⟦X⟧) ^ k * (PowerSeries.X : ℚ⟦X⟧) ^ (k * (k + 1) / 2) *
          Nat.Partition.partitionSeries ℚ) =
      (((-1 : ℤ) ^ k *
        Int.extendZero (fun m ↦ (Fintype.card m.Partition : ℤ))
          ((n : ℤ) - ((k * (k + 1) / 2 : ℕ) : ℤ)) : ℤ) : ℚ) := fun k ↦ by
    have hneg : (-1 : ℚ⟦X⟧) ^ k = PowerSeries.C ((-1 : ℚ) ^ k) := by
      rw [← map_one PowerSeries.C, ← map_neg, ← map_pow]
    rw [hneg, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    by_cases hle : k * (k + 1) / 2 ≤ n
    · rw [ite_eq_left hle, Nat.Partition.coeff_partitionSeries,
        Int.extendZero_of_nonneg _ (by omega),
        show ((n : ℤ) - ((k * (k + 1) / 2 : ℕ) : ℤ)).toNat = n - k * (k + 1) / 2 by omega,
        Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
    · rw [ite_eq_right hle, mul_zero, Int.extendZero_of_neg _ (by omega), mul_zero, Int.cast_zero]
  simp_rw [hterm] at hcoeff
  rw [← Int.cast_sum, ← Int.cast_natCast (nonnegCrankCount n)] at hcoeff
  have hfin : (nonnegCrankCount n : ℤ) =
      ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k *
        Int.extendZero (fun m ↦ (Fintype.card m.Partition : ℤ))
          ((n : ℤ) - ((k * (k + 1) / 2 : ℕ) : ℤ)) :=
    Int.cast_injective (α := ℚ) hcoeff
  rw [hfin, Int.finsum_eq_sum_range]
  intro j hj
  have hlt : n < j * (j + 1) / 2 := lt_of_lt_of_le (by omega) (self_le_tri j)
  rw [Int.extendZero_of_neg _ (by omega), mul_zero]

/-! ### Ballantine's Minimal Excludant Staircase Bijection -/

private lemma sum_Icc_one_eq_tri (j : ℕ) : ∑ r ∈ Finset.Icc 1 j, r = j * (j + 1) / 2 := by
  induction j with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos m), ih]
    refine Nat.eq_of_mul_eq_mul_left Nat.two_pos ?_
    have h1 : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
      Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self m))
    have h2 : 2 * ((m + 1) * (m + 1 + 1) / 2) = (m + 1) * (m + 2) :=
      Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (m + 1)))
    rw [mul_add, h1, h2]
    ring

private lemma val_sum_Icc_eq_tri (j : ℕ) : (Finset.Icc 1 j).val.sum = j * (j + 1) / 2 := by
  have h : ∑ r ∈ Finset.Icc 1 j, r = (Finset.Icc 1 j).val.sum :=
    congrArg Multiset.sum (Multiset.map_id' _)
  rw [← h, sum_Icc_one_eq_tri]

private lemma multiset_sum_le_of_le {s t : Multiset ℕ} (h : s ≤ t) : s.sum ≤ t.sum := by
  have hs := congrArg Multiset.sum (tsub_add_cancel_of_le h)
  rw [Multiset.sum_add] at hs
  omega

private lemma lt_mex_iff_forall_Icc {n j : ℕ} {p : n.Partition} :
    j < p.mex ↔ ∀ t ∈ Finset.Icc 1 j, 1 ≤ p.parts.count t := by
  have hm := (Nat.Partition.mex_eq_iff (p := p)).mp rfl
  constructor
  · intro hj t ht
    rw [Finset.mem_Icc] at ht
    exact hm.2.2 t ht.1 (lt_of_le_of_lt ht.2 hj)
  · intro hall
    by_contra! hle
    have hmem : p.mex ∈ Finset.Icc 1 j := Finset.mem_Icc.mpr ⟨hm.1, hle⟩
    have h1 := hall p.mex hmem
    omega

private lemma staircase_le_parts_of_lt_mex {n j : ℕ} {p : n.Partition} (hj : j < p.mex) :
    (Finset.Icc 1 j).val ≤ p.parts := by
  rw [Multiset.le_iff_count]
  intro a
  rw [Multiset.count_eq_of_nodup (Finset.nodup _)]
  by_cases ha : a ∈ Finset.Icc 1 j
  · simp only [Finset.mem_val, ha, ↓reduceIte]
    exact lt_mex_iff_forall_Icc.mp hj a ha
  · simp [Finset.mem_val, ha]

/-- **Ballantine's minimal excludant staircase bijection**: for $j(j+1)/2 \le n$, adding the
staircase parts $1, 2, \dots, j$ gives a bijection from $\mathcal{P}(n - j(j+1)/2)$ onto
$\{\lambda \in \mathcal{P}(n) \mid \mathrm{mex}(\lambda) > j\}$. -/
def mexGtEquiv {n j : ℕ} (hle : j * (j + 1) / 2 ≤ n) :
    (n - j * (j + 1) / 2).Partition ≃ {p : n.Partition // j < p.mex} where
  toFun q :=
    ⟨{ parts := (Finset.Icc 1 j).val + q.parts
       parts_pos := fun {a} ha ↦ by
         rcases Multiset.mem_add.mp ha with ha1 | ha2
         · exact (Finset.mem_Icc.mp (Finset.mem_val.mp ha1)).1
         · exact q.parts_pos ha2
       parts_sum := by
         rw [Multiset.sum_add, val_sum_Icc_eq_tri, q.parts_sum]
         omega },
     by
       rw [lt_mex_iff_forall_Icc]
       intro t ht
       change 1 ≤ ((Finset.Icc 1 j).val + q.parts).count t
       rw [Multiset.count_add, Multiset.count_eq_of_nodup (Finset.nodup _),
         ite_eq_left (Finset.mem_val.mpr ht)]
       omega⟩
  invFun x :=
    have hsub := staircase_le_parts_of_lt_mex x.2
    { parts := x.1.parts - (Finset.Icc 1 j).val
      parts_pos := fun {a} ha ↦ x.1.parts_pos (Multiset.mem_of_le tsub_le_self ha)
      parts_sum := by
        have hs := congrArg Multiset.sum (tsub_add_cancel_of_le hsub)
        rw [Multiset.sum_add, val_sum_Icc_eq_tri, x.1.parts_sum] at hs
        omega }
  left_inv q := Nat.Partition.ext (add_tsub_cancel_left _ _)
  right_inv x := Subtype.ext (Nat.Partition.ext (by
    dsimp only
    rw [add_comm, tsub_add_cancel_of_le (staircase_le_parts_of_lt_mex x.2)]))

/-- Cardinality of $\{\lambda \in \mathcal{P}(n) \mid \mathrm{mex}(\lambda) > j\}$ equals
$p(n - j(j+1)/2)$ for all $n, j \in \mathbb{N}$. -/
theorem card_filter_lt_mex (n j : ℕ) :
    (#{p : n.Partition | j < p.mex} : ℤ) =
      Int.extendZero (fun k ↦ (Fintype.card k.Partition : ℤ))
        ((n : ℤ) - ((j * (j + 1) / 2 : ℕ) : ℤ)) := by
  by_cases hle : j * (j + 1) / 2 ≤ n
  · rw [Int.extendZero_of_nonneg _ (by omega),
      show ((n : ℤ) - ((j * (j + 1) / 2 : ℕ) : ℤ)).toNat = n - j * (j + 1) / 2 by omega]
    congr 1
    rw [← Fintype.card_subtype]
    exact (Fintype.card_congr (mexGtEquiv hle)).symm
  · rw [Int.extendZero_of_neg _ (by omega)]
    suffices h0 : #{p : n.Partition | j < p.mex} = 0 by simp [h0]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ hj
    have hsum := multiset_sum_le_of_le (staircase_le_parts_of_lt_mex hj)
    rw [val_sum_Icc_eq_tri, p.parts_sum] at hsum
    omega

/-- Ballantine's difference identity:
$p(n - j(j+1)/2) - p(n - (j+1)(j+2)/2) = |\{\lambda \in \mathcal{P}(n) \mid
\mathrm{mex}(\lambda) = j + 1\}|$ for all $n, j \in \mathbb{N}$. -/
theorem card_filter_mex_eq_succ (n j : ℕ) :
    Int.extendZero (fun k ↦ (Fintype.card k.Partition : ℤ))
        ((n : ℤ) - ((j * (j + 1) / 2 : ℕ) : ℤ)) -
      Int.extendZero (fun k ↦ (Fintype.card k.Partition : ℤ))
        ((n : ℤ) - (((j + 1) * (j + 2) / 2 : ℕ) : ℤ)) =
      (#{p : n.Partition | p.mex = j + 1} : ℤ) := by
  rw [← card_filter_lt_mex n j, ← card_filter_lt_mex n (j + 1)]
  let S0 := Finset.univ.filter fun p : n.Partition ↦ j < p.mex
  let S1 := Finset.univ.filter fun p : n.Partition ↦ p.mex = j + 1
  let S2 := Finset.univ.filter fun p : n.Partition ↦ j + 1 < p.mex
  have hunion : S0 = S1 ∪ S2 := by
    ext p
    simp only [S0, S1, S2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    omega
  have hdisj : Disjoint S1 S2 :=
    Finset.disjoint_filter.mpr fun p _ h1 h2 ↦ by omega
  have hcard : S0.card = S1.card + S2.card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  change (S0.card : ℤ) - (S2.card : ℤ) = (S1.card : ℤ)
  omega

/-- Number of partitions of `n` whose minimal excludant `mex` is odd. -/
noncomputable def oddMexCount (n : ℕ) : ℕ :=
  #{p : n.Partition | Odd p.mex}

theorem oddMexCount_def (n : ℕ) : oddMexCount n = #{p : n.Partition | Odd p.mex} := by
  rfl

@[simp]
theorem oddMexCount_zero : oddMexCount 0 = 1 := by
  rw [oddMexCount_def, Finset.filter_true_of_mem, Finset.card_univ]
  · exact Fintype.card_unique
  · intro p _
    rw [Subsingleton.elim p default]
    have hm : (default : Nat.Partition 0).mex = 1 := by
      rw [Nat.Partition.mex_eq_iff]
      exact ⟨Nat.one_pos, by simp, fun _ ht0 ht1 ↦ by omega⟩
    rw [hm]
    exact odd_one

/-- **Ballantine's alternating triangular formula for odd minimal excludants**:
$|\{\lambda \in \mathcal{P}(n) \mid \mathrm{Odd}(\mathrm{mex}(\lambda))\}| =
\sum_{j=0}^\infty (-1)^j p(n - j(j+1)/2)$. -/
theorem oddMexCount_eq_sum_triangular (n : ℕ) :
    (oddMexCount n : ℤ) =
      ∑ᶠ j : ℕ, (-1 : ℤ) ^ j *
        Int.extendZero (fun k ↦ (Fintype.card k.Partition : ℤ))
          ((n : ℤ) - ((j * (j + 1) / 2 : ℕ) : ℤ)) := by
  have hm_le : ∀ p : n.Partition, p.mex ≤ n + 1 := fun p ↦ by
    by_contra! hlt
    have hsum := multiset_sum_le_of_le (staircase_le_parts_of_lt_mex (j := n + 1) hlt)
    rw [val_sum_Icc_eq_tri, p.parts_sum] at hsum
    have := self_le_tri (n + 1)
    omega
  have hodd_sum : (oddMexCount n : ℤ) =
      ∑ t ∈ Finset.range (n + 1), (#{p : n.Partition | p.mex = 2 * t + 1} : ℤ) := by
    rw [oddMexCount_def, ← Nat.cast_sum, Nat.cast_inj]
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun p : n.Partition ↦ p.mex / 2)
      (t := Finset.range (n + 1))
      fun p hp ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range] at hp ⊢
        have := hm_le p
        omega]
    refine Finset.sum_congr rfl fun t _ ↦ congrArg Finset.card ?_
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨k, hk⟩, hdiv⟩
      omega
    · intro hm
      exact ⟨⟨t, hm⟩, by omega⟩
  rw [hodd_sum]
  simp_rw [← card_filter_mex_eq_succ n (2 * _)]
  have hpair : (∑ t ∈ Finset.range (n + 1),
        (Int.extendZero (fun k ↦ (Fintype.card k.Partition : ℤ))
            ((n : ℤ) - (((2 * t) * (2 * t + 1) / 2 : ℕ) : ℤ)) -
          Int.extendZero (fun k ↦ (Fintype.card k.Partition : ℤ))
            ((n : ℤ) - (((2 * t + 1) * (2 * t + 2) / 2 : ℕ) : ℤ)))) =
      ∑ j ∈ Finset.range (2 * (n + 1)), (-1 : ℤ) ^ j *
        Int.extendZero (fun k ↦ (Fintype.card k.Partition : ℤ))
          ((n : ℤ) - ((j * (j + 1) / 2 : ℕ) : ℤ)) := by
    induction (n + 1) with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, show 2 * (m + 1) = 2 * m + 1 + 1 by ring,
        Finset.sum_range_succ, Finset.sum_range_succ]
      have hev : (-1 : ℤ) ^ (2 * m) = 1 := Even.neg_one_pow (even_two_mul m)
      have hodd : (-1 : ℤ) ^ (2 * m + 1) = -1 := Odd.neg_one_pow ⟨m, rfl⟩
      rw [hev, hodd, show 2 * m + 1 + 1 = 2 * m + 2 by ring]
      ring
  rw [hpair, Int.finsum_eq_sum_range]
  intro j hj
  have hlt : n < j * (j + 1) / 2 := lt_of_lt_of_le (by omega) (self_le_tri j)
  rw [Int.extendZero_of_neg _ (by omega), mul_zero]

/-- **Andrews–Newman / Hopkins–Sellers–Yee / Konan nonnegative-crank odd-mex theorem**:
for every $n \in \mathbb{N}$, the number $C(n)$ of partitions of $n$ with nonnegative crank equals
the number of partitions of $n$ with odd minimal excludant. -/
theorem nonnegCrankCount_eq_oddMexCount (n : ℕ) :
    nonnegCrankCount n = oddMexCount n :=
  Int.ofNat.inj ((nonnegCrankCount_eq_sum_triangular n).trans
    (oddMexCount_eq_sum_triangular n).symm)

/-- **Alternating triangular tail recurrence for negative crank counts**:
$|\{\lambda \vdash n \mid cr(\lambda) < 0\}| = \sum_{j=1}^\infty (-1)^{j+1} p(n - j(j+1)/2)$
for every $n \in \mathbb{N}$. -/
theorem negCrankCount_eq_sum_triangular (n : ℕ) :
    (negCrankCount n : ℤ) =
      ∑ᶠ j ∈ Set.Ici (1 : ℕ), (-1 : ℤ) ^ (j + 1) *
        Int.extendZero (fun k ↦ (Fintype.card k.Partition : ℤ))
          ((n : ℤ) - ((j * (j + 1) / 2 : ℕ) : ℤ)) := by
  have hsplit := nonnegCrankCount_add_negCrankCount n
  have hc := nonnegCrankCount_eq_sum_triangular n
  rw [Int.finsum_eq_sum_range (B := n + 1) (fun j hj ↦ by
    have hlt := lt_of_lt_of_le (by omega : n < j) (self_le_tri j)
    rw [Int.extendZero_of_neg _ (by omega), mul_zero]),
    Finset.sum_range_succ'] at hc
  simp only [pow_zero, Nat.zero_mul, Nat.zero_div, CharP.cast_eq_zero, sub_zero,
    Int.extendZero_of_nonneg _ (Int.natCast_nonneg n), Int.toNat_natCast, one_mul] at hc
  have hici : (∑ᶠ j ∈ Set.Ici (1 : ℕ), (-1 : ℤ) ^ (j + 1) *
        Int.extendZero (fun k ↦ (Fintype.card k.Partition : ℤ))
          ((n : ℤ) - ((j * (j + 1) / 2 : ℕ) : ℤ))) =
      ∑ j ∈ Finset.Icc 1 n, (-1 : ℤ) ^ (j + 1) *
        Int.extendZero (fun k ↦ (Fintype.card k.Partition : ℤ))
          ((n : ℤ) - ((j * (j + 1) / 2 : ℕ) : ℤ)) := by
    simpa only [zsmul_eq_mul, Int.cast_id] using
      finsum_ici_one_extendZero_sub_eq_sum_Icc (fun j : ℕ ↦ (-1 : ℤ) ^ (j + 1))
        (fun k ↦ (Fintype.card k.Partition : ℤ))
        (d := fun j ↦ j * (j + 1) / 2) (n := n) (N := n)
        fun j hj ↦ lt_of_lt_of_le hj (self_le_tri j)
  rw [hici, ← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Order.succ_eq_add_one,
    Nat.add_sub_cancel]
  have hneg : (∑ x ∈ Finset.range n, (-1 : ℤ) ^ (1 + x + 1) *
        Int.extendZero (fun k ↦ (Fintype.card k.Partition : ℤ))
          ((n : ℤ) - (((1 + x) * (1 + x + 1) / 2 : ℕ) : ℤ))) =
      -(∑ k ∈ Finset.range n, (-1 : ℤ) ^ (k + 1) *
        Int.extendZero (fun k ↦ (Fintype.card k.Partition : ℤ))
          ((n : ℤ) - (((k + 1) * (k + 1 + 1) / 2 : ℕ) : ℤ))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [add_comm 1 k, pow_succ]
    ring
  rw [hneg]
  omega

/-- **Alternating triangular tail recurrence for positive crank counts $D(n)$**:
$D(n) + \mathbf{1}_{n = 1} = \sum_{j=1}^\infty (-1)^{j+1} p(n - j(j+1)/2)$ for all
$n \in \mathbb{N}$. -/
theorem posCrankCount_add_ite_eq_sum_triangular (n : ℕ) :
    (posCrankCount n : ℤ) + (if n = 1 then (1 : ℤ) else 0) =
      ∑ᶠ j ∈ Set.Ici (1 : ℕ), (-1 : ℤ) ^ (j + 1) *
        Int.extendZero (fun k ↦ (Fintype.card k.Partition : ℤ))
          ((n : ℤ) - ((j * (j + 1) / 2 : ℕ) : ℤ)) := by
  rw [← negCrankCount_eq_sum_triangular]
  have h1 := nonnegCrankCount_add_posCrankCount_add_ite n
  have h2 := nonnegCrankCount_add_negCrankCount n
  omega

/-- For $n \neq 1$, $D(n) = \sum_{j=1}^\infty (-1)^{j+1} p(n - j(j+1)/2)$. -/
theorem posCrankCount_eq_sum_triangular_of_ne_one {n : ℕ} (hn : n ≠ 1) :
    (posCrankCount n : ℤ) =
      ∑ᶠ j ∈ Set.Ici (1 : ℕ), (-1 : ℤ) ^ (j + 1) *
        Int.extendZero (fun k ↦ (Fintype.card k.Partition : ℤ))
          ((n : ℤ) - ((j * (j + 1) / 2 : ℕ) : ℤ)) := by
  have h := posCrankCount_add_ite_eq_sum_triangular n
  rwa [ite_eq_right hn, add_zero] at h

/-! ### Merca's Corollaries 7.2 and 7.3 -/

/-- Alternating triangular identity for $a_{r,m}(n)$ and nonnegative crank counts $C(n)$
($0 \le r < m$):
$\sum_{j=0}^\infty (-1)^j a_{r,m}(n - j(j+1)/2) = \sum_{j=0}^\infty (mj + r) C(n - mj - r)$. -/
theorem merc_cor_7_2_i {m r : ℕ} (hrm : r < m) (n : ℕ) :
    ∑ᶠ j : ℕ, (-1 : ℤ) ^ j *
      Int.extendZero (fun k ↦ (congruentPartSum r m k : ℤ))
        ((n : ℤ) - ((j * (j + 1) / 2 : ℕ) : ℤ)) =
    ∑ᶠ j : ℕ, ((m * j + r : ℕ) : ℤ) *
      Int.extendZero (fun k ↦ (nonnegCrankCount k : ℤ))
        ((n : ℤ) - ((m * j + r : ℕ) : ℤ)) := by
  have htr := congruentPartSum_linear_transfer (Finset.range (n + 1))
    (fun j ↦ (-1 : ℤ) ^ j) (fun j ↦ j * (j + 1) / 2)
    (fun k ↦ (nonnegCrankCount k : ℤ)) hrm n fun N hNn ↦ by
      rw [nonnegCrankCount_eq_sum_triangular N, Int.finsum_eq_sum_range]
      intro j hj
      have hlt : N < j * (j + 1) / 2 :=
        lt_of_le_of_lt hNn (lt_of_lt_of_le (by omega) (self_le_tri j))
      rw [Int.extendZero_of_neg _ (by omega), mul_zero]
  rw [← htr, Int.finsum_eq_sum_range]
  intro j hj
  have hlt : n < j * (j + 1) / 2 := lt_of_lt_of_le (by omega) (self_le_tri j)
  rw [Int.extendZero_of_neg _ (by omega), mul_zero]

/-- Alternating triangular tail identity for $a_{r,m}(n)$ in terms of `negCrankCount`
($0 \le r < m$):
$\sum_{j=1}^\infty (-1)^{j+1} a_{r,m}(n - j(j+1)/2) =
\sum_{j=0}^\infty (mj + r) \, \mathrm{negCrankCount}(n - mj - r)$. -/
theorem merc_cor_7_2_ii_negCrank {m r : ℕ} (hrm : r < m) (n : ℕ) :
    ∑ᶠ j ∈ Set.Ici (1 : ℕ), (-1 : ℤ) ^ (j + 1) *
      Int.extendZero (fun k ↦ (congruentPartSum r m k : ℤ))
        ((n : ℤ) - ((j * (j + 1) / 2 : ℕ) : ℤ)) =
    ∑ᶠ j : ℕ, ((m * j + r : ℕ) : ℤ) *
      Int.extendZero (fun k ↦ (negCrankCount k : ℤ))
        ((n : ℤ) - ((m * j + r : ℕ) : ℤ)) := by
  have htr := congruentPartSum_linear_transfer (Finset.Icc 1 n)
    (fun j ↦ (-1 : ℤ) ^ (j + 1)) (fun j ↦ j * (j + 1) / 2)
    (fun k ↦ (negCrankCount k : ℤ)) hrm n fun N hNn ↦ by
      rw [negCrankCount_eq_sum_triangular N]
      symm
      simpa only [zsmul_eq_mul, Int.cast_id] using
        finsum_ici_one_extendZero_sub_eq_sum_Icc (fun j : ℕ ↦ (-1 : ℤ) ^ (j + 1))
          (fun k ↦ (Fintype.card k.Partition : ℤ))
          (d := fun j ↦ j * (j + 1) / 2) (n := N) (N := n)
          fun j hj ↦ lt_of_le_of_lt hNn (lt_of_lt_of_le hj (self_le_tri j))
  rw [← htr]
  simpa only [zsmul_eq_mul, Int.cast_id] using
    finsum_ici_one_extendZero_sub_eq_sum_Icc (fun j : ℕ ↦ (-1 : ℤ) ^ (j + 1))
      (fun k ↦ (congruentPartSum r m k : ℤ))
      (d := fun j ↦ j * (j + 1) / 2) (n := n) (N := n)
      fun j hj ↦ lt_of_lt_of_le hj (self_le_tri j)

/-- Repaired alternating triangular tail identity for $a_{r,m}(n)$ and positive crank counts
$D(n)$ ($0 \le r < m$), accounting for the $k = 1$ boundary term $D(1) = 0 \neq 1$:
$$\sum_{j=1}^\infty (-1)^{j+1} a_{r,m}(n - j(j+1)/2) =
\sum_{j=0}^\infty (mj + r) D(n - mj - r) +
\begin{cases}
n - 1 & \text{if } 1 \le n \text{ and } n - 1 \equiv r \pmod m, \\
0 & \text{otherwise.}
\end{cases}$$ -/
theorem merc_cor_7_2_ii {m r : ℕ} (hrm : r < m) (n : ℕ) :
    ∑ᶠ j ∈ Set.Ici (1 : ℕ), (-1 : ℤ) ^ (j + 1) *
      Int.extendZero (fun k ↦ (congruentPartSum r m k : ℤ))
        ((n : ℤ) - ((j * (j + 1) / 2 : ℕ) : ℤ)) =
    (∑ᶠ j : ℕ, ((m * j + r : ℕ) : ℤ) *
      Int.extendZero (fun k ↦ (posCrankCount k : ℤ))
        ((n : ℤ) - ((m * j + r : ℕ) : ℤ))) +
      if 1 ≤ n ∧ n - 1 ≡ r [MOD m] then ((n - 1 : ℕ) : ℤ) else 0 := by
  have hmpos : 0 < m := lt_of_le_of_lt (Nat.zero_le r) hrm
  rw [merc_cor_7_2_ii_negCrank hrm n]
  have hB : ∀ (g : ℕ → ℤ) (j : ℕ), n + 1 ≤ j →
      ((m * j + r : ℕ) : ℤ) * Int.extendZero g ((n : ℤ) - ((m * j + r : ℕ) : ℤ)) = 0 := by
    intro g j hj
    have hlt : n < m * j + r :=
      lt_of_lt_of_le (by omega) (le_trans (Nat.le_mul_of_pos_left j hmpos) (Nat.le_add_right _ _))
    rw [Int.extendZero_of_neg _ (by omega), mul_zero]
  rw [Int.finsum_eq_sum_range (B := n + 1) (hB _),
    Int.finsum_eq_sum_range (B := n + 1) (hB _)]
  have hdiff : ∀ j : ℕ,
      ((m * j + r : ℕ) : ℤ) *
        Int.extendZero (fun k ↦ (negCrankCount k : ℤ)) ((n : ℤ) - ((m * j + r : ℕ) : ℤ)) =
      ((m * j + r : ℕ) : ℤ) *
        Int.extendZero (fun k ↦ (posCrankCount k : ℤ)) ((n : ℤ) - ((m * j + r : ℕ) : ℤ)) +
        if m * j + r + 1 = n then ((n - 1 : ℕ) : ℤ) else 0 := fun j ↦ by
    by_cases hle : m * j + r ≤ n
    · have htoNat : ((n : ℤ) - ((m * j + r : ℕ) : ℤ)).toNat = n - (m * j + r) := by omega
      rw [Int.extendZero_of_nonneg _ (by omega), Int.extendZero_of_nonneg _ (by omega), htoNat]
      by_cases h1 : m * j + r + 1 = n
      · have hsub1 : n - (m * j + r) = 1 := by omega
        rw [ite_eq_left h1, hsub1, negCrankCount_one, posCrankCount_one]
        omega
      · have hne1 : n - (m * j + r) ≠ 1 := by omega
        rw [ite_eq_right h1, posCrankCount_eq_negCrankCount_of_ne_one hne1, add_zero]
    · rw [Int.extendZero_of_neg _ (by omega), Int.extendZero_of_neg _ (by omega),
        ite_eq_right (by omega), mul_zero, add_zero]
  simp_rw [hdiff, Finset.sum_add_distrib]
  congr 1
  split_ifs with hcond
  · obtain ⟨hn1, hmod⟩ := hcond
    let j₀ := (n - 1) / m
    have hrem : (n - 1) % m = r := by
      have h : (n - 1) % m = r % m := hmod
      rwa [Nat.mod_eq_of_lt hrm] at h
    have hj0_eq : m * j₀ + r + 1 = n := by
      have hdiv := Nat.div_add_mod (n - 1) m
      dsimp only [j₀]
      omega
    have hj0_mem : j₀ ∈ Finset.range (n + 1) := by
      rw [Finset.mem_range]
      have hle : j₀ ≤ n - 1 := Nat.div_le_self (n - 1) m
      omega
    rw [Finset.sum_eq_single j₀]
    · rw [ite_eq_left hj0_eq]
    · intro j _ hne
      rw [ite_eq_right fun heq ↦ hne (Nat.mul_left_cancel hmpos (by omega))]
    · exact fun hnot ↦ absurd hj0_mem hnot
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    refine ite_eq_right fun heq ↦ hcond ⟨by omega, ?_⟩
    have hsub : n - 1 = m * j + r := by omega
    rw [hsub, Nat.ModEq, Nat.mul_add_mod, Nat.mod_eq_of_lt hrm]

/-- When $n = 0$ or $n - 1 \not\equiv r \pmod m$ ($0 \le r < m$), the alternating triangular tail
sum $\sum_{j=1}^\infty (-1)^{j+1} a_{r,m}(n - j(j+1)/2)$ equals
$\sum_{j=0}^\infty (mj + r) D(n - mj - r)$ without a boundary correction term. -/
theorem merc_cor_7_2_ii_of_not_modEq {m r : ℕ} (hrm : r < m) {n : ℕ}
    (h : ¬ (1 ≤ n ∧ n - 1 ≡ r [MOD m])) :
    ∑ᶠ j ∈ Set.Ici (1 : ℕ), (-1 : ℤ) ^ (j + 1) *
      Int.extendZero (fun k ↦ (congruentPartSum r m k : ℤ))
        ((n : ℤ) - ((j * (j + 1) / 2 : ℕ) : ℤ)) =
    ∑ᶠ j : ℕ, ((m * j + r : ℕ) : ℤ) *
      Int.extendZero (fun k ↦ (posCrankCount k : ℤ))
        ((n : ℤ) - ((m * j + r : ℕ) : ℤ)) := by
  rw [merc_cor_7_2_ii hrm n, ite_eq_right h, add_zero]

/-- Combined alternating triangular identities for $a_{r,m}(n)$ ($0 \le r < m$) in terms of
nonnegative crank counts $C(n)$ and positive crank counts $D(n)$:
$\sum_{j=0}^\infty (-1)^j a_{r,m}(n - j(j+1)/2) = \sum_{j=0}^\infty (mj + r) C(n - mj - r)$ and
$\sum_{j=1}^\infty (-1)^{j+1} a_{r,m}(n - j(j+1)/2) = \sum_{j=0}^\infty (mj + r) D(n - mj - r) +
\mathbf{1}_{1 \le n \wedge n - 1 \equiv r \pmod m} (n - 1)$. -/
theorem merc_cor_7_2 {m r : ℕ} (hrm : r < m) (n : ℕ) :
    (∑ᶠ j : ℕ, (-1 : ℤ) ^ j *
      Int.extendZero (fun k ↦ (congruentPartSum r m k : ℤ))
        ((n : ℤ) - ((j * (j + 1) / 2 : ℕ) : ℤ)) =
    ∑ᶠ j : ℕ, ((m * j + r : ℕ) : ℤ) *
      Int.extendZero (fun k ↦ (nonnegCrankCount k : ℤ))
        ((n : ℤ) - ((m * j + r : ℕ) : ℤ))) ∧
    (∑ᶠ j ∈ Set.Ici (1 : ℕ), (-1 : ℤ) ^ (j + 1) *
      Int.extendZero (fun k ↦ (congruentPartSum r m k : ℤ))
        ((n : ℤ) - ((j * (j + 1) / 2 : ℕ) : ℤ)) =
    (∑ᶠ j : ℕ, ((m * j + r : ℕ) : ℤ) *
      Int.extendZero (fun k ↦ (posCrankCount k : ℤ))
        ((n : ℤ) - ((m * j + r : ℕ) : ℤ))) +
      if 1 ≤ n ∧ n - 1 ≡ r [MOD m] then ((n - 1 : ℕ) : ℤ) else 0) :=
  ⟨merc_cor_7_2_i hrm n, merc_cor_7_2_ii hrm n⟩

/-- Alternating triangular identity for $s_m(n)$ and nonnegative crank counts $C(n)$ ($0 < m$):
$\sum_{j=0}^\infty (-1)^j s_m(n - j(j+1)/2) = \sum_{j=0}^\infty j C(n - mj)$. -/
theorem merc_cor_7_3_i {m : ℕ} (hm : 0 < m) (n : ℕ) :
    ∑ᶠ j : ℕ, (-1 : ℤ) ^ j *
      Int.extendZero (fun k ↦ (frequentPartSum m k : ℤ))
        ((n : ℤ) - ((j * (j + 1) / 2 : ℕ) : ℤ)) =
    ∑ᶠ j : ℕ, (j : ℤ) *
      Int.extendZero (fun k ↦ (nonnegCrankCount k : ℤ))
        ((n : ℤ) - ((m * j : ℕ) : ℤ)) := by
  have htr := frequentPartSum_linear_transfer (Finset.range (n + 1))
    (fun j ↦ (-1 : ℤ) ^ j) (fun j ↦ j * (j + 1) / 2)
    (fun k ↦ (nonnegCrankCount k : ℤ)) hm n fun N hNn ↦ by
      rw [nonnegCrankCount_eq_sum_triangular N, Int.finsum_eq_sum_range]
      intro j hj
      have hlt : N < j * (j + 1) / 2 :=
        lt_of_le_of_lt hNn (lt_of_lt_of_le (by omega) (self_le_tri j))
      rw [Int.extendZero_of_neg _ (by omega), mul_zero]
  rw [← htr, Int.finsum_eq_sum_range]
  intro j hj
  have hlt : n < j * (j + 1) / 2 := lt_of_lt_of_le (by omega) (self_le_tri j)
  rw [Int.extendZero_of_neg _ (by omega), mul_zero]

/-- Alternating triangular tail identity for $s_m(n)$ in terms of `negCrankCount` ($0 < m$):
$\sum_{j=1}^\infty (-1)^{j+1} s_m(n - j(j+1)/2) =
\sum_{j=0}^\infty j \, \mathrm{negCrankCount}(n - mj)$. -/
theorem merc_cor_7_3_ii_negCrank {m : ℕ} (hm : 0 < m) (n : ℕ) :
    ∑ᶠ j ∈ Set.Ici (1 : ℕ), (-1 : ℤ) ^ (j + 1) *
      Int.extendZero (fun k ↦ (frequentPartSum m k : ℤ))
        ((n : ℤ) - ((j * (j + 1) / 2 : ℕ) : ℤ)) =
    ∑ᶠ j : ℕ, (j : ℤ) *
      Int.extendZero (fun k ↦ (negCrankCount k : ℤ))
        ((n : ℤ) - ((m * j : ℕ) : ℤ)) := by
  have htr := frequentPartSum_linear_transfer (Finset.Icc 1 n)
    (fun j ↦ (-1 : ℤ) ^ (j + 1)) (fun j ↦ j * (j + 1) / 2)
    (fun k ↦ (negCrankCount k : ℤ)) hm n fun N hNn ↦ by
      rw [negCrankCount_eq_sum_triangular N]
      symm
      simpa only [zsmul_eq_mul, Int.cast_id] using
        finsum_ici_one_extendZero_sub_eq_sum_Icc (fun j : ℕ ↦ (-1 : ℤ) ^ (j + 1))
          (fun k ↦ (Fintype.card k.Partition : ℤ))
          (d := fun j ↦ j * (j + 1) / 2) (n := N) (N := n)
          fun j hj ↦ lt_of_le_of_lt hNn (lt_of_lt_of_le hj (self_le_tri j))
  rw [← htr]
  simpa only [zsmul_eq_mul, Int.cast_id] using
    finsum_ici_one_extendZero_sub_eq_sum_Icc (fun j : ℕ ↦ (-1 : ℤ) ^ (j + 1))
      (fun k ↦ (frequentPartSum m k : ℤ))
      (d := fun j ↦ j * (j + 1) / 2) (n := n) (N := n)
      fun j hj ↦ lt_of_lt_of_le hj (self_le_tri j)

/-- Repaired alternating triangular tail identity for $s_m(n)$ and positive crank counts $D(n)$
($0 < m$), accounting for the $k = 1$ boundary term $D(1) = 0 \neq 1$:
$$\sum_{j=1}^\infty (-1)^{j+1} s_m(n - j(j+1)/2) =
\sum_{j=0}^\infty j D(n - mj) +
\begin{cases}
(n - 1) / m & \text{if } 1 \le n \text{ and } m \mid (n - 1), \\
0 & \text{otherwise.}
\end{cases}$$ -/
theorem merc_cor_7_3_ii {m : ℕ} (hm : 0 < m) (n : ℕ) :
    ∑ᶠ j ∈ Set.Ici (1 : ℕ), (-1 : ℤ) ^ (j + 1) *
      Int.extendZero (fun k ↦ (frequentPartSum m k : ℤ))
        ((n : ℤ) - ((j * (j + 1) / 2 : ℕ) : ℤ)) =
    (∑ᶠ j : ℕ, (j : ℤ) *
      Int.extendZero (fun k ↦ (posCrankCount k : ℤ))
        ((n : ℤ) - ((m * j : ℕ) : ℤ))) +
      if 1 ≤ n ∧ m ∣ n - 1 then (((n - 1) / m : ℕ) : ℤ) else 0 := by
  rw [merc_cor_7_3_ii_negCrank hm n]
  have hB : ∀ (g : ℕ → ℤ) (j : ℕ), n + 1 ≤ j →
      (j : ℤ) * Int.extendZero g ((n : ℤ) - ((m * j : ℕ) : ℤ)) = 0 := by
    intro g j hj
    have hlt : n < m * j := lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left j hm)
    rw [Int.extendZero_of_neg _ (by omega), mul_zero]
  rw [Int.finsum_eq_sum_range (B := n + 1) (hB _),
    Int.finsum_eq_sum_range (B := n + 1) (hB _)]
  have hdiff : ∀ j : ℕ,
      (j : ℤ) *
        Int.extendZero (fun k ↦ (negCrankCount k : ℤ)) ((n : ℤ) - ((m * j : ℕ) : ℤ)) =
      (j : ℤ) *
        Int.extendZero (fun k ↦ (posCrankCount k : ℤ)) ((n : ℤ) - ((m * j : ℕ) : ℤ)) +
        if m * j + 1 = n then (j : ℤ) else 0 := fun j ↦ by
    by_cases hle : m * j ≤ n
    · have htoNat : ((n : ℤ) - ((m * j : ℕ) : ℤ)).toNat = n - m * j := by omega
      rw [Int.extendZero_of_nonneg _ (by omega), Int.extendZero_of_nonneg _ (by omega), htoNat]
      by_cases h1 : m * j + 1 = n
      · have hsub1 : n - m * j = 1 := by omega
        rw [ite_eq_left h1, hsub1, negCrankCount_one, posCrankCount_one]
        omega
      · have hne1 : n - m * j ≠ 1 := by omega
        rw [ite_eq_right h1, posCrankCount_eq_negCrankCount_of_ne_one hne1, add_zero]
    · rw [Int.extendZero_of_neg _ (by omega), Int.extendZero_of_neg _ (by omega),
        ite_eq_right (by omega), mul_zero, add_zero]
  simp_rw [hdiff, Finset.sum_add_distrib]
  congr 1
  split_ifs with hcond
  · obtain ⟨hn1, ⟨j₀, hj₀⟩⟩ := hcond
    have hj0_eq : m * j₀ + 1 = n := by omega
    have hj0_div : (n - 1) / m = j₀ := by
      rw [hj₀, Nat.mul_div_cancel_left j₀ hm]
    have hj0_mem : j₀ ∈ Finset.range (n + 1) := by
      rw [Finset.mem_range]
      have hle : j₀ ≤ m * j₀ := Nat.le_mul_of_pos_left j₀ hm
      omega
    rw [hj0_div, Finset.sum_eq_single j₀]
    · rw [ite_eq_left hj0_eq]
    · intro j _ hne
      rw [ite_eq_right fun heq ↦ hne (Nat.mul_left_cancel hm (by omega))]
    · exact fun hnot ↦ absurd hj0_mem hnot
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    exact ite_eq_right fun heq ↦ hcond ⟨by omega, ⟨j, by omega⟩⟩

/-- When $n = 0$ or $m \nmid (n - 1)$ ($0 < m$), the alternating triangular tail sum
$\sum_{j=1}^\infty (-1)^{j+1} s_m(n - j(j+1)/2)$ equals $\sum_{j=0}^\infty j D(n - mj)$ without a
boundary correction term. -/
theorem merc_cor_7_3_ii_of_not_dvd {m : ℕ} (hm : 0 < m) {n : ℕ}
    (h : ¬ (1 ≤ n ∧ m ∣ n - 1)) :
    ∑ᶠ j ∈ Set.Ici (1 : ℕ), (-1 : ℤ) ^ (j + 1) *
      Int.extendZero (fun k ↦ (frequentPartSum m k : ℤ))
        ((n : ℤ) - ((j * (j + 1) / 2 : ℕ) : ℤ)) =
    ∑ᶠ j : ℕ, (j : ℤ) *
      Int.extendZero (fun k ↦ (posCrankCount k : ℤ))
        ((n : ℤ) - ((m * j : ℕ) : ℤ)) := by
  rw [merc_cor_7_3_ii hm n, ite_eq_right h, add_zero]

/-- Combined alternating triangular identities for $s_m(n)$ ($0 < m$) in terms of nonnegative
crank counts $C(n)$ and positive crank counts $D(n)$:
$\sum_{j=0}^\infty (-1)^j s_m(n - j(j+1)/2) = \sum_{j=0}^\infty j C(n - mj)$ and
$\sum_{j=1}^\infty (-1)^{j+1} s_m(n - j(j+1)/2) = \sum_{j=0}^\infty j D(n - mj) +
\mathbf{1}_{1 \le n \wedge m \mid (n - 1)} (n - 1) / m$. -/
theorem merc_cor_7_3 {m : ℕ} (hm : 0 < m) (n : ℕ) :
    (∑ᶠ j : ℕ, (-1 : ℤ) ^ j *
      Int.extendZero (fun k ↦ (frequentPartSum m k : ℤ))
        ((n : ℤ) - ((j * (j + 1) / 2 : ℕ) : ℤ)) =
    ∑ᶠ j : ℕ, (j : ℤ) *
      Int.extendZero (fun k ↦ (nonnegCrankCount k : ℤ))
        ((n : ℤ) - ((m * j : ℕ) : ℤ))) ∧
    (∑ᶠ j ∈ Set.Ici (1 : ℕ), (-1 : ℤ) ^ (j + 1) *
      Int.extendZero (fun k ↦ (frequentPartSum m k : ℤ))
        ((n : ℤ) - ((j * (j + 1) / 2 : ℕ) : ℤ)) =
    (∑ᶠ j : ℕ, (j : ℤ) *
      Int.extendZero (fun k ↦ (posCrankCount k : ℤ))
        ((n : ℤ) - ((m * j : ℕ) : ℤ))) +
      if 1 ≤ n ∧ m ∣ n - 1 then (((n - 1) / m : ℕ) : ℤ) else 0) :=
  ⟨merc_cor_7_3_i hm n, merc_cor_7_3_ii hm n⟩

/-! ### Compiled-Source Discrepancy Counterexamples -/

/-- Disproves the unadjusted $\sum_{j=0}^\infty (mj + r) D(n - mj - r)$ right-hand side for the
alternating triangular $a_{r,m}$ tail sum at `(m, r, n) = (2, 1, 2)`, where the left-hand side is
$1$ while the unadjusted right-hand side evaluates $1 \cdot D(1) = 0$. -/
theorem erratum_cor_7_2_ii :
    ¬ (∀ m r n : ℕ, r < m →
      ∑ᶠ j ∈ Set.Ici (1 : ℕ), (-1 : ℤ) ^ (j + 1) *
        Int.extendZero (fun k ↦ (congruentPartSum r m k : ℤ))
          ((n : ℤ) - ((j * (j + 1) / 2 : ℕ) : ℤ)) =
      ∑ᶠ j : ℕ, ((m * j + r : ℕ) : ℤ) *
        Int.extendZero (fun k ↦ (posCrankCount k : ℤ))
          ((n : ℤ) - ((m * j + r : ℕ) : ℤ))) := by
  intro h
  have h1 := h 2 1 2 (by omega)
  have h2 := merc_cor_7_2_ii (m := 2) (r := 1) (by omega) 2
  have hcond : 1 ≤ 2 ∧ 2 - 1 ≡ 1 [MOD 2] := ⟨by omega, rfl⟩
  rw [ite_eq_left hcond] at h2
  omega

/-- Disproves the unadjusted $\sum_{j=0}^\infty j D(n - mj)$ right-hand side for the alternating
triangular $s_m$ tail sum at `(m, n) = (2, 3)`, where the left-hand side exceeds the unadjusted
right-hand side by $(3 - 1) / 2 = 1$ since $D(1) = 0 \neq 1$. -/
theorem erratum_cor_7_3_ii :
    ¬ (∀ m n : ℕ, 0 < m →
      ∑ᶠ j ∈ Set.Ici (1 : ℕ), (-1 : ℤ) ^ (j + 1) *
        Int.extendZero (fun k ↦ (frequentPartSum m k : ℤ))
          ((n : ℤ) - ((j * (j + 1) / 2 : ℕ) : ℤ)) =
      ∑ᶠ j : ℕ, (j : ℤ) *
        Int.extendZero (fun k ↦ (posCrankCount k : ℤ))
          ((n : ℤ) - ((m * j : ℕ) : ℤ))) := by
  intro h
  have h1 := h 2 3 (by omega)
  have h2 := merc_cor_7_3_ii (m := 2) (by omega) 3
  have hcond : 1 ≤ 3 ∧ 2 ∣ 3 - 1 := ⟨by omega, ⟨1, rfl⟩⟩
  have hdiv : ((3 - 1) / 2 : ℕ) = 1 := by decide
  rw [ite_eq_left hcond, hdiv] at h2
  omega

end Papers.arxiv_2303_06764
