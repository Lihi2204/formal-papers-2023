module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina Ballantine, Mircea Merca,
   "$6$-regular partitions: new combinatorial properties, congruences, and linear inequalities",
   arXiv:2302.01253 (v1), https://arxiv.org/abs/2302.01253. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_01253.Recurrences

import PaperLib.NumberTheory.QSeries.Lebesgue
import PaperLib.NumberTheory.QSeries.RamanujanTheta
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generating-Series Identities, Congruences, and Recurrences for $Q_2(n)$

This module formalizes, in Lean with standard axioms, the partition expansions, even minimal
excludant ($\mathrm{mex}_{2,2}$) interpretation, congruence identities, and linear recurrence
relations for $Q_2(n)$ from Sections 1 and 7.1 of Cristina Ballantine and Mircea Merca,
"$6$-regular partitions: new combinatorial properties, congruences, and linear inequalities"
(`arXiv:2302.01253v1`).

## Main declarations

- **Theorem 8 (i)**: `rhoOblongSeries`, `q2Series_mul_pentagonalSeries`,
  `q2Series_eq_partitionSeries_mul_rhoOblongSeries`, `q2_eq_sum_range_rho_mul_pInt`,
  `q2_eq_finsum_rho_mul_pInt`, `q2_eq_tsum_rho_mul_pInt`.
- **Theorem 8 (ii) (analytic)**: `octagonalIndicatorSeries`,
  `q2Series_mul_expand_three_pentagonalSeries`,
  `q2Series_eq_expand_three_partitionSeries_mul_octagonal`,
  `q2_eq_sum_Icc_pDivThree_analytic`, `q2_eq_finsum_pDivThree_analytic`,
  `q2_eq_tsum_pDivThree_analytic`.
- **$\mathrm{mex}_{2,2}$ remark**: `pmEvenGt_eq_pInt_sub`, `pmEven_succ_eq_pInt_sub`,
  `q2_eq_card_mexEven_mod_six`, `mexEven_remark_counterexample_two`.
- **Congruences mod $2, 3$**: `sum_Icc_pInt_mod_two_eq_q2`, `finsum_pInt_mod_two_eq_q2`,
  `tsum_pInt_mod_two_eq_q2`, `sum_range_pInt_mod_three_eq_q2`, `finsum_pInt_mod_three_eq_q2`,
  `tsum_pInt_mod_three_eq_q2`.
- **Theorem 10 (i) and analytic (ii)**: `finsum_neg_one_pow_mul_q2Int`,
  `sum_Icc_neg_one_pow_mul_q2Int`, `tsum_neg_one_pow_mul_q2Int`,
  `sum_Icc_neg_one_pow_three_pentagonal_mul_q2Int_analytic`,
  `finsum_neg_one_pow_three_pentagonal_mul_q2Int_analytic`,
  `tsum_neg_one_pow_three_pentagonal_mul_q2Int_analytic`.

## Source correspondence

Source file: `main.tex` (`arXiv:2302.01253v1`):
- Lines 448–455, 787–809 (`\ref{Th:8}`, Sec. 7.1): Theorem 8 (i) & analytic (ii).
- Lines 457–459 (Remark `\mex_{2,2}`): `pmEvenGt_eq_pInt_sub` through
  `mexEven_remark_counterexample_two`.
- Lines 464–470 (Corollary): `sum_Icc_pInt_mod_two_eq_q2` through `tsum_pInt_mod_three_eq_q2`.
- Lines 481–495, 811–829 (`\ref{Th:10}`, Sec. 7.1): `finsum_neg_one_pow_mul_q2Int` through
  `tsum_neg_one_pow_three_pentagonal_mul_q2Int_analytic`.

## Formalization notes

- **Lines 458 ($\mathrm{mex}_{2,2}$ remark)**: The source states
  $p(n - j(j + 1)) - p(n - (j + 1)(j + 2)) = pm_{2j}(n)$ (matching `pmEven j n`), whereas
  $pm_{> 2j}(n) - pm_{> 2(j + 1)}(n) = pm_{2(j + 1)}(n)$ counts partitions with
  $\mathrm{mex}_{2,2}(\lambda) = 2(j + 1)$ (`pmEven (j + 1) n`). At $j = 0$ and $n = 2$,
  `pmEven 0 2 = 0` while `pInt 2 - pInt 0 = 1 = pmEven 1 2` (`mexEven_remark_counterexample_two`).
-/

public section

namespace Papers.arxiv_2302_01253

open scoped Finset PowerSeries PowerSeries.WithPiTopology

/-! ### 1. Arithmetic, Product-Expansion, and Support Helpers -/

section Helpers

private lemma lt_abs_of_notMem_Icc {B j : ℤ} (hj : j ∉ Finset.Icc (-B) B) : B < |j| := by
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hj
  rcases hj with h | h <;>
    [exact lt_of_lt_of_le (by omega) (neg_le_abs j); exact lt_of_lt_of_le h (le_abs_self j)]

private lemma hasFiniteSupport_Icc {M : Type*} [Zero M] (B : ℤ) {f : ℤ → M}
    (hf : ∀ j : ℤ, B < |j| → f j = 0) : Function.HasFiniteSupport f :=
  (Finset.Icc (-B) B).finite_toSet.subset fun j hj ↦
    by_contra fun hnot ↦ hj (hf j (lt_abs_of_notMem_Icc hnot))

private lemma hasFiniteSupport_range {M : Type*} [Zero M] (B : ℕ) {f : ℕ → M}
    (hf : ∀ j : ℕ, B ≤ j → f j = 0) : Function.HasFiniteSupport f :=
  (Finset.range B).finite_toSet.subset fun j hj ↦ by
    rw [Finset.mem_coe, Finset.mem_range]; by_contra! h; exact hj (hf j h)

private lemma two_mul_tri (k : ℕ) : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))

private lemma nat_lt_pentagonal_of_lt_abs {n : ℕ} {k : ℤ} (hk : (n : ℤ) < |k|) :
    n < pentagonal k := by
  have h := two_mul_natCast_pentagonal k
  rcases le_or_gt 0 k with h0 | h0 <;>
    [rw [abs_of_nonneg h0] at hk; rw [abs_of_neg h0] at hk] <;> nlinarith

private lemma nonneg_octagonal (k : ℤ) : 0 ≤ k * (3 * k - 2) := by
  rcases le_or_gt k 0 with hk0 | hk0 <;> nlinarith

private lemma nat_lt_octagonal_of_lt_abs {n : ℕ} {k : ℤ} (hk : (n : ℤ) < |k|) :
    n < (k * (3 * k - 2)).toNat := by
  have h0 := nonneg_octagonal k
  have hle : k * (3 * k - 2) ≤ (n : ℤ) → False := by
    intro hle
    rcases le_or_gt 0 k with hk0 | hk0 <;>
      [rw [abs_of_nonneg hk0] at hk; rw [abs_of_neg hk0] at hk] <;> nlinarith
  by_contra! h; exact hle (by omega)

private lemma pDivThree_of_neg {z : ℤ} (hz : z < 0) : pDivThree z = 0 := by
  rw [pDivThree_def]; split_ifs with hd
  · obtain ⟨k, rfl⟩ := hd; rw [Int.mul_ediv_cancel_left _ (by decide)]; exact pInt_of_neg (by omega)
  · rfl

private lemma pDivThree_eq_extendZero (z : ℤ) :
    (pDivThree z : ℤ) = Int.extendZero (fun m : ℕ ↦ (pDivThree (m : ℤ) : ℤ)) z := by
  cases z with
  | ofNat n => rw [Int.extendZero_ofNat, Int.ofNat_eq_natCast]
  | negSucc m =>
    rw [Int.extendZero_negSucc, pDivThree_of_neg (Int.negSucc_lt_zero m), Nat.cast_zero]

private lemma map_pentagonalSeries {R : Type*} [CommRing R] :
    PowerSeries.map (Int.castRingHom R) (PowerSeries.pentagonalSeries ℤ) =
      PowerSeries.pentagonalSeries R := by
  ext n; rw [PowerSeries.coeff_map]
  by_cases hn : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hn
    rw [PowerSeries.coeff_pentagonalSeries_pentagonal,
      PowerSeries.coeff_pentagonalSeries_pentagonal, map_intCast]
  · rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℤ hn,
      PowerSeries.coeff_pentagonalSeries_eq_zero R hn, map_zero]

private lemma map_expand_eq {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (m : ℕ)
    (hm : m ≠ 0) (f : R⟦X⟧) :
    PowerSeries.map φ (PowerSeries.expand m hm f) =
      PowerSeries.expand m hm (PowerSeries.map φ f) := by
  ext n; rw [PowerSeries.coeff_map]
  by_cases hd : m ∣ n
  · obtain ⟨k, rfl⟩ := hd
    rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul, PowerSeries.coeff_map]
  · rw [PowerSeries.coeff_expand_of_not_dvd m hm _ hd,
      PowerSeries.coeff_expand_of_not_dvd m hm _ hd, map_zero]

private lemma multipliable_one_add_X_pow {R : Type*} [CommRing R] [TopologicalSpace R]
    {a b : ℕ} (ha : a ≠ 0) :
    Multipliable fun k : ℕ ↦ 1 + (PowerSeries.X : R⟦X⟧) ^ (a * k + b) := by
  have hq : PowerSeries.constantCoeff ((PowerSeries.X : R⟦X⟧) ^ a) = 0 := by
    rw [map_pow, PowerSeries.constantCoeff_X, zero_pow ha]
  simpa only [← pow_mul, ← pow_add, add_comm b (a * _)] using
    PowerSeries.multipliable_one_add_mul_pow ((PowerSeries.X : R⟦X⟧) ^ b) hq

private lemma multipliable_one_sub_X_pow {R : Type*} [CommRing R] [TopologicalSpace R]
    {a b : ℕ} (ha : a ≠ 0) :
    Multipliable fun k : ℕ ↦ 1 - (PowerSeries.X : R⟦X⟧) ^ (a * k + b) := by
  have hq : PowerSeries.constantCoeff ((PowerSeries.X : R⟦X⟧) ^ a) = 0 := by
    rw [map_pow, PowerSeries.constantCoeff_X, zero_pow ha]
  simpa only [← pow_mul, ← pow_add, add_comm b (a * _)] using
    PowerSeries.multipliable_one_sub_mul_pow ((PowerSeries.X : R⟦X⟧) ^ b) hq

private lemma dvd_one_sub_X_pow {R : Type*} [CommRing R] {a b : ℕ} (ha : a ≠ 0) :
    ∀ d, ∃ B, ∀ i, B ≤ i →
      PowerSeries.X ^ (d + 1) ∣ (1 - (PowerSeries.X : R⟦X⟧) ^ (a * i + b)) - 1 := fun d ↦
  ⟨d + 1, fun i hi ↦ by
    have := Nat.le_mul_of_pos_left i (Nat.pos_of_ne_zero ha)
    rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow PowerSeries.X (by omega))⟩

private lemma dvd_one_add_X_pow {R : Type*} [CommRing R] {a b : ℕ} (ha : a ≠ 0) :
    ∀ d, ∃ B, ∀ i, B ≤ i →
      PowerSeries.X ^ (d + 1) ∣ (1 + (PowerSeries.X : R⟦X⟧) ^ (a * i + b)) - 1 := fun d ↦
  ⟨d + 1, fun i hi ↦ by
    have := Nat.le_mul_of_pos_left i (Nat.pos_of_ne_zero ha)
    rw [add_sub_cancel_left]; exact pow_dvd_pow PowerSeries.X (by omega)⟩

end Helpers

/-! ### 2. Oblong-Number Series `rhoOblongSeries` and Theorem 8 (i) -/

section RhoOblong

/-- Formal power series $\sum_{k = 0}^{\infty} \rho_k X^{k(k+1)} \in R\llbracket X \rrbracket$,
obtained by expanding `rhoTriSeries R` by $2$. -/
noncomputable def rhoOblongSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.expand 2 (NeZero.ne 2) (rhoTriSeries R)

/-- Coefficient formula for `rhoOblongSeries`. -/
theorem coeff_rhoOblongSeries (R : Type*) [CommRing R] (n : ℕ) :
    (rhoOblongSeries R).coeff n = if 2 ∣ n then (rhoTriSeries R).coeff (n / 2) else 0 := by
  change (PowerSeries.expand 2 (NeZero.ne 2) (rhoTriSeries R)).coeff n = _
  by_cases hd : 2 ∣ n
  · obtain ⟨q, rfl⟩ := hd
    rw [PowerSeries.coeff_expand_mul, Nat.mul_div_cancel_left _ (by decide),
      ite_eq_left_iff.mpr fun h ↦ absurd (dvd_mul_right 2 q) h]
  · rw [PowerSeries.coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ hd,
      ite_eq_right_iff.mpr fun h ↦ absurd h hd]

/-- Definitional unfolding of `rhoOblongSeries`. -/
theorem rhoOblongSeries_def (R : Type*) [CommRing R] :
    rhoOblongSeries R = PowerSeries.expand 2 (NeZero.ne 2) (rhoTriSeries R) := by
  ext n; rw [coeff_rhoOblongSeries]
  by_cases hd : 2 ∣ n
  · obtain ⟨q, rfl⟩ := hd
    rw [PowerSeries.coeff_expand_mul, Nat.mul_div_cancel_left _ (by decide),
      ite_eq_left_iff.mpr fun h ↦ absurd (dvd_mul_right 2 q) h]
  · rw [PowerSeries.coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ hd,
      ite_eq_right_iff.mpr fun h ↦ absurd h hd]

/-- At the $k$-th oblong index $k(k + 1)$, `rhoOblongSeries R` has coefficient `(rho k : R)`. -/
@[simp] theorem coeff_rhoOblongSeries_oblong (R : Type*) [CommRing R] (k : ℕ) :
    (rhoOblongSeries R).coeff (k * (k + 1)) = (rho k : R) := by
  rw [rhoOblongSeries_def, ← two_mul_tri k, PowerSeries.coeff_expand_mul, coeff_rhoTriSeries_tri]

/-- At non-oblong indices, `rhoOblongSeries R` has coefficient `0`. -/
theorem coeff_rhoOblongSeries_eq_zero (R : Type*) [CommRing R] {n : ℕ}
    (hn : ∀ k : ℕ, k * (k + 1) ≠ n) : (rhoOblongSeries R).coeff n = 0 := by
  rw [coeff_rhoOblongSeries]; split_ifs with hd
  · obtain ⟨q, rfl⟩ := hd; rw [Nat.mul_div_cancel_left _ (by decide)]
    exact coeff_rhoTriSeries_eq_zero R fun k hk ↦ hn k (by rw [← two_mul_tri k, hk])
  · rfl

/-- Constant coefficient of `rhoOblongSeries R` is `1`. -/
@[simp] theorem constantCoeff_rhoOblongSeries (R : Type*) [CommRing R] :
    (rhoOblongSeries R).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simpa using coeff_rhoOblongSeries_oblong R 0

/-- Ring homomorphisms commute with `rhoOblongSeries`. -/
@[simp] theorem map_rhoOblongSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (rhoOblongSeries R) = rhoOblongSeries S := by
  ext n; rw [PowerSeries.coeff_map, coeff_rhoOblongSeries, coeff_rhoOblongSeries]
  split_ifs <;> [rw [← PowerSeries.coeff_map, map_rhoTriSeries]; simp]

/-- `HasSum` expansion of `rhoOblongSeries R` over oblong monomials. -/
theorem hasSum_rhoOblongSeries (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (fun k : ℕ ↦ (rho k : R) • (PowerSeries.X : R⟦X⟧) ^ (k * (k + 1)))
      (rhoOblongSeries R) := by
  rw [rhoOblongSeries_def]
  refine (PowerSeries.hasSum_expand (hasSum_rhoTriSeries R) 2 (NeZero.ne 2)).congr_fun fun k ↦ ?_
  rw [map_smul, map_pow, PowerSeries.expand_X, ← pow_mul, two_mul_tri]

/-- Convergent `tsum` representation of `rhoOblongSeries R`. -/
theorem rhoOblongSeries_eq_tsum (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    rhoOblongSeries R = ∑' k : ℕ, (rho k : R) • (PowerSeries.X : R⟦X⟧) ^ (k * (k + 1)) :=
  (hasSum_rhoOblongSeries R).tsum_eq.symm

private lemma q2Series_mul_pentagonalSeries_int :
    q2Series ℤ * PowerSeries.pentagonalSeries ℤ = rhoOblongSeries ℤ := by
  let : TopologicalSpace ℤ := ⊥
  have : DiscreteTopology ℤ := ⟨rfl⟩
  have hcancel :
      (∏' k : ℕ, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (6 * k + 6))) *
          (∏' m : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (12 * m + 6))) = 1 := by
    have h := congrArg (PowerSeries.expand 6 (NeZero.ne 6))
      (PowerSeries.tprod_one_add_succ_mul_tprod_one_sub_odd (R := ℤ))
    have hm1 : Multipliable fun n : ℕ ↦ 1 + (PowerSeries.X : ℤ⟦X⟧) ^ (n + 1) := by
      simpa only [one_mul] using multipliable_one_add_X_pow (R := ℤ) (a := 1) (b := 1) one_ne_zero
    have hm2 := multipliable_one_sub_X_pow (R := ℤ) (a := 2) (b := 1) (by decide)
    rw [map_mul, map_one, PowerSeries.expand_tprod hm1, PowerSeries.expand_tprod hm2] at h
    calc
      (∏' k : ℕ, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (6 * k + 6))) *
          (∏' m : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (12 * m + 6)))
        = (∏' k : ℕ, PowerSeries.expand 6 (NeZero.ne 6) (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (k + 1))) *
            (∏' m : ℕ, PowerSeries.expand 6 (NeZero.ne 6)
              (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * m + 1))) := by
          refine congrArg₂ (· * ·) (tprod_congr fun k ↦ ?_) (tprod_congr fun m ↦ ?_)
          · rw [map_add, map_one, map_pow, PowerSeries.expand_X, ← pow_mul,
              show 6 * (k + 1) = 6 * k + 6 by omega]
          · rw [map_sub, map_one, map_pow, PowerSeries.expand_X, ← pow_mul,
              show 6 * (2 * m + 1) = 12 * m + 6 by omega]
      _ = 1 := h
  have hsplit3 :
      (∏' k : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (4 * k + 2))) =
        (∏' m : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (12 * m + 2))) *
          (∏' m : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (12 * m + 6))) *
          (∏' m : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (12 * m + 10))) := by
    have hs := PowerSeries.tprod_eq_prod_range_tprod_mul_add (R := ℤ) (NeZero.ne 3)
      (g := fun k : ℕ ↦ 1 - (PowerSeries.X : ℤ⟦X⟧) ^ (4 * k + 2))
      (dvd_one_sub_X_pow (R := ℤ) (a := 4) (b := 2) (by decide))
    rw [hs, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (tprod_congr fun m ↦ ?_) (tprod_congr fun m ↦ ?_))
      (tprod_congr fun m ↦ ?_)
    · rw [show 4 * (3 * m + 0) + 2 = 12 * m + 2 by omega]
    · rw [show 4 * (3 * m + 1) + 2 = 12 * m + 6 by omega]
    · rw [show 4 * (3 * m + 2) + 2 = 12 * m + 10 by omega]
  have hexp2 :
      PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries ℤ) *
          (∏' m : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (12 * m + 2))) *
          (∏' m : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (12 * m + 10))) = rhoOblongSeries ℤ := by
    have h := congrArg (PowerSeries.expand 2 (NeZero.ne 2))
      (pentagonalSeries_mul_tprod_one_sub_six_eq_rhoTriSeries ℤ)
    have hm1 := multipliable_one_sub_X_pow (R := ℤ) (a := 6) (b := 1) (by decide)
    have hm5 := multipliable_one_sub_X_pow (R := ℤ) (a := 6) (b := 5) (by decide)
    rw [map_mul, map_mul, PowerSeries.expand_tprod hm1, PowerSeries.expand_tprod hm5,
      ← rhoOblongSeries_def] at h
    rw [← h]
    refine congrArg₂ (· * ·) (congrArg (PowerSeries.expand 2 _ (PowerSeries.pentagonalSeries ℤ) *
      ·) (tprod_congr fun m ↦ ?_)) (tprod_congr fun m ↦ ?_)
    · rw [map_sub, map_one, map_pow, PowerSeries.expand_X, ← pow_mul,
        show 2 * (6 * m + 1) = 12 * m + 2 by omega]
    · rw [map_sub, map_one, map_pow, PowerSeries.expand_X, ← pow_mul,
        show 2 * (6 * m + 5) = 12 * m + 10 by omega]
  calc
    q2Series ℤ * PowerSeries.pentagonalSeries ℤ
      = (∏' k : ℕ, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 * k + 1))) *
          (∏' k : ℕ, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (6 * k + 6))) *
          ((∏' k : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * k + 1))) *
            PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries ℤ)) := by
        rw [q2Series_eq_tprod_odd_mul_six, PowerSeries.tprod_one_sub_odd_mul_expand_two]
    _ = ((∏' k : ℕ, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 * k + 1))) *
            (∏' k : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * k + 1)))) *
          (∏' k : ℕ, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (6 * k + 6))) *
          PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries ℤ) := by ring
    _ = (PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries ℤ) *
            (∏' m : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (12 * m + 2))) *
            (∏' m : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (12 * m + 10)))) *
          ((∏' k : ℕ, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (6 * k + 6))) *
            (∏' m : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (12 * m + 6)))) := by
        rw [PowerSeries.tprod_one_add_odd_mul_tprod_one_sub_odd, hsplit3]; ring
    _ = rhoOblongSeries ℤ := by rw [hexp2, hcancel, mul_one]

/-- Generating-series identity relating $Q_2(n)$ and $\rho_k$ over any commutative ring `R`:
`q2Series R * PowerSeries.pentagonalSeries R = rhoOblongSeries R`. -/
theorem q2Series_mul_pentagonalSeries (R : Type*) [CommRing R] :
    q2Series R * PowerSeries.pentagonalSeries R = rhoOblongSeries R := by
  have h := congrArg (PowerSeries.map (Int.castRingHom R)) q2Series_mul_pentagonalSeries_int
  rwa [map_mul, map_q2Series, map_pentagonalSeries, map_rhoOblongSeries] at h

/-- Partition-convolution generating series for $Q_2(n)$ (Theorem 8 (i)):
`q2Series R = Nat.Partition.partitionSeries R * rhoOblongSeries R`. -/
theorem q2Series_eq_partitionSeries_mul_rhoOblongSeries (R : Type*) [CommRing R] :
    q2Series R = Nat.Partition.partitionSeries R * rhoOblongSeries R := by
  calc
    q2Series R = q2Series R * (PowerSeries.pentagonalSeries R * Nat.Partition.partitionSeries R) :=
        by rw [Nat.Partition.pentagonalSeries_mul_partitionSeries, mul_one]
    _ = (q2Series R * PowerSeries.pentagonalSeries R) * Nat.Partition.partitionSeries R :=
        (mul_assoc _ _ _).symm
    _ = Nat.Partition.partitionSeries R * rhoOblongSeries R := by
        rw [q2Series_mul_pentagonalSeries, mul_comm]

/-- Expansion of $Q_2(n)$ in terms of $p(n - j(j + 1))$ with $\rho_j$ weights over
`Finset.range (n + 1)` (Theorem 8 (i)). -/
theorem q2_eq_sum_range_rho_mul_pInt (n : ℕ) :
    (q2 n : ℤ) =
      ∑ j ∈ Finset.range (n + 1), rho j * (pInt ((n : ℤ) - (j : ℤ) * ((j : ℤ) + 1)) : ℤ) := by
  have hser := congrArg (PowerSeries.coeff n) (q2Series_eq_partitionSeries_mul_rhoOblongSeries ℤ)
  have hsum := hasSum_rhoOblongSeries ℤ
  have hcoeff := PowerSeries.coeff_mul_tsum_nat_eq_sum_range (Nat.Partition.partitionSeries ℤ)
    hsum.summable (n := n) (B := n + 1) fun k hk ↦ by
    have : k ≤ k * (k + 1) := by nlinarith
    omega
  rw [hsum.tsum_eq] at hcoeff; rw [coeff_q2Series, hcoeff] at hser; rw [hser]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Int.cast_id]; congr 1
  have hfun : (fun m : ℕ ↦ (Nat.Partition.partitionSeries ℤ).coeff m) =
      fun m ↦ (partitionCount m : ℤ) := funext fun m ↦ coeff_partitionSeries_eq ℤ m
  rw [hfun, ← Int.natCast_extendZero partitionCount, pInt_def]; push_cast; rfl

/-- `finsum` form of Theorem 8 (i) over $\mathbb{N}$. -/
theorem q2_eq_finsum_rho_mul_pInt (n : ℕ) :
    (q2 n : ℤ) = ∑ᶠ j : ℕ, rho j * (pInt ((n : ℤ) - (j : ℤ) * ((j : ℤ) + 1)) : ℤ) := by
  rw [q2_eq_sum_range_rho_mul_pInt n, ← Int.finsum_eq_sum_range]
  intro j hj; rw [pInt_of_neg (by nlinarith), Nat.cast_zero, mul_zero]

/-- `tsum` form of Theorem 8 (i) over $\mathbb{N}$. -/
theorem q2_eq_tsum_rho_mul_pInt (n : ℕ) :
    (q2 n : ℤ) = ∑' j : ℕ, rho j * (pInt ((n : ℤ) - (j : ℤ) * ((j : ℤ) + 1)) : ℤ) := by
  rw [tsum_eq_finsum (hasFiniteSupport_range (n + 1) fun j hj ↦ by
    rw [pInt_of_neg (by nlinarith), Nat.cast_zero, mul_zero])]
  exact q2_eq_finsum_rho_mul_pInt n

end RhoOblong

/-! ### 3. Generalized-Octagonal Indicator Series and Theorem 8 (ii) -/

section OctagonalAnalytic

/-- Indicator power series $\sum_{k = -\infty}^{\infty} X^{k(3k-2)} \in R\llbracket X
\rrbracket$ for generalized octagonal numbers. -/
noncomputable def octagonalIndicatorSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ if IsGeneralizedOctagonal n then 1 else 0

/-- Coefficient formula for `octagonalIndicatorSeries`. -/
theorem coeff_octagonalIndicatorSeries (R : Type*) [CommRing R] (n : ℕ) :
    (octagonalIndicatorSeries R).coeff n = if IsGeneralizedOctagonal n then 1 else 0 :=
  PowerSeries.coeff_mk n _

/-- Definitional unfolding of `octagonalIndicatorSeries`. -/
theorem octagonalIndicatorSeries_def (R : Type*) [CommRing R] :
    octagonalIndicatorSeries R =
      PowerSeries.mk fun n ↦ if IsGeneralizedOctagonal n then 1 else 0 := by
  ext n; rw [coeff_octagonalIndicatorSeries, PowerSeries.coeff_mk]

/-- At every generalized octagonal index $(k(3k - 2)).\mathrm{toNat}$,
`octagonalIndicatorSeries R` has coefficient `1`. -/
@[simp] theorem coeff_octagonalIndicatorSeries_octagonal (R : Type*) [CommRing R] (k : ℤ) :
    (octagonalIndicatorSeries R).coeff (k * (3 * k - 2)).toNat = 1 := by
  rw [coeff_octagonalIndicatorSeries,
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨k, by have := nonneg_octagonal k; omega⟩ h]

/-- At non-octagonal indices, `octagonalIndicatorSeries R` has coefficient `0`. -/
theorem coeff_octagonalIndicatorSeries_eq_zero (R : Type*) [CommRing R] {n : ℕ}
    (hn : ¬ IsGeneralizedOctagonal n) : (octagonalIndicatorSeries R).coeff n = 0 := by
  rw [coeff_octagonalIndicatorSeries, ite_eq_right_iff.mpr fun h ↦ absurd h hn]

/-- Constant coefficient of `octagonalIndicatorSeries R` is `1`. -/
@[simp] theorem constantCoeff_octagonalIndicatorSeries (R : Type*) [CommRing R] :
    (octagonalIndicatorSeries R).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  simpa using coeff_octagonalIndicatorSeries_octagonal R 0

/-- Ring homomorphisms commute with `octagonalIndicatorSeries`. -/
@[simp] theorem map_octagonalIndicatorSeries {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) :
    PowerSeries.map φ (octagonalIndicatorSeries R) = octagonalIndicatorSeries S := by
  ext n; rw [PowerSeries.coeff_map, coeff_octagonalIndicatorSeries, coeff_octagonalIndicatorSeries]
  split_ifs <;> simp

/-- `HasSum` expansion of `octagonalIndicatorSeries R` over generalized octagonal monomials. -/
theorem hasSum_octagonalIndicatorSeries (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (fun k : ℤ ↦ (PowerSeries.X : R⟦X⟧) ^ (k * (3 * k - 2)).toNat)
      (octagonalIndicatorSeries R) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro n; simp_rw [PowerSeries.coeff_X_pow]
  suffices h : ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
      (if n = (k * (3 * k - 2)).toNat then (1 : R) else 0) =
      (octagonalIndicatorSeries R).coeff n by
    rw [← h]; refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
    have hlt := nat_lt_octagonal_of_lt_abs (lt_abs_of_notMem_Icc hk)
    exact ite_eq_right_iff.mpr fun h ↦ by omega
  by_cases hoct : IsGeneralizedOctagonal n
  · obtain ⟨k, hk⟩ := hoct
    have hk_mem : k ∈ Finset.Icc (-(n : ℤ)) n :=
      Finset.mem_Icc.mpr ⟨by by_contra! h; nlinarith, by by_contra! h; nlinarith⟩
    rw [coeff_octagonalIndicatorSeries, ite_eq_left_iff.mpr fun h ↦ absurd ⟨k, hk⟩ h,
      Finset.sum_eq_single k]
    · simp [show (k * (3 * k - 2)).toNat = n by omega]
    · intro j _ hne
      simp [show n ≠ (j * (3 * j - 2)).toNat from fun heq ↦
        hne (betaArg_injective (show j * (3 * j - 2) = k * (3 * k - 2) by
          have := nonneg_octagonal j; omega))]
    · exact fun hnot ↦ absurd hk_mem hnot
  · rw [coeff_octagonalIndicatorSeries_eq_zero R hoct]
    exact Finset.sum_eq_zero fun k _ ↦ by
      simp [show n ≠ (k * (3 * k - 2)).toNat from fun heq ↦
        hoct ⟨k, by have := nonneg_octagonal k; omega⟩]

/-- Convergent `tsum` representation of `octagonalIndicatorSeries R`. -/
theorem octagonalIndicatorSeries_eq_tsum (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] :
    octagonalIndicatorSeries R = ∑' k : ℤ, (PowerSeries.X : R⟦X⟧) ^ (k * (3 * k - 2)).toNat :=
  (hasSum_octagonalIndicatorSeries R).tsum_eq.symm

private lemma jacobiTerm_X_X_five (k : ℤ) :
    QAnalogue.jacobiTerm (PowerSeries.X : ℤ⟦X⟧) (PowerSeries.X ^ 5) k =
      (PowerSeries.X : ℤ⟦X⟧) ^ (k * (3 * k - 2)).toNat := by
  cases k with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, QAnalogue.jacobiTerm_natCast, ← pow_mul, ← pow_add]; congr 1
    rcases n with _ | m
    · rfl
    · simp only [Nat.add_sub_cancel, Nat.mul_comm (m + 1) m, show m + 1 + 1 = m + 2 by omega]
      have hz1 : (2 : ℤ) * (((m + 1) * (m + 2) / 2 : ℕ) : ℤ) =
          ((m : ℤ) + 1) * ((m : ℤ) + 2) := by
        exact_mod_cast (show 2 * ((m + 1) * (m + 2) / 2) = (m + 1) * (m + 2) by
          exact two_mul_tri (m + 1))
      have hz2 : (2 : ℤ) * ((m * (m + 1) / 2 : ℕ) : ℤ) =
          (m : ℤ) * ((m : ℤ) + 1) := by exact_mod_cast two_mul_tri m
      have hz : (2 : ℤ) * (((m + 1) * (m + 2) / 2 + 5 * (m * (m + 1) / 2) : ℕ) : ℤ) =
          2 * (((m + 1 : ℕ) : ℤ) * (3 * ((m + 1 : ℕ) : ℤ) - 2)) := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        linear_combination hz1 + 5 * hz2 + (by push_cast; ring :
          ((m : ℤ) + 1) * ((m : ℤ) + 2) + 5 * ((m : ℤ) * ((m : ℤ) + 1)) -
            2 * (((m + 1 : ℕ) : ℤ) * (3 * ((m + 1 : ℕ) : ℤ) - 2)) = 0)
      have := nonneg_octagonal (m + 1 : ℤ); omega
  | negSucc m =>
    simp only [QAnalogue.jacobiTerm_negSucc, ← pow_mul, ← pow_add]; congr 1
    have hz1 : (2 : ℤ) * ((m * (m + 1) / 2 : ℕ) : ℤ) = (m : ℤ) * ((m : ℤ) + 1) := by
      exact_mod_cast two_mul_tri m
    have hz2 : (2 : ℤ) * (((m + 1) * (m + 2) / 2 : ℕ) : ℤ) =
        ((m : ℤ) + 1) * ((m : ℤ) + 2) := by exact_mod_cast two_mul_tri (m + 1)
    rw [Int.negSucc_eq]
    have hz : (2 : ℤ) * ((m * (m + 1) / 2 + 5 * ((m + 1) * (m + 2) / 2) : ℕ) : ℤ) =
        2 * (-(m + 1 : ℤ) * (3 * -(m + 1 : ℤ) - 2)) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      linear_combination hz1 + 5 * hz2 + (by ring :
        (m : ℤ) * ((m : ℤ) + 1) + 5 * (((m : ℤ) + 1) * ((m : ℤ) + 2)) -
          2 * (-(m + 1 : ℤ) * (3 * -(m + 1 : ℤ) - 2)) = 0)
    have := nonneg_octagonal (-(m + 1 : ℤ)); omega

private lemma q2Series_mul_expand_three_pentagonalSeries_int :
    q2Series ℤ * PowerSeries.expand 3 (NeZero.ne 3) (PowerSeries.pentagonalSeries ℤ) =
      octagonalIndicatorSeries ℤ := by
  let : TopologicalSpace ℤ := ⊥
  have : DiscreteTopology ℤ := ⟨rfl⟩
  have hmod2 :
      (∏' k : ℕ, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (6 * k + 3))) *
          (∏' k : ℕ, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (6 * k + 6))) =
        PowerSeries.expand 3 (NeZero.ne 3) (∏' n : ℕ, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (n + 1))) := by
    have hm1 : Multipliable fun n : ℕ ↦ 1 + (PowerSeries.X : ℤ⟦X⟧) ^ (n + 1) := by
      simpa only [one_mul] using multipliable_one_add_X_pow (R := ℤ) (a := 1) (b := 1) one_ne_zero
    rw [PowerSeries.expand_tprod hm1]
    have hdvd : ∀ d, ∃ B, ∀ i, B ≤ i →
        PowerSeries.X ^ (d + 1) ∣ (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (3 * (i + 1))) - 1 := by
      have h := dvd_one_add_X_pow (R := ℤ) (a := 3) (b := 3) (by decide)
      simpa only [mul_add, mul_one] using h
    have hs := PowerSeries.tprod_eq_prod_range_tprod_mul_add (R := ℤ) (NeZero.ne 2)
      (g := fun n : ℕ ↦ 1 + (PowerSeries.X : ℤ⟦X⟧) ^ (3 * (n + 1))) hdvd
    have hexp :
        (∏' n : ℕ, PowerSeries.expand 3 (NeZero.ne 3) (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (n + 1))) =
          ∏' n : ℕ, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (3 * (n + 1))) := tprod_congr fun n ↦ by
      rw [map_add, map_one, map_pow, PowerSeries.expand_X, ← pow_mul]
    rw [hexp, hs, Finset.prod_range_succ, Finset.prod_range_one]
    refine congrArg₂ (· * ·) (tprod_congr fun k ↦ ?_) (tprod_congr fun k ↦ ?_)
    · rw [show 3 * (2 * k + 0 + 1) = 6 * k + 3 by omega]
    · rw [show 3 * (2 * k + 1 + 1) = 6 * k + 6 by omega]
  have heuler3 :
      PowerSeries.expand 3 (NeZero.ne 3) (∏' n : ℕ, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (n + 1))) *
          PowerSeries.expand 3 (NeZero.ne 3) (PowerSeries.pentagonalSeries ℤ) =
        ∏' k : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (6 * (k + 1))) := by
    rw [← map_mul, PowerSeries.tprod_one_add_succ_mul_pentagonalSeries,
      show PowerSeries.expand 3 (NeZero.ne 3) (PowerSeries.expand 2 (NeZero.ne 2)
        (PowerSeries.pentagonalSeries ℤ)) =
        PowerSeries.expand 6 (NeZero.ne 6) (PowerSeries.pentagonalSeries ℤ) by
        ext m; by_cases hm : 6 ∣ m
        · obtain ⟨q, rfl⟩ := hm
          rw [PowerSeries.coeff_expand_mul, show 6 * q = 3 * (2 * q) by omega,
            PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul]
        · rw [PowerSeries.coeff_expand_of_not_dvd 6 (NeZero.ne 6) _ hm]
          by_cases h3 : 3 ∣ m
          · obtain ⟨r, rfl⟩ := h3; rw [PowerSeries.coeff_expand_mul]
            exact PowerSeries.coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ fun ⟨q, hq⟩ ↦
              hm ⟨q, by omega⟩
          · exact PowerSeries.coeff_expand_of_not_dvd 3 (NeZero.ne 3) _ h3,
      PowerSeries.expand_pentagonalSeries_eq_tprod (NeZero.ne 6)]
  have ha0 : PowerSeries.constantCoeff (PowerSeries.X : ℤ⟦X⟧) = 0 := PowerSeries.constantCoeff_X
  have hb0 : PowerSeries.constantCoeff (PowerSeries.X ^ 5 : ℤ⟦X⟧) = 0 := by simp
  calc
    q2Series ℤ * PowerSeries.expand 3 (NeZero.ne 3) (PowerSeries.pentagonalSeries ℤ)
      = ((∏' k : ℕ, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (6 * k + 1))) *
            (∏' k : ℕ, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (6 * k + 5)))) *
          (((∏' k : ℕ, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (6 * k + 3))) *
            (∏' k : ℕ, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (6 * k + 6)))) *
            PowerSeries.expand 3 (NeZero.ne 3) (PowerSeries.pentagonalSeries ℤ)) := by
        rw [q2Series_eq_tprod ℤ]; ring
    _ = (∏' k : ℕ, (1 - ((PowerSeries.X : ℤ⟦X⟧) * PowerSeries.X ^ 5) ^ (k + 1))) *
          (∏' k : ℕ, (1 + (PowerSeries.X : ℤ⟦X⟧) *
            ((PowerSeries.X : ℤ⟦X⟧) * PowerSeries.X ^ 5) ^ k)) *
          (∏' k : ℕ, (1 + (PowerSeries.X ^ 5 : ℤ⟦X⟧) *
            ((PowerSeries.X : ℤ⟦X⟧) * PowerSeries.X ^ 5) ^ k)) := by
        rw [hmod2, heuler3, show (PowerSeries.X : ℤ⟦X⟧) * PowerSeries.X ^ 5 = PowerSeries.X ^ 6 by
          ring]
        have hp1 : (∏' k : ℕ, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (6 * k + 1))) =
            ∏' k : ℕ, (1 + (PowerSeries.X : ℤ⟦X⟧) * (PowerSeries.X ^ 6) ^ k) :=
          tprod_congr fun k ↦ by rw [← pow_mul, ← pow_succ']
        have hp5 : (∏' k : ℕ, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (6 * k + 5))) =
            ∏' k : ℕ, (1 + (PowerSeries.X ^ 5 : ℤ⟦X⟧) * (PowerSeries.X ^ 6) ^ k) :=
          tprod_congr fun k ↦ by rw [← pow_mul, ← pow_add, add_comm 5 (6 * k)]
        have hp6 : (∏' k : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (6 * (k + 1)))) =
            ∏' k : ℕ, (1 - (PowerSeries.X ^ 6 : ℤ⟦X⟧) ^ (k + 1)) :=
          tprod_congr fun k ↦ by rw [← pow_mul]
        rw [hp1, hp5, hp6]; ring
    _ = ∑' k : ℤ, QAnalogue.jacobiTerm (PowerSeries.X : ℤ⟦X⟧) (PowerSeries.X ^ 5) k :=
        PowerSeries.jacobi_triple_product ha0 hb0
    _ = octagonalIndicatorSeries ℤ := by
        rw [octagonalIndicatorSeries_eq_tsum ℤ]; exact tsum_congr fun k ↦ jacobiTerm_X_X_five k

/-- Generating-series identity relating $Q_2(n)$ to generalized octagonal numbers over any
commutative ring `R`:
`q2Series R * expand 3 (pentagonalSeries R) = octagonalIndicatorSeries R`. -/
theorem q2Series_mul_expand_three_pentagonalSeries (R : Type*) [CommRing R] :
    q2Series R * PowerSeries.expand 3 (NeZero.ne 3) (PowerSeries.pentagonalSeries R) =
      octagonalIndicatorSeries R := by
  have h := congrArg (PowerSeries.map (Int.castRingHom R))
    q2Series_mul_expand_three_pentagonalSeries_int
  rwa [map_mul, map_q2Series, map_expand_eq, map_pentagonalSeries,
    map_octagonalIndicatorSeries] at h

/-- Watson-type generating-series identity for $Q_2(n)$ (Theorem 8 (ii), analytic):
`q2Series R = expand 3 (partitionSeries R) * octagonalIndicatorSeries R`. -/
theorem q2Series_eq_expand_three_partitionSeries_mul_octagonal (R : Type*) [CommRing R] :
    q2Series R =
      PowerSeries.expand 3 (NeZero.ne 3) (Nat.Partition.partitionSeries R) *
        octagonalIndicatorSeries R := by
  have hinv : PowerSeries.expand 3 (NeZero.ne 3) (PowerSeries.pentagonalSeries R) *
      PowerSeries.expand 3 (NeZero.ne 3) (Nat.Partition.partitionSeries R) = 1 := by
    rw [← map_mul, Nat.Partition.pentagonalSeries_mul_partitionSeries, map_one]
  calc
    q2Series R = q2Series R *
        (PowerSeries.expand 3 (NeZero.ne 3) (PowerSeries.pentagonalSeries R) *
          PowerSeries.expand 3 (NeZero.ne 3) (Nat.Partition.partitionSeries R)) := by
        rw [hinv, mul_one]
    _ = (q2Series R * PowerSeries.expand 3 (NeZero.ne 3) (PowerSeries.pentagonalSeries R)) *
          PowerSeries.expand 3 (NeZero.ne 3) (Nat.Partition.partitionSeries R) :=
        (mul_assoc _ _ _).symm
    _ = _ := by rw [q2Series_mul_expand_three_pentagonalSeries, mul_comm]

private lemma coeff_expand_three_partitionSeries (m : ℕ) :
    (PowerSeries.expand 3 (NeZero.ne 3) (Nat.Partition.partitionSeries ℤ)).coeff m =
      (pDivThree (m : ℤ) : ℤ) := by
  by_cases hd : 3 ∣ m
  · obtain ⟨q, rfl⟩ := hd
    rw [PowerSeries.coeff_expand_mul, coeff_partitionSeries_eq, ← pInt_natCast q,
      ← pDivThree_three_mul (q : ℤ), Nat.cast_mul, Nat.cast_ofNat]
  · rw [PowerSeries.coeff_expand_of_not_dvd 3 (NeZero.ne 3) _ hd,
      pDivThree_of_not_dvd (fun h ↦ hd (by exact_mod_cast h)), Nat.cast_zero]

private lemma coeff_mul_octagonalIndicatorSeries {R : Type*} [CommRing R] (f : R⟦X⟧) (n : ℕ) :
    (f * octagonalIndicatorSeries R).coeff n =
      ∑ j ∈ Finset.Icc (-(n : ℤ)) n,
        Int.extendZero (fun m ↦ f.coeff m) ((n : ℤ) - ↑(j * (3 * j - 2)).toNat) := by
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  let c : ℤ → R := fun _ ↦ 1
  have hsum : HasSum (fun k : ℤ ↦ c k • (PowerSeries.X : R⟦X⟧) ^ (k * (3 * k - 2)).toNat)
      (octagonalIndicatorSeries R) :=
    (hasSum_octagonalIndicatorSeries R).congr_fun fun _ ↦ one_smul R _
  rw [← hsum.tsum_eq]
  simpa only [c, one_mul] using PowerSeries.coeff_mul_tsum_int_eq_sum_Icc f hsum.summable
    (n := n) (B := n) fun _ hk ↦ nat_lt_octagonal_of_lt_abs hk

/-- Analytic formula for $Q_2(n)$ in terms of $p((n - j(3j - 2))/3)$ over
`Finset.Icc (-n) n` (Theorem 8 (ii)). -/
theorem q2_eq_sum_Icc_pDivThree_analytic (n : ℕ) :
    q2 n = ∑ j ∈ Finset.Icc (-(n : ℤ)) n, pDivThree ((n : ℤ) - j * (3 * j - 2)) := by
  have hser := congrArg (PowerSeries.coeff n)
    (q2Series_eq_expand_three_partitionSeries_mul_octagonal ℤ)
  rw [coeff_q2Series, coeff_mul_octagonalIndicatorSeries] at hser
  have hz : (q2 n : ℤ) =
      ∑ j ∈ Finset.Icc (-(n : ℤ)) n, (pDivThree ((n : ℤ) - j * (3 * j - 2)) : ℤ) := by
    rw [hser]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hfun : (fun m : ℕ ↦
        (PowerSeries.expand 3 (NeZero.ne 3) (Nat.Partition.partitionSeries ℤ)).coeff m) =
        fun m : ℕ ↦ (pDivThree (m : ℤ) : ℤ) := funext coeff_expand_three_partitionSeries
    rw [hfun, ← pDivThree_eq_extendZero, Int.toNat_of_nonneg (nonneg_octagonal j)]
  exact_mod_cast hz

/-- Bilateral `finsum` form of Theorem 8 (ii) over $\mathbb{Z}$. -/
theorem q2_eq_finsum_pDivThree_analytic (n : ℕ) :
    q2 n = ∑ᶠ j : ℤ, pDivThree ((n : ℤ) - j * (3 * j - 2)) := by
  rw [q2_eq_sum_Icc_pDivThree_analytic n, ← Int.finsum_eq_sum_Icc_symm]
  intro j hj; have := nonneg_octagonal j; have := nat_lt_octagonal_of_lt_abs hj
  exact pDivThree_of_neg (by omega)

/-- Bilateral `tsum` form of Theorem 8 (ii) over $\mathbb{Z}$. -/
theorem q2_eq_tsum_pDivThree_analytic (n : ℕ) :
    q2 n = ∑' j : ℤ, pDivThree ((n : ℤ) - j * (3 * j - 2)) := by
  rw [tsum_eq_finsum (hasFiniteSupport_Icc n fun j hj ↦ by
    have := nonneg_octagonal j; have := nat_lt_octagonal_of_lt_abs hj
    exact pDivThree_of_neg (by omega))]
  exact q2_eq_finsum_pDivThree_analytic n

end OctagonalAnalytic

/-! ### 4. Even Minimal Excludant ($\mathrm{mex}_{2,2}$) Remark -/

section MexEvenRemark

private def evenSeq : ℕ → Multiset ℕ
  | 0 => 0
  | j + 1 => (2 * (j + 1)) ::ₘ evenSeq j

private lemma evenSeq_sum (j : ℕ) : (evenSeq j).sum = j * (j + 1) := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [evenSeq, Multiset.sum_cons, ih]; ring

private lemma evenSeq_bounds {j x : ℕ} (hx : x ∈ evenSeq j) : 0 < x ∧ x ≤ 2 * j := by
  induction j with
  | zero => simp [evenSeq] at hx
  | succ j ih =>
    simp only [evenSeq, Multiset.mem_cons] at hx
    rcases hx with rfl | hx <;> [omega; exact ⟨(ih hx).1, le_trans (ih hx).2 (by omega)⟩]

private lemma evenSeq_nodup (j : ℕ) : (evenSeq j).Nodup := by
  induction j with
  | zero => simp [evenSeq]
  | succ j ih =>
    simp only [evenSeq, Multiset.nodup_cons]
    exact ⟨fun h ↦ by have := (evenSeq_bounds h).2; omega, ih⟩

private lemma mem_evenSeq_iff {j x : ℕ} : x ∈ evenSeq j ↔ ∃ i, 0 < i ∧ i ≤ j ∧ x = 2 * i := by
  induction j with
  | zero =>
    simp only [evenSeq, Multiset.notMem_zero, false_iff, not_exists]; rintro i ⟨_, _, _⟩; omega
  | succ j ih =>
    simp only [evenSeq, Multiset.mem_cons, ih]
    refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨i, hi0, hij, rfl⟩)
      · exact ⟨j + 1, Nat.succ_pos j, le_rfl, rfl⟩
      · exact ⟨i, hi0, by omega, rfl⟩
    · rintro ⟨i, hi0, hij, rfl⟩
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨i, hi0, by omega, rfl⟩

private lemma evenSeq_le_parts_iff {n j : ℕ} (p : n.Partition) :
    evenSeq j ≤ p.parts ↔ 2 * j < mexEven p := by
  rw [Multiset.le_iff_subset (evenSeq_nodup j), two_mul_lt_mexEven_iff]
  exact ⟨fun h i hi0 hij ↦ h (mem_evenSeq_iff.mpr ⟨i, hi0, hij, rfl⟩),
    fun h x hx ↦ by obtain ⟨i, hi0, hij, rfl⟩ := mem_evenSeq_iff.mp hx; exact h i hi0 hij⟩

/-- Exact partition-shift bijection for $pm_{> 2j}(n)$:
$pm_{> 2j}(n) = p(n - j(j + 1))$. -/
theorem pmEvenGt_eq_pInt_sub (j n : ℕ) :
    pmEvenGt j n = pInt ((n : ℤ) - (j : ℤ) * ((j : ℤ) + 1)) := by
  rw [pmEvenGt_def]
  have hcast : ((j * (j + 1) : ℕ) : ℤ) = (j : ℤ) * ((j : ℤ) + 1) := by push_cast; rfl
  rw [← hcast]
  by_cases hle : j * (j + 1) ≤ n
  · rw [pInt_of_nonneg (by omega), partitionCount_def,
      show ((n : ℤ) - ((j * (j + 1) : ℕ) : ℤ)).toNat = n - j * (j + 1) by omega]
    refine Finset.card_bij
      (fun p hp ↦ Nat.Partition.ofSums (n - j * (j + 1)) (p.parts - evenSeq j) (by
        have hex := (evenSeq_le_parts_iff p).mpr (Finset.mem_filter.mp hp).2
        have hsum := congrArg Multiset.sum (Multiset.sub_add_cancel hex)
        rw [Multiset.sum_add, evenSeq_sum, p.parts_sum] at hsum; omega))
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro p₁ hp₁ p₂ hp₂ heq
      have hex₁ := (evenSeq_le_parts_iff p₁).mpr (Finset.mem_filter.mp hp₁).2
      have hex₂ := (evenSeq_le_parts_iff p₂).mpr (Finset.mem_filter.mp hp₂).2
      have hparts := congrArg (fun q : (n - j * (j + 1)).Partition ↦ q.parts + evenSeq j) heq
      simp only [Nat.Partition.ofSums_parts] at hparts
      have hf1 : (p₁.parts - evenSeq j).filter (· ≠ 0) = p₁.parts - evenSeq j :=
        Multiset.filter_eq_self.mpr fun x hx ↦
          (p₁.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self p₁.parts (evenSeq j)) hx)).ne'
      have hf2 : (p₂.parts - evenSeq j).filter (· ≠ 0) = p₂.parts - evenSeq j :=
        Multiset.filter_eq_self.mpr fun x hx ↦
          (p₂.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self p₂.parts (evenSeq j)) hx)).ne'
      rw [hf1, hf2, Multiset.sub_add_cancel hex₁, Multiset.sub_add_cancel hex₂] at hparts
      ext1; exact hparts
    · intro q _
      let p : n.Partition := Nat.Partition.ofSums n (q.parts + evenSeq j) (by
        rw [Multiset.sum_add, q.parts_sum, evenSeq_sum]; omega)
      have hp_parts : p.parts = q.parts + evenSeq j := by
        simp only [p, Nat.Partition.ofSums_parts, Multiset.filter_eq_self]
        intro x hx; rcases Multiset.mem_add.mp hx with hqx | hevx
        · exact (q.parts_pos hqx).ne'
        · exact (evenSeq_bounds hevx).1.ne'
      refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (evenSeq_le_parts_iff p).mp ?_⟩, ?_⟩
      · rw [hp_parts]; exact Multiset.le_add_left _ _
      · ext1; simp only [Nat.Partition.ofSums_parts, Multiset.filter_eq_self, hp_parts,
          Multiset.add_sub_cancel_right]
        exact fun x hx ↦ (q.parts_pos hx).ne'
  · rw [pInt_of_neg (by omega), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ hlt
    obtain ⟨r, hr⟩ := Multiset.le_iff_exists_add.mp ((evenSeq_le_parts_iff p).mpr hlt)
    have hsum := congrArg Multiset.sum hr
    rw [p.parts_sum, Multiset.sum_add, evenSeq_sum] at hsum; omega

/-- Step formula relating $pm_{2(j + 1)}(n)$ to $p(n - j(j + 1)) - p(n - (j + 1)(j + 2))$. -/
theorem pmEven_succ_eq_pInt_sub (j n : ℕ) :
    (pmEven (j + 1) n : ℤ) =
      (pInt ((n : ℤ) - (j : ℤ) * ((j : ℤ) + 1)) : ℤ) -
        (pInt ((n : ℤ) - ((j : ℤ) + 1) * ((j : ℤ) + 2)) : ℤ) := by
  have h1 := pmEvenGt_eq_add_succ j n
  have h2 := pmEvenGt_eq_pInt_sub j n
  have h3 := pmEvenGt_eq_pInt_sub (j + 1) n
  have hcast : ((j + 1 : ℕ) : ℤ) * (((j + 1 : ℕ) : ℤ) + 1) = ((j : ℤ) + 1) * ((j : ℤ) + 2) := by
    push_cast; ring
  rw [hcast] at h3; omega

private def mexWeight (j : ℕ) : ℤ :=
  if j % 3 = 0 then 1 else if j % 3 = 1 then -1 else 0

private lemma mexWeight_succ_sub (j : ℕ) : mexWeight (j + 1) - mexWeight j = rho ((j : ℤ) + 1) := by
  dsimp only [mexWeight]
  rcases (by omega : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2) with h | h | h
  · have hm1 : (j + 1) % 3 = 1 := by omega
    rw [rho_of_mod_three_eq_one (by omega : ((j : ℤ) + 1) % 3 = 1)]; simp [h, hm1]
  · have hm2 : (j + 1) % 3 = 2 := by omega
    rw [rho_of_mod_three_eq_two (by omega : ((j : ℤ) + 1) % 3 = 2)]; simp [h, hm2]
  · have hm0 : (j + 1) % 3 = 0 := by omega
    rw [rho_of_mod_three_eq_zero (by omega : ((j : ℤ) + 1) % 3 = 0)]; simp [h, hm0]

private lemma sum_range_mexWeight_mul_sub (a : ℕ → ℤ) (N : ℕ) :
    ∑ j ∈ Finset.range (N + 1), mexWeight j * (a j - a (j + 1)) =
      (∑ j ∈ Finset.range (N + 1), rho j * a j) - mexWeight N * a (N + 1) := by
  induction N with
  | zero => simp [mexWeight]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    conv_rhs => rw [Finset.sum_range_succ]
    have hstep := mexWeight_succ_sub N
    rw [Nat.cast_add, Nat.cast_one]
    linear_combination a (N + 1) * hstep

private lemma mexEven_div_two_sub_one_le {n : ℕ} (p : n.Partition) :
    mexEven p / 2 - 1 ≤ n := by
  obtain ⟨k, hk⟩ := mexEven_even p; have hpos := mexEven_pos p
  set j : ℕ := mexEven p / 2 - 1
  obtain ⟨r, hr⟩ := Multiset.le_iff_exists_add.mp ((evenSeq_le_parts_iff (j := j) p).mpr (by omega))
  have hsum := congrArg Multiset.sum hr
  rw [p.parts_sum, Multiset.sum_add, evenSeq_sum] at hsum
  have : j ≤ j * (j + 1) := Nat.le_mul_of_pos_right j (Nat.succ_pos j); omega

/-- Andrews--Newman $\mathrm{mex}_{2,2}$ interpretation of Theorem 8 (i):
$Q_2(n)$ equals the number of partitions of $n$ with $\mathrm{mex}_{2,2}(\lambda) \equiv 2
\pmod{6}$ minus the number with $\mathrm{mex}_{2,2}(\lambda) \equiv 4 \pmod{6}$. -/
theorem q2_eq_card_mexEven_mod_six (n : ℕ) :
    (q2 n : ℤ) =
      #(Finset.univ.filter fun p : n.Partition ↦ mexEven p % 6 = 2) -
        #(Finset.univ.filter fun p : n.Partition ↦ mexEven p % 6 = 4) := by
  let a : ℕ → ℤ := fun j ↦ (pInt ((n : ℤ) - (j : ℤ) * ((j : ℤ) + 1)) : ℤ)
  have han : a (n + 1) = 0 := by
    dsimp only [a]
    have hlt : (n : ℤ) - ((n + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) + 1) < 0 := by
      push_cast; nlinarith
    rw [pInt_of_neg hlt, Nat.cast_zero]
  have hsum_w :
      ∑ j ∈ Finset.range (n + 1), mexWeight j * (pmEven (j + 1) n : ℤ) = (q2 n : ℤ) := by
    have hs := sum_range_mexWeight_mul_sub a n
    simp_rw [han, mul_zero, sub_zero] at hs
    have hcongr :
        ∑ j ∈ Finset.range (n + 1), mexWeight j * (pmEven (j + 1) n : ℤ) =
          ∑ j ∈ Finset.range (n + 1), mexWeight j * (a j - a (j + 1)) :=
      Finset.sum_congr rfl fun j _ ↦ congrArg (mexWeight j * ·) (pmEven_succ_eq_pInt_sub j n)
    rw [hcongr, hs, ← q2_eq_sum_range_rho_mul_pInt n]
  have hfib :
      ∑ p : n.Partition, mexWeight (mexEven p / 2 - 1) =
        ∑ j ∈ Finset.range (n + 1), mexWeight j * (pmEven (j + 1) n : ℤ) := by
    have hf := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset n.Partition))
      (t := Finset.range (n + 1)) (g := fun p : n.Partition ↦ mexEven p / 2 - 1)
      (f := fun p ↦ mexWeight (mexEven p / 2 - 1))
      fun p _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (mexEven_div_two_sub_one_le p))
    rw [← hf]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hfilt : (Finset.univ.filter fun p : n.Partition ↦ mexEven p / 2 - 1 = j) =
        Finset.univ.filter fun p : n.Partition ↦ mexEven p = 2 * (j + 1) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      obtain ⟨k, hk⟩ := mexEven_even p; have := mexEven_pos p; omega
    rw [Finset.sum_congr rfl (fun p hp ↦ congrArg mexWeight (Finset.mem_filter.mp hp).2),
      Finset.sum_const, nsmul_eq_mul, hfilt, ← pmEven_def, mul_comm]
  have hw_eq : ∀ p : n.Partition, mexWeight (mexEven p / 2 - 1) =
      (if mexEven p % 6 = 2 then (1 : ℤ) else 0) - if mexEven p % 6 = 4 then 1 else 0 :=
    fun p ↦ by
      obtain ⟨k, hk⟩ := mexEven_even p; have := mexEven_pos p
      set j : ℕ := mexEven p / 2 - 1; rw [show mexEven p = 2 * (j + 1) by omega]
      dsimp only [mexWeight]
      rcases (by omega : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2) with h | h | h
      · have h2 : 2 * (j + 1) % 6 = 2 := by omega
        simp [h, h2]
      · have h4 : 2 * (j + 1) % 6 = 4 := by omega
        simp [h, h4]
      · have h0 : 2 * (j + 1) % 6 = 0 := by omega
        simp [h, h0]
  rw [← hsum_w, ← hfib]
  simp_rw [hw_eq, Finset.sum_sub_distrib, Finset.sum_boole]

/-- Concrete witness of the $\mathrm{mex}_{2,2}$ index-shift erratum at $j = 0, n = 2$:
$pm_0(2) = 0$ whereas $p(2) - p(0) = 1 = pm_2(2)$. -/
theorem mexEven_remark_counterexample_two :
    (pmEven 0 2 : ℤ) = 0 ∧ (pInt 2 : ℤ) - (pInt 0 : ℤ) = 1 ∧ (pmEven 1 2 : ℤ) = 1 := by
  have hp2 : partitionCount 2 = 2 := by
    have h := Nat.Partition.card_partition_eq_sum_pentagonal (n := 2) (by decide)
    simp only [Nat.cast_ofNat] at h
    have hpent : ∀ k : ℤ, 2 * (pentagonal k : ℤ) = k * (3 * k - 1) := two_mul_natCast_pentagonal
    have hpm2 : pentagonal (-2) = 7 := by have := hpent (-2); omega
    have hpm1 : pentagonal (-1) = 2 := by have := hpent (-1); omega
    have hp1 : pentagonal 1 = 1 := by have := hpent 1; omega
    have hp2' : pentagonal 2 = 5 := by have := hpent 2; omega
    have hfilt :
        (Finset.Icc (-2 : ℤ) 2).filter (fun k ↦ k ≠ 0 ∧ pentagonal k ≤ 2) = {-1, 1} := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hk1, hk2⟩, hne, hle⟩
        rcases (by omega : k = -2 ∨ k = -1 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl | rfl <;>
          [omega; exact Or.inl rfl; exact Or.inr rfl; omega]
      · rintro (rfl | rfl) <;> [exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩;
          exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩]
    rw [← partitionCount_def, hfilt, Finset.sum_pair (by decide), hpm1, hp1] at h
    have hs1 : ((-1 - 1 : ℤ).negOnePow : ℤ) = 1 := by decide
    have hs2 : ((1 - 1 : ℤ).negOnePow : ℤ) = 1 := by decide
    have hc0 : Fintype.card (2 - 2).Partition = 1 := partitionCount_zero
    have hc1 : Fintype.card (2 - 1).Partition = 1 := partitionCount_one
    rw [hs1, hs2, hc0, hc1] at h; omega
  have hsub : (pInt 2 : ℤ) - (pInt 0 : ℤ) = 1 := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, pInt_natCast, pInt_zero, hp2]
    decide
  exact ⟨by simp [pmEven_zero_left], hsub, by simpa using (pmEven_succ_eq_pInt_sub 0 2).trans hsub⟩

end MexEvenRemark

/-! ### 5. Modulo-$2$ and Modulo-$3$ Congruences and Theorem 10 -/

section CongruencesAndTh10

private def threePentTriIdx : ℤ → ℕ
  | Int.ofNat 0 => 0
  | Int.ofNat (m + 1) => 3 * m + 2
  | Int.negSucc m => 3 * (m + 1)

private lemma threePentTriIdx_oblong (n : ℤ) :
    ((threePentTriIdx n : ℤ) * ((threePentTriIdx n : ℤ) + 1)) = 3 * n * (3 * n - 1) := by
  have hp := two_mul_natCast_pentagonal n
  rw [show 3 * n * (3 * n - 1) = 6 * (pentagonal n : ℤ) by linarith]
  cases n with
  | ofNat k =>
    cases k with
    | zero => simp [threePentTriIdx, pentagonal_def]
    | succ m =>
      simp only [threePentTriIdx]
      have hk : (Int.ofNat (m + 1) : ℤ) = (m : ℤ) + 1 := rfl
      rw [show (6 : ℤ) * (pentagonal (Int.ofNat (m + 1)) : ℤ) =
          3 * (2 * (pentagonal (Int.ofNat (m + 1)) : ℤ)) by ring, hp, hk]
      push_cast; ring
  | negSucc m =>
    simp only [threePentTriIdx]
    have hk : (Int.negSucc m : ℤ) = -((m : ℤ) + 1) := by omega
    rw [show (6 : ℤ) * (pentagonal (Int.negSucc m) : ℤ) =
        3 * (2 * (pentagonal (Int.negSucc m) : ℤ)) by ring, hp, hk]
    push_cast; ring

private lemma threePentTriIdx_injective : Function.Injective threePentTriIdx := fun a b h ↦ by
  have h1 : (threePentTriIdx a : ℤ) * ((threePentTriIdx a : ℤ) + 1) =
      (threePentTriIdx b : ℤ) * ((threePentTriIdx b : ℤ) + 1) := by rw [h]
  rw [threePentTriIdx_oblong, threePentTriIdx_oblong] at h1; exact alphaArg_injective h1

private lemma threePentTriIdx_mod_three_ne_one (n : ℤ) : threePentTriIdx n % 3 ≠ 1 := by
  cases n with
  | ofNat k => cases k <;> simp [threePentTriIdx]
  | negSucc m => simp [threePentTriIdx]

private lemma exists_threePentTriIdx_of_mod_three_ne_one {k : ℕ} (hk : k % 3 ≠ 1) :
    ∃ n : ℤ, threePentTriIdx n = k := by
  rcases (by omega : k % 3 = 0 ∨ k % 3 = 2) with h0 | h2
  · rcases eq_or_ne k 0 with rfl | _
    · exact ⟨0, rfl⟩
    · exact ⟨Int.negSucc (k / 3 - 1), by simp only [threePentTriIdx]; omega⟩
  · exact ⟨Int.ofNat (k / 3 + 1), by simp only [threePentTriIdx]; omega⟩

/-- Congruence identity (Corollary of Theorem 8 (i), part (i)):
$\sum_{j = -n}^n p(n - 3j(3j - 1)) \equiv Q_2(n) \pmod{2}$. -/
theorem sum_Icc_pInt_mod_two_eq_q2 (n : ℕ) :
    (∑ j ∈ Finset.Icc (-(n : ℤ)) n, (pInt ((n : ℤ) - 3 * j * (3 * j - 1)) : ℤ)) % 2 =
      (q2 n : ℤ) % 2 := by
  let g : ℕ → ℤ := fun j ↦
    if j % 3 = 1 then 0 else (pInt ((n : ℤ) - (j : ℤ) * ((j : ℤ) + 1)) : ℤ)
  have hmod :
      (∑ j ∈ Finset.range (n + 1), rho j * (pInt ((n : ℤ) - (j : ℤ) * ((j : ℤ) + 1)) : ℤ)) % 2 =
        (∑ j ∈ Finset.range (n + 1), g j) % 2 := by
    have hdvd : (2 : ℤ) ∣
        (∑ j ∈ Finset.range (n + 1), rho j * (pInt ((n : ℤ) - (j : ℤ) * ((j : ℤ) + 1)) : ℤ)) -
          ∑ j ∈ Finset.range (n + 1), g j := by
      rw [← Finset.sum_sub_distrib]; refine Finset.dvd_sum fun j _ ↦ ?_; dsimp only [g]
      by_cases hj : (j : ℤ) % 3 = 1
      · rw [rho_of_mod_three_eq_one hj, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h), sub_zero]
        exact ⟨-(pInt ((n : ℤ) - (j : ℤ) * ((j : ℤ) + 1)) : ℤ), by ring⟩
      · rw [rho_def, ite_eq_right_iff.mpr fun h ↦ absurd h hj,
          ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), one_mul, sub_self]
        exact dvd_zero 2
    obtain ⟨q, hq⟩ := hdvd; omega
  have hpad : ∑ j ∈ Finset.range (n + 1), g j = ∑ j ∈ Finset.range (3 * n + 3), g j := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj ↦ ?_
    rw [Finset.mem_range, not_lt] at hj; dsimp only [g]
    rw [pInt_of_neg (by nlinarith), Nat.cast_zero, ite_self]
  have hreidx : ∑ j ∈ Finset.Icc (-(n : ℤ)) n, (pInt ((n : ℤ) - 3 * j * (3 * j - 1)) : ℤ) =
      ∑ j ∈ Finset.range (3 * n + 3), g j := by
    refine Finset.sum_of_injOn threePentTriIdx threePentTriIdx_injective.injOn ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_coe, Finset.mem_Icc, Finset.mem_range] at hj ⊢
      cases j with
      | ofNat m =>
        cases m with
        | zero => simp [threePentTriIdx]
        | succ k => simp only [threePentTriIdx, Int.ofNat_eq_natCast] at hj ⊢; omega
      | negSucc k => simp only [threePentTriIdx, Int.negSucc_eq] at hj ⊢; omega
    · intro k _ hnot
      by_cases hk1 : k % 3 = 1
      · simp [g, hk1]
      · obtain ⟨m, rfl⟩ := exists_threePentTriIdx_of_mod_three_ne_one hk1
        have hlt := nat_lt_pentagonal_of_lt_abs (lt_abs_of_notMem_Icc fun hm ↦ hnot ⟨m, hm, rfl⟩)
        have hp := two_mul_natCast_pentagonal m; dsimp only [g]
        rw [threePentTriIdx_oblong, pInt_of_neg (by linarith), Nat.cast_zero, ite_self]
    · intro j _; dsimp only [g]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (threePentTriIdx_mod_three_ne_one j),
        threePentTriIdx_oblong]
  rw [hreidx, ← hpad, ← hmod, ← q2_eq_sum_range_rho_mul_pInt n]

/-- Bilateral `finsum` form of the mod-$2$ congruence identity for $Q_2(n)$. -/
theorem finsum_pInt_mod_two_eq_q2 (n : ℕ) :
    (∑ᶠ j : ℤ, (pInt ((n : ℤ) - 3 * j * (3 * j - 1)) : ℤ)) % 2 = (q2 n : ℤ) % 2 := by
  rw [Int.finsum_eq_sum_Icc_symm (B := n) fun j hj ↦ ?_]
  · exact sum_Icc_pInt_mod_two_eq_q2 n
  · have := nat_lt_pentagonal_of_lt_abs hj; have := two_mul_natCast_pentagonal j
    rw [pInt_of_neg (by linarith), Nat.cast_zero]

/-- Bilateral `tsum` form of the mod-$2$ congruence identity for $Q_2(n)$. -/
theorem tsum_pInt_mod_two_eq_q2 (n : ℕ) :
    (∑' j : ℤ, (pInt ((n : ℤ) - 3 * j * (3 * j - 1)) : ℤ)) % 2 = (q2 n : ℤ) % 2 := by
  rw [tsum_eq_finsum (hasFiniteSupport_Icc n fun j hj ↦ by
    have := nat_lt_pentagonal_of_lt_abs hj; have := two_mul_natCast_pentagonal j
    rw [pInt_of_neg (by linarith), Nat.cast_zero])]
  exact finsum_pInt_mod_two_eq_q2 n

/-- Congruence identity (Corollary of Theorem 8 (i), part (ii)):
$\sum_{j = 0}^n p(n - j(j + 1)) \equiv Q_2(n) \pmod{3}$. -/
theorem sum_range_pInt_mod_three_eq_q2 (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), (pInt ((n : ℤ) - (j : ℤ) * ((j : ℤ) + 1)) : ℤ)) % 3 =
      (q2 n : ℤ) % 3 := by
  rw [q2_eq_sum_range_rho_mul_pInt n]
  have hdvd : (3 : ℤ) ∣
      (∑ j ∈ Finset.range (n + 1), rho j * (pInt ((n : ℤ) - (j : ℤ) * ((j : ℤ) + 1)) : ℤ)) -
        ∑ j ∈ Finset.range (n + 1), (pInt ((n : ℤ) - (j : ℤ) * ((j : ℤ) + 1)) : ℤ) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.dvd_sum fun j _ ↦ ?_
    have hmod := rho_emod_three j; obtain ⟨q, hq⟩ : (3 : ℤ) ∣ rho j - 1 := by omega
    exact ⟨q * (pInt ((n : ℤ) - (j : ℤ) * ((j : ℤ) + 1)) : ℤ), by
      linear_combination (pInt ((n : ℤ) - (j : ℤ) * ((j : ℤ) + 1)) : ℤ) * hq⟩
  obtain ⟨q, hq⟩ := hdvd; omega

/-- `finsum` form of the mod-$3$ congruence identity for $Q_2(n)$. -/
theorem finsum_pInt_mod_three_eq_q2 (n : ℕ) :
    (∑ᶠ j : ℕ, (pInt ((n : ℤ) - (j : ℤ) * ((j : ℤ) + 1)) : ℤ)) % 3 = (q2 n : ℤ) % 3 := by
  rw [Int.finsum_eq_sum_range (B := n + 1) fun j hj ↦ ?_]
  · exact sum_range_pInt_mod_three_eq_q2 n
  · rw [pInt_of_neg (by nlinarith), Nat.cast_zero]

/-- `tsum` form of the mod-$3$ congruence identity for $Q_2(n)$. -/
theorem tsum_pInt_mod_three_eq_q2 (n : ℕ) :
    (∑' j : ℕ, (pInt ((n : ℤ) - (j : ℤ) * ((j : ℤ) + 1)) : ℤ)) % 3 = (q2 n : ℤ) % 3 := by
  rw [tsum_eq_finsum (hasFiniteSupport_range (n + 1) fun j hj ↦ by
    rw [pInt_of_neg (by nlinarith), Nat.cast_zero])]
  exact finsum_pInt_mod_three_eq_q2 n

private lemma coeff_rhoOblongSeries_eq_gammaSeq (n : ℕ) :
    (rhoOblongSeries ℤ).coeff n = gammaSeq n := by
  by_cases hmem : ∃ k : ℕ, k * (k + 1) = n
  · obtain ⟨k, rfl⟩ := hmem; rw [coeff_rhoOblongSeries_oblong, Int.cast_id, gammaSeq_eval]
  · push Not at hmem
    rw [coeff_rhoOblongSeries_eq_zero ℤ hmem,
      gammaSeq_eq_zero_of_forall_ne fun k hk ↦ hmem k hk.symm]

/-- Pentagonal linear recurrence for $Q_2(n)$ as a `finsum` over $\mathbb{Z}$ (Theorem 10 (i)).
-/
theorem finsum_neg_one_pow_mul_q2Int (n : ℕ) :
    ∑ᶠ j : ℤ, j.negOnePow * (q2Int ((n : ℤ) - (pentagonal j : ℤ)) : ℤ) = gammaSeq n := by
  have hser := congrArg (PowerSeries.coeff n) (q2Series_mul_pentagonalSeries ℤ)
  rw [PowerSeries.coeff_mul_pentagonalSeries, coeff_rhoOblongSeries_eq_gammaSeq] at hser
  rw [← hser]; refine finsum_congr fun j ↦ ?_; rw [Units.smul_def, zsmul_eq_mul]; congr 1
  have hfun : (fun m : ℕ ↦ (q2Series ℤ).coeff m) = fun m ↦ (q2 m : ℤ) :=
    funext fun m ↦ coeff_q2Series ℤ m
  rw [hfun, ← Int.natCast_extendZero q2, q2Int_def]

/-- Pentagonal linear recurrence for $Q_2(n)$ over `Finset.Icc (-n) n` (Theorem 10 (i)). -/
theorem sum_Icc_neg_one_pow_mul_q2Int (n : ℕ) :
    ∑ j ∈ Finset.Icc (-(n : ℤ)) n, j.negOnePow * (q2Int ((n : ℤ) - (pentagonal j : ℤ)) : ℤ) =
      gammaSeq n := by
  rw [← finsum_neg_one_pow_mul_q2Int n, Int.finsum_eq_sum_Icc_symm]
  intro j hj
  rw [q2Int_of_neg (by have := nat_lt_pentagonal_of_lt_abs hj; omega), Nat.cast_zero, mul_zero]

/-- Pentagonal linear recurrence for $Q_2(n)$ as a `tsum` over $\mathbb{Z}$ (Theorem 10 (i)). -/
theorem tsum_neg_one_pow_mul_q2Int (n : ℕ) :
    ∑' j : ℤ, j.negOnePow * (q2Int ((n : ℤ) - (pentagonal j : ℤ)) : ℤ) = gammaSeq n := by
  rw [tsum_eq_finsum (hasFiniteSupport_Icc n fun j hj ↦ by
    rw [q2Int_of_neg (by have := nat_lt_pentagonal_of_lt_abs hj; omega), Nat.cast_zero, mul_zero])]
  exact finsum_neg_one_pow_mul_q2Int n

private lemma coeff_mul_expand_three_pentagonalSeries {R : Type*} [CommRing R] (f : R⟦X⟧)
    (n : ℕ) :
    (f * PowerSeries.expand 3 (NeZero.ne 3) (PowerSeries.pentagonalSeries R)).coeff n =
      ∑ j ∈ Finset.Icc (-(n : ℤ)) n, (j.negOnePow : R) *
        Int.extendZero (fun m ↦ f.coeff m) ((n : ℤ) - ↑(3 * pentagonal j)) := by
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  have hsum : HasSum (fun j : ℤ ↦ ((j.negOnePow : ℤ) : R) •
      (PowerSeries.X : R⟦X⟧) ^ (3 * pentagonal j))
      (PowerSeries.expand 3 (NeZero.ne 3) (PowerSeries.pentagonalSeries R)) := by
    refine (PowerSeries.hasSum_expand
      (PowerSeries.WithPiTopology.hasSum_pentagonalSeries R) 3 (NeZero.ne 3)).congr_fun
      fun j ↦ ?_
    rw [map_mul, map_intCast, map_pow, PowerSeries.expand_X, ← pow_mul, Algebra.smul_def,
      PowerSeries.algebraMap_eq, PowerSeries.C_eq_algebraMap, map_intCast]
  rw [← hsum.tsum_eq]
  exact PowerSeries.coeff_mul_tsum_int_eq_sum_Icc f hsum.summable (n := n) (B := n)
    fun _ hj ↦ by have := nat_lt_pentagonal_of_lt_abs hj; omega

/-- Generalized-octagonal recurrence for $Q_2(n)$ over `Finset.Icc (-n) n`
(Theorem 10 (ii), analytic). -/
theorem sum_Icc_neg_one_pow_three_pentagonal_mul_q2Int_analytic (n : ℕ) :
    ∑ j ∈ Finset.Icc (-(n : ℤ)) n,
        j.negOnePow * (q2Int ((n : ℤ) - 3 * (pentagonal j : ℤ)) : ℤ) =
      if IsGeneralizedOctagonal n then 1 else 0 := by
  have hser := congrArg (PowerSeries.coeff n) (q2Series_mul_expand_three_pentagonalSeries ℤ)
  rw [coeff_mul_expand_three_pentagonalSeries, coeff_octagonalIndicatorSeries] at hser
  rw [← hser]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Int.cast_id]; congr 1
  have hfun : (fun m : ℕ ↦ (q2Series ℤ).coeff m) = fun m ↦ (q2 m : ℤ) :=
    funext fun m ↦ coeff_q2Series ℤ m
  rw [hfun, ← Int.natCast_extendZero q2, q2Int_def]; push_cast; rfl

/-- Bilateral `finsum` form of Theorem 10 (ii) (analytic). -/
theorem finsum_neg_one_pow_three_pentagonal_mul_q2Int_analytic (n : ℕ) :
    ∑ᶠ j : ℤ, j.negOnePow * (q2Int ((n : ℤ) - 3 * (pentagonal j : ℤ)) : ℤ) =
      if IsGeneralizedOctagonal n then 1 else 0 := by
  rw [← sum_Icc_neg_one_pow_three_pentagonal_mul_q2Int_analytic n, Int.finsum_eq_sum_Icc_symm]
  intro j hj; have := nat_lt_pentagonal_of_lt_abs hj
  rw [q2Int_of_neg (by omega), Nat.cast_zero, mul_zero]

/-- Bilateral `tsum` form of Theorem 10 (ii) (analytic). -/
theorem tsum_neg_one_pow_three_pentagonal_mul_q2Int_analytic (n : ℕ) :
    ∑' j : ℤ, j.negOnePow * (q2Int ((n : ℤ) - 3 * (pentagonal j : ℤ)) : ℤ) =
      if IsGeneralizedOctagonal n then 1 else 0 := by
  rw [tsum_eq_finsum (hasFiniteSupport_Icc n fun j hj ↦ by
    have := nat_lt_pentagonal_of_lt_abs hj; rw [q2Int_of_neg (by omega), Nat.cast_zero, mul_zero])]
  exact finsum_neg_one_pow_three_pentagonal_mul_q2Int_analytic n

/-- Concrete non-vacuity checks for $Q_2(n)$ congruences and recurrences at $n = 2, 5, 14$:
$Q_2(14) = 5$, Theorem 10 (i) at $n = 2$ yields $\rho_1 = -2$, and Theorem 10 (ii) distinguishes
the octagonal number $5$ from $14$. -/
theorem q2_recurrences_concrete_witnesses :
    q2 14 = 5 ∧ IsGeneralizedOctagonal 5 ∧ ¬ IsGeneralizedOctagonal 14 ∧
      ∑ j ∈ Finset.Icc (-2 : ℤ) 2, j.negOnePow * (q2Int (2 - (pentagonal j : ℤ)) : ℤ) = -2 ∧
      ∑ j ∈ Finset.Icc (-5 : ℤ) 5,
        j.negOnePow * (q2Int (5 - 3 * (pentagonal j : ℤ)) : ℤ) = 1 ∧
      ∑ j ∈ Finset.Icc (-14 : ℤ) 14,
        j.negOnePow * (q2Int (14 - 3 * (pentagonal j : ℤ)) : ℤ) = 0 := by
  have h14 : q2 14 = 5 := q2_fourteen
  have h5o : IsGeneralizedOctagonal 5 := ⟨-1, by decide⟩
  have h14n : ¬ IsGeneralizedOctagonal 14 := by decide
  have ht1 : ∑ j ∈ Finset.Icc (-2 : ℤ) 2,
      j.negOnePow * (q2Int (2 - (pentagonal j : ℤ)) : ℤ) = -2 := by
    have h := sum_Icc_neg_one_pow_mul_q2Int 2
    rw [show (2 : ℕ) = 1 * (1 + 1) by decide, gammaSeq_eval, Nat.cast_one, rho_one] at h
    exact h
  have ht2_5 : ∑ j ∈ Finset.Icc (-5 : ℤ) 5,
      j.negOnePow * (q2Int (5 - 3 * (pentagonal j : ℤ)) : ℤ) = 1 := by
    simpa [h5o] using sum_Icc_neg_one_pow_three_pentagonal_mul_q2Int_analytic 5
  have ht2_14 : ∑ j ∈ Finset.Icc (-14 : ℤ) 14,
      j.negOnePow * (q2Int (14 - 3 * (pentagonal j : ℤ)) : ℤ) = 0 := by
    simpa [h14n] using sum_Icc_neg_one_pow_three_pentagonal_mul_q2Int_analytic 14
  exact ⟨h14, h5o, h14n, ht1, ht2_5, ht2_14⟩

end CongruencesAndTh10

end Papers.arxiv_2302_01253
