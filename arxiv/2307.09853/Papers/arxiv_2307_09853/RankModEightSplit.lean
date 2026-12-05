module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renrong Mao, Ernest X.W. Xia, "A proof of a
   conjecture of Mao on Beck's partition statistics modulo 8", arXiv:2307.09853,
   https://arxiv.org/abs/2307.09853, DOI: https://doi.org/10.1016/j.jmaa.2023.127837. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_09853/README.md.
-/

public import Papers.arxiv_2307_09853.RankBaileyDiff

/-!
# Modulo-4 Splitting of the `(2, 8)` Rank-Difference Generating Function (`\eqref{11201930}`)

Specializes Mao's Lemma 2.1 (`mao_nt_diff_genfun`) to `(b, k) = (2, 8)` and establishes the
modulo-4 splitting (`\eqref{11201930}`) via `n ↦ -n` bilateral symmetry and the partial-fraction
identity $4 / (1 - u^2)^2 = (2 - u)/(1 - u)^2 + (2 + u)/(1 + u)^2$.

## Main declarations

* `Papers.arxiv_2307_09853.finite_rankMod4_full`: cofinite order bound for bilateral rank-type
  terms with denominator `(1 + sgn * q^{4n})^2` (including `n = 0`), for arbitrary `a : ℤ`.
* `Papers.arxiv_2307_09853.rankMod4Family`,
  `Papers.arxiv_2307_09853.rankMod4PlusFullFamily`: bilateral `SummableFamily` objects for
  arbitrary `a : ℤ`.
* `Papers.arxiv_2307_09853.rankMod4Family_symm`: `n ↦ -n` symmetry `a ↔ 7 - a` for arbitrary
  `a : ℤ`.
* `Papers.arxiv_2307_09853.nt_2_8_diff_split_mod4`: the modulo-4 splitting `\eqref{11201930}`.

## Source correspondence

`main.tex`: `\eqref{11201930}` (lines 785–817).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_09853

open HahnSeries PowerSeries LaurentSeries
open scoped LaurentSeries PowerSeries

private lemma pentagonal_add_mul_ge_natAbs (a n : ℤ)
    (hn : (a.natAbs : ℤ) + 3 ≤ (n.natAbs : ℤ)) :
    (n.natAbs : ℤ) ≤ n * (3 * n + 1) / 2 + a * n := by
  set mAbs : ℕ := n.natAbs
  have h2 := two_mul_pentagonal_add n
  have ha_abs : -(a.natAbs : ℤ) ≤ a ∧ a ≤ (a.natAbs : ℤ) := by omega
  have hm_ge : (a.natAbs : ℤ) + 3 ≤ (mAbs : ℤ) := hn
  rcases lt_or_gt_of_ne (by omega : n ≠ 0) with hneg | hpos
  · have hnm : n = -(mAbs : ℤ) := by omega
    have hquad : (mAbs : ℤ) * (3 * (mAbs : ℤ) - 1) - 2 * a * (mAbs : ℤ) ≥
        2 * (mAbs : ℤ) := by nlinarith [ha_abs.2, hm_ge]
    have h2m : n * (3 * n + 1) + 2 * (a * n) =
        (mAbs : ℤ) * (3 * (mAbs : ℤ) - 1) - 2 * a * (mAbs : ℤ) := by rw [hnm]; ring
    linarith
  · have hnm : n = (mAbs : ℤ) := by omega
    have hquad : (mAbs : ℤ) * (3 * (mAbs : ℤ) + 1) + 2 * a * (mAbs : ℤ) ≥
        2 * (mAbs : ℤ) := by nlinarith [ha_abs.1, hm_ge]
    have h2m : n * (3 * n + 1) + 2 * (a * n) =
        (mAbs : ℤ) * (3 * (mAbs : ℤ) + 1) + 2 * a * (mAbs : ℤ) := by rw [hnm]; ring
    linarith

private lemma orderTop_one_sub_zpow_le_zero {K : Type*} [Field K] {q : K⸨X⸩}
    (hq : 0 < q.orderTop) (hq0 : q ≠ 0) {n : ℤ} (hn : n ≠ 0) :
    (1 - q ^ n).orderTop ≤ 0 := by
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -n)
    have hm1 : 1 ≤ m := by omega
    have hqm_ord : 0 < (q ^ m).orderTop :=
      (WithTop.coe_pos.mpr (by omega : (0 : ℤ) < m)).trans_le (orderTop_pow_ge_nat hq0 hq m)
    have hinv_ord : ((q ^ m)⁻¹).orderTop < 0 := by
      have hm_mul := congrArg HahnSeries.orderTop (mul_inv_cancel₀ (pow_ne_zero m hq0))
      rw [orderTop_mul, orderTop_one] at hm_mul
      cases h1 : (q ^ m).orderTop using WithTop.recTopCoe with
      | top => rw [h1] at hm_mul; simp at hm_mul
      | coe x =>
        cases h2 : ((q ^ m)⁻¹).orderTop using WithTop.recTopCoe with
        | top => rw [h2] at hm_mul; simp at hm_mul
        | coe y =>
          rw [h1, WithTop.coe_pos] at hqm_ord
          rw [h1, h2, ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_eq_coe] at hm_mul
          rw [WithTop.coe_lt_zero]; omega
    have hsub1_ord : (q ^ m - 1).orderTop = 0 := by
      rw [show q ^ m - 1 = -(1 - q ^ m) by ring, orderTop_neg]
      exact orderTop_one_sub_eq_zero hqm_ord
    have hq_eq : 1 - q ^ n = (q ^ m)⁻¹ * (q ^ m - 1) := by
      rw [show n = -(m : ℤ) by omega, zpow_neg, zpow_natCast]
      field_simp [pow_ne_zero m hq0]
    rw [hq_eq, orderTop_mul, hsub1_ord, add_zero]
    exact hinv_ord.le
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n)
    have hm1 : 1 ≤ m := by omega
    have hqm_ord : 0 < (q ^ m).orderTop :=
      (WithTop.coe_pos.mpr (by omega : (0 : ℤ) < m)).trans_le (orderTop_pow_ge_nat hq0 hq m)
    rw [hm, zpow_natCast, orderTop_one_sub_eq_zero hqm_ord]

/-- Cofinite order bound for bilateral rank-type terms with denominator `(1 + sgn * q^{4n})^2`
(including `n = 0`), for arbitrary `a : ℤ`. -/
theorem finite_rankMod4_full {K : Type*} [Field K] (sgn : K) (a : ℤ) {q : K⸨X⸩}
    (hq : 0 < q.orderTop) (D : ℤ) :
    {n : ℤ | ¬ (D : WithTop ℤ) ≤
      (((-1 : K⸨X⸩) ^ n) * q ^ (n * (3 * n + 1) / 2 + a * n) /
        (1 + HahnSeries.C sgn * q ^ ((4 : ℤ) * n)) ^ 2).orderTop}.Finite := by
  by_cases hq0 : q = 0
  · set M : ℕ := a.natAbs + 3
    refine (Finset.Icc (-(M : ℤ)) (M : ℤ)).finite_toSet.subset fun n hn ↦ ?_
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_Icc] at hn ⊢
    by_contra hnot
    have hna : (a.natAbs : ℤ) + 3 ≤ (n.natAbs : ℤ) := by omega
    have hexp := pentagonal_add_mul_ge_natAbs a n hna
    have hpow0 : q ^ (n * (3 * n + 1) / 2 + a * n) = 0 := by
      subst hq0; exact zero_zpow _ (by omega)
    simp [hpow0] at hn
  · by_cases hsgn : sgn = 0
    · subst hsgn
      simp only [map_zero, zero_mul, add_zero, one_pow, div_one]
      set B : ℕ := max (a.natAbs + 3) D.toNat
      refine (Finset.Icc (-(B : ℤ)) (B : ℤ)).finite_toSet.subset fun n hn ↦ ?_
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_Icc] at hn ⊢
      by_contra hnot
      have hna : B < n.natAbs := by omega
      have hexp := pentagonal_add_mul_ge_natAbs a n (by omega)
      apply hn
      rw [orderTop_mul, neg_one_zpow_orderTop_zero, zero_add]
      lift (n * (3 * n + 1) / 2 + a * n) to ℕ using (by omega) with e he
      rw [zpow_natCast]
      exact (WithTop.coe_le_coe.mpr (by omega : D ≤ (e : ℤ))).trans
        (orderTop_pow_ge_nat hq0 hq e)
    · have hfin := finite_bilateral_gen (-sgn) (neg_ne_zero.mpr hsgn) a 4 2 (by omega)
        (by omega) hq D
      simp only [Nat.cast_ofNat] at hfin
      refine (hfin.union (Set.finite_singleton (0 : ℤ))).subset fun n hn ↦ ?_
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff] at hn ⊢
      by_cases hn0 : n = 0
      · exact Or.inr hn0
      · left
        rw [ite_eq_right hn0]
        have h1qn : (1 - q ^ n).orderTop ≤ 0 := orderTop_one_sub_zpow_le_zero hq hq0 hn0
        have hrel : ((-1 : K⸨X⸩) ^ n) * q ^ (n * (3 * n + 1) / 2 + a * n) * (1 - q ^ n) /
              (1 - HahnSeries.C (-sgn) * q ^ ((4 : ℤ) * n)) ^ 2 =
            (((-1 : K⸨X⸩) ^ n) * q ^ (n * (3 * n + 1) / 2 + a * n) /
              (1 + HahnSeries.C sgn * q ^ ((4 : ℤ) * n)) ^ 2) * (1 - q ^ n) := by
          rw [map_neg]; ring
        by_contra hnot
        have hn_fin : (D : WithTop ℤ) ≤ (((-1 : K⸨X⸩) ^ n) * q ^ (n * (3 * n + 1) / 2 + a * n) *
            (1 - q ^ n) / (1 - HahnSeries.C (-sgn) * q ^ ((4 : ℤ) * n)) ^ 2).orderTop := hnot
        apply hn
        rw [hrel, orderTop_mul] at hn_fin
        cases h1 : (((-1 : K⸨X⸩) ^ n) * q ^ (n * (3 * n + 1) / 2 + a * n) /
            (1 + HahnSeries.C sgn * q ^ ((4 : ℤ) * n)) ^ 2).orderTop using
            WithTop.recTopCoe with
        | top => exact le_top
        | coe x =>
          cases h2 : (1 - q ^ n).orderTop using WithTop.recTopCoe with
          | top => rw [h2] at h1qn; exact absurd h1qn (by simp)
          | coe y =>
            rw [h1, h2, ← WithTop.coe_add, WithTop.coe_le_coe] at hn_fin
            rw [h2, WithTop.coe_le_zero] at h1qn
            rw [WithTop.coe_le_coe]; omega

/-- Bilateral rank-type family indexed by `ℤ` with denominator `(1 + sgn * q^{4n})^2` and `0` at
`n = 0`, guarded by `0 < q.orderTop` for arbitrary `a : ℤ`. -/
noncomputable def rankMod4Family {K : Type*} [Field K] (sgn : K) (a : ℤ) (q : K⸨X⸩) :
    HahnSeries.SummableFamily ℤ K ℤ := by
  classical
  exact if hq : 0 < q.orderTop then
    summableFamilyOfOrderTopFinite
      (fun n ↦ if n = 0 then 0
        else ((-1 : K⸨X⸩) ^ n) * q ^ (n * (3 * n + 1) / 2 + a * n) /
          (1 + HahnSeries.C sgn * q ^ ((4 : ℤ) * n)) ^ 2)
      (fun D ↦ ((finite_rankMod4_full sgn a hq D).subset fun n hn ↦ by
        simp only [Set.mem_ofPred_eq] at hn ⊢
        by_cases hn0 : n = 0
        · exfalso; apply hn; simp [hn0]
        · rwa [ite_eq_right hn0] at hn))
  else 0

@[simp, grind =]
theorem rankMod4Family_apply {K : Type*} [Field K] (sgn : K) (a : ℤ) {q : K⸨X⸩}
    (hq : 0 < q.orderTop) (n : ℤ) :
    rankMod4Family sgn a q n =
      if n = 0 then 0
      else ((-1 : K⸨X⸩) ^ n) * q ^ (n * (3 * n + 1) / 2 + a * n) /
        (1 + HahnSeries.C sgn * q ^ ((4 : ℤ) * n)) ^ 2 := by
  classical
  have h1 : rankMod4Family sgn a q = _ := dite_eq_left hq
  rw [h1, summableFamilyOfOrderTopFinite_apply]

/-- Full bilateral family indexed by `ℤ` (including `n = 0`) with denominator `(1 + q^{4n})^2`,
guarded by `0 < q.orderTop` for arbitrary `a : ℤ`. -/
noncomputable def rankMod4PlusFullFamily {K : Type*} [Field K] (a : ℤ) (q : K⸨X⸩) :
    HahnSeries.SummableFamily ℤ K ℤ := by
  classical
  exact if hq : 0 < q.orderTop then
    summableFamilyOfOrderTopFinite
      (fun n ↦ ((-1 : K⸨X⸩) ^ n) * q ^ (n * (3 * n + 1) / 2 + a * n) /
        (1 + q ^ ((4 : ℤ) * n)) ^ 2)
      (by
        have hfin := finite_rankMod4_full (1 : K) a hq
        simpa only [map_one, one_mul] using hfin)
  else 0

@[simp, grind =]
theorem rankMod4PlusFullFamily_apply {K : Type*} [Field K] (a : ℤ) {q : K⸨X⸩}
    (hq : 0 < q.orderTop) (n : ℤ) :
    rankMod4PlusFullFamily a q n =
      ((-1 : K⸨X⸩) ^ n) * q ^ (n * (3 * n + 1) / 2 + a * n) /
        (1 + q ^ ((4 : ℤ) * n)) ^ 2 := by
  classical
  have h1 : rankMod4PlusFullFamily a q = _ := dite_eq_left hq
  rw [h1, summableFamilyOfOrderTopFinite_apply]

/-- Bilateral `n ↦ -n` symmetry for `rankMod4Family`: shifting `a ↔ 7 - a` preserves the sum for
arbitrary `a : ℤ`. -/
theorem rankMod4Family_symm {K : Type*} [Field K] (sgn : K) (a : ℤ) {q : K⸨X⸩}
    (hq : 0 < q.orderTop) (hq0 : q ≠ 0) (hsgn : sgn ^ 2 = 1) :
    (rankMod4Family sgn a q).hsum = (rankMod4Family sgn (7 - a) q).hsum := by
  have heq : rankMod4Family sgn a q =
      HahnSeries.SummableFamily.Equiv (Equiv.neg ℤ) (rankMod4Family sgn (7 - a) q) := by
    ext n d
    congr 1
    rw [HahnSeries.SummableFamily.Equiv_toFun]
    change rankMod4Family sgn a q n = rankMod4Family sgn (7 - a) q (-n)
    rw [rankMod4Family_apply sgn a hq n, rankMod4Family_apply sgn (7 - a) hq (-n)]
    by_cases hn0 : n = 0
    · simp [hn0]
    · rw [ite_eq_right hn0, ite_eq_right (neg_ne_zero.mpr hn0), neg_one_zpow_neg, pentagonal_neg]
      have hexp : n * (3 * n + 1) / 2 - n + (7 - a) * -n =
          n * (3 * n + 1) / 2 + a * n - 8 * n := by ring
      rw [hexp, zpow_sub₀ hq0]
      have hden : 1 + HahnSeries.C sgn * q ^ ((4 : ℤ) * -n) =
          (q ^ ((4 : ℤ) * n))⁻¹ * (q ^ ((4 : ℤ) * n) + HahnSeries.C sgn) := by
        rw [show (4 : ℤ) * -n = -((4 : ℤ) * n) by ring, zpow_neg]
        field_simp [zpow_ne_zero _ hq0]
      have hden_C : (HahnSeries.C sgn : K⸨X⸩) ^ 2 = 1 := by rw [← map_pow, hsgn, map_one]
      have hden_sq : (q ^ ((4 : ℤ) * n) + HahnSeries.C sgn) ^ 2 =
          (1 + HahnSeries.C sgn * q ^ ((4 : ℤ) * n)) ^ 2 := by
        calc (q ^ ((4 : ℤ) * n) + HahnSeries.C sgn) ^ 2
            = (q ^ ((4 : ℤ) * n)) ^ 2 + 2 * HahnSeries.C sgn * q ^ ((4 : ℤ) * n) +
                (HahnSeries.C sgn) ^ 2 := by ring
          _ = 1 + 2 * HahnSeries.C sgn * q ^ ((4 : ℤ) * n) +
                (HahnSeries.C sgn) ^ 2 * (q ^ ((4 : ℤ) * n)) ^ 2 := by
              rw [hden_C, one_mul]; ring
          _ = (1 + HahnSeries.C sgn * q ^ ((4 : ℤ) * n)) ^ 2 := by ring
      rw [hden, mul_pow, inv_pow, ← zpow_natCast (q ^ ((4 : ℤ) * n)) 2, ← zpow_mul,
        show ((4 : ℤ) * n) * (2 : ℕ) = 8 * n by push_cast; ring, hden_sq]
      field_simp [zpow_ne_zero _ hq0]
  rw [heq, HahnSeries.SummableFamily.hsum_equiv]

private lemma single_one_zpow_rat (n : ℤ) :
    (HahnSeries.single (1 : ℤ) (1 : ℚ)) ^ n = HahnSeries.single n (1 : ℚ) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ i ih => rw [zpow_add_one₀ (by simp), ih, HahnSeries.single_mul_single, one_mul]
  | pred i ih =>
    rw [zpow_sub_one₀ (by simp), ih, HahnSeries.inv_single, inv_one,
      HahnSeries.single_mul_single, one_mul]; rfl

private lemma single_one_sub_zpow_ne_zero {m : ℤ} (hm : m ≠ 0) :
    (1 : ℚ⸨X⸩) - (HahnSeries.single 1 (1 : ℚ)) ^ m ≠ 0 := fun h ↦ by
  have hc := congrArg (fun f : ℚ⸨X⸩ ↦ f.coeff 0) h
  rw [HahnSeries.coeff_sub, single_one_zpow_rat m, HahnSeries.coeff_single_of_ne hm.symm] at hc
  simp at hc

private lemma single_one_add_zpow_ne_zero {m : ℤ} (hm : m ≠ 0) :
    (1 : ℚ⸨X⸩) + (HahnSeries.single 1 (1 : ℚ)) ^ m ≠ 0 := fun h ↦ by
  have hc := congrArg (fun f : ℚ⸨X⸩ ↦ f.coeff 0) h
  rw [HahnSeries.coeff_add, single_one_zpow_rat m, HahnSeries.coeff_single_of_ne hm.symm] at hc
  simp at hc

/-- **Modulo-4 splitting for `(b, k) = (2, 8)` with `n ≠ 0` on both sums**: intermediate step of
`\eqref{11201930}` before restoring the vanishing `n = 0` contribution on `(1 + q^{4n})^2`. -/
theorem nt_2_8_diff_split_mod4_nonzero :
    let q : ℚ⸨X⸩ := HahnSeries.single 1 (1 : ℚ)
    ((ntDiffSeries ℚ 2 8 : ℚ⟦X⟧) : ℚ⸨X⸩) =
      (1 / (2 * jSeries 1 q)) *
        ((9 : ℚ⸨X⸩) * (rankMod4Family (-1) 1 q).hsum -
         (9 : ℚ⸨X⸩) * (rankMod4Family (-1) 2 q).hsum +
         (3 : ℚ⸨X⸩) * (rankMod4Family (-1) 9 q).hsum -
         (3 : ℚ⸨X⸩) * (rankMod4Family (-1) 10 q).hsum) +
      (1 / (2 * jSeries 1 q)) *
        ((7 : ℚ⸨X⸩) * (rankMod4Family 1 1 q).hsum -
         (7 : ℚ⸨X⸩) * (rankMod4Family 1 2 q).hsum -
         (3 : ℚ⸨X⸩) * (rankMod4Family 1 9 q).hsum +
         (3 : ℚ⸨X⸩) * (rankMod4Family 1 10 q).hsum) := by
  intro q
  have hq : 0 < q.orderTop := by simp [q]
  have hq0 : q ≠ 0 := by simp [q]
  have hj_ne : jSeries 1 q ≠ 0 := jSeries_ne_zero one_pos hq
  have hgen := mao_nt_diff_genfun (b := 2) (k := 8) (by omega) (by omega)
  dsimp only at hgen
  change ((ntDiffSeries ℚ 2 8 : ℚ⟦X⟧) : ℚ⸨X⸩) =
    ((8 : ℚ⸨X⸩) / jSeries 1 q) * (rankTermSqFamily 2 8 q).hsum -
      ((6 : ℚ⸨X⸩) / jSeries 1 q) * (rankTermLinFamily 2 8 q).hsum at hgen
  let F9 : HahnSeries.SummableFamily ℤ ℚ ℤ :=
    summableFamilyOfOrderTopFinite
      (fun n ↦ if n = 0 then 0
        else ((-1 : ℚ⸨X⸩) ^ n) * q ^ (n * (3 * n + 1) / 2 + 9 * n) * (1 - q ^ n) /
          (1 - q ^ ((8 : ℤ) * n)) ^ 2)
      (by
        have hfin := finite_bilateral_gen (1 : ℚ) one_ne_zero 9 8 2 (by omega) (by omega) hq
        simpa only [map_one, one_mul, Nat.cast_ofNat] using hfin)
  let F5 : HahnSeries.SummableFamily ℤ ℚ ℤ :=
    summableFamilyOfOrderTopFinite
      (fun n ↦ if n = 0 then 0
        else ((-1 : ℚ⸨X⸩) ^ n) * q ^ (n * (3 * n + 1) / 2 + 5 * n) * (1 - q ^ n) /
          (1 - q ^ ((8 : ℤ) * n)) ^ 2)
      (by
        have hfin := finite_bilateral_gen (1 : ℚ) one_ne_zero 5 8 2 (by omega) (by omega) hq
        simpa only [map_one, one_mul, Nat.cast_ofNat] using hfin)
  have hF_sum : F9.hsum + F5.hsum = 0 := by
    have heq : F5 + HahnSeries.SummableFamily.Equiv (Equiv.neg ℤ) F9 = 0 := by
      ext n d
      congr 1
      rw [HahnSeries.SummableFamily.add_apply, HahnSeries.SummableFamily.Equiv_toFun]
      change F5 n + F9 (-n) = (0 : ℚ⸨X⸩)
      dsimp only [F5, F9]
      rw [summableFamilyOfOrderTopFinite_apply, summableFamilyOfOrderTopFinite_apply]
      by_cases hn0 : n = 0
      · simp [hn0]
      · have hqn0 : q ^ n ≠ 0 := zpow_ne_zero n hq0
        have hq8n0 : q ^ ((8 : ℤ) * n) ≠ 0 := zpow_ne_zero ((8 : ℤ) * n) hq0
        have h1q8n : 1 - q ^ ((8 : ℤ) * n) ≠ 0 :=
          single_one_sub_zpow_ne_zero (mul_ne_zero (by omega) hn0)
        rw [ite_eq_right hn0, ite_eq_right (neg_ne_zero.mpr hn0), neg_one_zpow_neg, pentagonal_neg]
        have hexp : n * (3 * n + 1) / 2 - n + 9 * -n =
            n * (3 * n + 1) / 2 + 5 * n - 15 * n := by ring
        have h1n : 1 - q ^ (-n) = -(q ^ n)⁻¹ * (1 - q ^ n) := by
          rw [zpow_neg]; field_simp [hqn0]; ring
        have h8n : (1 - q ^ ((8 : ℤ) * -n)) ^ 2 =
            ((q ^ ((8 : ℤ) * n)) ^ 2)⁻¹ * (1 - q ^ ((8 : ℤ) * n)) ^ 2 := by
          rw [show (8 : ℤ) * -n = -((8 : ℤ) * n) by ring, zpow_neg]
          field_simp [hq8n0]; ring
        have hqpow : q ^ (n * (3 * n + 1) / 2 + 5 * n - 15 * n) * (q ^ n)⁻¹ *
            ((q ^ ((8 : ℤ) * n)) ^ 2) = q ^ (n * (3 * n + 1) / 2 + 5 * n) := by
          rw [zpow_sub₀ hq0, ← zpow_natCast (q ^ ((8 : ℤ) * n)) 2, ← zpow_mul,
            show ((8 : ℤ) * n) * (2 : ℕ) = 16 * n by push_cast; ring,
            show (15 : ℤ) * n = 16 * n - n by ring, zpow_sub₀ hq0]
          field_simp [hqn0, zpow_ne_zero (16 * n) hq0]
        rw [hexp, h1n, h8n]
        have hcalc : (-1 : ℚ⸨X⸩) ^ n * q ^ (n * (3 * n + 1) / 2 + 5 * n - 15 * n) *
              (-(q ^ n)⁻¹ * (1 - q ^ n)) /
              (((q ^ ((8 : ℤ) * n)) ^ 2)⁻¹ * (1 - q ^ ((8 : ℤ) * n)) ^ 2) =
            -((-1 : ℚ⸨X⸩) ^ n *
              (q ^ (n * (3 * n + 1) / 2 + 5 * n - 15 * n) * (q ^ n)⁻¹ *
                ((q ^ ((8 : ℤ) * n)) ^ 2)) *
              (1 - q ^ n) / (1 - q ^ ((8 : ℤ) * n)) ^ 2) := by
          field_simp [hqn0, hq8n0, h1q8n]
        rw [hcalc, hqpow]; ring
    have h0 := congrArg HahnSeries.SummableFamily.hsum heq
    rw [HahnSeries.SummableFamily.hsum_add, HahnSeries.SummableFamily.hsum_equiv,
      HahnSeries.SummableFamily.hsum_zero, add_comm] at h0
    exact h0
  let S_pre : HahnSeries.SummableFamily ℤ ℚ ℤ :=
    (1 / (2 : ℚ⸨X⸩)) •
      (((2 : ℚ⸨X⸩) • rankMod4Family (-1) 1 q - (2 : ℚ⸨X⸩) • rankMod4Family (-1) 2 q -
        (7 : ℚ⸨X⸩) • rankMod4Family (-1) 5 q + (7 : ℚ⸨X⸩) • rankMod4Family (-1) 6 q +
        (3 : ℚ⸨X⸩) • rankMod4Family (-1) 9 q - (3 : ℚ⸨X⸩) • rankMod4Family (-1) 10 q) +
       ((2 : ℚ⸨X⸩) • rankMod4Family 1 1 q - (2 : ℚ⸨X⸩) • rankMod4Family 1 2 q -
        (5 : ℚ⸨X⸩) • rankMod4Family 1 5 q + (5 : ℚ⸨X⸩) • rankMod4Family 1 6 q -
        (3 : ℚ⸨X⸩) • rankMod4Family 1 9 q + (3 : ℚ⸨X⸩) • rankMod4Family 1 10 q))
  have hLR : ((8 : ℚ⸨X⸩) • rankTermSqFamily 2 8 q - (6 : ℚ⸨X⸩) • rankTermLinFamily 2 8 q) -
      S_pre = (6 : ℚ⸨X⸩) • (F9 + F5) := by
    ext n d
    congr 1
    simp only [S_pre, F9, F5, HahnSeries.SummableFamily.sub_apply,
      HahnSeries.SummableFamily.add_apply, HahnSeries.SummableFamily.smul_apply,
      HahnSeries.of_symm_smul_of_eq_mul, summableFamilyOfOrderTopFinite_apply]
    by_cases hn0 : n = 0
    · simp [hn0, rankTermSqFamily_apply (b := 2) (k := 8) hq (by decide) (by decide),
        rankTermLinFamily_apply (b := 2) (k := 8) hq (by decide) (by decide),
        rankMod4Family_apply _ _ hq]
    · simp only [rankTermSqFamily_apply (b := 2) (k := 8) hq (by decide) (by decide) n,
        rankTermLinFamily_apply (b := 2) (k := 8) hq (by decide) (by decide) n,
        rankMod4Family_apply _ _ hq n, ite_eq_right hn0, Nat.cast_ofNat]
      have h1q4n_sub : 1 + HahnSeries.C (-1 : ℚ) * q ^ ((4 : ℤ) * n) = 1 - q ^ ((4 : ℤ) * n) := by
        rw [map_neg, map_one]; ring
      have h1q4n_add : 1 + HahnSeries.C (1 : ℚ) * q ^ ((4 : ℤ) * n) = 1 + q ^ ((4 : ℤ) * n) := by
        rw [map_one, one_mul]
      have h4n0 : (4 : ℤ) * n ≠ 0 := mul_ne_zero (by omega) hn0
      have h8n0 : (8 : ℤ) * n ≠ 0 := mul_ne_zero (by omega) hn0
      have hsub_ne : 1 - q ^ ((4 : ℤ) * n) ≠ 0 := single_one_sub_zpow_ne_zero h4n0
      have hadd_ne : 1 + q ^ ((4 : ℤ) * n) ≠ 0 := single_one_add_zpow_ne_zero h4n0
      have h8_ne : 1 - q ^ ((8 : ℤ) * n) ≠ 0 := single_one_sub_zpow_ne_zero h8n0
      have hv0 : q ^ n ≠ 0 := zpow_ne_zero n hq0
      have hsq_u : q ^ ((8 : ℤ) * n) = (q ^ ((4 : ℤ) * n)) ^ 2 := by
        rw [← zpow_natCast (q ^ ((4 : ℤ) * n)) 2, ← zpow_mul]; congr 1; push_cast; ring
      have h8u_ne : 1 - (q ^ ((4 : ℤ) * n)) ^ 2 ≠ 0 := by rw [← hsq_u]; exact h8_ne
      have h2_ne : (2 : ℚ⸨X⸩) ≠ 0 := by
        rw [← map_ofNat (HahnSeries.C : ℚ →+* ℚ⸨X⸩)]
        exact HahnSeries.C_ne_zero (by norm_num)
      have hpow_4 : (q ^ n) ^ (4 : ℤ) = q ^ ((4 : ℤ) * n) := by rw [← zpow_mul, mul_comm]
      have hpow_8 : (q ^ n) ^ (8 : ℤ) = (q ^ ((4 : ℤ) * n)) ^ 2 := by
        rw [← hsq_u, ← zpow_mul, mul_comm]
      have hexp_rw : ∀ a : ℤ, q ^ (n * (3 * n + 1) / 2 + a * n) =
          q ^ (n * (3 * n + 1) / 2) * (q ^ n) ^ a := fun a ↦ by
        rw [zpow_add₀ hq0, ← zpow_mul, mul_comm n a]
      have h21 : ((2 : ℤ) - 1) = 1 := by norm_num
      rw [h1q4n_sub, h1q4n_add, h21]
      simp only [hexp_rw]
      have hq1 : (q ^ n) ^ (1 : ℤ) = q ^ n := zpow_one _
      have hq2 : (q ^ n) ^ (2 : ℤ) = q ^ n * q ^ n := by
        rw [show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast, sq]
      have hq5 : (q ^ n) ^ (5 : ℤ) = q ^ n * q ^ ((4 : ℤ) * n) := by
        rw [show (5 : ℤ) = 1 + 4 by norm_num, zpow_add₀ hv0, zpow_one, hpow_4]
      have hq6 : (q ^ n) ^ (6 : ℤ) = (q ^ n * q ^ n) * q ^ ((4 : ℤ) * n) := by
        rw [show (6 : ℤ) = 2 + 4 by norm_num, zpow_add₀ hv0, hq2, hpow_4]
      have hq9 : (q ^ n) ^ (9 : ℤ) = q ^ n * (q ^ ((4 : ℤ) * n)) ^ 2 := by
        rw [show (9 : ℤ) = 1 + 8 by norm_num, zpow_add₀ hv0, zpow_one, hpow_8]
      have hq10 : (q ^ n) ^ (10 : ℤ) = (q ^ n * q ^ n) * (q ^ ((4 : ℤ) * n)) ^ 2 := by
        rw [show (10 : ℤ) = 2 + 8 by norm_num, zpow_add₀ hv0, hq2, hpow_8]
      rw [hq1, hq2, hq5, hq6, hq9, hq10, hsq_u]
      field_simp [h2_ne, hsub_ne, hadd_ne, h8u_ne]
      ring
  have hL_eq_R : (8 : ℚ⸨X⸩) * (rankTermSqFamily 2 8 q).hsum -
      (6 : ℚ⸨X⸩) * (rankTermLinFamily 2 8 q).hsum = S_pre.hsum := by
    have hdiff := congrArg HahnSeries.SummableFamily.hsum hLR
    simp only [HahnSeries.SummableFamily.hsum_sub, HahnSeries.SummableFamily.hsum_smul,
      HahnSeries.SummableFamily.hsum_add, hF_sum, mul_zero] at hdiff
    exact sub_eq_zero.mp hdiff
  have hS_pre_eq : S_pre.hsum =
      (1 / (2 : ℚ⸨X⸩)) *
        (((9 : ℚ⸨X⸩) * (rankMod4Family (-1) 1 q).hsum -
          (9 : ℚ⸨X⸩) * (rankMod4Family (-1) 2 q).hsum +
          (3 : ℚ⸨X⸩) * (rankMod4Family (-1) 9 q).hsum -
          (3 : ℚ⸨X⸩) * (rankMod4Family (-1) 10 q).hsum) +
         ((7 : ℚ⸨X⸩) * (rankMod4Family 1 1 q).hsum -
          (7 : ℚ⸨X⸩) * (rankMod4Family 1 2 q).hsum -
          (3 : ℚ⸨X⸩) * (rankMod4Family 1 9 q).hsum +
          (3 : ℚ⸨X⸩) * (rankMod4Family 1 10 q).hsum)) := by
    dsimp only [S_pre]
    simp only [HahnSeries.SummableFamily.hsum_smul, HahnSeries.SummableFamily.hsum_add,
      HahnSeries.SummableFamily.hsum_sub]
    have hm5 : (rankMod4Family (-1 : ℚ) 5 q).hsum = (rankMod4Family (-1 : ℚ) 2 q).hsum :=
      rankMod4Family_symm (-1) 5 hq hq0 (by norm_num)
    have hm6 : (rankMod4Family (-1 : ℚ) 6 q).hsum = (rankMod4Family (-1 : ℚ) 1 q).hsum :=
      rankMod4Family_symm (-1) 6 hq hq0 (by norm_num)
    have hp5 : (rankMod4Family (1 : ℚ) 5 q).hsum = (rankMod4Family (1 : ℚ) 2 q).hsum :=
      rankMod4Family_symm 1 5 hq hq0 (by norm_num)
    have hp6 : (rankMod4Family (1 : ℚ) 6 q).hsum = (rankMod4Family (1 : ℚ) 1 q).hsum :=
      rankMod4Family_symm 1 6 hq hq0 (by norm_num)
    rw [hm5, hm6, hp5, hp6]
    ring
  rw [hgen]
  have hdiv : ((8 : ℚ⸨X⸩) / jSeries 1 q) * (rankTermSqFamily 2 8 q).hsum -
      ((6 : ℚ⸨X⸩) / jSeries 1 q) * (rankTermLinFamily 2 8 q).hsum =
    (1 / jSeries 1 q) * ((8 : ℚ⸨X⸩) * (rankTermSqFamily 2 8 q).hsum -
      (6 : ℚ⸨X⸩) * (rankTermLinFamily 2 8 q).hsum) := by ring
  rw [hdiv, hL_eq_R, hS_pre_eq]
  field_simp [hj_ne]

/-- **Modulo-4 splitting for `(b, k) = (2, 8)` (`\eqref{11201930}`)**:
$\sum_{n=0}^\infty (NT(2, 8, n) - NT(6, 8, n)) q^n = \frac{1}{2 J_1} \sum_{n \neq 0}
\frac{(-1)^n q^{n(3n+1)/2}(9q^n - 9q^{2n} + 3q^{9n} - 3q^{10n})}{(1 - q^{4n})^2} +
\frac{1}{2 J_1} \sum_{n \in \mathbb{Z}}
\frac{(-1)^n q^{n(3n+1)/2}(7q^n - 7q^{2n} - 3q^{9n} + 3q^{10n})}{(1 + q^{4n})^2}$. -/
theorem nt_2_8_diff_split_mod4 :
    let q : ℚ⸨X⸩ := HahnSeries.single 1 (1 : ℚ)
    ((ntDiffSeries ℚ 2 8 : ℚ⟦X⟧) : ℚ⸨X⸩) =
      (1 / (2 * jSeries 1 q)) *
        ((9 : ℚ⸨X⸩) * (rankMod4Family (-1) 1 q).hsum -
         (9 : ℚ⸨X⸩) * (rankMod4Family (-1) 2 q).hsum +
         (3 : ℚ⸨X⸩) * (rankMod4Family (-1) 9 q).hsum -
         (3 : ℚ⸨X⸩) * (rankMod4Family (-1) 10 q).hsum) +
      (1 / (2 * jSeries 1 q)) *
        ((7 : ℚ⸨X⸩) * (rankMod4PlusFullFamily 1 q).hsum -
         (7 : ℚ⸨X⸩) * (rankMod4PlusFullFamily 2 q).hsum -
         (3 : ℚ⸨X⸩) * (rankMod4PlusFullFamily 9 q).hsum +
         (3 : ℚ⸨X⸩) * (rankMod4PlusFullFamily 10 q).hsum) := by
  intro q
  have hq : 0 < q.orderTop := by simp [q]
  have hplus : (7 : ℚ⸨X⸩) * (rankMod4PlusFullFamily 1 q).hsum -
        (7 : ℚ⸨X⸩) * (rankMod4PlusFullFamily 2 q).hsum -
        (3 : ℚ⸨X⸩) * (rankMod4PlusFullFamily 9 q).hsum +
        (3 : ℚ⸨X⸩) * (rankMod4PlusFullFamily 10 q).hsum =
      (7 : ℚ⸨X⸩) * (rankMod4Family 1 1 q).hsum -
        (7 : ℚ⸨X⸩) * (rankMod4Family 1 2 q).hsum -
        (3 : ℚ⸨X⸩) * (rankMod4Family 1 9 q).hsum +
        (3 : ℚ⸨X⸩) * (rankMod4Family 1 10 q).hsum := by
    rw [← HahnSeries.SummableFamily.hsum_smul, ← HahnSeries.SummableFamily.hsum_smul,
      ← HahnSeries.SummableFamily.hsum_smul, ← HahnSeries.SummableFamily.hsum_smul,
      ← HahnSeries.SummableFamily.hsum_sub, ← HahnSeries.SummableFamily.hsum_sub,
      ← HahnSeries.SummableFamily.hsum_add,
      ← HahnSeries.SummableFamily.hsum_smul, ← HahnSeries.SummableFamily.hsum_smul,
      ← HahnSeries.SummableFamily.hsum_smul, ← HahnSeries.SummableFamily.hsum_smul,
      ← HahnSeries.SummableFamily.hsum_sub, ← HahnSeries.SummableFamily.hsum_sub,
      ← HahnSeries.SummableFamily.hsum_add]
    congr 1; ext n d; congr 1
    simp only [HahnSeries.SummableFamily.add_apply, HahnSeries.SummableFamily.sub_apply,
      HahnSeries.SummableFamily.smul_apply, HahnSeries.of_symm_smul_of_eq_mul,
      rankMod4PlusFullFamily_apply _ hq, rankMod4Family_apply _ _ hq]
    by_cases hn0 : n = 0
    · simp only [hn0, mul_zero, add_zero, zpow_zero, one_mul, ite_true]
      norm_num
    · simp only [ite_eq_right hn0, map_one, one_mul]
  rw [hplus]
  exact nt_2_8_diff_split_mod4_nonzero

end Papers.arxiv_2307_09853
