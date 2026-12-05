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

public import Papers.arxiv_2307_09853.GeneralizedLambert
public import PaperLib.Combinatorics.Enumerative.RankBailey
public import Mathlib.Basic.Complex.Basic

/-!
# Bilateral Rank Series, Order Helpers, and Perturbative `ε`-Extraction

Provides generating series `ntDiffSeries` and `rankZetaWeightedSeries`, pentagonal and `orderTop`
lemmas, cofinite order bounds and summable families (`rankZetaBilateralFamily`,
`rankTermSqFamily`, `rankTermLinFamily`), and perturbative `ε`-extraction in `(ℂ⸨X⸩)⸨X⸩` for
differentiating Watson's rank Bailey pair.

## Main declarations

* `Papers.arxiv_2307_09853.ntDiffSeries`,
  `Papers.arxiv_2307_09853.rankZetaWeightedSeries`: generating series of
  $NT(b, k, n) - NT(k - b, k, n)$ and $\sum_{p \vdash n} \mathrm{rank}(p) z^{\mathrm{rank}(p)}$.
* `Papers.arxiv_2307_09853.finite_bilateral_gen`: cofinite order bound for bilateral rank-type
  $q$-series terms for arbitrary `a : ℤ`, `1 ≤ k`, `1 ≤ d`.
* `Papers.arxiv_2307_09853.rankZetaBilateralFamily`,
  `Papers.arxiv_2307_09853.rankTermSqFamily`,
  `Papers.arxiv_2307_09853.rankTermLinFamily`: bilateral `HahnSeries.SummableFamily` objects.
* `Papers.arxiv_2307_09853.embL`, `Papers.arxiv_2307_09853.EpsOrderGe`,
  `Papers.arxiv_2307_09853.extractEps0`, `Papers.arxiv_2307_09853.extractEps1`: perturbative
  order-0 and order-1 extraction API in `(ℂ⸨X⸩)⸨X⸩`.

## Source correspondence

`main.tex`: preparation for `\eqref{gen7121}` and `\eqref{11201930}`
(lines 777–817).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_09853

open HahnSeries PowerSeries LaurentSeries
open scoped LaurentSeries PowerSeries

/-! ### Section 1: Generating Series and Bilateral Summable Families -/

section SeriesAndFamilies

/-- Difference generating series $\sum_{n=0}^\infty (NT(b, k, n) - NT(k - b, k, n)) X^n$. -/
noncomputable def ntDiffSeries (R : Type*) [Ring R] (b k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    (Nat.Partition.beckNT b k n : R) - (Nat.Partition.beckNT (k - b) k n : R)

/-- Definitional formula for `ntDiffSeries`. -/
theorem ntDiffSeries_def (R : Type*) [Ring R] (b k : ℕ) :
    ntDiffSeries R b k = PowerSeries.mk fun n ↦
      (Nat.Partition.beckNT b k n : R) - (Nat.Partition.beckNT (k - b) k n : R) := by rfl

@[simp]
theorem coeff_ntDiffSeries (R : Type*) [Ring R] (b k n : ℕ) :
    PowerSeries.coeff n (ntDiffSeries R b k) =
      (Nat.Partition.beckNT b k n : R) - (Nat.Partition.beckNT (k - b) k n : R) := by
  rw [ntDiffSeries_def, PowerSeries.coeff_mk]

@[simp]
theorem constantCoeff_ntDiffSeries (R : Type*) [Ring R] (b k : ℕ) :
    PowerSeries.constantCoeff (ntDiffSeries R b k) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_ntDiffSeries]; simp

/-- Rank-weighted generating series $\sum_{n=0}^\infty (\sum_{p \vdash n} \mathrm{rank}(p)
z^{\mathrm{rank}(p)}) X^n$. -/
noncomputable def rankZetaWeightedSeries (z : ℂˣ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ p : n.Partition, (p.rank : ℂ) * ((z ^ p.rank : ℂˣ) : ℂ)

/-- Definitional formula for `rankZetaWeightedSeries`. -/
theorem rankZetaWeightedSeries_def (z : ℂˣ) :
    rankZetaWeightedSeries z =
      PowerSeries.mk fun n ↦ ∑ p : n.Partition, (p.rank : ℂ) * ((z ^ p.rank : ℂˣ) : ℂ) := by rfl

@[simp]
theorem coeff_rankZetaWeightedSeries (z : ℂˣ) (n : ℕ) :
    PowerSeries.coeff n (rankZetaWeightedSeries z) =
      ∑ p : n.Partition, (p.rank : ℂ) * ((z ^ p.rank : ℂˣ) : ℂ) := by
  rw [rankZetaWeightedSeries_def, PowerSeries.coeff_mk]

/-- Exact `2`-divisibility identity for generalized pentagonal numbers. -/
theorem two_mul_pentagonal_add (n : ℤ) :
    2 * (n * (3 * n + 1) / 2) = n * (3 * n + 1) := by
  have hdvd : 2 ∣ n * (3 * n + 1) := by
    rw [show n * (3 * n + 1) = n * (n + 1) + 2 * n ^ 2 by ring]
    exact dvd_add (Int.even_mul_succ_self n).two_dvd (dvd_mul_right 2 _)
  exact Int.mul_ediv_cancel' hdvd

/-- Negation identity `(-n)(3(-n)+1)/2 = n(3n+1)/2 - n`. -/
theorem pentagonal_neg (n : ℤ) :
    (-n) * (3 * (-n) + 1) / 2 = n * (3 * n + 1) / 2 - n := by
  have h1 := two_mul_pentagonal_add (-n); have h2 := two_mul_pentagonal_add n; linarith

/-- An element `u` with `u * u = 1` in `K⸨X⸩` has `orderTop = 0`. -/
theorem orderTop_eq_zero_of_mul_self_eq_one {K : Type*} [Field K] {u : K⸨X⸩}
    (hu : u * u = 1) : u.orderTop = 0 := by
  have hord := congrArg HahnSeries.orderTop hu
  rw [orderTop_mul, orderTop_one] at hord
  cases h : u.orderTop using WithTop.recTopCoe with
  | top => rw [h] at hord; simp at hord
  | coe v =>
    rw [h, ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_eq_coe] at hord
    rw [← WithTop.coe_zero, WithTop.coe_eq_coe]; omega

/-- `((-1 : K⸨X⸩) ^ n).orderTop = 0` for all `n : ℤ`. -/
theorem neg_one_zpow_orderTop_zero {K : Type*} [Field K] (n : ℤ) :
    ((-1 : K⸨X⸩) ^ n).orderTop = 0 :=
  orderTop_eq_zero_of_mul_self_eq_one (by
    rw [← zpow_add₀ (by norm_num), show n + n = 2 * n by omega, zpow_mul]; simp)

/-- `(-1 : K⸨X⸩) ^ (-n) = (-1 : K⸨X⸩) ^ n` for all `n : ℤ`. -/
theorem neg_one_zpow_neg {K : Type*} [Field K] (n : ℤ) :
    (-1 : K⸨X⸩) ^ (-n) = (-1 : K⸨X⸩) ^ n := by
  rw [zpow_neg]
  exact inv_eq_of_mul_eq_one_left (by
    rw [← zpow_add₀ (by norm_num), show n + n = 2 * n by omega, zpow_mul]; simp)

/-- The inverse of a unit of `orderTop = 0` also has `orderTop = 0`. -/
theorem orderTop_inv_eq_zero {K : Type*} [Field K] {u : K⸨X⸩} (hu : u.orderTop = 0) :
    (u⁻¹).orderTop = 0 := by
  have hne : u ≠ 0 := fun h ↦ by rw [h, orderTop_zero] at hu; exact WithTop.top_ne_zero hu
  have hm := congrArg HahnSeries.orderTop (mul_inv_cancel₀ hne)
  rw [orderTop_mul, hu, zero_add, orderTop_one] at hm; exact hm

/-- `(1 - C c * q ^ m)⁻¹` has `orderTop = 0` when `0 < q.orderTop` and `1 ≤ m`. -/
theorem orderTop_one_sub_C_mul_pow_inv {K : Type*} [Field K] (c : K) {q : K⸨X⸩}
    (hq : 0 < q.orderTop) {m : ℕ} (hm : 1 ≤ m) :
    ((1 - HahnSeries.C c * q ^ m)⁻¹).orderTop = 0 := by
  by_cases hq0 : q = 0
  · simp [hq0, show m ≠ 0 by omega]
  have hc_nn : 0 ≤ (HahnSeries.C c : K⸨X⸩).orderTop := by by_cases hc : c = 0 <;> simp [hc]
  have hqm : 0 < (q ^ m).orderTop :=
    (WithTop.coe_pos.mpr (by omega : (0 : ℤ) < m)).trans_le (orderTop_pow_ge_nat hq0 hq m)
  have hu : 0 < (HahnSeries.C c * q ^ m).orderTop := by
    rw [orderTop_mul]
    cases h1 : (HahnSeries.C c : K⸨X⸩).orderTop using WithTop.recTopCoe with
    | top => simp
    | coe x =>
      cases h2 : (q ^ m).orderTop using WithTop.recTopCoe with
      | top => simp
      | coe y =>
        rw [h1, WithTop.coe_nonneg] at hc_nn
        rw [h2, WithTop.coe_pos] at hqm
        rw [← WithTop.coe_add, WithTop.coe_pos]; omega
  exact orderTop_inv_eq_zero (orderTop_one_sub_eq_zero hu)

/-- Powers of an `orderTop = 0` Laurent series have `orderTop = 0`. -/
theorem orderTop_pow_eq_zero {K : Type*} [Field K] {u : K⸨X⸩} (hu : u.orderTop = 0)
    (d : ℕ) : (u ^ d).orderTop = 0 := by
  induction d with
  | zero => simp
  | succ d ih => rw [pow_succ, orderTop_mul, ih, hu, add_zero]

/-- Cofinite order bound for bilateral rank-type $q$-series terms for arbitrary `a : ℤ`, `1 ≤ k`,
`1 ≤ d`. -/
theorem finite_bilateral_gen {K : Type*} [Field K] (c : K) (hc : c ≠ 0) (a : ℤ)
    (k d : ℕ) (hk : 1 ≤ k) (hd : 1 ≤ d) {q : K⸨X⸩} (hq : 0 < q.orderTop) (D : ℤ) :
    {n : ℤ | ¬ (D : WithTop ℤ) ≤
      (if n = 0 then 0 else ((-1 : K⸨X⸩) ^ n) * q ^ (n * (3 * n + 1) / 2 + a * n) *
        (1 - q ^ n) / (1 - HahnSeries.C c * q ^ ((k : ℤ) * n)) ^ d).orderTop}.Finite := by
  set M : ℕ := a.natAbs + 3
  set B : ℕ := max M D.toNat
  refine (Finset.Icc (-(B : ℤ)) (B : ℤ)).finite_toSet.subset fun n hn ↦ ?_
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_Icc] at hn ⊢
  by_contra hnot
  have hna : B < n.natAbs := by omega
  have hn0 : n ≠ 0 := by omega
  have hD : D ≤ (n.natAbs : ℤ) := by omega
  set mAbs : ℕ := n.natAbs
  have hexp_ge_abs : (mAbs : ℤ) ≤ n * (3 * n + 1) / 2 + a * n := by
    have h2 := two_mul_pentagonal_add n
    have ha_abs : -(a.natAbs : ℤ) ≤ a ∧ a ≤ (a.natAbs : ℤ) := by omega
    have hm_ge : (a.natAbs : ℤ) + 3 ≤ (mAbs : ℤ) := by omega
    rcases lt_or_gt_of_ne hn0 with hneg | hpos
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
  apply hn
  rw [ite_eq_right hn0]
  by_cases hq0 : q = 0
  · have hexp_pos : n * (3 * n + 1) / 2 + a * n ≠ 0 := by omega
    have hqpow0 : q ^ (n * (3 * n + 1) / 2 + a * n) = 0 := by
      subst hq0; exact zero_zpow _ hexp_pos
    simp [hqpow0]
  have hord_zpow : ∀ {e : ℤ}, 0 ≤ e → (e : WithTop ℤ) ≤ (q ^ e).orderTop := fun {e} he ↦ by
    lift e to ℕ using he; simpa using orderTop_pow_ge_nat hq0 hq e
  rcases lt_or_gt_of_ne hn0 with hneg | hpos
  · obtain ⟨m, hm_eq⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -n)
    have hm1 : 1 ≤ m := by omega
    have hn_eq : n = -(m : ℤ) := by omega
    have hqm0 : q ^ m ≠ 0 := pow_ne_zero m hq0
    have hqkm0 : q ^ (k * m) ≠ 0 := pow_ne_zero (k * m) hq0
    have hinv_den : ((1 - HahnSeries.C c⁻¹ * q ^ (k * m))⁻¹).orderTop = 0 :=
      orderTop_one_sub_C_mul_pow_inv c⁻¹ hq (Nat.mul_pos hk hm1)
    have hden_nz : 1 - HahnSeries.C c⁻¹ * q ^ (k * m) ≠ 0 := fun h ↦ by
      have h0 := hinv_den; rw [h, inv_zero, orderTop_zero] at h0; exact WithTop.top_ne_zero h0
    have hterm_rw : ((-1 : K⸨X⸩) ^ n) * q ^ (n * (3 * n + 1) / 2 + a * n) * (1 - q ^ n) /
          (1 - HahnSeries.C c * q ^ ((k : ℤ) * n)) ^ d =
        ((-1 : K⸨X⸩) ^ n * (-1 : K⸨X⸩)) *
          q ^ (n * (3 * n + 1) / 2 + a * n + ((d * k - 1 : ℕ) : ℤ) * m) *
          (1 - q ^ m) * ((-HahnSeries.C c)⁻¹) ^ d *
          ((1 - HahnSeries.C c⁻¹ * q ^ (k * m))⁻¹) ^ d := by
      have h1_rw : 1 - q ^ n = -(q ^ m)⁻¹ * (1 - q ^ m) := by
        rw [hn_eq, zpow_neg, zpow_natCast]; field_simp [hqm0]; ring
      have h2_rw : 1 - HahnSeries.C c * q ^ ((k : ℤ) * n) =
          (q ^ (k * m))⁻¹ * ((-HahnSeries.C c) * (1 - HahnSeries.C c⁻¹ * q ^ (k * m))) := by
        rw [hn_eq, show (k : ℤ) * -(m : ℤ) = -((k * m : ℕ) : ℤ) by push_cast; ring,
          zpow_neg, zpow_natCast, map_inv₀ (HahnSeries.C : K →+* K⸨X⸩)]
        field_simp [hqkm0]
        rw [mul_sub, mul_one, mul_div_cancel₀ _ (show (HahnSeries.C c : K⸨X⸩) ≠ 0 by simp [hc])]
        ring
      have hqkm_pow : (q ^ (k * m)) ^ d = q ^ (m : ℕ) * q ^ (((d * k - 1 : ℕ) : ℤ) * m) := by
        rw [← pow_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hq0]
        congr 1; have hdk1 : 1 ≤ d * k := Nat.mul_pos hd hk; zify [hdk1]; ring
      have h2_inv : ((1 - HahnSeries.C c * q ^ ((k : ℤ) * n)) ^ d)⁻¹ =
          (q ^ (m : ℕ) * q ^ (((d * k - 1 : ℕ) : ℤ) * m)) *
            ((-HahnSeries.C c)⁻¹) ^ d * ((1 - HahnSeries.C c⁻¹ * q ^ (k * m))⁻¹) ^ d := by
        rw [h2_rw, mul_pow, mul_pow, mul_inv, mul_inv, inv_pow, inv_inv, hqkm_pow,
          ← inv_pow, ← inv_pow]
        ring
      rw [div_eq_mul_inv, h1_rw, h2_inv, zpow_add₀ hq0, zpow_add₀ hq0, zpow_add₀ hq0]
      calc (-1 : K⸨X⸩) ^ n * (q ^ (n * (3 * n + 1) / 2) * q ^ (a * n)) *
            (-(q ^ m)⁻¹ * (1 - q ^ m)) *
            (q ^ m * q ^ (((d * k - 1 : ℕ) : ℤ) * m) * ((-HahnSeries.C c)⁻¹) ^ d *
              ((1 - HahnSeries.C c⁻¹ * q ^ (k * m))⁻¹) ^ d)
          = ((-1 : K⸨X⸩) ^ n * (-1 : K⸨X⸩)) *
              ((q ^ (n * (3 * n + 1) / 2) * q ^ (a * n)) * q ^ (((d * k - 1 : ℕ) : ℤ) * m)) *
              ((q ^ m)⁻¹ * q ^ m) * (1 - q ^ m) * ((-HahnSeries.C c)⁻¹) ^ d *
              ((1 - HahnSeries.C c⁻¹ * q ^ (k * m))⁻¹) ^ d := by ring
        _ = _ := by rw [inv_mul_cancel₀ hqm0, mul_one]
    rw [hterm_rw, orderTop_mul, orderTop_mul, orderTop_mul, orderTop_mul, orderTop_mul,
      neg_one_zpow_orderTop_zero, orderTop_neg, orderTop_one,
      orderTop_one_sub_eq_zero ((WithTop.coe_pos.mpr (by omega : (0 : ℤ) < m)).trans_le
        (orderTop_pow_ge_nat hq0 hq m)),
      orderTop_pow_eq_zero (by simp [hc]) d, orderTop_pow_eq_zero hinv_den d]
    simp only [zero_add, add_zero]
    have hdkm : 0 ≤ ((d * k - 1 : ℕ) : ℤ) * (m : ℤ) :=
      Int.mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hD_le : D ≤ n * (3 * n + 1) / 2 + a * n + ((d * k - 1 : ℕ) : ℤ) * m := by omega
    have hexp_nn : 0 ≤ n * (3 * n + 1) / 2 + a * n + ((d * k - 1 : ℕ) : ℤ) * m := by omega
    exact (WithTop.coe_le_coe.mpr hD_le).trans (hord_zpow hexp_nn)
  · obtain ⟨m, hm_eq⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n)
    have hm1 : 1 ≤ m := by omega
    have h1 : (1 - q ^ n).orderTop = 0 := by
      rw [hm_eq, zpow_natCast]
      exact orderTop_one_sub_eq_zero ((WithTop.coe_pos.mpr (by omega : (0 : ℤ) < m)).trans_le
        (orderTop_pow_ge_nat hq0 hq m))
    have h2 : ((1 - HahnSeries.C c * q ^ ((k : ℤ) * n))⁻¹ ^ d).orderTop = 0 := by
      rw [hm_eq, show (k : ℤ) * (m : ℤ) = ((k * m : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
      exact orderTop_pow_eq_zero (orderTop_one_sub_C_mul_pow_inv c hq (Nat.mul_pos hk hm1)) d
    have hD_le : D ≤ n * (3 * n + 1) / 2 + a * n := by omega
    have hexp_nn : 0 ≤ n * (3 * n + 1) / 2 + a * n := by omega
    rw [div_eq_mul_inv, ← inv_pow, orderTop_mul, orderTop_mul, orderTop_mul,
      neg_one_zpow_orderTop_zero, h1, h2]
    simp only [zero_add, add_zero]
    exact (WithTop.coe_le_coe.mpr hD_le).trans (hord_zpow hexp_nn)

/-- Bilateral rank $q$-series family indexed by `ℤ` for a unit `ζ : ℂˣ` (`0` at `n = 0`). -/
noncomputable def rankZetaBilateralFamily (ζ : ℂˣ) (q : ℂ⸨X⸩) :
    HahnSeries.SummableFamily ℤ ℂ ℤ := by
  classical
  exact if hq : 0 < q.orderTop then
    summableFamilyOfOrderTopFinite
      (fun n ↦ if n = 0 then 0
        else ((-1 : ℂ⸨X⸩) ^ n) * q ^ (n * (3 * n + 1) / 2) * (1 - q ^ n) *
          HahnSeries.C (ζ : ℂ) / (1 - HahnSeries.C (ζ : ℂ) * q ^ n) ^ 2)
      (fun D ↦ ((finite_bilateral_gen (ζ : ℂ) ζ.ne_zero 0 1 2 le_rfl (by omega) hq D).subset
        fun n hn ↦ by
        simp only [Set.mem_ofPred_eq] at hn ⊢
        by_contra hnot
        apply hn
        by_cases hn0 : n = 0
        · simp [hn0]
        · rw [ite_eq_right hn0] at hnot ⊢
          have heq : ((-1 : ℂ⸨X⸩) ^ n) * q ^ (n * (3 * n + 1) / 2) * (1 - q ^ n) *
                HahnSeries.C (ζ : ℂ) / (1 - HahnSeries.C (ζ : ℂ) * q ^ n) ^ 2 =
              HahnSeries.C (ζ : ℂ) * (((-1 : ℂ⸨X⸩) ^ n) * q ^ (n * (3 * n + 1) / 2 + 0 * n) *
                (1 - q ^ n) / (1 - HahnSeries.C (ζ : ℂ) * q ^ ((1 : ℕ) * n)) ^ 2) := by
            simp only [Nat.cast_one, one_mul, zero_mul, add_zero]; ring
          rw [heq, orderTop_mul]
          exact (zero_add _).symm.trans_le (add_le_add (by simp [ζ.ne_zero]) hnot)))
  else 0

@[simp, grind =]
theorem rankZetaBilateralFamily_apply (ζ : ℂˣ) {q : ℂ⸨X⸩} (hq : 0 < q.orderTop) (n : ℤ) :
    rankZetaBilateralFamily ζ q n =
      if n = 0 then 0
      else ((-1 : ℂ⸨X⸩) ^ n) * q ^ (n * (3 * n + 1) / 2) * (1 - q ^ n) *
        HahnSeries.C (ζ : ℂ) / (1 - HahnSeries.C (ζ : ℂ) * q ^ n) ^ 2 := by
  classical
  have h1 : rankZetaBilateralFamily ζ q = _ := dite_eq_left hq
  rw [h1, summableFamilyOfOrderTopFinite_apply]

/-- Quadratic-denominator bilateral family on the RHS of `\eqref{gen7121}` (`0` at `n = 0`). -/
noncomputable def rankTermSqFamily {K : Type*} [Field K] (b k : ℕ) (q : K⸨X⸩) :
    HahnSeries.SummableFamily ℤ K ℤ := by
  classical
  exact if h : 0 < q.orderTop ∧ 1 ≤ b ∧ b ≤ k - 1 then
    summableFamilyOfOrderTopFinite
      (fun n ↦ if n = 0 then 0
        else ((-1 : K⸨X⸩) ^ n) * q ^ (n * (3 * n + 1) / 2 + ((b : ℤ) - 1) * n) * (1 - q ^ n) /
          (1 - q ^ ((k : ℤ) * n)) ^ 2)
      (by
        have hfin := finite_bilateral_gen (1 : K) one_ne_zero ((b : ℤ) - 1) k 2
          (by omega) (by omega) h.1
        simpa only [map_one, one_mul] using hfin)
  else 0

@[simp, grind =]
theorem rankTermSqFamily_apply {K : Type*} [Field K] {b k : ℕ} {q : K⸨X⸩}
    (hq : 0 < q.orderTop) (hb : 1 ≤ b) (hbk : b ≤ k - 1) (n : ℤ) :
    rankTermSqFamily b k q n =
      if n = 0 then 0
      else ((-1 : K⸨X⸩) ^ n) * q ^ (n * (3 * n + 1) / 2 + ((b : ℤ) - 1) * n) * (1 - q ^ n) /
        (1 - q ^ ((k : ℤ) * n)) ^ 2 := by
  classical
  have h1 : rankTermSqFamily b k q = _ := dite_eq_left ⟨hq, hb, hbk⟩
  rw [h1, summableFamilyOfOrderTopFinite_apply]

/-- Linear-denominator bilateral family on the RHS of `\eqref{gen7121}` (`0` at `n = 0`). -/
noncomputable def rankTermLinFamily {K : Type*} [Field K] (b k : ℕ) (q : K⸨X⸩) :
    HahnSeries.SummableFamily ℤ K ℤ := by
  classical
  exact if h : 0 < q.orderTop ∧ 1 ≤ b ∧ b ≤ k - 1 then
    summableFamilyOfOrderTopFinite
      (fun n ↦ if n = 0 then 0
        else ((-1 : K⸨X⸩) ^ n) * q ^ (n * (3 * n + 1) / 2 + ((b : ℤ) - 1) * n) * (1 - q ^ n) /
          (1 - q ^ ((k : ℤ) * n)))
      (by
        have hfin := finite_bilateral_gen (1 : K) one_ne_zero ((b : ℤ) - 1) k 1
          (by omega) le_rfl h.1
        simpa only [map_one, one_mul, pow_one] using hfin)
  else 0

@[simp, grind =]
theorem rankTermLinFamily_apply {K : Type*} [Field K] {b k : ℕ} {q : K⸨X⸩}
    (hq : 0 < q.orderTop) (hb : 1 ≤ b) (hbk : b ≤ k - 1) (n : ℤ) :
    rankTermLinFamily b k q n =
      if n = 0 then 0
      else ((-1 : K⸨X⸩) ^ n) * q ^ (n * (3 * n + 1) / 2 + ((b : ℤ) - 1) * n) * (1 - q ^ n) /
        (1 - q ^ ((k : ℤ) * n)) := by
  classical
  have h1 : rankTermLinFamily b k q = _ := dite_eq_left ⟨hq, hb, hbk⟩
  rw [h1, summableFamilyOfOrderTopFinite_apply]

end SeriesAndFamilies

/-! ### Section 2: Perturbative `ε`-Extraction in `(ℂ⸨X⸩)⸨X⸩` -/

section EpsExtraction

/-- Coefficientwise embedding `ℂ⸨X⸩ →+* (ℂ⸨X⸩)⸨X⸩` sending constants to constant series in `ε`. -/
noncomputable def embL : ℂ⸨X⸩ →+* (ℂ⸨X⸩)⸨X⸩ :=
  HahnSeries.mapRingHom (HahnSeries.C : ℂ →+* ℂ⸨X⸩)

/-- Definitional formula for `embL`. -/
theorem embL_def : embL = HahnSeries.mapRingHom (HahnSeries.C : ℂ →+* ℂ⸨X⸩) := by rfl

/-- Application formula for `embL`. -/
theorem embL_apply (f : ℂ⸨X⸩) : embL f = f.map (HahnSeries.C : ℂ →+* ℂ⸨X⸩) := by
  rw [embL_def, HahnSeries.mapRingHom_apply]

@[simp]
theorem embL_coeff (f : ℂ⸨X⸩) (d : ℤ) :
    (embL f).coeff d = HahnSeries.C (f.coeff d) := by
  rw [embL_def, HahnSeries.coeff_mapRingHom]

/-- Lower bound `k ≤ (f.coeff d).orderTop` on the `ε`-valuation of every `q^d`-coefficient. -/
def EpsOrderGe (k : ℤ) (f : (ℂ⸨X⸩)⸨X⸩) : Prop :=
  ∀ d : ℤ, (k : WithTop ℤ) ≤ (f.coeff d).orderTop

/-- Definitional characterization of `EpsOrderGe`. -/
theorem epsOrderGe_iff (k : ℤ) (f : (ℂ⸨X⸩)⸨X⸩) :
    EpsOrderGe k f ↔ ∀ d : ℤ, (k : WithTop ℤ) ≤ (f.coeff d).orderTop := by rfl

/-- Constant-term (`ε^0`) extraction `(ℂ⸨X⸩)⸨X⸩ → ℂ⸨X⸩`. -/
def extractEps0 (f : (ℂ⸨X⸩)⸨X⸩) : ℂ⸨X⸩ where
  coeff d := (f.coeff d).coeff 0
  isPWO_support' := f.isPWO_support.mono fun d hd ↦ by
    simp only [HahnSeries.mem_support, ne_eq] at hd ⊢
    intro h0; apply hd; exact congrArg (fun x : ℂ⸨X⸩ ↦ x.coeff 0) h0

/-- Linear-term (`ε^1`) extraction `(ℂ⸨X⸩)⸨X⸩ → ℂ⸨X⸩`. -/
def extractEps1 (f : (ℂ⸨X⸩)⸨X⸩) : ℂ⸨X⸩ where
  coeff d := (f.coeff d).coeff 1
  isPWO_support' := f.isPWO_support.mono fun d hd ↦ by
    simp only [HahnSeries.mem_support, ne_eq] at hd ⊢
    intro h0; apply hd; exact congrArg (fun x : ℂ⸨X⸩ ↦ x.coeff 1) h0

@[simp]
theorem extractEps0_coeff (f : (ℂ⸨X⸩)⸨X⸩) (d : ℤ) :
    (extractEps0 f).coeff d = (f.coeff d).coeff 0 := by rfl

@[simp]
theorem extractEps1_coeff (f : (ℂ⸨X⸩)⸨X⸩) (d : ℤ) :
    (extractEps1 f).coeff d = (f.coeff d).coeff 1 := by rfl

@[simp]
theorem extractEps0_embL (f : ℂ⸨X⸩) : extractEps0 (embL f) = f := by ext d; simp

@[simp]
theorem extractEps1_embL (f : ℂ⸨X⸩) : extractEps1 (embL f) = 0 := by ext d; simp

@[simp]
theorem extractEps0_one : extractEps0 (1 : (ℂ⸨X⸩)⸨X⸩) = 1 := by
  ext d; by_cases hd : d = 0 <;> simp [hd]

@[simp]
theorem extractEps1_one : extractEps1 (1 : (ℂ⸨X⸩)⸨X⸩) = 0 := by
  ext d; by_cases hd : d = 0 <;> simp [hd]

theorem extractEps0_add (f g : (ℂ⸨X⸩)⸨X⸩) :
    extractEps0 (f + g) = extractEps0 f + extractEps0 g := by ext d; simp

theorem extractEps1_add (f g : (ℂ⸨X⸩)⸨X⸩) :
    extractEps1 (f + g) = extractEps1 f + extractEps1 g := by ext d; simp

theorem extractEps0_sub (f g : (ℂ⸨X⸩)⸨X⸩) :
    extractEps0 (f - g) = extractEps0 f - extractEps0 g := by ext d; simp

theorem extractEps1_sub (f g : (ℂ⸨X⸩)⸨X⸩) :
    extractEps1 (f - g) = extractEps1 f - extractEps1 g := by ext d; simp

theorem epsOrderGe_zero_one : EpsOrderGe 0 (1 : (ℂ⸨X⸩)⸨X⸩) := by
  rw [epsOrderGe_iff]; intro d; by_cases hd : d = 0 <;> simp [hd]

theorem epsOrderGe_zero_embL (f : ℂ⸨X⸩) : EpsOrderGe 0 (embL f) := by
  rw [epsOrderGe_iff]; intro d; rw [embL_coeff]
  by_cases h : f.coeff d = 0 <;> simp [h]

theorem epsOrderGe_zero_add {f g : (ℂ⸨X⸩)⸨X⸩} (hf : EpsOrderGe 0 f) (hg : EpsOrderGe 0 g) :
    EpsOrderGe 0 (f + g) := by
  rw [epsOrderGe_iff] at hf hg ⊢; intro d
  rw [HahnSeries.coeff_add]; exact le_trans (le_min (hf d) (hg d)) min_orderTop_le_orderTop_add

theorem epsOrderGe_zero_neg {f : (ℂ⸨X⸩)⸨X⸩} (hf : EpsOrderGe 0 f) : EpsOrderGe 0 (-f) := by
  rw [epsOrderGe_iff] at hf ⊢; intro d
  rw [HahnSeries.coeff_neg, orderTop_neg]; exact hf d

theorem epsOrderGe_zero_sub {f g : (ℂ⸨X⸩)⸨X⸩} (hf : EpsOrderGe 0 f) (hg : EpsOrderGe 0 g) :
    EpsOrderGe 0 (f - g) := by
  rw [epsOrderGe_iff] at hf hg ⊢; intro d
  rw [HahnSeries.coeff_sub, sub_eq_add_neg]
  exact le_trans (le_min (hf d) (by rw [orderTop_neg]; exact hg d)) min_orderTop_le_orderTop_add

/-- Order lower bound for a finite sum of Hahn series. -/
theorem hahn_orderTop_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ⸨X⸩) (k : ℤ)
    (hf : ∀ i ∈ s, (k : WithTop ℤ) ≤ (f i).orderTop) :
    (k : WithTop ℤ) ≤ (∑ i ∈ s, f i).orderTop := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x t hx ih =>
    rw [Finset.sum_cons]
    exact le_trans (le_min (hf x (Finset.mem_cons_self x t))
      (ih fun y hy ↦ hf y (Finset.mem_cons_of_mem hy))) min_orderTop_le_orderTop_add

theorem epsOrderGe_zero_mul {f g : (ℂ⸨X⸩)⸨X⸩} (hf : EpsOrderGe 0 f) (hg : EpsOrderGe 0 g) :
    EpsOrderGe 0 (f * g) := by
  rw [epsOrderGe_iff] at hf hg ⊢; intro d
  rw [HahnSeries.coeff_mul]
  exact hahn_orderTop_sum _ _ 0 fun (ij : ℤ × ℤ) _ ↦ by
    rw [orderTop_mul]; exact add_nonneg (hf ij.1) (hg ij.2)

theorem epsOrderGe_zero_pow {f : (ℂ⸨X⸩)⸨X⸩} (hf : EpsOrderGe 0 f) (n : ℕ) :
    EpsOrderGe 0 (f ^ n) := by
  induction n with
  | zero => exact epsOrderGe_zero_one
  | succ n ih => rw [pow_succ]; exact epsOrderGe_zero_mul ih hf

/-- Constant coefficient of a product of nonnegative-order Laurent series. -/
theorem hahn_coeff_zero_mul {u v : ℂ⸨X⸩} (hu : 0 ≤ u.orderTop) (hv : 0 ≤ v.orderTop) :
    (u * v).coeff 0 = u.coeff 0 * v.coeff 0 := by
  change (u * v).coeff ((0 : ℕ) : ℤ) = u.coeff ((0 : ℕ) : ℤ) * v.coeff ((0 : ℕ) : ℤ)
  rw [← LaurentSeries.coeff_toPowerSeries (u * v) 0, toPowerSeries_mul hu hv,
    PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
    ← PowerSeries.coeff_zero_eq_constantCoeff, LaurentSeries.coeff_toPowerSeries,
    LaurentSeries.coeff_toPowerSeries]

/-- Linear coefficient of a product of nonnegative-order Laurent series. -/
theorem hahn_coeff_one_mul {u v : ℂ⸨X⸩} (hu : 0 ≤ u.orderTop) (hv : 0 ≤ v.orderTop) :
    (u * v).coeff 1 = u.coeff 0 * v.coeff 1 + u.coeff 1 * v.coeff 0 := by
  change (u * v).coeff ((1 : ℕ) : ℤ) =
    u.coeff ((0 : ℕ) : ℤ) * v.coeff ((1 : ℕ) : ℤ) +
      u.coeff ((1 : ℕ) : ℤ) * v.coeff ((0 : ℕ) : ℤ)
  rw [← LaurentSeries.coeff_toPowerSeries (u * v) 1, toPowerSeries_mul hu hv,
    PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
      PowerSeries.coeff i (toPowerSeries u) * PowerSeries.coeff j (toPowerSeries v)),
    Finset.sum_range_succ, Finset.sum_range_one]
  simp [LaurentSeries.coeff_toPowerSeries]

theorem extractEps0_mul {f g : (ℂ⸨X⸩)⸨X⸩} (hf : EpsOrderGe 0 f) (hg : EpsOrderGe 0 g) :
    extractEps0 (f * g) = extractEps0 f * extractEps0 g := by
  rw [epsOrderGe_iff] at hf hg
  ext d
  simp only [extractEps0_coeff, HahnSeries.coeff_mul]
  trans ∑ ij ∈ Finset.antidiagonal f.isPWO_support g.isPWO_support d,
      (extractEps0 f).coeff ij.1 * (extractEps0 g).coeff ij.2
  · rw [HahnSeries.coeff_sum]
    simp only [extractEps0_coeff]
    exact Finset.sum_congr rfl fun (ij : ℤ × ℤ) _ ↦ hahn_coeff_zero_mul (hf ij.1) (hg ij.2)
  · refine Eq.symm (Finset.sum_subset (fun ij hij ↦ ?_) (fun ij hij hnot ↦ ?_))
    · rw [Finset.mem_antidiagonal] at hij ⊢
      exact ⟨fun h0 ↦ hij.1 (by simp [h0]), fun h0 ↦ hij.2.1 (by simp [h0]), hij.2.2⟩
    · rw [Finset.mem_antidiagonal] at hij hnot
      by_cases h1 : (extractEps0 f).coeff ij.1 = 0
      · simp only [extractEps0_coeff] at h1; simp [h1]
      · have h2 : (extractEps0 g).coeff ij.2 = 0 := by
          by_contra hne; exact hnot ⟨h1, hne, hij.2.2⟩
        simp only [extractEps0_coeff] at h2; simp [h2]

theorem extractEps1_mul {f g : (ℂ⸨X⸩)⸨X⸩} (hf : EpsOrderGe 0 f) (hg : EpsOrderGe 0 g) :
    extractEps1 (f * g) = extractEps0 f * extractEps1 g + extractEps1 f * extractEps0 g := by
  rw [epsOrderGe_iff] at hf hg
  ext d
  simp only [extractEps1_coeff, HahnSeries.coeff_add]
  have h1 : ∀ x : (ℂ⸨X⸩)⸨X⸩, (extractEps0 x).support ⊆ x.support := fun x k hk ↦ by
    simp only [HahnSeries.mem_support, ne_eq] at hk ⊢; intro h0; apply hk; simp [h0]
  have h2 : ∀ x : (ℂ⸨X⸩)⸨X⸩, (extractEps1 x).support ⊆ x.support := fun x k hk ↦ by
    simp only [HahnSeries.mem_support, ne_eq] at hk ⊢; intro h0; apply hk; simp [h0]
  have hsum_eq : ∀ (A B : ℂ⸨X⸩), (A.support ⊆ f.support) → (B.support ⊆ g.support) →
      (A * B).coeff d = ∑ ij ∈ Finset.antidiagonal f.isPWO_support g.isPWO_support d,
        A.coeff ij.1 * B.coeff ij.2 := fun A B hA hB ↦ by
    rw [HahnSeries.coeff_mul]
    refine Finset.sum_subset (fun ij hij ↦ ?_) (fun ij hij hnot ↦ ?_)
    · rw [Finset.mem_antidiagonal] at hij ⊢; exact ⟨hA hij.1, hB hij.2.1, hij.2.2⟩
    · rw [Finset.mem_antidiagonal] at hij hnot
      by_cases h1a : A.coeff ij.1 = 0
      · simp [h1a]
      · have h2b : B.coeff ij.2 = 0 := by by_contra hne; exact hnot ⟨h1a, hne, hij.2.2⟩
        simp [h2b]
  rw [hsum_eq (extractEps0 f) (extractEps1 g) (h1 f) (h2 g),
    hsum_eq (extractEps1 f) (extractEps0 g) (h2 f) (h1 g),
    ← Finset.sum_add_distrib, HahnSeries.coeff_mul, HahnSeries.coeff_sum]
  simp only [extractEps0_coeff, extractEps1_coeff]
  exact Finset.sum_congr rfl fun (ij : ℤ × ℤ) _ ↦ hahn_coeff_one_mul (hf ij.1) (hg ij.2)

theorem epsOrderGe_zero_one_sub_inv {u : (ℂ⸨X⸩)⸨X⸩} (hu_pos : 0 < u.orderTop)
    (hu : EpsOrderGe 0 u) : EpsOrderGe 0 ((1 - u)⁻¹) := by
  rw [epsOrderGe_iff]; intro d
  set D : ℕ := d.toNat + 1
  have h0 : (1 - u).orderTop = 0 := orderTop_one_sub_eq_zero hu_pos
  have hne : 1 - u ≠ 0 := fun h ↦ by rw [h, orderTop_zero] at h0; exact WithTop.top_ne_zero h0
  have hinv_ord : ((1 - u)⁻¹).orderTop = 0 := orderTop_inv_eq_zero h0
  have hgeom : (1 - u)⁻¹ - ∑ j ∈ Finset.range D, u ^ j = (1 - u)⁻¹ * u ^ D := by
    have hmul : (1 - u) * ∑ j ∈ Finset.range D, u ^ j = 1 - u ^ D :=
      (mul_comm (1 - u) _).trans (geom_sum_mul_neg u D)
    calc (1 - u)⁻¹ - ∑ j ∈ Finset.range D, u ^ j
        = (1 - u)⁻¹ * (1 - (1 - u) * ∑ j ∈ Finset.range D, u ^ j) := by
          rw [mul_sub, mul_one, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
      _ = (1 - u)⁻¹ * u ^ D := by rw [hmul]; ring
  have huD : ((D : ℤ) : WithTop ℤ) ≤ (u ^ D).orderTop := by
    by_cases hu0 : u = 0
    · rw [hu0, zero_pow (by omega : D ≠ 0), orderTop_zero]; exact le_top
    · exact orderTop_pow_ge_nat hu0 hu_pos D
  have herr : ((D : ℤ) : WithTop ℤ) ≤ ((1 - u)⁻¹ - ∑ j ∈ Finset.range D, u ^ j).orderTop := by
    rw [hgeom, orderTop_mul, hinv_ord, zero_add]; exact huD
  have hcd := HahnSeries.coeff_eq_zero_of_lt_orderTop
    ((WithTop.coe_lt_coe.mpr (by omega : d < (D : ℤ))).trans_le herr)
  rw [HahnSeries.coeff_sub, sub_eq_zero] at hcd
  rw [hcd, HahnSeries.coeff_sum]
  exact hahn_orderTop_sum _ _ 0 fun j _ ↦ (epsOrderGe_iff 0 (u ^ j)).mp (epsOrderGe_zero_pow hu j) d

private lemma orderTop_extractEps0_pos_of_pos {u : (ℂ⸨X⸩)⸨X⸩} (hu_pos : 0 < u.orderTop) :
    0 < (extractEps0 u).orderTop := by
  have h1 : ((1 : ℤ) : WithTop ℤ) ≤ u.orderTop := by
    cases h : u.orderTop using WithTop.recTopCoe with
    | top => exact le_top
    | coe v => rw [h, WithTop.coe_pos] at hu_pos; rw [WithTop.coe_le_coe]; omega
  exact lt_of_lt_of_le (WithTop.coe_pos.mpr zero_lt_one) (le_orderTop_iff_forall.mpr fun d hd ↦ by
    rw [extractEps0_coeff, HahnSeries.coeff_eq_zero_of_lt_orderTop (hd.trans_le h1)]; simp)

theorem extractEps0_one_sub_inv {u : (ℂ⸨X⸩)⸨X⸩} (hu_pos : 0 < u.orderTop)
    (hu : EpsOrderGe 0 u) : extractEps0 ((1 - u)⁻¹) = (1 - extractEps0 u)⁻¹ := by
  have h0 : (1 - u).orderTop = 0 := orderTop_one_sub_eq_zero hu_pos
  have hne : 1 - u ≠ 0 := fun h ↦ by rw [h, orderTop_zero] at h0; exact WithTop.top_ne_zero h0
  have hmul0 := congrArg extractEps0 (mul_inv_cancel₀ hne)
  rw [extractEps0_mul (epsOrderGe_zero_sub epsOrderGe_zero_one hu)
      (epsOrderGe_zero_one_sub_inv hu_pos hu),
    extractEps0_sub, extractEps0_one] at hmul0
  exact (inv_eq_of_mul_eq_one_right hmul0).symm

theorem extractEps1_one_sub_inv {u : (ℂ⸨X⸩)⸨X⸩} (hu_pos : 0 < u.orderTop)
    (hu : EpsOrderGe 0 u) : extractEps1 ((1 - u)⁻¹) = extractEps1 u / (1 - extractEps0 u) ^ 2 := by
  have h0 : (1 - u).orderTop = 0 := orderTop_one_sub_eq_zero hu_pos
  have hne : 1 - u ≠ 0 := fun h ↦ by rw [h, orderTop_zero] at h0; exact WithTop.top_ne_zero h0
  have h1u0 : 1 - extractEps0 u ≠ 0 := fun h ↦ by
    have h0' := orderTop_one_sub_eq_zero (orderTop_extractEps0_pos_of_pos hu_pos)
    rw [h, orderTop_zero] at h0'; exact WithTop.top_ne_zero h0'
  have hmul1 := congrArg extractEps1 (mul_inv_cancel₀ hne)
  rw [extractEps1_mul (epsOrderGe_zero_sub epsOrderGe_zero_one hu)
      (epsOrderGe_zero_one_sub_inv hu_pos hu),
    extractEps0_one_sub_inv hu_pos hu,
    extractEps0_sub, extractEps0_one,
    extractEps1_sub, extractEps1_one, zero_sub] at hmul1
  have hmul2 : (1 - extractEps0 u) ^ 2 * extractEps1 ((1 - u)⁻¹) = extractEps1 u := by
    calc (1 - extractEps0 u) ^ 2 * extractEps1 ((1 - u)⁻¹)
        = (1 - extractEps0 u) * ((1 - extractEps0 u) * extractEps1 ((1 - u)⁻¹) +
            -extractEps1 u * (1 - extractEps0 u)⁻¹) +
          extractEps1 u * ((1 - extractEps0 u) * (1 - extractEps0 u)⁻¹) := by ring
      _ = (1 - extractEps0 u) * 0 + extractEps1 u * 1 := by rw [hmul1, mul_inv_cancel₀ h1u0]
      _ = extractEps1 u := by ring
  rw [eq_div_iff (pow_ne_zero 2 h1u0), mul_comm]; exact hmul2

/-- Low-order coefficients of `(1 + ε)^m` in `ℂ⸨X⸩` for `m : ℤ`. -/
theorem one_add_eps_zpow_coeffs (m : ℤ) :
    let ε : ℂ⸨X⸩ := HahnSeries.single 1 1
    0 ≤ ((1 + ε) ^ m).orderTop ∧ ((1 + ε) ^ m).coeff 0 = 1 ∧
      ((1 + ε) ^ m).coeff 1 = (m : ℂ) := by
  intro ε
  have hpos_nat : ∀ k : ℕ, 0 ≤ ((1 + ε) ^ k).orderTop ∧
      ((1 + ε) ^ k).coeff 0 = 1 ∧ ((1 + ε) ^ k).coeff 1 = (k : ℂ) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have h1e : 0 ≤ (1 + ε).orderTop := by
        rw [le_orderTop_iff_forall]; intro g hg
        have hg0 : g < 0 := WithTop.coe_lt_coe.mp hg
        simp [ε, show g ≠ 0 by omega, show g ≠ 1 by omega]
      rw [pow_succ]
      refine ⟨(add_nonneg ih.1 h1e).trans orderTop_add_le_mul, ?_, ?_⟩
      · rw [hahn_coeff_zero_mul ih.1 h1e, ih.2.1]; simp [ε]
      · rw [hahn_coeff_one_mul ih.1 h1e, ih.2.1, ih.2.2]
        simp only [HahnSeries.coeff_add, HahnSeries.coeff_one, HahnSeries.coeff_single, ε]
        norm_num; ring
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · simpa using hpos_nat k
  · have hk := hpos_nat k
    have hne : (1 + ε) ^ k ≠ 0 := fun h ↦ by
      have hc := congrArg (fun f : ℂ⸨X⸩ ↦ f.coeff 0) h; rw [hk.2.1] at hc; norm_num at hc
    have h0 : ((1 + ε) ^ k).orderTop = 0 :=
      le_antisymm (orderTop_le_of_coeff_ne_zero (by rw [hk.2.1]; exact one_ne_zero)) hk.1
    have hinv_ord : (((1 + ε) ^ k)⁻¹).orderTop = 0 := orderTop_inv_eq_zero h0
    have h1_0 : (1 : ℂ⸨X⸩).coeff 0 = 1 := by simp
    have h1_1 : (1 : ℂ⸨X⸩).coeff 1 = 0 := by simp
    have hmul0 := congrArg (fun f : ℂ⸨X⸩ ↦ f.coeff 0) (mul_inv_cancel₀ hne)
    have hmul1 := congrArg (fun f : ℂ⸨X⸩ ↦ f.coeff 1) (mul_inv_cancel₀ hne)
    rw [hahn_coeff_zero_mul hk.1 hinv_ord.ge, hk.2.1, one_mul, h1_0] at hmul0
    rw [hahn_coeff_one_mul hk.1 hinv_ord.ge, hk.2.1, hk.2.2, hmul0, one_mul, mul_one,
      h1_1] at hmul1
    rw [zpow_neg, zpow_natCast]
    exact ⟨hinv_ord.ge, hmul0, by push_cast; linear_combination hmul1⟩

end EpsExtraction

end Papers.arxiv_2307_09853
