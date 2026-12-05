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

public import Papers.arxiv_2307_09853.ChanThreePole

/-!
# Preparation for Mao's Three-Term Squared-Denominator Identities

Defines the summable series families (`maoTermFamily`, `maoS1`, `maoS2Family`, `maoS2`,
`maoChan1ZeroFamily`, `maoChan1Sum0Family`) and finite-truncation objects (`xlamFin`, `maoPFin`,
`maoHFin`, `maoS2SingleFin`, `maoS2Fin`, `maoTermVal`) used for `\eqref{chan0}`, `\eqref{defs1}`,
`\eqref{defs2}`, and `\eqref{chan1}`, and proves the finite truncation `finite_mao_chan0` over
any field `F`.

## Main declarations

* `Papers.arxiv_2307_09853.maoTermFamily`, `Papers.arxiv_2307_09853.maoS1`,
  `Papers.arxiv_2307_09853.maoS2Family`, `Papers.arxiv_2307_09853.maoS2`,
  `Papers.arxiv_2307_09853.maoChan1ZeroFamily`, `Papers.arxiv_2307_09853.maoChan1Sum0Family`:
  summable series families and auxiliary series for `\eqref{chan0}`–`\eqref{chan1}`.
* `Papers.arxiv_2307_09853.xlamFin`, `Papers.arxiv_2307_09853.maoPFin`,
  `Papers.arxiv_2307_09853.maoHFin`, `Papers.arxiv_2307_09853.maoS2SingleFin`,
  `Papers.arxiv_2307_09853.maoS2Fin`, `Papers.arxiv_2307_09853.maoTermVal`:
  finite-truncation partial sums and products over any field.
* `Papers.arxiv_2307_09853.finite_mao_chan0`: finite dual-number version of `\eqref{chan0}`.

## Source correspondence

`main.tex`: `\eqref{chan0}`, `\eqref{chan1}`, `\eqref{defs1}`, and
`\eqref{defs2}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_09853

open HahnSeries LaurentSeries
open scoped LaurentSeries PowerSeries

/-! ### Section 1: Order Bounds and Series Families -/

section SeriesDefs

/-- Lower bound `-(x.order.natAbs) ≤ x.orderTop` for any Laurent series `x`. -/
theorem orderTop_ge_neg_order_natAbs {R : Type*} [CommRing R] (x : R⸨X⸩) :
    ((-(x.order.natAbs : ℤ) : ℤ) : WithTop ℤ) ≤ x.orderTop := by
  by_cases hx : x = 0; · subst hx; simp
  · rw [← HahnSeries.order_eq_orderTop_of_ne_zero hx, WithTop.coe_le_coe]; omega

/-- Product order lower bound from lower bounds on both factors. -/
theorem orderTop_mul_ge {R : Type*} [CommRing R] {x y : R⸨X⸩} {cx cy : ℤ}
    (hx : (cx : WithTop ℤ) ≤ x.orderTop) (hy : (cy : WithTop ℤ) ≤ y.orderTop) :
    ((cx + cy : ℤ) : WithTop ℤ) ≤ (x * y).orderTop :=
  (WithTop.coe_add cx cy).symm ▸ (add_le_add hx hy).trans orderTop_add_le_mul

/-- Nonnegative order bound `0 ≤ (HahnSeries.C c).orderTop`. -/
theorem orderTop_C_nonneg {K : Type*} [Field K] (c : K) :
    (0 : WithTop ℤ) ≤ (HahnSeries.C c).orderTop := by
  by_cases hc : c = 0; · simp [hc]
  · rw [HahnSeries.C_apply, HahnSeries.orderTop_single hc]; rfl

private lemma orderTop_two_nonneg {K : Type*} [Field K] : (0 : WithTop ℤ) ≤ (2 : K⸨X⸩).orderTop :=
  (map_ofNat (HahnSeries.C : K →+* K⸨X⸩) 2) ▸ orderTop_C_nonneg 2

private lemma orderTop_pow_nonneg {K : Type*} [Field K] {q : K⸨X⸩} (hq0 : q ≠ 0)
    (hq : 0 < q.orderTop) (k : ℕ) : (0 : WithTop ℤ) ≤ (q ^ k).orderTop :=
  (WithTop.coe_nonneg.mpr (Nat.cast_nonneg k)).trans (orderTop_pow_ge_nat hq0 hq k)

/-- Non-unit positive powers `q ^ k ≠ 1` for `0 < q.orderTop`, `q ≠ 0`, and `1 ≤ k`. -/
theorem pow_ne_one_of_orderTop_pos {K : Type*} [Field K] {q : K⸨X⸩}
    (hq : 0 < q.orderTop) (hq0 : q ≠ 0) {k : ℕ} (hk : 1 ≤ k) : q ^ k ≠ 1 := fun h1 ↦ by
  have ho := (WithTop.coe_pos.mpr (by omega : (0 : ℤ) < k)).trans_le (orderTop_pow_ge_nat hq0 hq k)
  rw [h1, orderTop_one] at ho; exact lt_irrefl _ ho

/-- From `∀ n : ℤ, x ≠ q ^ n`, deduce `x * q ^ m ≠ 1` for all `m : ℤ`. -/
theorem mul_zpow_ne_one_of_ne_zpow {F : Type*} [DivisionRing F] {x q : F}
    (hx : ∀ n : ℤ, x ≠ q ^ n) (m : ℤ) : x * q ^ m ≠ 1 := fun h1 ↦
  hx (-m) (by rw [zpow_neg]; exact eq_inv_of_mul_eq_one_left h1)

/-- Symmetry of non-`q`-power ratios under swapping numerator and denominator. -/
theorem div_ne_zpow_swap {F : Type*} [Field F] {x y q : F}
    (h : ∀ n : ℤ, y / x ≠ q ^ n) : ∀ n : ℤ, x / y ≠ q ^ n := fun n h1 ↦
  h (-n) (by rw [zpow_neg, ← h1, inv_div])

private lemma orderTop_inv_one_sub_of_pos {K : Type*} [Field K] {u : K⸨X⸩} (hu : 0 < u.orderTop) :
    ((1 - u)⁻¹).orderTop = 0 := by
  have h0 := orderTop_one_sub_eq_zero hu
  have hne : 1 - u ≠ 0 := fun h ↦ by rw [h, orderTop_zero] at h0; exact WithTop.top_ne_zero h0
  have hm := congrArg HahnSeries.orderTop (mul_inv_cancel₀ hne)
  rwa [HahnSeries.orderTop_mul, h0, zero_add, orderTop_one] at hm

private lemma orderTop_mul_pow_nonneg_of {K : Type*} [Field K] {c q : K⸨X⸩} {N₁ : ℕ}
    (hq : 0 < q.orderTop) (hN₁ : 0 < (c * q ^ N₁).orderTop) {n : ℕ} (hn : N₁ ≤ n) :
    0 ≤ (c * q ^ n).orderTop := by
  by_cases hq0 : q = 0
  · subst hq0; rcases eq_or_ne n 0 with rfl | hn0
    · exact (Nat.eq_zero_of_le_zero hn ▸ hN₁).le
    · simp [hn0]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn; rw [pow_add, ← mul_assoc]
    exact (add_nonneg hN₁.le (orderTop_pow_nonneg hq0 hq k)).trans orderTop_add_le_mul

private lemma finite_orderTop_add {K ι : Type*} [Field K] {f g : ι → K⸨X⸩} {D : ℤ}
    (hf : {n : ι | ¬ (D : WithTop ℤ) ≤ (f n).orderTop}.Finite)
    (hg : {n : ι | ¬ (D : WithTop ℤ) ≤ (g n).orderTop}.Finite) :
    {n : ι | ¬ (D : WithTop ℤ) ≤ (f n + g n).orderTop}.Finite :=
  (hf.union hg).subset fun n hn ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hn ⊢; by_contra h; push Not at h
    exact hn ((le_min h.1 h.2).trans min_orderTop_le_orderTop_add)

private lemma orderTop_inv_one_sub_zpow_ge {K : Type*} [Field K] (a : K⸨X⸩) {q : K⸨X⸩}
    (ha : a ≠ 0) (hq0 : q ≠ 0) (hq : 0 < q.orderTop) :
    ∃ C : ℤ, ∀ n : ℤ, (C : WithTop ℤ) ≤ ((1 - a * q ^ n)⁻¹).orderTop := by
  obtain ⟨N₁, hN₁⟩ := exists_orderTop_pos_mul_pow a hq
  obtain ⟨N₂, hN₂⟩ := exists_orderTop_pos_mul_pow a⁻¹ hq
  let f : ℤ → K⸨X⸩ := fun k ↦ (1 - a * q ^ k)⁻¹
  set S : ℤ := ∑ k ∈ Finset.Icc (-(N₂ : ℤ)) N₁, ((f k).order.natAbs : ℤ)
  set C : ℤ := -((a⁻¹).order.natAbs : ℤ) - S
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  refine ⟨C, fun n ↦ ?_⟩
  by_cases hhi : (N₁ : ℤ) ≤ n
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n - N₁ by omega)
    have hu : 0 < (a * q ^ n).orderTop := by
      rw [show n = ((N₁ + k : ℕ) : ℤ) by omega, zpow_natCast, pow_add, ← mul_assoc]
      exact (add_pos_of_pos_of_nonneg hN₁ (orderTop_pow_nonneg hq0 hq k)).trans_le
        orderTop_add_le_mul
    exact (WithTop.coe_le_coe.mpr (by omega)).trans (orderTop_inv_one_sub_of_pos hu).ge
  · by_cases hlo : n ≤ -(N₂ : ℤ)
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n - N₂ by omega)
      have hn : -n = ((N₂ + k : ℕ) : ℤ) := by omega
      have hu : 0 < (a⁻¹ * q ^ (N₂ + k)).orderTop := by
        rw [pow_add, ← mul_assoc]
        exact (add_pos_of_pos_of_nonneg hN₂ (orderTop_pow_nonneg hq0 hq k)).trans_le
          orderTop_add_le_mul
      have hfac : 1 - a * q ^ n = (-(a * q ^ n)) * (1 - a⁻¹ * q ^ (N₂ + k)) := by
        rw [← zpow_natCast q (N₂ + k), ← hn, zpow_neg]; field_simp [ha, zpow_ne_zero n hq0]; ring
      change (C : WithTop ℤ) ≤ (f n).orderTop; dsimp [f]
      rw [hfac, mul_inv, HahnSeries.orderTop_mul, orderTop_inv_one_sub_of_pos hu, add_zero,
        inv_neg, orderTop_neg, mul_inv, ← zpow_neg, hn, zpow_natCast]
      exact ((WithTop.coe_le_coe.mpr (sub_le_self _ hS)).trans
        (orderTop_ge_neg_order_natAbs a⁻¹)).trans (by simpa [add_zero] using
        (add_le_add le_rfl (orderTop_pow_nonneg hq0 hq (N₂ + k))).trans orderTop_add_le_mul)
    · have hle : ((f n).order.natAbs : ℤ) ≤ S := Finset.single_le_sum
        (f := fun k ↦ ((f k).order.natAbs : ℤ)) (fun _ _ ↦ Nat.cast_nonneg _)
        (Finset.mem_Icc.mpr (by omega))
      exact (WithTop.coe_le_coe.mpr (by omega)).trans (orderTop_ge_neg_order_natAbs (f n))

/-- Cofinite order bound for Mao's squared-denominator bilateral summands. -/
theorem finite_maoTerm {K : Type*} [Field K] (b₁ b₂ b₃ q : K⸨X⸩)
    (hq : 0 < q.orderTop) (hq0 : q ≠ 0) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) (hb₃ : b₃ ≠ 0) (D : ℤ) :
    {n : ℤ | ¬ (D : WithTop ℤ) ≤ ((-1 : K⸨X⸩) ^ n * b₁ * q ^ (3 * n * (n + 1) / 2) *
      (b₁ ^ 2 * q / (b₂ * b₃)) ^ n / (1 - b₁ * q ^ n) ^ 2).orderTop}.Finite := by
  obtain ⟨Cinv, hCinv⟩ := orderTop_inv_one_sub_zpow_ge b₁ hb₁ hq0 hq
  refine (finite_threePoleSingleUnitTerm (Units.mk0 b₁ hb₁) (Units.mk0 b₂ hb₂) (Units.mk0 b₃ hb₃)
    (Units.mk0 q hq0) hq (D - Cinv)).subset fun n hn ↦ ?_
  simp only [Set.mem_ofPred_eq] at hn ⊢; intro hs; apply hn
  rw [show (-1 : K⸨X⸩) ^ n * b₁ * q ^ (3 * n * (n + 1) / 2) *
      (b₁ ^ 2 * q / (b₂ * b₃)) ^ n / (1 - b₁ * q ^ n) ^ 2 =
    (((((-1 : (K⸨X⸩)ˣ) ^ n * Units.mk0 b₁ hb₁ * Units.mk0 q hq0 ^ (3 * n * (n + 1) / 2) *
        (Units.mk0 b₁ hb₁ ^ 2 * Units.mk0 q hq0 / (Units.mk0 b₂ hb₂ * Units.mk0 b₃ hb₃)) ^ n :
        (K⸨X⸩)ˣ) : K⸨X⸩)) * Ring.inverse (1 - (Units.mk0 b₁ hb₁ : K⸨X⸩) *
      (((Units.mk0 q hq0 ^ n : (K⸨X⸩)ˣ) : K⸨X⸩)))) * (1 - b₁ * q ^ n)⁻¹ by
      simp only [Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val,
        Units.val_neg, Units.val_one, Units.val_mk0, Ring.inverse_eq_inv, div_eq_mul_inv,
        mul_inv, sq]; ring, show D = (D - Cinv) + Cinv by ring]
  exact orderTop_mul_ge hs (hCinv n)

/-- Bilateral summable family over `K⸨X⸩` for Mao's squared-denominator series (`\eqref{chan0}`),
guarded to `0` unless `0 < q.orderTop ∧ q ≠ 0 ∧ b₁ ≠ 0 ∧ b₂ ≠ 0 ∧ b₃ ≠ 0`. -/
noncomputable def maoTermFamily {K : Type*} [Field K] (b₁ b₂ b₃ q : K⸨X⸩) :
    HahnSeries.SummableFamily ℤ K ℤ := by
  classical exact (if h : 0 < q.orderTop ∧ q ≠ 0 ∧ b₁ ≠ 0 ∧ b₂ ≠ 0 ∧ b₃ ≠ 0 then
    summableFamilyOfOrderTopFinite (fun n ↦ (-1 : K⸨X⸩) ^ n * b₁ * q ^ (3 * n * (n + 1) / 2) *
        (b₁ ^ 2 * q / (b₂ * b₃)) ^ n / (1 - b₁ * q ^ n) ^ 2)
      (finite_maoTerm b₁ b₂ b₃ q h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2) else 0)

/-- Pointwise evaluation of `maoTermFamily`. -/
@[simp, grind =]
theorem maoTermFamily_apply {K : Type*} [Field K] {b₁ b₂ b₃ q : K⸨X⸩} (hq : 0 < q.orderTop)
    (hq0 : q ≠ 0) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) (hb₃ : b₃ ≠ 0) (n : ℤ) :
    maoTermFamily b₁ b₂ b₃ q n = (-1 : K⸨X⸩) ^ n * b₁ * q ^ (3 * n * (n + 1) / 2) *
      (b₁ ^ 2 * q / (b₂ * b₃)) ^ n / (1 - b₁ * q ^ n) ^ 2 := by
  classical rw [show maoTermFamily b₁ b₂ b₃ q = _ from dite_eq_left ⟨hq, hq0, hb₁, hb₂, hb₃⟩,
    summableFamilyOfOrderTopFinite_apply]

/-- Guard value `maoTermFamily b₁ b₂ b₃ q = 0` outside its convergence conditions. -/
theorem maoTermFamily_of_not_cond {K : Type*} [Field K] {b₁ b₂ b₃ q : K⸨X⸩}
    (h : ¬ (0 < q.orderTop ∧ q ≠ 0 ∧ b₁ ≠ 0 ∧ b₂ ≠ 0 ∧ b₃ ≠ 0)) :
    maoTermFamily b₁ b₂ b₃ q = 0 := by classical exact dite_eq_right h

private lemma finite_one_sided_sq_div {K : Type*} [Field K] (c q : K⸨X⸩) (hq : 0 < q.orderTop)
    (P : ℕ → K⸨X⸩) (N₀ : ℕ) (hP : ∀ n : ℕ, N₀ ≤ n → 0 ≤ (P n).orderTop) (D : ℤ) :
    {n : ℕ | ¬ (D : WithTop ℤ) ≤ (P n * (c * q ^ n) / (1 - c * q ^ n) ^ 2).orderTop}.Finite := by
  by_cases hc0 : c = 0; · simp [hc0]
  by_cases hq0 : q = 0
  · refine (Finset.range 1).finite_toSet.subset fun n hn ↦ ?_
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_range] at hn ⊢
    by_contra hge; exact hn (by simp [hq0, zero_pow (by omega : n ≠ 0)])
  obtain ⟨N₁, hN₁⟩ := exists_orderTop_pos_mul_pow c hq
  refine (Finset.range (max N₀ (N₁ + D.toNat + 1))).finite_toSet.subset fun n hn ↦ ?_
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_range] at hn ⊢; by_contra hge
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show N₁ ≤ n by omega)
  have hcq : 0 < (c * q ^ (N₁ + k)).orderTop := by
    rw [pow_add, ← mul_assoc]
    exact (add_pos_of_pos_of_nonneg hN₁ (orderTop_pow_nonneg hq0 hq k)).trans_le orderTop_add_le_mul
  have hinv_sq : (((1 - c * q ^ (N₁ + k)) ^ 2)⁻¹).orderTop = 0 := by
    rw [sq, mul_inv, HahnSeries.orderTop_mul, orderTop_inv_one_sub_of_pos hcq, zero_add]
  apply hn; rw [div_eq_mul_inv, HahnSeries.orderTop_mul, HahnSeries.orderTop_mul, hinv_sq, add_zero]
  refine (zero_add (D : WithTop ℤ)).symm.trans_le
    (add_le_add (hP _ ((le_max_left _ _).trans (Nat.le_of_not_lt hge))) ?_)
  rw [pow_add, ← mul_assoc]
  exact (WithTop.coe_le_coe.mpr (by omega : D ≤ 0 + k)).trans
    (orderTop_mul_ge hN₁.le (orderTop_pow_ge_nat hq0 hq k))

/-- Cofinite order bound for the positive head term of `maoS2SingleFin`. -/
theorem finite_maoS2_head {K : Type*} [Field K] (a q : K⸨X⸩) (hq : 0 < q.orderTop)
    (D : ℤ) : {n : ℕ | ¬ (D : WithTop ℤ) ≤
      ((2 * a * q ^ n - a ^ 2 * q ^ (2 * n)) / (1 - a * q ^ n) ^ 2).orderTop}.Finite := by
  obtain ⟨N₁, hN₁⟩ := exists_orderTop_pos_mul_pow a hq
  refine (finite_one_sided_sq_div a q hq (fun n ↦ 2 - a * q ^ n) N₁ (fun n hn ↦ by
    rw [sub_eq_add_neg]; exact (le_min orderTop_two_nonneg
      (by rw [orderTop_neg]; exact orderTop_mul_pow_nonneg_of hq hN₁ hn)).trans
      min_orderTop_le_orderTop_add) D).subset fun n hn ↦ ?_
  simp only [Set.mem_ofPred_eq] at hn ⊢
  rwa [show (2 - a * q ^ n) * (a * q ^ n) / (1 - a * q ^ n) ^ 2 =
      (2 * a * q ^ n - a ^ 2 * q ^ (2 * n)) / (1 - a * q ^ n) ^ 2 by
    rw [show 2 * n = n + n by omega, pow_add]; ring]

private lemma finite_maoS2_pair {K : Type*} [Field K] (a q : K⸨X⸩) (hq : 0 < q.orderTop)
    (D : ℤ) : {n : ℕ | ¬ (D : WithTop ℤ) ≤
      ((2 * a * q ^ n - a ^ 2 * q ^ (2 * n)) / (1 - a * q ^ n) ^ 2 +
        q ^ (2 * n + 2) / a ^ 2 / (1 - q ^ (n + 1) / a) ^ 2).orderTop}.Finite := by
  obtain ⟨N₂, hN₂⟩ := exists_orderTop_pos_mul_pow (q / a) hq
  refine finite_orderTop_add (finite_maoS2_head a q hq D) ((finite_one_sided_sq_div (q / a) q hq
    (fun n ↦ q / a * q ^ n) N₂ (fun _ hn ↦ orderTop_mul_pow_nonneg_of hq hN₂ hn) D).subset
    fun n hn ↦ ?_)
  simpa only [Set.mem_ofPred_eq, show (q / a * q ^ n) * (q / a * q ^ n) / (1 - q / a * q ^ n) ^ 2 =
    q ^ (2 * n + 2) / a ^ 2 / (1 - q ^ (n + 1) / a) ^ 2 by
      rw [show 2 * n + 2 = (n + 1) + (n + 1) by omega, pow_add, pow_succ']; ring] using hn

/-- Cofinite order bound for the terms of `maoS2Family`. -/
theorem finite_maoS2 {K : Type*} [Field K] (b₁ b₂ q : K⸨X⸩) (hq : 0 < q.orderTop)
    (D : ℤ) : {n : ℕ | ¬ (D : WithTop ℤ) ≤
      ((2 * b₁ * q ^ n - b₁ ^ 2 * q ^ (2 * n)) / (1 - b₁ * q ^ n) ^ 2 +
        q ^ (2 * n + 2) / b₁ ^ 2 / (1 - q ^ (n + 1) / b₁) ^ 2 +
        (2 * b₂ * q ^ n - b₂ ^ 2 * q ^ (2 * n)) / (1 - b₂ * q ^ n) ^ 2 +
        q ^ (2 * n + 2) / b₂ ^ 2 / (1 - q ^ (n + 1) / b₂) ^ 2).orderTop}.Finite := by
  simpa only [add_assoc] using finite_orderTop_add (finite_maoS2_pair b₁ q hq D)
    (finite_maoS2_pair b₂ q hq D)

/-- Mao's auxiliary series $\mathcal{S}_1(b_1, b_2; q) := X(b_1; q) + X(b_2; q)$
(`main.tex` `\eqref{defs1}`). -/
noncomputable def maoS1 {K : Type*} [Field K] (b₁ b₂ q : K⸨X⸩) : K⸨X⸩ := Xlam b₁ q + Xlam b₂ q

/-- Defining formula for `maoS1` (`main.tex` `\eqref{defs1}`). -/
theorem maoS1_def {K : Type*} [Field K] (b₁ b₂ q : K⸨X⸩) :
    maoS1 b₁ b₂ q = Xlam b₁ q + Xlam b₂ q := by rfl

/-- Summable family defining Mao's auxiliary series $\mathcal{S}_2(b_1, b_2; q)$
(`main.tex` `\eqref{defs2}`), guarded to `0` unless `0 < q.orderTop ∧ b₁ ≠ 0 ∧ b₂ ≠ 0`. -/
noncomputable def maoS2Family {K : Type*} [Field K] (b₁ b₂ q : K⸨X⸩) :
    HahnSeries.SummableFamily ℤ K ℕ := by
  classical exact (if h : 0 < q.orderTop ∧ b₁ ≠ 0 ∧ b₂ ≠ 0 then
    summableFamilyOfOrderTopFinite
      (fun n ↦ (2 * b₁ * q ^ n - b₁ ^ 2 * q ^ (2 * n)) / (1 - b₁ * q ^ n) ^ 2 +
        q ^ (2 * n + 2) / b₁ ^ 2 / (1 - q ^ (n + 1) / b₁) ^ 2 +
        (2 * b₂ * q ^ n - b₂ ^ 2 * q ^ (2 * n)) / (1 - b₂ * q ^ n) ^ 2 +
        q ^ (2 * n + 2) / b₂ ^ 2 / (1 - q ^ (n + 1) / b₂) ^ 2) (finite_maoS2 b₁ b₂ q h.1) else 0)

/-- Pointwise evaluation of `maoS2Family`. -/
@[simp, grind =]
theorem maoS2Family_apply {K : Type*} [Field K] {b₁ b₂ q : K⸨X⸩}
    (hq : 0 < q.orderTop) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) (n : ℕ) :
    maoS2Family b₁ b₂ q n =
      (2 * b₁ * q ^ n - b₁ ^ 2 * q ^ (2 * n)) / (1 - b₁ * q ^ n) ^ 2 +
        q ^ (2 * n + 2) / b₁ ^ 2 / (1 - q ^ (n + 1) / b₁) ^ 2 +
        (2 * b₂ * q ^ n - b₂ ^ 2 * q ^ (2 * n)) / (1 - b₂ * q ^ n) ^ 2 +
        q ^ (2 * n + 2) / b₂ ^ 2 / (1 - q ^ (n + 1) / b₂) ^ 2 := by
  classical rw [show maoS2Family b₁ b₂ q = _ from dite_eq_left ⟨hq, hb₁, hb₂⟩,
    summableFamilyOfOrderTopFinite_apply]

/-- Guard value `maoS2Family b₁ b₂ q = 0` outside its convergence conditions. -/
theorem maoS2Family_of_not_cond {K : Type*} [Field K] {b₁ b₂ q : K⸨X⸩}
    (h : ¬ (0 < q.orderTop ∧ b₁ ≠ 0 ∧ b₂ ≠ 0)) : maoS2Family b₁ b₂ q = 0 := by
  classical exact dite_eq_right h

/-- Mao's auxiliary series $\mathcal{S}_2(b_1, b_2; q)$ (`main.tex` `\eqref{defs2}`). -/
noncomputable def maoS2 {K : Type*} [Field K] (b₁ b₂ q : K⸨X⸩) : K⸨X⸩ :=
  (maoS2Family b₁ b₂ q).hsum

/-- Defining formula for `maoS2` (`main.tex` `\eqref{defs2}`). -/
theorem maoS2_def {K : Type*} [Field K] (b₁ b₂ q : K⸨X⸩) :
    maoS2 b₁ b₂ q = (maoS2Family b₁ b₂ q).hsum := by rfl

/-- Cofinite order bound for the terms of `maoChan1ZeroFamily`. -/
theorem finite_maoChan1Zero {K : Type*} [Field K] (q : K⸨X⸩) (hq : 0 < q.orderTop)
    (D : ℤ) : {n : ℕ | ¬ (D : WithTop ℤ) ≤
      (if n = 0 then (0 : K⸨X⸩) else -2 * q ^ n / (1 - q ^ n) ^ 2).orderTop}.Finite := by
  refine (finite_one_sided_sq_div 1 q hq (fun _ ↦ -2) 0
    (fun _ _ ↦ by rw [orderTop_neg]; exact orderTop_two_nonneg) D).subset fun n hn ↦ ?_
  simp only [Set.mem_ofPred_eq] at hn ⊢; by_cases hn0 : n = 0
  · subst hn0; simp at hn
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn0] at hn; simpa only [mul_assoc, one_mul] using hn

/-- Summable family for $\sum_{n=1}^\infty \frac{-2 q^n}{(1 - q^n)^2}$ in `\eqref{chan1}`
(returning `0` at `n = 0`), guarded to `0` if `¬ 0 < q.orderTop`. -/
noncomputable def maoChan1ZeroFamily {K : Type*} [Field K] (q : K⸨X⸩) :
    HahnSeries.SummableFamily ℤ K ℕ := by
  classical exact (if hq : 0 < q.orderTop then
    summableFamilyOfOrderTopFinite (fun n ↦ if n = 0 then 0 else -2 * q ^ n / (1 - q ^ n) ^ 2)
      (finite_maoChan1Zero q hq) else 0)

/-- Pointwise evaluation of `maoChan1ZeroFamily` for `0 < q.orderTop`. -/
@[simp, grind =]
theorem maoChan1ZeroFamily_apply {K : Type*} [Field K] {q : K⸨X⸩} (hq : 0 < q.orderTop) (n : ℕ) :
    maoChan1ZeroFamily q n = if n = 0 then 0 else -2 * q ^ n / (1 - q ^ n) ^ 2 := by
  classical rw [show maoChan1ZeroFamily q = _ from dite_eq_left hq,
    summableFamilyOfOrderTopFinite_apply]

/-- Guard value `maoChan1ZeroFamily q = 0` when `¬ 0 < q.orderTop`. -/
theorem maoChan1ZeroFamily_of_not_cond {K : Type*} [Field K] {q : K⸨X⸩} (hq : ¬ 0 < q.orderTop) :
    maoChan1ZeroFamily q = 0 := by classical exact dite_eq_right hq

/-- Evaluation of `maoChan1ZeroFamily` at `n = 0`. -/
theorem maoChan1ZeroFamily_zero {K : Type*} [Field K] (q : K⸨X⸩) :
    maoChan1ZeroFamily q 0 = 0 := by
  classical by_cases hq : 0 < q.orderTop
  · simp [maoChan1ZeroFamily_apply hq]
  · simp [maoChan1ZeroFamily_of_not_cond hq]

/-- Evaluation of `maoChan1ZeroFamily` at `1 ≤ n`. -/
theorem maoChan1ZeroFamily_apply_pos {K : Type*} [Field K] {q : K⸨X⸩} (hq : 0 < q.orderTop)
    {n : ℕ} (hn : 1 ≤ n) : maoChan1ZeroFamily q n = -2 * q ^ n / (1 - q ^ n) ^ 2 := by
  rw [maoChan1ZeroFamily_apply hq, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]

/-- Cofinite order bound for the punctured terms of `maoChan1Sum0Family`. -/
theorem finite_maoChan1Sum0 {K : Type*} [Field K] (b₁ b₂ q : K⸨X⸩)
    (hq : 0 < q.orderTop) (hq0 : q ≠ 0) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) (D : ℤ) :
    {n : ℤ | ¬ (D : WithTop ℤ) ≤
      (if n = 0 then (0 : K⸨X⸩) else (-1 : K⸨X⸩) ^ n * q ^ (3 * n * (n + 1) / 2) /
        (1 - q ^ n) ^ 2 * (q / (b₁ * b₂)) ^ n).orderTop}.Finite := by
  refine (finite_maoTerm 1 b₁ b₂ q hq hq0 one_ne_zero hb₁ hb₂ D).subset fun n hn ↦ ?_
  simp only [Set.mem_ofPred_eq] at hn ⊢; by_cases hn0 : n = 0
  · subst hn0; simp at hn
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn0] at hn
    rwa [show (-1 : K⸨X⸩) ^ n * 1 * q ^ (3 * n * (n + 1) / 2) *
        (1 ^ 2 * q / (b₁ * b₂)) ^ n / (1 - 1 * q ^ n) ^ 2 =
      (-1 : K⸨X⸩) ^ n * q ^ (3 * n * (n + 1) / 2) / (1 - q ^ n) ^ 2 * (q / (b₁ * b₂)) ^ n by
      simp only [one_pow, mul_one, one_mul]; ring]

/-- Bilateral summable family for the punctured sum in `\eqref{chan1}`, returning `0` at `n = 0`
and guarded to `0` unless `0 < q.orderTop ∧ q ≠ 0 ∧ b₁ ≠ 0 ∧ b₂ ≠ 0`. -/
noncomputable def maoChan1Sum0Family {K : Type*} [Field K] (b₁ b₂ q : K⸨X⸩) :
    HahnSeries.SummableFamily ℤ K ℤ := by
  classical exact (if h : 0 < q.orderTop ∧ q ≠ 0 ∧ b₁ ≠ 0 ∧ b₂ ≠ 0 then
    summableFamilyOfOrderTopFinite (fun n ↦ if n = 0 then 0 else
        (-1 : K⸨X⸩) ^ n * q ^ (3 * n * (n + 1) / 2) / (1 - q ^ n) ^ 2 * (q / (b₁ * b₂)) ^ n)
      (finite_maoChan1Sum0 b₁ b₂ q h.1 h.2.1 h.2.2.1 h.2.2.2) else 0)

/-- Pointwise evaluation of `maoChan1Sum0Family`. -/
@[simp, grind =]
theorem maoChan1Sum0Family_apply {K : Type*} [Field K] {b₁ b₂ q : K⸨X⸩} (hq : 0 < q.orderTop)
    (hq0 : q ≠ 0) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) (n : ℤ) :
    maoChan1Sum0Family b₁ b₂ q n = if n = 0 then 0 else
      (-1 : K⸨X⸩) ^ n * q ^ (3 * n * (n + 1) / 2) / (1 - q ^ n) ^ 2 * (q / (b₁ * b₂)) ^ n := by
  classical rw [show maoChan1Sum0Family b₁ b₂ q = _ from dite_eq_left ⟨hq, hq0, hb₁, hb₂⟩,
    summableFamilyOfOrderTopFinite_apply]

/-- Guard value `maoChan1Sum0Family b₁ b₂ q = 0` outside its convergence conditions. -/
theorem maoChan1Sum0Family_of_not_cond {K : Type*} [Field K] {b₁ b₂ q : K⸨X⸩}
    (h : ¬ (0 < q.orderTop ∧ q ≠ 0 ∧ b₁ ≠ 0 ∧ b₂ ≠ 0)) :
    maoChan1Sum0Family b₁ b₂ q = 0 := by classical exact dite_eq_right h

/-- Evaluation of `maoChan1Sum0Family` at `n = 0`. -/
theorem maoChan1Sum0Family_zero {K : Type*} [Field K] (b₁ b₂ q : K⸨X⸩) :
    maoChan1Sum0Family b₁ b₂ q 0 = 0 := by
  classical by_cases h : 0 < q.orderTop ∧ q ≠ 0 ∧ b₁ ≠ 0 ∧ b₂ ≠ 0
  · simp [maoChan1Sum0Family_apply h.1 h.2.1 h.2.2.1 h.2.2.2]
  · simp [maoChan1Sum0Family_of_not_cond h]

/-- Evaluation of `maoChan1Sum0Family` at `n ≠ 0`. -/
theorem maoChan1Sum0Family_apply_ne_zero {K : Type*} [Field K] {b₁ b₂ q : K⸨X⸩}
    (hq : 0 < q.orderTop) (hq0 : q ≠ 0) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) {n : ℤ} (hn : n ≠ 0) :
    maoChan1Sum0Family b₁ b₂ q n =
      (-1 : K⸨X⸩) ^ n * q ^ (3 * n * (n + 1) / 2) / (1 - q ^ n) ^ 2 * (q / (b₁ * b₂)) ^ n := by
  rw [maoChan1Sum0Family_apply hq hq0 hb₁ hb₂, ite_eq_right_iff.mpr fun h ↦ absurd h hn]

end SeriesDefs

/-! ### Section 2: Finite Truncation of `\eqref{chan0}` Over Any Field -/

section FiniteMaoChan0

/-- Finite truncation of the generalized Lambert series $X(a; q)$ at order `N`. -/
noncomputable def xlamFin {F : Type*} [Field F] (a q : F) (N : ℕ) : F :=
  (∑ k ∈ Finset.range (N + 1), a * q ^ k / (1 - a * q ^ k)) -
    ∑ k ∈ Finset.range N, q ^ (k + 1) / a / (1 - q ^ (k + 1) / a)

/-- Defining formula for `xlamFin`. -/
theorem xlamFin_def {F : Type*} [Field F] (a q : F) (N : ℕ) :
    xlamFin a q N = (∑ k ∈ Finset.range (N + 1), a * q ^ k / (1 - a * q ^ k)) -
      ∑ k ∈ Finset.range N, q ^ (k + 1) / a / (1 - q ^ (k + 1) / a) := by rfl

/-- Finite truncation of `[x; q]_∞` as `(x; q)_{N+1} * (q/x; q)_N`. -/
noncomputable def maoPFin {F : Type*} [Field F] (x q : F) (N : ℕ) : F :=
  TauCeti.qPochhammer x q (N + 1) * TauCeti.qPochhammer (q / x) q N

/-- Defining formula for `maoPFin`. -/
theorem maoPFin_def {F : Type*} [Field F] (x q : F) (N : ℕ) :
    maoPFin x q N = TauCeti.qPochhammer x q (N + 1) * TauCeti.qPochhammer (q / x) q N := by rfl

/-- Finite partial sum $\sum_{k=1}^N q^k / (1 - q^k)^2$ in `\eqref{chan1}`. -/
noncomputable def maoHFin {F : Type*} [Field F] (q : F) (N : ℕ) : F :=
  ∑ k ∈ Finset.range N, q ^ (k + 1) / (1 - q ^ (k + 1)) ^ 2

/-- Defining formula for `maoHFin`. -/
theorem maoHFin_def {F : Type*} [Field F] (q : F) (N : ℕ) :
    maoHFin q N = ∑ k ∈ Finset.range N, q ^ (k + 1) / (1 - q ^ (k + 1)) ^ 2 := by rfl

/-- Finite truncation of the single-parameter $\mathcal{S}_2$-contribution in `\eqref{defs2}`. -/
noncomputable def maoS2SingleFin {F : Type*} [Field F] (x q : F) (N : ℕ) : F :=
  (∑ k ∈ Finset.range (N + 1), (2 * x * q ^ k - x ^ 2 * q ^ (2 * k)) / (1 - x * q ^ k) ^ 2) +
    ∑ k ∈ Finset.range N, q ^ (2 * k + 2) / x ^ 2 / (1 - q ^ (k + 1) / x) ^ 2

/-- Defining formula for `maoS2SingleFin`. -/
theorem maoS2SingleFin_def {F : Type*} [Field F] (x q : F) (N : ℕ) :
    maoS2SingleFin x q N =
      (∑ k ∈ Finset.range (N + 1), (2 * x * q ^ k - x ^ 2 * q ^ (2 * k)) / (1 - x * q ^ k) ^ 2) +
        ∑ k ∈ Finset.range N, q ^ (2 * k + 2) / x ^ 2 / (1 - q ^ (k + 1) / x) ^ 2 := by rfl

/-- Finite truncation $\mathcal{S}_{2,N}(b_1, b_2; q)$ of `maoS2`. -/
noncomputable def maoS2Fin {F : Type*} [Field F] (b₁ b₂ q : F) (N : ℕ) : F :=
  maoS2SingleFin b₁ q N + maoS2SingleFin b₂ q N

/-- Defining formula for `maoS2Fin`. -/
theorem maoS2Fin_def {F : Type*} [Field F] (b₁ b₂ q : F) (N : ℕ) :
    maoS2Fin b₁ b₂ q N = maoS2SingleFin b₁ q N + maoS2SingleFin b₂ q N := by rfl

/-- Single summand of Mao's squared-denominator series over any field `F`. -/
noncomputable def maoTermVal {F : Type*} [Field F] (x y z q : F) (n : ℤ) : F :=
  (-1 : F) ^ n * x * q ^ (3 * n * (n + 1) / 2) * (x ^ 2 * q / (y * z)) ^ n / (1 - x * q ^ n) ^ 2

/-- Defining formula for `maoTermVal`. -/
theorem maoTermVal_def {F : Type*} [Field F] (x y z q : F) (n : ℤ) :
    maoTermVal x y z q n =
      (-1 : F) ^ n * x * q ^ (3 * n * (n + 1) / 2) * (x ^ 2 * q / (y * z)) ^ n /
        (1 - x * q ^ n) ^ 2 := by rfl

/-- Nonvanishing `(2 : K⸨X⸩) ≠ 0` when `(2 : K) ≠ 0`. -/
theorem two_ne_zero_laurent {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    (2 : K⸨X⸩) ≠ 0 := fun h0 ↦ h2 (by
  rw [← map_ofNat (HahnSeries.C : K →+* K⸨X⸩) 2] at h0
  simpa using congrArg (fun x : K⸨X⸩ ↦ x.coeff 0) h0)

private abbrev inlD (F : Type*) [CommRing F] : F →+* DualNumber F := TrivSqZeroExt.inlHom F F

/-- Ring homomorphisms commute with finite `q`-Pochhammer products. -/
theorem map_qPochhammer {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (u y : R)
    (M : ℕ) : φ (TauCeti.qPochhammer u y M) = TauCeti.qPochhammer (φ u) (φ y) M := by
  induction M with
  | zero => simp
  | succ k ih => rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, map_mul, ih, map_sub,
      map_one, map_mul, map_pow]

private lemma unit_mul_div_mul_cancel {G : Type*} [Group G] (a b c : G) :
    (a * c) / (b * c) = a / b := by simp only [div_eq_mul_inv]; group

private lemma group_sq_div_cancel {R : Type*} [CommMonoid R] (x y z q u : Rˣ) :
    (x * u) ^ 2 * q / (y * u * (z * u)) = x ^ 2 * q / (y * z) := by
  calc (x * u) ^ 2 * q / (y * u * (z * u))
      = (x * u / (y * u)) * (x * u / (z * u)) * q := by
        simp only [div_eq_mul_inv, sq, mul_inv]; ac_rfl
    _ = (x / y) * (x / z) * q := by rw [unit_mul_div_mul_cancel, unit_mul_div_mul_cancel]
    _ = x ^ 2 * q / (y * z) := by simp only [div_eq_mul_inv, sq, mul_inv]; ac_rfl

private lemma dual_pair_mul {F : Type*} [Field F] (a b c d : F) :
    (inlD F a + DualNumber.eps * inlD F b) * (inlD F c + DualNumber.eps * inlD F d) =
      inlD F (a * c) + DualNumber.eps * inlD F (a * d + b * c) := by
  have he2 : (DualNumber.eps : DualNumber F) ^ 2 = 0 := by rw [sq, DualNumber.eps_mul_eps]
  calc _ = inlD F a * inlD F c + DualNumber.eps * (inlD F a * inlD F d + inlD F b * inlD F c) +
        (DualNumber.eps : DualNumber F) ^ 2 * (inlD F b * inlD F d) := by ring
    _ = _ := by simp only [← map_mul, ← map_add, he2, zero_mul, add_zero]

private lemma inlD_mul_one_add_eps {F : Type*} [Field F] (u v : F) :
    inlD F u * (1 + DualNumber.eps * inlD F v) = inlD F u + DualNumber.eps * inlD F (u * v) := by
  rw [mul_add, mul_one, ← mul_assoc, mul_comm (inlD F u) DualNumber.eps, mul_assoc, ← map_mul]

private lemma one_sub_eps_inlD {F : Type*} [Field F] (u : F) :
    1 - DualNumber.eps * inlD F u = 1 + DualNumber.eps * inlD F (-u) := by
  rw [map_neg, mul_neg, sub_eq_add_neg]

private lemma dual_pair_inv {F : Type*} [Field F] {a : F} (ha : a ≠ 0) (b : F) :
    IsUnit (inlD F a + DualNumber.eps * inlD F b) ∧
      Ring.inverse (inlD F a + DualNumber.eps * inlD F b) =
        inlD F a⁻¹ + DualNumber.eps * inlD F (-b / a ^ 2) := by
  set w : DualNumber F := inlD F a⁻¹ + DualNumber.eps * inlD F (-b / a ^ 2)
  have hzw : (inlD F a + DualNumber.eps * inlD F b) * w = 1 := by
    rw [dual_pair_mul, mul_inv_cancel₀ ha,
      show a * (-b / a ^ 2) + b * a⁻¹ = 0 by field_simp [ha]; ring,
      map_zero, mul_zero, add_zero, map_one]
  let u : (DualNumber F)ˣ := ⟨_, w, hzw, mul_comm w _ ▸ hzw⟩
  exact ⟨u.isUnit, by change Ring.inverse (u : DualNumber F) = w; rw [Ring.inverse_unit]; rfl⟩

private lemma dual_pair_snd {F : Type*} [Field F] (a b : F) :
    (inlD F a + DualNumber.eps * inlD F b).snd = b := by
  change (TrivSqZeroExt.inl a + DualNumber.eps * TrivSqZeroExt.inl b).snd = b
  simp only [DualNumber.eps, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, zero_add,
    TrivSqZeroExt.inr_mul_inl, TrivSqZeroExt.snd_inr, op_smul_eq_mul, one_mul]

private lemma dual_qPochhammer_eps {F : Type*} [Field F] (c q s : F) (N : ℕ)
    (hc : ∀ k < N, c * q ^ k ≠ 1) :
    TauCeti.qPochhammer (inlD F c * (1 + DualNumber.eps * inlD F s)) (inlD F q) N =
      inlD F (TauCeti.qPochhammer c q N) *
        (1 - DualNumber.eps * inlD F (s * ∑ k ∈ Finset.range N, c * q ^ k / (1 - c * q ^ k))) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ,
      ih (fun k hk ↦ hc k (Nat.lt_succ_of_lt hk)), Finset.sum_range_succ, mul_add s]
    set t := c * q ^ N
    have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr (hc N (Nat.lt_succ_self N)).symm
    have hfac : 1 - inlD F c * (1 + DualNumber.eps * inlD F s) * (inlD F q) ^ N =
        inlD F (1 - t) + DualNumber.eps * inlD F (-(s * t)) := by
      rw [inlD_mul_one_add_eps, ← map_pow (inlD F), add_mul, mul_assoc DualNumber.eps,
        ← map_mul (inlD F), ← map_mul (inlD F), mul_right_comm c s (q ^ N),
        mul_comm (c * q ^ N) s, show c * q ^ N = t from rfl,
        sub_add_eq_sub_sub, map_sub, map_one, map_neg, mul_neg, sub_eq_add_neg]
    rw [hfac, one_sub_eps_inlD, one_sub_eps_inlD, inlD_mul_one_add_eps, inlD_mul_one_add_eps,
      dual_pair_mul]
    congr 2; congr 1; field_simp [h1t]; ring

private lemma q_ne_one_split {F : Type*} [Field F] {x q : F} (hx0 : x ≠ 0) (hq0 : q ≠ 0)
    {N : ℕ} (hx : ∀ m ∈ Finset.Icc (-(N : ℤ)) N, x * q ^ m ≠ 1) :
    (∀ k < N + 1, x * q ^ k ≠ 1) ∧ (∀ k < N, q / x * q ^ k ≠ 1) :=
  ⟨fun k hk ↦ by simpa only [zpow_natCast] using hx (k : ℤ) (Finset.mem_Icc.mpr (by omega)),
   fun k hk h0 ↦ hx (-((k + 1 : ℕ) : ℤ)) (Finset.mem_Icc.mpr (by omega)) (by
     rw [zpow_neg, zpow_natCast]
     have h1 : q ^ (k + 1) / x = 1 := by rw [pow_succ', div_eq_mul_inv]; linear_combination h0
     rw [← (div_eq_one_iff_eq hx0).mp h1, mul_inv_cancel₀ (pow_ne_zero _ hq0)])⟩

/-- Nonvanishing of `maoPFin x q N` when `x * q^m ≠ 1` for `-N ≤ m ≤ N`. -/
theorem qPoch_pair_ne_zero {F : Type*} [Field F] {x q : F} (hx0 : x ≠ 0) (hq0 : q ≠ 0)
    {N : ℕ} (hx : ∀ m ∈ Finset.Icc (-(N : ℤ)) N, x * q ^ m ≠ 1) : maoPFin x q N ≠ 0 := by
  have ⟨hp, hn⟩ := q_ne_one_split hx0 hq0 hx
  rw [maoPFin, mul_ne_zero_iff, TauCeti.qPochhammer_ne_zero_iff, TauCeti.qPochhammer_ne_zero_iff]
  exact ⟨hp, hn⟩

private lemma rat_swap_ne_one {F : Type*} [Field F] {x y q : Fˣ} {M : ℤ}
    (hxy : ∀ k ∈ Finset.Icc (-M) M, ((y / x : Fˣ) : F) * (((q ^ k : Fˣ) : F)) ≠ 1) :
    ∀ k ∈ Finset.Icc (-M) M, ((x / y : Fˣ) : F) * (((q ^ k : Fˣ) : F)) ≠ 1 :=
  fun k hk h1 ↦ hxy (-k) (Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hk; omega)) (by
    have hv : (((y / x : Fˣ) : F) * (((q ^ (-k) : Fˣ) : F))) *
        (((x / y : Fˣ) : F) * (((q ^ k : Fˣ) : F))) = 1 := by
      rw [Units.val_div_eq_div_val, Units.val_div_eq_div_val, Units.val_zpow_eq_zpow_val,
        Units.val_zpow_eq_zpow_val, zpow_neg]
      field_simp [x.ne_zero, y.ne_zero, zpow_ne_zero k q.ne_zero]
    rwa [h1, mul_one] at hv)

/-- Nonvanishing of `threePoleDenFactor x y z q N n` under standard unit-root avoidance. -/
theorem threePoleDenFactor_ne_zero {F : Type*} [Field F] {x y z q : Fˣ} {N : ℕ} {n : ℤ}
    (hqq : ∀ k : ℕ, 1 ≤ k → k ≤ 2 * N → (q : F) ^ k ≠ 1)
    (hxy : ∀ k ∈ Finset.Icc (-(2 * (N : ℤ))) (2 * N),
      ((y / x : Fˣ) : F) * (((q ^ k : Fˣ) : F)) ≠ 1)
    (hxz : ∀ k ∈ Finset.Icc (-(2 * (N : ℤ))) (2 * N),
      ((z / x : Fˣ) : F) * (((q ^ k : Fˣ) : F)) ≠ 1)
    (hn : n ∈ Finset.Icc (-(N : ℤ)) N) : threePoleDenFactor x y z q N n ≠ 0 := by
  rw [Finset.mem_Icc] at hn
  have hq_ne : ∀ M ≤ 2 * N, TauCeti.qPochhammer (q : F) (q : F) M ≠ 0 := fun M hM ↦
    TauCeti.qPochhammer_ne_zero_iff.mpr fun k hk ↦ by
      rw [← pow_succ']; exact hqq (k + 1) (by omega) (by omega)
  have hrat_ne : ∀ (w : Fˣ),
      (∀ k ∈ Finset.Icc (-(2 * (N : ℤ))) (2 * N), ((w / x : Fˣ) : F) * (((q ^ k : Fˣ) : F)) ≠ 1) →
      TauCeti.qPochhammer ((w : F) * (↑x⁻¹ : F)) (q : F) (N - n + 1).toNat *
        TauCeti.qPochhammer ((q : F) * (x : F) * (↑w⁻¹ : F)) (q : F) (N + n).toNat ≠ 0 :=
    fun w hw ↦ by
      rw [mul_ne_zero_iff, TauCeti.qPochhammer_ne_zero_iff, TauCeti.qPochhammer_ne_zero_iff]
      refine ⟨fun k hk ↦ ?_, fun k hk h1 ↦ hw (-((k + 1 : ℕ) : ℤ))
        (Finset.mem_Icc.mpr (by omega)) ?_⟩
      · have h0 := hw (k : ℤ) (Finset.mem_Icc.mpr (by omega))
        rwa [Units.val_div_eq_div_val, div_eq_mul_inv, ← Units.val_inv_eq_inv_val,
          Units.val_zpow_eq_zpow_val, zpow_natCast] at h0
      · have hinv : (((w / x : Fˣ) : F) * (((q ^ (-((k + 1 : ℕ) : ℤ)) : Fˣ) : F))) *
            ((q : F) * (x : F) * (↑w⁻¹ : F) * (q : F) ^ k) = 1 := by
          rw [Units.val_div_eq_div_val, Units.val_zpow_eq_zpow_val, zpow_neg, zpow_natCast,
            pow_succ']; field_simp [x.ne_zero, w.ne_zero, pow_ne_zero (k + 1) q.ne_zero]
          exact Units.mul_inv w
        rwa [h1, mul_one] at hinv
  rw [threePoleDenFactor_def]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hq_ne (N - n).toNat (by omega))
    (hq_ne (N + n).toNat (by omega))) (hrat_ne y hxy)) (hrat_ne z hxz)

/-- Finite truncation of `\eqref{chan0}` over any field `F` via dual-number differentiation. -/
theorem finite_mao_chan0 {F : Type*} [Field F] (a b c q : Fˣ) {N : ℕ} (hN : 1 ≤ N)
    (ha : ∀ m ∈ Finset.Icc (-(N : ℤ)) N, (a : F) * (((q ^ m : Fˣ) : F)) ≠ 1)
    (hb : ∀ m ∈ Finset.Icc (-(N : ℤ)) N, (b : F) * (((q ^ m : Fˣ) : F)) ≠ 1)
    (hc : ∀ m ∈ Finset.Icc (-(N : ℤ)) N, (c : F) * (((q ^ m : Fˣ) : F)) ≠ 1)
    (hqq : ∀ k : ℕ, 1 ≤ k → k ≤ 2 * N → (q : F) ^ k ≠ 1)
    (hab : ∀ k ∈ Finset.Icc (-(2 * (N : ℤ))) (2 * N),
      ((b / a : Fˣ) : F) * (((q ^ k : Fˣ) : F)) ≠ 1)
    (hac : ∀ k ∈ Finset.Icc (-(2 * (N : ℤ))) (2 * N),
      ((c / a : Fˣ) : F) * (((q ^ k : Fˣ) : F)) ≠ 1)
    (hbc : ∀ k ∈ Finset.Icc (-(2 * (N : ℤ))) (2 * N),
      ((c / b : Fˣ) : F) * (((q ^ k : Fˣ) : F)) ≠ 1) :
    (xlamFin (a : F) (q : F) N + xlamFin (b : F) (q : F) N + xlamFin (c : F) (q : F) N) /
        threePoleNumFactor a b c q N =
      (∑ n ∈ Finset.Icc (-(N : ℤ)) N,
        maoTermVal (a : F) (b : F) (c : F) (q : F) n / threePoleDenFactor a b c q N n) +
      (∑ n ∈ Finset.Icc (-(N : ℤ)) N,
        maoTermVal (b : F) (c : F) (a : F) (q : F) n / threePoleDenFactor b c a q N n) +
      (∑ n ∈ Finset.Icc (-(N : ℤ)) N,
        maoTermVal (c : F) (a : F) (b : F) (q : F) n / threePoleDenFactor c a b q N n) := by
  let ueps : (DualNumber F)ˣ := ⟨1 + DualNumber.eps, 1 - DualNumber.eps,
    by rw [add_mul, mul_sub, mul_sub, one_mul, mul_one, DualNumber.eps_mul_eps]; ring,
    by rw [sub_mul, mul_add, mul_add, one_mul, mul_one, DualNumber.eps_mul_eps]; ring⟩
  let toD : Fˣ →* (DualNumber F)ˣ := Units.map (inlD F).toMonoidHom
  let xs : Fˣ → (DualNumber F)ˣ := fun x ↦ toD x * ueps
  have htoD_zpow : ∀ (x : Fˣ) (m : ℤ),
      (((toD x ^ m : (DualNumber F)ˣ) : DualNumber F)) = inlD F (((x ^ m : Fˣ) : F)) :=
    fun x m ↦ by rw [← map_zpow toD]; rfl
  have h1_mul : ∀ (x : Fˣ) (m : ℤ),
      1 - (xs x : DualNumber F) * (((toD q ^ m : (DualNumber F)ˣ) : DualNumber F)) =
      inlD F (1 - (x : F) * (((q ^ m : Fˣ) : F))) +
        DualNumber.eps * inlD F (-((x : F) * (((q ^ m : Fˣ) : F)))) := fun x m ↦ by
    rw [show (xs x : DualNumber F) = inlD F (x : F) * (1 + DualNumber.eps) from rfl,
      htoD_zpow, map_sub, map_one, map_neg, map_mul]; ring
  have h1_unit : ∀ {x : Fˣ}, (∀ m ∈ Finset.Icc (-(N : ℤ)) N, (x : F) * (((q ^ m : Fˣ) : F)) ≠ 1) →
      ∀ m ∈ Finset.Icc (-(N : ℤ)) N,
        IsUnit (1 - (xs x : DualNumber F) * (((toD q ^ m : (DualNumber F)ˣ) : DualNumber F))) :=
    fun hx m hm ↦ by rw [h1_mul]; exact (dual_pair_inv (sub_ne_zero.mpr (hx m hm).symm) _).1
  have hrat_unit : ∀ {x y : Fˣ},
      (∀ k ∈ Finset.Icc (-(2 * (N : ℤ))) (2 * N), ((y / x : Fˣ) : F) * (((q ^ k : Fˣ) : F)) ≠ 1) →
      ∀ k ∈ Finset.Icc (-(2 * (N : ℤ))) (2 * N),
        IsUnit (1 - ((xs y / xs x : (DualNumber F)ˣ) : DualNumber F) *
          (((toD q ^ k : (DualNumber F)ˣ) : DualNumber F))) := fun hxy k hk ↦ by
    dsimp [xs]; rw [unit_mul_div_mul_cancel, ← map_div toD, htoD_zpow,
      show (toD (_ / _) : DualNumber F) = inlD F _ from rfl,
      ← map_mul (inlD F), ← map_one (inlD F), ← map_sub (inlD F)]
    exact (inlD F).isUnit_map (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hxy k hk).symm))
  have hqq_unit : ∀ k : ℕ, 1 ≤ k → k ≤ 2 * N → IsUnit (1 - (toD q : DualNumber F) ^ k) :=
    fun k hk1 hk2 ↦ by
      rw [show (toD q : DualNumber F) = inlD F (q : F) from rfl, ← map_pow (inlD F),
        ← map_one (inlD F), ← map_sub (inlD F)]
      exact (inlD F).isUnit_map (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hqq k hk1 hk2).symm))
  have hfin := finite_three_pole_unit (xs a) (xs b) (xs c) (toD q) hN
    (h1_unit ha) (h1_unit hb) (h1_unit hc) hqq_unit (hrat_unit hab) (hrat_unit hac) (hrat_unit hbc)
  have hnum_fac : ∀ (x : Fˣ),
      (∀ m ∈ Finset.Icc (-(N : ℤ)) N, (x : F) * (((q ^ m : Fˣ) : F)) ≠ 1) →
      TauCeti.qPochhammer (xs x : DualNumber F) (toD q : DualNumber F) (N + 1) *
        TauCeti.qPochhammer ((toD q : DualNumber F) * (↑(xs x)⁻¹ : DualNumber F))
          (toD q : DualNumber F) N =
      inlD F (maoPFin (x : F) (q : F) N) +
        DualNumber.eps * inlD F (-(maoPFin (x : F) (q : F) N * xlamFin (x : F) (q : F) N)) :=
    fun x hx ↦ by
      obtain ⟨hx_pos, hx_neg⟩ := q_ne_one_split (N := N) x.ne_zero q.ne_zero fun m hm ↦ by
        simpa only [Units.val_zpow_eq_zpow_val] using hx m hm
      have hi : (toD q : DualNumber F) * (↑(xs x)⁻¹ : DualNumber F) =
          inlD F ((q : F) / (x : F)) * (1 + DualNumber.eps * inlD F (-1)) := by
        dsimp [xs]
        rw [mul_inv_rev, Units.val_mul, show (↑ueps⁻¹ : DualNumber F) = 1 - DualNumber.eps from rfl,
          ← map_inv toD, show (toD x⁻¹ : DualNumber F) = inlD F (↑x⁻¹ : F) from rfl,
          Units.val_inv_eq_inv_val, show (toD q : DualNumber F) = inlD F (q : F) from rfl,
          div_eq_mul_inv, map_mul, map_neg, map_one]; ring
      have hs2 : (∑ k ∈ Finset.range N, (q : F) / (x : F) * (q : F) ^ k /
            (1 - (q : F) / (x : F) * (q : F) ^ k)) =
          ∑ k ∈ Finset.range N, (q : F) ^ (k + 1) / (x : F) / (1 - (q : F) ^ (k + 1) / (x : F)) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']; ring
      rw [hi, show (xs x : DualNumber F) = inlD F (x : F) * (1 + DualNumber.eps * inlD F 1) by
          change inlD F (x : F) * (1 + DualNumber.eps) = _; simp,
        show (toD q : DualNumber F) = inlD F (q : F) from rfl,
        dual_qPochhammer_eps (x : F) (q : F) 1 (N + 1) hx_pos,
        dual_qPochhammer_eps ((q : F) / (x : F)) (q : F) (-1) N hx_neg,
        one_mul, neg_mul, one_mul, one_sub_eps_inlD, one_sub_eps_inlD, neg_neg,
        inlD_mul_one_add_eps, inlD_mul_one_add_eps, dual_pair_mul, maoPFin, xlamFin, hs2]
      refine congrArg₂ (· + ·) rfl (congrArg (DualNumber.eps * inlD F ·) ?_); ring
  let S₁ := xlamFin (a : F) (q : F) N + xlamFin (b : F) (q : F) N + xlamFin (c : F) (q : F) N
  let P₀ := threePoleNumFactor a b c q N
  have hnum_eq : threePoleNumFactor (xs a) (xs b) (xs c) (toD q) N =
      inlD F P₀ + DualNumber.eps * inlD F (-(P₀ * S₁)) := by
    rw [threePoleNumFactor_def, hnum_fac a ha, hnum_fac b hb, hnum_fac c hc,
      dual_pair_mul, dual_pair_mul]
    refine congrArg₂ (· + ·)
      (by simp only [P₀, threePoleNumFactor_def, maoPFin, Units.val_inv_eq_inv_val, div_eq_mul_inv])
      (congrArg (DualNumber.eps * inlD F ·) (by
        dsimp only [P₀, S₁]; rw [threePoleNumFactor_def, maoPFin, maoPFin, maoPFin]
        simp only [Units.val_inv_eq_inv_val, div_eq_mul_inv]; ring))
  have hP_ne : ∀ {x : Fˣ}, (∀ m ∈ Finset.Icc (-(N : ℤ)) N, (x : F) * (((q ^ m : Fˣ) : F)) ≠ 1) →
      maoPFin (x : F) (q : F) N ≠ 0 := fun {x} hx ↦ qPoch_pair_ne_zero x.ne_zero q.ne_zero
    fun m hm ↦ by simpa only [Units.val_zpow_eq_zpow_val] using hx m hm
  have hnum_ne : P₀ ≠ 0 := by
    simpa only [P₀, threePoleNumFactor_def, maoPFin, Units.val_inv_eq_inv_val, div_eq_mul_inv]
      using mul_ne_zero (mul_ne_zero (hP_ne ha) (hP_ne hb)) (hP_ne hc)
  have hnum_inv := dual_pair_inv hnum_ne (-(P₀ * S₁)); rw [← hnum_eq] at hnum_inv
  have hden_eq : ∀ (x y z : Fˣ) (n : ℤ),
      threePoleDenFactor (xs x) (xs y) (xs z) (toD q) N n =
        inlD F (threePoleDenFactor x y z q N n) := fun x y z n ↦ by
    have hdiv : ∀ (v w : Fˣ), (xs v : DualNumber F) * (↑(xs w)⁻¹ : DualNumber F) =
        inlD F ((v : F) * (↑w⁻¹ : F)) := fun v w ↦ by
      rw [← Units.val_mul, ← div_eq_mul_inv]; dsimp [xs]
      rw [unit_mul_div_mul_cancel, ← map_div toD]; change inlD F ((v / w : Fˣ) : F) = _
      rw [Units.val_div_eq_div_val, div_eq_mul_inv, Units.val_inv_eq_inv_val]
    have hdivq : ∀ (v w : Fˣ), (toD q : DualNumber F) * (xs v : DualNumber F) *
        (↑(xs w)⁻¹ : DualNumber F) = inlD F ((q : F) * (v : F) * (↑w⁻¹ : F)) := fun v w ↦ by
      rw [mul_assoc, hdiv v w, show (toD q : DualNumber F) = inlD F (q : F) from rfl,
        ← map_mul, mul_assoc]
    rw [threePoleDenFactor_def, threePoleDenFactor_def, hdiv y x, hdivq x y, hdiv z x, hdivq x z,
      show (toD q : DualNumber F) = inlD F (q : F) from rfl]
    simp only [← map_qPochhammer (inlD F), ← map_mul]
  have hterm_snd : ∀ (x y z : Fˣ),
      (∀ m ∈ Finset.Icc (-(N : ℤ)) N, (x : F) * (((q ^ m : Fˣ) : F)) ≠ 1) →
      (∀ k ∈ Finset.Icc (-(2 * (N : ℤ))) (2 * N), ((y / x : Fˣ) : F) * (((q ^ k : Fˣ) : F)) ≠ 1) →
      (∀ k ∈ Finset.Icc (-(2 * (N : ℤ))) (2 * N), ((z / x : Fˣ) : F) * (((q ^ k : Fˣ) : F)) ≠ 1) →
      threePoleNumFactor (xs x) (xs y) (xs z) (toD q) N =
        threePoleNumFactor (xs a) (xs b) (xs c) (toD q) N →
      ∀ n ∈ Finset.Icc (-(N : ℤ)) N,
        (threePoleFiniteSingle (xs x) (xs y) (xs z) (toD q) N n *
          Ring.inverse (threePoleNumFactor (xs a) (xs b) (xs c) (toD q) N)).snd =
        maoTermVal (x : F) (y : F) (z : F) (q : F) n / threePoleDenFactor x y z q N n :=
    fun x y z hx hxy hxz hnum_eq' n hn ↦ by
      rw [threePoleFiniteSingle_def, ← hnum_eq', show ∀ u₁ u₂ u₃ u₄ : DualNumber F,
          u₁ * u₂ * u₃ * u₄ * Ring.inverse u₃ = (u₁ * u₂ * u₄) * (u₃ * Ring.inverse u₃) by
        intro _ _ _ _; ring, hnum_eq', Ring.mul_inverse_cancel _ hnum_inv.1, mul_one, hden_eq]
      have hd_ne := threePoleDenFactor_ne_zero hqq hxy hxz hn
      have h1x : 1 - (x : F) * (((q ^ n : Fˣ) : F)) ≠ 0 := sub_ne_zero.mpr (hx n hn).symm
      have hrat : xs x ^ 2 * toD q / (xs y * xs z) = toD (x ^ 2 * q / (y * z)) := by
        dsimp [xs]
        rw [group_sq_div_cancel, ← map_pow toD, ← map_mul toD, ← map_mul toD, ← map_div toD]
      let u₀ := (-1 : Fˣ) ^ n * x * q ^ (3 * n * (n + 1) / 2) * (x ^ 2 * q / (y * z)) ^ n
      have hnum_p : ((((-1 : (DualNumber F)ˣ) ^ n * xs x * toD q ^ (3 * n * (n + 1) / 2) *
            (xs x ^ 2 * toD q / (xs y * xs z)) ^ n : (DualNumber F)ˣ) : DualNumber F)) =
          inlD F (u₀ : F) + DualNumber.eps * inlD F (u₀ : F) := by
        rw [hrat, show (-1 : (DualNumber F)ˣ) = toD (-1 : Fˣ) from Units.ext (by simp [toD])]
        have hu : toD (-1 : Fˣ) ^ n * xs x * toD q ^ (3 * n * (n + 1) / 2) *
            toD (x ^ 2 * q / (y * z)) ^ n = toD u₀ * ueps := by
          dsimp [xs, u₀]; simp only [map_mul, map_zpow]; rw [mul_assoc _ _ ueps]
          exact Units.ext (by simp only [Units.val_mul]; ring)
        simpa only [hu, Units.val_mul, show (toD u₀ : DualNumber F) = inlD F (u₀ : F) from rfl,
          show (ueps : DualNumber F) = 1 + DualNumber.eps from rfl, mul_one, map_one] using
          inlD_mul_one_add_eps (u₀ : F) 1
      rw [show Ring.inverse (inlD F (threePoleDenFactor x y z q N n)) =
          inlD F (threePoleDenFactor x y z q N n)⁻¹ + DualNumber.eps * inlD F 0 by
          simpa only [map_zero, mul_zero, add_zero, neg_zero, zero_div] using
            (dual_pair_inv hd_ne 0).2,
        h1_mul, (dual_pair_inv h1x _).2, neg_neg, hnum_p, dual_pair_mul, dual_pair_mul,
        dual_pair_snd, maoTermVal]
      simp only [u₀, Units.val_zpow_eq_zpow_val, Units.val_div_eq_div_val, Units.val_mul,
        Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one] at h1x ⊢
      field_simp [h1x, hd_ne]; ring
  have hmul := congrArg (fun z : DualNumber F ↦
    (z * Ring.inverse (threePoleNumFactor (xs a) (xs b) (xs c) (toD q) N)).snd) hfin
  have hsnd_sum : ∀ (s : Finset ℤ) (g : ℤ → DualNumber F),
      (∑ n ∈ s, g n).snd = ∑ n ∈ s, (g n).snd := fun s g ↦
    map_sum (TrivSqZeroExt.sndHom F F).toAddMonoidHom g s
  rw [one_mul, add_mul, add_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
    TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_add, hsnd_sum, hsnd_sum, hsnd_sum] at hmul
  rw [← show (Ring.inverse (threePoleNumFactor (xs a) (xs b) (xs c) (toD q) N)).snd = S₁ / P₀ by
      rw [hnum_inv.2, dual_pair_snd]; field_simp [hnum_ne], hmul]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun n hn ↦ hterm_snd a b c ha hab hac rfl n hn)
    (Finset.sum_congr rfl fun n hn ↦ hterm_snd b c a hb hbc (rat_swap_ne_one hab)
      (by rw [threePoleNumFactor_def, threePoleNumFactor_def]; ring) n hn))
    (Finset.sum_congr rfl fun n hn ↦ hterm_snd c a b hc (rat_swap_ne_one hac)
      (rat_swap_ne_one hbc) (by rw [threePoleNumFactor_def, threePoleNumFactor_def]; ring) n hn)

end FiniteMaoChan0

end Papers.arxiv_2307_09853
