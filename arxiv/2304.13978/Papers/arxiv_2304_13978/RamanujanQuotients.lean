module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masato Kobayashi, "Applications of
   Ramanujan's work on Eisenstein series", arXiv:2304.13978 (v1),
   https://arxiv.org/abs/2304.13978. Original paper copyright (c) 2023 Masato Kobayashi,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2304_13978.EllipticEisenstein

import PaperLib.NumberTheory.QSeries.ThetaAsymptotics
import Mathlib.NumberTheory.ModularForms.RamanujanFormula

/-!
# Ramanujan's Weighted Pentagonal and Triangular Quotient Identities

This module formalizes Section 2.1 of Masato Kobayashi, *Applications of Ramanujan's work on
Eisenstein series* (`main.tex`, `arXiv:2304.13978v1`):

1. **Weighted pentagonal series $T_{2n}(q)$** (`ramanujanT`): definition on $\mathbb{C}$, Euler's
   pentagonal identity $T_0(q) = (q; q)_\infty = \prod_{n=1}^{\infty} (1 - q^n)$, unit-disc
   analyticity and nonvanishing of $T_0$, the differential recurrence
   $24 q T_{2n}' = T_{2n+2} - T_{2n}$, and Theorem `\label{t1}` expressing $T_{2n} / T_0$ as
   polynomials in $P, Q, R$ for $n = 1, 2, 3, 4$.
2. **Weighted triangular series $F_n(q)$** (`triangularWeightedSeries`): definition on
   $\mathbb{C}$, the Gauss--Jacobi cube identity
   $F_0(q) = \prod_{n=1}^{\infty} (1 - q^n)^3 = (q; q)_\infty^3 = T_0(q)^3$, unit-disc analyticity
   and nonvanishing of $F_0$, the differential recurrence $8 q F_n' = F_{n+2} - F_n$, and Theorem
   `\label{t2}` expressing $F_{2n} / F_0$ as rational polynomials in $P, Q, R$ for
   $n = 1, 2, 3, 4$.

## Main declarations

* `Papers.«arxiv-2304.13978».ramanujanT`,
  `Papers.«arxiv-2304.13978».ramanujanT_zero_eq_qPochhammerInf`,
  `Papers.«arxiv-2304.13978».ramanujanT_zero_eq_tprod`,
  `Papers.«arxiv-2304.13978».ramanujanT_zero_ne_zero`,
  `Papers.«arxiv-2304.13978».twentyfour_mul_q_mul_deriv_ramanujanT`,
  `Papers.«arxiv-2304.13978».ramanujanT_div_zero_identities`.
* `Papers.«arxiv-2304.13978».triangularWeightedSeries`,
  `Papers.«arxiv-2304.13978».triangularWeightedSeries_zero_eq_qPochhammerInf_cube`,
  `Papers.«arxiv-2304.13978».triangularWeightedSeries_zero_eq_tprod_cube`,
  `Papers.«arxiv-2304.13978».triangularWeightedSeries_zero_ne_zero`,
  `Papers.«arxiv-2304.13978».eight_mul_q_mul_deriv_triangularWeightedSeries`,
  `Papers.«arxiv-2304.13978».triangularWeightedSeries_div_zero_identities`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2304.13978v1`):

* Section 2.1 Definition & Pentagonal Recurrence (lines 1353–1373):
  `ramanujanT`, `ramanujanT_zero_eq_qPochhammerInf`, `twentyfour_mul_q_mul_deriv_ramanujanT`.
* Section 2.1 Theorem (`\label{t1}`, lines 1374–1383):
  `ramanujanT_one_div_zero`, `ramanujanT_two_div_zero`, `ramanujanT_three_div_zero`,
  `ramanujanT_four_div_zero`, `ramanujanT_div_zero_identities`.
* Section 2.1 Definition & Gauss--Jacobi / Triangular Recurrence (lines 1389–1409):
  `triangularWeightedSeries`, `triangularWeightedSeries_zero_eq_qPochhammerInf_cube`,
  `triangularWeightedSeries_zero_eq_tprod_cube`, `eight_mul_q_mul_deriv_triangularWeightedSeries`.
* Section 2.1 Theorem (`\label{t2}`, lines 1410–1418):
  `triangularWeightedSeries_two_div_zero`, `triangularWeightedSeries_four_div_zero`,
  `triangularWeightedSeries_six_div_zero`, `triangularWeightedSeries_eight_div_zero`,
  `triangularWeightedSeries_div_zero_identities`.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_13978

open Filter Metric UpperHalfPlane ModularForm QSeries
open scoped Topology

/-! ### 1. Weighted Pentagonal Series $T_{2n}(q)$ and Theorem `\label{t1}` -/

/-- Ramanujan's weighted pentagonal series:
$T_{2n}(q) = 1 + \sum_{k=1}^{\infty} (-1)^k \bigl((6k - 1)^{2n} q^{k(3k - 1)/2} +
(6k + 1)^{2n} q^{k(3k + 1)/2}\bigr)$. -/
def ramanujanT (n : ℕ) (q : ℂ) : ℂ :=
  1 + ∑' k : ℕ+, (-1 : ℂ) ^ (k : ℕ) *
    ((6 * (k : ℂ) - 1) ^ (2 * n) * q ^ ((k : ℕ) * (3 * (k : ℕ) - 1) / 2) +
      (6 * (k : ℂ) + 1) ^ (2 * n) * q ^ ((k : ℕ) * (3 * (k : ℕ) + 1) / 2))

/-- Explicit defining formula for `ramanujanT`. -/
theorem ramanujanT_def (n : ℕ) (q : ℂ) :
    ramanujanT n q = 1 + ∑' k : ℕ+, (-1 : ℂ) ^ (k : ℕ) *
      ((6 * (k : ℂ) - 1) ^ (2 * n) * q ^ ((k : ℕ) * (3 * (k : ℕ) - 1) / 2) +
        (6 * (k : ℂ) + 1) ^ (2 * n) * q ^ ((k : ℕ) * (3 * (k : ℕ) + 1) / 2)) := by rfl

private lemma even_mul_three_mul_sub_one (m : ℕ) : Even (m * (3 * m - 1)) := by
  rcases Nat.even_or_odd m with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact ⟨j * (3 * (j + j) - 1), by ring⟩
  · refine ⟨(2 * j + 1) * (3 * j + 1), ?_⟩
    have h : 1 ≤ 3 * (2 * j + 1) := by omega
    zify [h]; ring

private lemma even_mul_three_mul_add_one (m : ℕ) : Even (m * (3 * m + 1)) := by
  rcases Nat.even_or_odd m with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact ⟨j * (3 * (j + j) + 1), by ring⟩
  · exact ⟨(2 * j + 1) * (3 * j + 2), by ring⟩

private lemma pnat_le_pentagonal_sub (k : ℕ+) : (k : ℕ) ≤ (k : ℕ) * (3 * (k : ℕ) - 1) / 2 := by
  have h2 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (even_mul_three_mul_sub_one (k : ℕ)))
  have hk : 1 ≤ (k : ℕ) := k.2
  have h3 : 2 * (k : ℕ) ≤ (k : ℕ) * (3 * (k : ℕ) - 1) := by
    have : 2 ≤ 3 * (k : ℕ) - 1 := by omega
    nlinarith
  rw [← Nat.mul_le_mul_left_iff two_pos, h2]; exact h3

private lemma pnat_le_pentagonal_add (k : ℕ+) : (k : ℕ) ≤ (k : ℕ) * (3 * (k : ℕ) + 1) / 2 := by
  have h2 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (even_mul_three_mul_add_one (k : ℕ)))
  have hk : 1 ≤ (k : ℕ) := k.2
  rw [← Nat.mul_le_mul_left_iff two_pos, h2]; nlinarith

private lemma pentagonal_pnat (m : ℕ+) :
    pentagonal (m : ℤ) = (m : ℕ) * (3 * (m : ℕ) - 1) / 2 := by
  have hm0 : 1 ≤ (m : ℕ) := m.2
  have hm : 1 ≤ 3 * (m : ℕ) := by omega
  have h1 : 2 * pentagonal (m : ℤ) = (m : ℕ) * (3 * (m : ℕ) - 1) := by
    zify [hm]; exact two_mul_natCast_pentagonal (m : ℤ)
  have h2 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (even_mul_three_mul_sub_one (m : ℕ)))
  exact Nat.eq_of_mul_eq_mul_left two_pos (h1.trans h2.symm)

private lemma pentagonal_neg_pnat (m : ℕ+) :
    pentagonal (-(m : ℤ)) = (m : ℕ) * (3 * (m : ℕ) + 1) / 2 := by
  have h1 : 2 * pentagonal (-(m : ℤ)) = (m : ℕ) * (3 * (m : ℕ) + 1) := by
    zify; exact two_mul_natCast_pentagonal_neg (m : ℤ)
  have h2 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (even_mul_three_mul_add_one (m : ℕ)))
  exact Nat.eq_of_mul_eq_mul_left two_pos (h1.trans h2.symm)

@[simp, grind =]
theorem ramanujanT_zero (n : ℕ) : ramanujanT n 0 = 1 := by
  rw [ramanujanT_def]
  have h1 : ∀ k : ℕ+, (k : ℕ) * (3 * (k : ℕ) - 1) / 2 ≠ 0 :=
    fun k ↦ (lt_of_lt_of_le k.2 (pnat_le_pentagonal_sub k)).ne'
  have h2 : ∀ k : ℕ+, (k : ℕ) * (3 * (k : ℕ) + 1) / 2 ≠ 0 :=
    fun k ↦ (lt_of_lt_of_le k.2 (pnat_le_pentagonal_add k)).ne'
  simp [h1, h2]

private def ramanujanTTerm (n : ℕ) (k : ℕ+) (q : ℂ) : ℂ :=
  (-1 : ℂ) ^ (k : ℕ) *
    ((6 * (k : ℂ) - 1) ^ (2 * n) * q ^ ((k : ℕ) * (3 * (k : ℕ) - 1) / 2) +
      (6 * (k : ℂ) + 1) ^ (2 * n) * q ^ ((k : ℕ) * (3 * (k : ℕ) + 1) / 2))

private lemma norm_six_mul_nat_add_one_le (k : ℕ) :
    ‖6 * (k : ℂ) + 1‖ ≤ 7 * ((k + 1 : ℕ) : ℝ) := by
  refine (norm_add_le (6 * (k : ℂ)) 1).trans ?_
  rw [norm_mul, Complex.norm_ofNat, Complex.norm_natCast, norm_one]; push_cast; linarith

private lemma norm_six_mul_nat_sub_one_le (k : ℕ) :
    ‖6 * (k : ℂ) - 1‖ ≤ 7 * ((k + 1 : ℕ) : ℝ) := by
  refine (norm_sub_le (6 * (k : ℂ)) 1).trans ?_
  rw [norm_mul, Complex.norm_ofNat, Complex.norm_natCast, norm_one]; push_cast; linarith

private lemma norm_ramanujanTTerm_le (n : ℕ) (k : ℕ+) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {w : ℂ} (hw : ‖w‖ ≤ r) :
    ‖ramanujanTTerm n k w‖ ≤ 2 * (7 : ℝ) ^ (2 * n) * ((k : ℝ) ^ (2 * n) * r ^ (k : ℕ)) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := mod_cast k.2
  have hb1 : ‖6 * (k : ℂ) - 1‖ ≤ 7 * (k : ℝ) := by
    refine (norm_sub_le (6 * (k : ℂ)) 1).trans ?_
    rw [norm_mul, Complex.norm_ofNat, Complex.norm_natCast, norm_one]; linarith
  have hb2 : ‖6 * (k : ℂ) + 1‖ ≤ 7 * (k : ℝ) := by
    refine (norm_add_le (6 * (k : ℂ)) 1).trans ?_
    rw [norm_mul, Complex.norm_ofNat, Complex.norm_natCast, norm_one]; linarith
  have hp1 : ‖w‖ ^ ((k : ℕ) * (3 * (k : ℕ) - 1) / 2) ≤ r ^ (k : ℕ) :=
    (pow_le_pow_left₀ (norm_nonneg w) hw _).trans
      (pow_le_pow_of_le_one hr0 hr1.le (pnat_le_pentagonal_sub k))
  have hp2 : ‖w‖ ^ ((k : ℕ) * (3 * (k : ℕ) + 1) / 2) ≤ r ^ (k : ℕ) :=
    (pow_le_pow_left₀ (norm_nonneg w) hw _).trans
      (pow_le_pow_of_le_one hr0 hr1.le (pnat_le_pentagonal_add k))
  dsimp only [ramanujanTTerm]
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, norm_pow]
  have h1 := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hb1 (2 * n)) hp1
    (pow_nonneg (norm_nonneg _) _) (by positivity)
  have h2 := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hb2 (2 * n)) hp2
    (pow_nonneg (norm_nonneg _) _) (by positivity)
  rw [mul_pow] at h1 h2; linarith

private lemma summable_succ_pow_mul_geom (m : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ m * r ^ k := by
  by_cases hr : r = 0
  · subst hr; refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
    rw [Finset.mem_singleton] at hk; simp [hk]
  · have hrn : ‖r‖ < 1 := by simpa only [Real.norm_eq_abs, abs_of_nonneg hr0] using hr1
    have hs := ((summable_norm_pow_mul_geometric_of_norm_lt_one m hrn).comp_injective
      Nat.succ_injective).congr fun k ↦ by
      rw [Function.comp_apply, Real.norm_of_nonneg (by positivity)]
    exact (hs.div_const r).congr fun k ↦ by
      rw [Nat.succ_eq_add_one, pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hr]

private lemma summable_norm_pow_pnat (m : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun k : ℕ+ ↦ (k : ℝ) ^ m * r ^ (k : ℕ) := by
  have hrn : ‖r‖ < 1 := by simpa only [Real.norm_eq_abs, abs_of_nonneg hr0] using hr1
  exact ((summable_norm_pow_mul_geometric_of_norm_lt_one m hrn).comp_injective
    PNat.coe_injective).congr fun k ↦ by
    dsimp only [Function.comp_apply]; rw [Real.norm_of_nonneg (by positivity)]

/-- Absolute summability of the series defining `ramanujanT n q` for $\lVert q \rVert < 1$. -/
theorem summable_norm_ramanujanT_term (n : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun k : ℕ+ ↦ ‖(-1 : ℂ) ^ (k : ℕ) *
      ((6 * (k : ℂ) - 1) ^ (2 * n) * q ^ ((k : ℕ) * (3 * (k : ℕ) - 1) / 2) +
        (6 * (k : ℂ) + 1) ^ (2 * n) * q ^ ((k : ℕ) * (3 * (k : ℕ) + 1) / 2))‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun k ↦ norm_ramanujanTTerm_le n k (norm_nonneg q) hq le_rfl)
    ((summable_norm_pow_pnat (2 * n) (norm_nonneg q) hq).mul_left (2 * (7 : ℝ) ^ (2 * n)))

/-- Bilateral $\mathbb{Z}$-indexed form of `ramanujanT`: for $\lVert q \rVert < 1$,
$T_{2n}(q) = \sum_{k \in \mathbb{Z}} (-1)^k (6k - 1)^{2n} q^{k(3k - 1)/2}$. -/
theorem ramanujanT_eq_tsum_int (n : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanT n q =
      ∑' k : ℤ, (-1 : ℂ) ^ k * (6 * (k : ℂ) - 1) ^ (2 * n) * q ^ pentagonal k := by
  have hle_nat : ∀ k : ℕ, k ≤ pentagonal (k : ℤ) := fun k ↦ by
    rcases k with _ | m
    · simp
    · let p : ℕ+ := ⟨m + 1, Nat.succ_pos m⟩
      have hp : (p : ℕ) = m + 1 := rfl
      rw [← hp, pentagonal_pnat p]; exact pnat_le_pentagonal_sub p
  have hle_neg : ∀ k : ℕ, k ≤ pentagonal (-(k : ℤ)) := fun k ↦ by
    rcases k with _ | m
    · simp
    · let p : ℕ+ := ⟨m + 1, Nat.succ_pos m⟩
      have hp : (p : ℕ) = m + 1 := rfl
      rw [← hp, pentagonal_neg_pnat p]; exact pnat_le_pentagonal_add p
  have hs_geom : Summable fun k : ℕ ↦
      (7 : ℝ) ^ (2 * n) * (((k + 1 : ℕ) : ℝ) ^ (2 * n) * ‖q‖ ^ k) :=
    (summable_succ_pow_mul_geom (2 * n) (norm_nonneg q) hq).mul_left ((7 : ℝ) ^ (2 * n))
  let f : ℤ → ℂ := fun k ↦ (-1 : ℂ) ^ k * (6 * (k : ℂ) - 1) ^ (2 * n) * q ^ pentagonal k
  have hz : Summable f := by
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨Summable.of_norm_bounded hs_geom fun k ↦ ?_,
      Summable.of_norm_bounded hs_geom fun k ↦ ?_⟩
    · dsimp only [f]
      simp only [Int.cast_natCast, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
        norm_pow]
      have hmul := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_six_mul_nat_sub_one_le k)
        (2 * n)) (pow_le_pow_of_le_one (norm_nonneg q) hq.le (hle_nat k))
        (pow_nonneg (norm_nonneg q) _) (by positivity)
      rw [mul_pow, mul_assoc] at hmul; exact hmul
    · dsimp only [f]
      simp only [Int.cast_neg, Int.cast_natCast, norm_mul, norm_zpow, norm_neg, norm_one,
        one_zpow, one_mul, norm_pow]
      have hb : ‖6 * -(k : ℂ) - 1‖ ≤ 7 * ((k + 1 : ℕ) : ℝ) := by
        rw [show 6 * -(k : ℂ) - 1 = -(6 * (k : ℂ) + 1) by ring, norm_neg]
        exact norm_six_mul_nat_add_one_le k
      have hmul := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hb (2 * n))
        (pow_le_pow_of_le_one (norm_nonneg q) hq.le (hle_neg k))
        (pow_nonneg (norm_nonneg q) _) (by positivity)
      rw [mul_pow, mul_assoc] at hmul; exact hmul
  have hz_pos : Summable fun m : ℕ+ ↦ f m :=
    hz.comp_injective fun _ _ h ↦ PNat.coe_injective (Int.natCast_inj.mp h)
  have hz_neg : Summable fun m : ℕ+ ↦ f (-m) :=
    hz.comp_injective fun _ _ h ↦ PNat.coe_injective (Int.natCast_inj.mp (neg_inj.mp h))
  rw [ramanujanT_def]
  change (1 : ℂ) + ∑' m : ℕ+, ramanujanTTerm n m q = ∑' k : ℤ, f k
  rw [tsum_int_eq_zero_add_tsum_pnat hz, add_assoc, ← hz_pos.tsum_add hz_neg]
  congr 1
  · simp [f, pentagonal_def]
  · refine tsum_congr fun m ↦ ?_
    dsimp only [f, ramanujanTTerm]
    have hs1 : (-1 : ℂ) ^ (m : ℤ) = (-1 : ℂ) ^ (m : ℕ) := zpow_natCast (-1 : ℂ) (m : ℕ)
    have hs2 : (-1 : ℂ) ^ (-(m : ℤ)) = (-1 : ℂ) ^ (m : ℕ) := by
      rw [zpow_neg, hs1, ← inv_pow, inv_neg, inv_one]
    have hev : (6 * -(m : ℂ) - 1) ^ (2 * n) = (6 * (m : ℂ) + 1) ^ (2 * n) := by
      rw [show 6 * -(m : ℂ) - 1 = -(6 * (m : ℂ) + 1) by ring, (even_two_mul n).neg_pow]
    rw [pentagonal_pnat m, pentagonal_neg_pnat m, hs1, hs2]
    simp only [Int.cast_neg, Int.cast_natCast, hev]
    ring

/-- **Euler's pentagonal identity for $T_0$**: for $\lVert q \rVert < 1$,
$T_0(q) = (q; q)_\infty$. -/
theorem ramanujanT_zero_eq_qPochhammerInf {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanT 0 q = TauCeti.qPochhammerInf q q := by
  rw [ramanujanT_eq_tsum_int 0 hq, ← QCalculus.tsum_pentagonal_eq_qPochhammerInf hq]
  refine tsum_congr fun k ↦ ?_
  rw [mul_zero, pow_zero, mul_one]
  by_cases hq0 : q = 0
  · subst hq0
    rcases eq_or_ne k 0 with rfl | hk
    · simp [pentagonal_def]
    · have hp : 2 ≤ k * (3 * k - 1) := by rcases lt_or_gt_of_ne hk with h | h <;> nlinarith
      have hp2 : 0 < k * (3 * k - 1) / 2 := by omega
      have hp1 : 0 < pentagonal k := by
        exact_mod_cast (natCast_pentagonal k).symm ▸ (by omega : (0 : ℤ) < k * (3 * k - 1) / 2)
      rw [zero_pow hp1.ne', zero_zpow _ hp2.ne']
  · rw [← zpow_natCast q (pentagonal k), natCast_pentagonal]

/-- Infinite-product representation $T_0(q) = \prod_{n=1}^{\infty} (1 - q^n)$ for
$\lVert q \rVert < 1$. -/
theorem ramanujanT_zero_eq_tprod {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanT 0 q = ∏' n : ℕ+, (1 - q ^ (n : ℕ)) := by
  rw [ramanujanT_zero_eq_qPochhammerInf hq, qPochhammerInf_self_eq_tprod_pnat hq]

/-- Nonvanishing of $T_0(q)$ on the open unit disc: `ramanujanT 0 q ≠ 0` for
$\lVert q \rVert < 1$. -/
theorem ramanujanT_zero_ne_zero {q : ℂ} (hq : ‖q‖ < 1) : ramanujanT 0 q ≠ 0 := by
  rw [ramanujanT_zero_eq_qPochhammerInf hq]
  exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq

/-- `ramanujanT n` is differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_ramanujanT (n : ℕ) :
    DifferentiableOn ℂ (ramanujanT n) (Metric.ball (0 : ℂ) 1) := by
  intro q hq
  have hqn : ‖q‖ < 1 := mem_ball_zero_iff.mp hq
  let r : ℝ := (‖q‖ + 1) / 2
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hqr : q ∈ Metric.ball (0 : ℂ) r := mem_ball_zero_iff.mpr (by dsimp [r]; linarith)
  have hdiff : DifferentiableOn ℂ (fun w ↦ ∑' k : ℕ+, ramanujanTTerm n k w)
      (Metric.ball (0 : ℂ) r) :=
    Complex.differentiableOn_tsum_of_summable_norm
      ((summable_norm_pow_pnat (2 * n) hr0.le hr1).mul_left (2 * (7 : ℝ) ^ (2 * n)))
      (fun k ↦ (by unfold ramanujanTTerm; fun_prop :
        Differentiable ℂ (ramanujanTTerm n k)).differentiableOn)
      Metric.isOpen_ball
      fun k w hw ↦ norm_ramanujanTTerm_le n k hr0.le hr1 (mem_ball_zero_iff.mp hw).le
  have hd_at : DifferentiableAt ℂ (ramanujanT n) q := by
    rw [show ramanujanT n = fun w ↦ 1 + ∑' k : ℕ+, ramanujanTTerm n k w from
      funext (ramanujanT_def n)]
    exact (differentiableAt_const (1 : ℂ)).fun_add
      (hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds hqr))
  exact hd_at.differentiableWithinAt

/-- `ramanujanT n` is complex analytic on `Metric.ball (0 : ℂ) 1`. -/
theorem analyticOnNhd_ramanujanT (n : ℕ) :
    AnalyticOnNhd ℂ (ramanujanT n) (Metric.ball (0 : ℂ) 1) :=
  (differentiableOn_ramanujanT n).analyticOnNhd Metric.isOpen_ball

/-- `ramanujanT n` is differentiable at every point with $\lVert q \rVert < 1$. -/
theorem differentiableAt_ramanujanT (n : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    DifferentiableAt ℂ (ramanujanT n) q :=
  (analyticOnNhd_ramanujanT n q (mem_ball_zero_iff.mpr hq)).differentiableAt

private lemma twentyfour_mul_pentagonal_sub (k : ℕ+) :
    (24 : ℂ) * (((k : ℕ) * (3 * (k : ℕ) - 1) / 2 : ℕ) : ℂ) = (6 * (k : ℂ) - 1) ^ 2 - 1 := by
  have h2 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (even_mul_three_mul_sub_one (k : ℕ)))
  have hk0 : 1 ≤ (k : ℕ) := k.2
  have hk : 1 ≤ 3 * (k : ℕ) := by omega
  have h2C : (2 : ℂ) * (((k : ℕ) * (3 * (k : ℕ) - 1) / 2 : ℕ) : ℂ) =
      (k : ℂ) * (3 * (k : ℂ) - 1) := by
    simpa [Nat.cast_sub hk] using congrArg (Nat.cast : ℕ → ℂ) h2
  calc
    (24 : ℂ) * (((k : ℕ) * (3 * (k : ℕ) - 1) / 2 : ℕ) : ℂ)
        = 12 * (2 * (((k : ℕ) * (3 * (k : ℕ) - 1) / 2 : ℕ) : ℂ)) := by ring
    _ = 12 * ((k : ℂ) * (3 * (k : ℂ) - 1)) := by rw [h2C]
    _ = (6 * (k : ℂ) - 1) ^ 2 - 1 := by ring

private lemma twentyfour_mul_pentagonal_add (k : ℕ+) :
    (24 : ℂ) * (((k : ℕ) * (3 * (k : ℕ) + 1) / 2 : ℕ) : ℂ) = (6 * (k : ℂ) + 1) ^ 2 - 1 := by
  have h2 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (even_mul_three_mul_add_one (k : ℕ)))
  have h2C : (2 : ℂ) * (((k : ℕ) * (3 * (k : ℕ) + 1) / 2 : ℕ) : ℂ) =
      (k : ℂ) * (3 * (k : ℂ) + 1) := by exact_mod_cast h2
  calc
    (24 : ℂ) * (((k : ℕ) * (3 * (k : ℕ) + 1) / 2 : ℕ) : ℂ)
        = 12 * (2 * (((k : ℕ) * (3 * (k : ℕ) + 1) / 2 : ℕ) : ℂ)) := by ring
    _ = 12 * ((k : ℂ) * (3 * (k : ℂ) + 1)) := by rw [h2C]
    _ = (6 * (k : ℂ) + 1) ^ 2 - 1 := by ring

/-- Differential recurrence for `ramanujanT`: for every $n \in \mathbb{N}$ and
$\lVert q \rVert < 1$, $24 q T_{2n}'(q) = T_{2n+2}(q) - T_{2n}(q)$. -/
theorem twentyfour_mul_q_mul_deriv_ramanujanT (n : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    24 * q * deriv (ramanujanT n) q = ramanujanT (n + 1) q - ramanujanT n q := by
  let r : ℝ := (‖q‖ + 1) / 2
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hqr : q ∈ Metric.ball (0 : ℂ) r := mem_ball_zero_iff.mpr (by dsimp [r]; linarith)
  have hderiv_sum := Complex.hasSum_deriv_of_summable_norm
    ((summable_norm_pow_pnat (2 * n) hr0.le hr1).mul_left (2 * (7 : ℝ) ^ (2 * n)))
    (fun k ↦ (by unfold ramanujanTTerm; fun_prop :
      Differentiable ℂ (ramanujanTTerm n k)).differentiableOn)
    Metric.isOpen_ball
    (fun k w hw ↦ norm_ramanujanTTerm_le n k hr0.le hr1 (mem_ball_zero_iff.mp hw).le) hqr
  have hderiv_eq : deriv (ramanujanT n) q = deriv (fun w ↦ ∑' k : ℕ+, ramanujanTTerm n k w) q := by
    rw [show ramanujanT n = fun w ↦ 1 + ∑' k : ℕ+, ramanujanTTerm n k w from
      funext (ramanujanT_def n), deriv_const_add]
  have hmul : HasSum (fun k : ℕ+ ↦ 24 * q * deriv (ramanujanTTerm n k) q)
      (24 * q * deriv (ramanujanT n) q) := by
    rw [hderiv_eq]; exact hderiv_sum.mul_left (24 * q)
  have hsum : (∑' k : ℕ+, ramanujanTTerm (n + 1) k q) - (∑' k : ℕ+, ramanujanTTerm n k q) =
      ramanujanT (n + 1) q - ramanujanT n q := by
    rw [ramanujanT_def (n + 1), ramanujanT_def n]
    change _ = (1 + ∑' k : ℕ+, ramanujanTTerm (n + 1) k q) -
      (1 + ∑' k : ℕ+, ramanujanTTerm n k q)
    ring
  have hdiff : HasSum (fun k : ℕ+ ↦ ramanujanTTerm (n + 1) k q - ramanujanTTerm n k q)
      (ramanujanT (n + 1) q - ramanujanT n q) := by
    rw [← hsum]
    exact ((summable_norm_ramanujanT_term (n + 1) hq).of_norm.hasSum).sub
      ((summable_norm_ramanujanT_term n hq).of_norm.hasSum)
  refine hmul.unique (hdiff.congr_fun fun k ↦ ?_)
  set e₁ : ℕ := (k : ℕ) * (3 * (k : ℕ) - 1) / 2
  set e₂ : ℕ := (k : ℕ) * (3 * (k : ℕ) + 1) / 2
  have hdt : HasDerivAt (ramanujanTTerm n k)
      ((-1 : ℂ) ^ (k : ℕ) * ((6 * (k : ℂ) - 1) ^ (2 * n) * ((e₁ : ℂ) * q ^ (e₁ - 1)) +
        (6 * (k : ℂ) + 1) ^ (2 * n) * ((e₂ : ℂ) * q ^ (e₂ - 1)))) q :=
    ((((hasDerivAt_pow e₁ q).const_mul _).add ((hasDerivAt_pow e₂ q).const_mul _)).const_mul _)
  rw [hdt.deriv]
  have hq1 : q * q ^ (e₁ - 1) = q ^ e₁ :=
    by rw [← pow_succ', Nat.sub_add_cancel (lt_of_lt_of_le k.2 (pnat_le_pentagonal_sub k))]
  have hq2 : q * q ^ (e₂ - 1) = q ^ e₂ :=
    by rw [← pow_succ', Nat.sub_add_cancel (lt_of_lt_of_le k.2 (pnat_le_pentagonal_add k))]
  calc
    24 * q * ((-1 : ℂ) ^ (k : ℕ) * ((6 * (k : ℂ) - 1) ^ (2 * n) * ((e₁ : ℂ) * q ^ (e₁ - 1)) +
          (6 * (k : ℂ) + 1) ^ (2 * n) * ((e₂ : ℂ) * q ^ (e₂ - 1))))
        = (-1 : ℂ) ^ (k : ℕ) *
            ((6 * (k : ℂ) - 1) ^ (2 * n) * (24 * (e₁ : ℂ)) * (q * q ^ (e₁ - 1)) +
              (6 * (k : ℂ) + 1) ^ (2 * n) * (24 * (e₂ : ℂ)) * (q * q ^ (e₂ - 1))) := by ring
    _ = (-1 : ℂ) ^ (k : ℕ) *
          ((6 * (k : ℂ) - 1) ^ (2 * n) * ((6 * (k : ℂ) - 1) ^ 2 - 1) * q ^ e₁ +
            (6 * (k : ℂ) + 1) ^ (2 * n) * ((6 * (k : ℂ) + 1) ^ 2 - 1) * q ^ e₂) := by
          rw [hq1, hq2, twentyfour_mul_pentagonal_sub k, twentyfour_mul_pentagonal_add k]
    _ = ramanujanTTerm (n + 1) k q - ramanujanTTerm n k q := by
          dsimp only [ramanujanTTerm, e₁, e₂]
          rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add, pow_add]; ring

/-- Base identity $T_2(q) = P(q)\,T_0(q)$ for $\lVert q \rVert < 1$. -/
theorem ramanujanT_one_eq_mul {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanT 1 q = ramanujanP q * ramanujanT 0 q := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  · set τ : ℍ := ⟨Function.Periodic.invQParam 1 q,
      Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos hq hq0⟩
    have hqτ : Function.Periodic.qParam 1 (τ : ℂ) = q :=
      Function.Periodic.qParam_right_inv one_ne_zero hq0
    have hev : ModularForm.eta =ᶠ[𝓝 (τ : ℂ)]
        fun w ↦ Function.Periodic.qParam 24 w * ramanujanT 0 (Function.Periodic.qParam 1 w) := by
      filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with w hw
      have hqw : ‖Function.Periodic.qParam 1 w‖ < 1 := by
        simpa using UpperHalfPlane.norm_qParam_lt_one 1 ⟨w, hw⟩
      rw [ModularForm.eta, ramanujanT_zero_eq_qPochhammerInf hqw, qPochhammerInf_self_eq_tprod hqw]
    have hlog_eq : logDeriv ModularForm.eta (τ : ℂ) =
        logDeriv (fun w ↦ Function.Periodic.qParam 24 w *
          ramanujanT 0 (Function.Periodic.qParam 1 w)) (τ : ℂ) := by
      simp only [logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
    have hd_q24 := (TauCeti.Periodic.hasDerivAt_qParam 24 (τ : ℂ)).differentiableAt
    have hd_q1 := (TauCeti.Periodic.hasDerivAt_qParam 1 (τ : ℂ)).differentiableAt
    have hd_T0 : DifferentiableAt ℂ (ramanujanT 0) (Function.Periodic.qParam 1 (τ : ℂ)) := by
      rw [hqτ]; exact differentiableAt_ramanujanT 0 hq
    have hlog_mul : logDeriv (fun w ↦ Function.Periodic.qParam 24 w *
          ramanujanT 0 (Function.Periodic.qParam 1 w)) (τ : ℂ) =
        logDeriv (Function.Periodic.qParam 24) (τ : ℂ) +
          logDeriv (ramanujanT 0 ∘ Function.Periodic.qParam 1) (τ : ℂ) :=
      logDeriv_fun_mul (τ : ℂ) (Function.Periodic.qParam_ne_zero _)
        (by rw [hqτ]; exact ramanujanT_zero_ne_zero hq) hd_q24 (hd_T0.comp (τ : ℂ) hd_q1)
    have hE2 := ModularForm.logDeriv_eta_eq_E2 τ
    rw [hlog_eq, hlog_mul, logDeriv_comp hd_T0 hd_q1, ModularForm.logDeriv_qParam 24 (τ : ℂ),
      TauCeti.Periodic.deriv_qParam 1 (τ : ℂ), hqτ, ← ramanujanP_qParam τ, hqτ,
      logDeriv_apply] at hE2
    have hpiI : (Real.pi : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero
    have hP_rel : 1 + 24 * q * deriv (ramanujanT 0) q / ramanujanT 0 q = ramanujanP q := by
      refine mul_left_cancel₀ (show ((Real.pi : ℂ) * Complex.I / 12 : ℂ) ≠ 0 from
        div_ne_zero hpiI (by norm_num)) ?_
      rw [← hE2]; simp only [Complex.ofReal_one, div_one, Complex.ofReal_ofNat]; ring
    have hrec := twentyfour_mul_q_mul_deriv_ramanujanT 0 hq
    have hT0_q_ne := ramanujanT_zero_ne_zero hq
    calc
      ramanujanT 1 q = ramanujanT 0 q + 24 * q * deriv (ramanujanT 0) q := by
        linear_combination -hrec
      _ = (1 + 24 * q * deriv (ramanujanT 0) q / ramanujanT 0 q) * ramanujanT 0 q := by
        field_simp [hT0_q_ne]
      _ = ramanujanP q * ramanujanT 0 q := by rw [hP_rel]

private lemma ramanujanT_succ_eq_of_eqOn {n : ℕ} {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    (hT : ∀ w : ℂ, ‖w‖ < 1 → ramanujanT n w = g w * ramanujanT 0 w)
    {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanT (n + 1) q = (24 * q * deriv g q + g q * ramanujanP q) * ramanujanT 0 q := by
  have hev : ramanujanT n =ᶠ[𝓝 q] fun w ↦ g w * ramanujanT 0 w := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hq)] with w hw
    exact hT w (mem_ball_zero_iff.mp hw)
  have hg_at := hg.differentiableAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hq))
  have hd : deriv (ramanujanT n) q = deriv g q * ramanujanT 0 q + g q * deriv (ramanujanT 0) q := by
    rw [hev.deriv_eq, deriv_fun_mul hg_at (differentiableAt_ramanujanT 0 hq)]
  have hrec_n := twentyfour_mul_q_mul_deriv_ramanujanT n hq
  have hrec_0 := twentyfour_mul_q_mul_deriv_ramanujanT 0 hq
  rw [zero_add] at hrec_0; rw [hd] at hrec_n
  linear_combination -hrec_n + g q * hrec_0 + hT q hq + g q * ramanujanT_one_eq_mul hq

/-- Division-free identity $T_4(q) = (3 P(q)^2 - 2 Q(q))\,T_0(q)$ for $\lVert q \rVert < 1$. -/
theorem ramanujanT_two_eq_mul {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanT 2 q = (3 * ramanujanP q ^ 2 - 2 * ramanujanQ q) * ramanujanT 0 q := by
  have hdiff : DifferentiableOn ℂ ramanujanP (Metric.ball (0 : ℂ) 1) := fun w hw ↦
    (differentiableAt_ramanujanP (mem_ball_zero_iff.mp hw)).differentiableWithinAt
  rw [ramanujanT_succ_eq_of_eqOn hdiff (fun w hw ↦ ramanujanT_one_eq_mul hw) hq]
  linear_combination (24 * ramanujanT 0 q) * mul_deriv_ramanujanP hq

/-- Division-free identity $T_6(q) = (15 P(q)^3 - 30 P(q) Q(q) + 16 R(q))\,T_0(q)$ for
$\lVert q \rVert < 1$. -/
theorem ramanujanT_three_eq_mul {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanT 3 q =
      (15 * ramanujanP q ^ 3 - 30 * ramanujanP q * ramanujanQ q +
        16 * ramanujanR q) * ramanujanT 0 q := by
  let g : ℂ → ℂ := fun w ↦ 3 * ramanujanP w ^ 2 - 2 * ramanujanQ w
  have hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) := fun w hw ↦ by
    have hP := differentiableAt_ramanujanP (mem_ball_zero_iff.mp hw)
    have hQ := differentiableAt_ramanujanQ (mem_ball_zero_iff.mp hw)
    exact (((hP.fun_pow 2).const_mul 3).fun_sub (hQ.const_mul 2)).differentiableWithinAt
  have hP := differentiableAt_ramanujanP hq
  have hQ := differentiableAt_ramanujanQ hq
  have hd : deriv g q = 6 * ramanujanP q * deriv ramanujanP q - 2 * deriv ramanujanQ q := by
    dsimp only [g]
    rw [deriv_fun_sub ((hP.fun_pow 2).const_mul 3) (hQ.const_mul 2),
      deriv_const_mul _ (hP.fun_pow 2), deriv_const_mul _ hQ, deriv_fun_pow hP 2]
    norm_num; ring
  rw [ramanujanT_succ_eq_of_eqOn hg (fun w hw ↦ ramanujanT_two_eq_mul hw) hq, hd]
  dsimp only [g]
  linear_combination (144 * ramanujanP q * ramanujanT 0 q) * mul_deriv_ramanujanP hq -
    (48 * ramanujanT 0 q) * mul_deriv_ramanujanQ hq

/-- Division-free identity
$T_8(q) = (105 P(q)^4 - 420 P(q)^2 Q(q) + 448 P(q) R(q) - 132 Q(q)^2)\,T_0(q)$ for
$\lVert q \rVert < 1$. -/
theorem ramanujanT_four_eq_mul {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanT 4 q =
      (105 * ramanujanP q ^ 4 - 420 * ramanujanP q ^ 2 * ramanujanQ q +
        448 * ramanujanP q * ramanujanR q - 132 * ramanujanQ q ^ 2) * ramanujanT 0 q := by
  let g : ℂ → ℂ := fun w ↦
    15 * ramanujanP w ^ 3 - 30 * (ramanujanP w * ramanujanQ w) + 16 * ramanujanR w
  have hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) := fun w hw ↦ by
    have hP := differentiableAt_ramanujanP (mem_ball_zero_iff.mp hw)
    have hQ := differentiableAt_ramanujanQ (mem_ball_zero_iff.mp hw)
    have hR := differentiableAt_ramanujanR (mem_ball_zero_iff.mp hw)
    exact ((((hP.fun_pow 3).const_mul 15).fun_sub
      ((hP.fun_mul hQ).const_mul 30)).fun_add (hR.const_mul 16)).differentiableWithinAt
  have hP := differentiableAt_ramanujanP hq
  have hQ := differentiableAt_ramanujanQ hq
  have hR := differentiableAt_ramanujanR hq
  have hd : deriv g q =
      45 * ramanujanP q ^ 2 * deriv ramanujanP q -
        30 * (deriv ramanujanP q * ramanujanQ q + ramanujanP q * deriv ramanujanQ q) +
        16 * deriv ramanujanR q := by
    dsimp only [g]
    rw [deriv_fun_add (((hP.fun_pow 3).const_mul 15).fun_sub ((hP.fun_mul hQ).const_mul 30))
        (hR.const_mul 16),
      deriv_fun_sub ((hP.fun_pow 3).const_mul 15) ((hP.fun_mul hQ).const_mul 30),
      deriv_const_mul _ (hP.fun_pow 3), deriv_const_mul _ (hP.fun_mul hQ),
      deriv_const_mul _ hR, deriv_fun_pow hP 3, deriv_fun_mul hP hQ]
    norm_num; ring
  rw [ramanujanT_succ_eq_of_eqOn hg (fun w hw ↦ by
      simpa only [mul_assoc] using ramanujanT_three_eq_mul hw) hq, hd]
  dsimp only [g]
  linear_combination ((1080 * ramanujanP q ^ 2 - 720 * ramanujanQ q) * ramanujanT 0 q) *
      mul_deriv_ramanujanP hq -
    (720 * ramanujanP q * ramanujanT 0 q) * mul_deriv_ramanujanQ hq +
    (384 * ramanujanT 0 q) * mul_deriv_ramanujanR hq

/-- Quotient identity $T_2(q) / T_0(q) = P(q)$ for $\lVert q \rVert < 1$. -/
theorem ramanujanT_one_div_zero {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanT 1 q / ramanujanT 0 q = ramanujanP q :=
  div_eq_of_eq_mul (ramanujanT_zero_ne_zero hq) (ramanujanT_one_eq_mul hq)

/-- Quotient identity $T_4(q) / T_0(q) = 3 P(q)^2 - 2 Q(q)$ for $\lVert q \rVert < 1$. -/
theorem ramanujanT_two_div_zero {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanT 2 q / ramanujanT 0 q = 3 * ramanujanP q ^ 2 - 2 * ramanujanQ q :=
  div_eq_of_eq_mul (ramanujanT_zero_ne_zero hq) (ramanujanT_two_eq_mul hq)

/-- Quotient identity $T_6(q) / T_0(q) = 15 P(q)^3 - 30 P(q) Q(q) + 16 R(q)$ for
$\lVert q \rVert < 1$. -/
theorem ramanujanT_three_div_zero {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanT 3 q / ramanujanT 0 q =
      15 * ramanujanP q ^ 3 - 30 * ramanujanP q * ramanujanQ q + 16 * ramanujanR q :=
  div_eq_of_eq_mul (ramanujanT_zero_ne_zero hq) (ramanujanT_three_eq_mul hq)

/-- Quotient identity
$T_8(q) / T_0(q) = 105 P(q)^4 - 420 P(q)^2 Q(q) + 448 P(q) R(q) - 132 Q(q)^2$ for
$\lVert q \rVert < 1$. -/
theorem ramanujanT_four_div_zero {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanT 4 q / ramanujanT 0 q =
      105 * ramanujanP q ^ 4 - 420 * ramanujanP q ^ 2 * ramanujanQ q +
        448 * ramanujanP q * ramanujanR q - 132 * ramanujanQ q ^ 2 :=
  div_eq_of_eq_mul (ramanujanT_zero_ne_zero hq) (ramanujanT_four_eq_mul hq)

/-- **Theorem `\label{t1}`**: Ramanujan's $T_{2n}/T_0$ polynomial formulas for $n = 1, 2, 3, 4$ on
$\lVert q \rVert < 1$. -/
theorem ramanujanT_div_zero_identities {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanT 1 q / ramanujanT 0 q = ramanujanP q ∧
      ramanujanT 2 q / ramanujanT 0 q = 3 * ramanujanP q ^ 2 - 2 * ramanujanQ q ∧
      ramanujanT 3 q / ramanujanT 0 q =
        15 * ramanujanP q ^ 3 - 30 * ramanujanP q * ramanujanQ q + 16 * ramanujanR q ∧
      ramanujanT 4 q / ramanujanT 0 q =
        105 * ramanujanP q ^ 4 - 420 * ramanujanP q ^ 2 * ramanujanQ q +
          448 * ramanujanP q * ramanujanR q - 132 * ramanujanQ q ^ 2 :=
  ⟨ramanujanT_one_div_zero hq, ramanujanT_two_div_zero hq, ramanujanT_three_div_zero hq,
    ramanujanT_four_div_zero hq⟩

/-! ### 2. Weighted Triangular Series $F_n(q)$ and Theorem `\label{t2}` -/

/-- Ramanujan's weighted triangular series:
$F_n(q) = \sum_{k=0}^{\infty} (-1)^k (2k + 1)^{n + 1} q^{k(k + 1)/2}$. -/
def triangularWeightedSeries (n : ℕ) (q : ℂ) : ℂ :=
  ∑' k : ℕ, (-1 : ℂ) ^ k * (2 * (k : ℂ) + 1) ^ (n + 1) * q ^ (k * (k + 1) / 2)

/-- Explicit defining formula for `triangularWeightedSeries`. -/
theorem triangularWeightedSeries_def (n : ℕ) (q : ℂ) :
    triangularWeightedSeries n q =
      ∑' k : ℕ, (-1 : ℂ) ^ k * (2 * (k : ℂ) + 1) ^ (n + 1) * q ^ (k * (k + 1) / 2) := by rfl

private lemma nat_le_tri (k : ℕ) : k ≤ k * (k + 1) / 2 := by
  have h2 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))
  rcases k with _ | m
  · simp
  · rw [← Nat.mul_le_mul_left_iff two_pos, h2]; nlinarith

@[simp, grind =]
theorem triangularWeightedSeries_zero (n : ℕ) : triangularWeightedSeries n 0 = 1 := by
  rw [triangularWeightedSeries_def, tsum_eq_single 0]
  · simp
  · intro k hk
    have hpos : 0 < k * (k + 1) / 2 := lt_of_lt_of_le (Nat.pos_of_ne_zero hk) (nat_le_tri k)
    rw [zero_pow hpos.ne', mul_zero]

private def triangularWeightedTerm (n k : ℕ) (q : ℂ) : ℂ :=
  (-1 : ℂ) ^ k * (2 * (k : ℂ) + 1) ^ (n + 1) * q ^ (k * (k + 1) / 2)

private lemma norm_triangularWeightedTerm_le (n k : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {w : ℂ} (hw : ‖w‖ ≤ r) :
    ‖triangularWeightedTerm n k w‖ ≤
      (3 : ℝ) ^ (n + 1) * (((k + 1 : ℕ) : ℝ) ^ (n + 1) * r ^ k) := by
  have hb : ‖2 * (k : ℂ) + 1‖ ≤ 3 * ((k + 1 : ℕ) : ℝ) := by
    refine (norm_add_le (2 * (k : ℂ)) 1).trans ?_
    rw [norm_mul, Complex.norm_ofNat, Complex.norm_natCast, norm_one]; push_cast; linarith
  have hp : ‖w‖ ^ (k * (k + 1) / 2) ≤ r ^ k :=
    (pow_le_pow_left₀ (norm_nonneg w) hw _).trans
      (pow_le_pow_of_le_one hr0 hr1.le (nat_le_tri k))
  dsimp only [triangularWeightedTerm]
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, norm_pow]
  have hle := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hb (n + 1)) hp
    (pow_nonneg (norm_nonneg _) _) (by positivity)
  rw [mul_pow] at hle; linarith

/-- Absolute summability of the series defining `triangularWeightedSeries n q` for
$\lVert q \rVert < 1$. -/
theorem summable_norm_triangularWeightedSeries_term (n : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun k : ℕ ↦
      ‖(-1 : ℂ) ^ k * (2 * (k : ℂ) + 1) ^ (n + 1) * q ^ (k * (k + 1) / 2)‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun k ↦ norm_triangularWeightedTerm_le n k (norm_nonneg q) hq le_rfl)
    ((summable_succ_pow_mul_geom (n + 1) (norm_nonneg q) hq).mul_left ((3 : ℝ) ^ (n + 1)))

/-- Convergence of the series defining `triangularWeightedSeries n q` for $\lVert q \rVert < 1$. -/
theorem hasSum_triangularWeightedSeries (n : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun k : ℕ ↦ (-1 : ℂ) ^ k * (2 * (k : ℂ) + 1) ^ (n + 1) * q ^ (k * (k + 1) / 2))
      (triangularWeightedSeries n q) := by
  rw [triangularWeightedSeries_def]
  exact (summable_norm_triangularWeightedSeries_term n hq).of_norm.hasSum

/-- **Gauss--Jacobi identity for $F_0$**: for $\lVert q \rVert < 1$,
$F_0(q) = (q; q)_\infty^3$. -/
theorem triangularWeightedSeries_zero_eq_qPochhammerInf_cube {q : ℂ} (hq : ‖q‖ < 1) :
    triangularWeightedSeries 0 q = TauCeti.qPochhammerInf q q ^ 3 := by
  rw [triangularWeightedSeries_def]; simp only [zero_add, pow_one]
  exact tsum_neg_one_pow_mul_odd_pow_tri_eq_qPochhammerInf_cube hq

/-- Infinite-product representation $F_0(q) = \prod_{n=1}^{\infty} (1 - q^n)^3$ for
$\lVert q \rVert < 1$. -/
theorem triangularWeightedSeries_zero_eq_tprod_cube {q : ℂ} (hq : ‖q‖ < 1) :
    triangularWeightedSeries 0 q = ∏' n : ℕ+, (1 - q ^ (n : ℕ)) ^ 3 := by
  have hm := (TauCeti.multipliable_one_sub_pow_mul hq 1).tprod_pow 3
  simp only [mul_one] at hm
  rw [triangularWeightedSeries_zero_eq_qPochhammerInf_cube hq, qPochhammerInf_self_eq_tprod hq,
    ← hm, ← tprod_pnat_eq_tprod_succ (f := fun n : ℕ ↦ (1 - q ^ n) ^ 3)]

/-- Comparison $F_0(q) = T_0(q)^3$ for $\lVert q \rVert < 1$. -/
theorem triangularWeightedSeries_zero_eq_ramanujanT_zero_cube {q : ℂ} (hq : ‖q‖ < 1) :
    triangularWeightedSeries 0 q = ramanujanT 0 q ^ 3 := by
  rw [triangularWeightedSeries_zero_eq_qPochhammerInf_cube hq, ramanujanT_zero_eq_qPochhammerInf hq]

/-- Nonvanishing of $F_0(q)$ on the open unit disc: `triangularWeightedSeries 0 q ≠ 0` for
$\lVert q \rVert < 1$. -/
theorem triangularWeightedSeries_zero_ne_zero {q : ℂ} (hq : ‖q‖ < 1) :
    triangularWeightedSeries 0 q ≠ 0 := by
  rw [triangularWeightedSeries_zero_eq_ramanujanT_zero_cube hq]
  exact pow_ne_zero 3 (ramanujanT_zero_ne_zero hq)

/-- `triangularWeightedSeries n` is differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_triangularWeightedSeries (n : ℕ) :
    DifferentiableOn ℂ (triangularWeightedSeries n) (Metric.ball (0 : ℂ) 1) := by
  intro q hq
  have hqn : ‖q‖ < 1 := mem_ball_zero_iff.mp hq
  let r : ℝ := (‖q‖ + 1) / 2
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hqr : q ∈ Metric.ball (0 : ℂ) r := mem_ball_zero_iff.mpr (by dsimp [r]; linarith)
  have hdiff : DifferentiableOn ℂ (fun w ↦ ∑' k : ℕ, triangularWeightedTerm n k w)
      (Metric.ball (0 : ℂ) r) :=
    Complex.differentiableOn_tsum_of_summable_norm
      ((summable_succ_pow_mul_geom (n + 1) hr0.le hr1).mul_left ((3 : ℝ) ^ (n + 1)))
      (fun k ↦ (by unfold triangularWeightedTerm; fun_prop :
        Differentiable ℂ (triangularWeightedTerm n k)).differentiableOn)
      Metric.isOpen_ball
      fun k w hw ↦ norm_triangularWeightedTerm_le n k hr0.le hr1 (mem_ball_zero_iff.mp hw).le
  have hd_at : DifferentiableAt ℂ (triangularWeightedSeries n) q := by
    rw [show triangularWeightedSeries n = fun w ↦ ∑' k : ℕ, triangularWeightedTerm n k w from
      funext (triangularWeightedSeries_def n)]
    exact hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds hqr)
  exact hd_at.differentiableWithinAt

/-- `triangularWeightedSeries n` is complex analytic on `Metric.ball (0 : ℂ) 1`. -/
theorem analyticOnNhd_triangularWeightedSeries (n : ℕ) :
    AnalyticOnNhd ℂ (triangularWeightedSeries n) (Metric.ball (0 : ℂ) 1) :=
  (differentiableOn_triangularWeightedSeries n).analyticOnNhd Metric.isOpen_ball

/-- `triangularWeightedSeries n` is differentiable at every point with $\lVert q \rVert < 1$. -/
theorem differentiableAt_triangularWeightedSeries (n : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    DifferentiableAt ℂ (triangularWeightedSeries n) q :=
  (analyticOnNhd_triangularWeightedSeries n q (mem_ball_zero_iff.mpr hq)).differentiableAt

private lemma eight_mul_tri (k : ℕ) :
    (8 : ℂ) * ((k * (k + 1) / 2 : ℕ) : ℂ) = (2 * (k : ℂ) + 1) ^ 2 - 1 := by
  have h2C : (2 : ℂ) * ((k * (k + 1) / 2 : ℕ) : ℂ) = (k : ℂ) * ((k : ℂ) + 1) := by
    exact_mod_cast Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))
  calc
    (8 : ℂ) * ((k * (k + 1) / 2 : ℕ) : ℂ) = 4 * (2 * ((k * (k + 1) / 2 : ℕ) : ℂ)) := by ring
    _ = 4 * ((k : ℂ) * ((k : ℂ) + 1)) := by rw [h2C]
    _ = (2 * (k : ℂ) + 1) ^ 2 - 1 := by ring

/-- Differential recurrence for `triangularWeightedSeries`: for every $n \in \mathbb{N}$ and
$\lVert q \rVert < 1$, $8 q F_n'(q) = F_{n+2}(q) - F_n(q)$. -/
theorem eight_mul_q_mul_deriv_triangularWeightedSeries (n : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    8 * q * deriv (triangularWeightedSeries n) q =
      triangularWeightedSeries (n + 2) q - triangularWeightedSeries n q := by
  let r : ℝ := (‖q‖ + 1) / 2
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hqr : q ∈ Metric.ball (0 : ℂ) r := mem_ball_zero_iff.mpr (by dsimp [r]; linarith)
  have hderiv_sum := Complex.hasSum_deriv_of_summable_norm
    ((summable_succ_pow_mul_geom (n + 1) hr0.le hr1).mul_left ((3 : ℝ) ^ (n + 1)))
    (fun k ↦ (by unfold triangularWeightedTerm; fun_prop :
      Differentiable ℂ (triangularWeightedTerm n k)).differentiableOn)
    Metric.isOpen_ball
    (fun k w hw ↦ norm_triangularWeightedTerm_le n k hr0.le hr1 (mem_ball_zero_iff.mp hw).le) hqr
  have hderiv_eq : deriv (triangularWeightedSeries n) q =
      deriv (fun w ↦ ∑' k : ℕ, triangularWeightedTerm n k w) q := by
    rw [show triangularWeightedSeries n = fun w ↦ ∑' k : ℕ, triangularWeightedTerm n k w from
      funext (triangularWeightedSeries_def n)]
  have hmul : HasSum (fun k : ℕ ↦ 8 * q * deriv (triangularWeightedTerm n k) q)
      (8 * q * deriv (triangularWeightedSeries n) q) := by
    rw [hderiv_eq]; exact hderiv_sum.mul_left (8 * q)
  have hdiff : HasSum
      (fun k : ℕ ↦ triangularWeightedTerm (n + 2) k q - triangularWeightedTerm n k q)
      (triangularWeightedSeries (n + 2) q - triangularWeightedSeries n q) :=
    (hasSum_triangularWeightedSeries (n + 2) hq).sub (hasSum_triangularWeightedSeries n hq)
  refine hmul.unique (hdiff.congr_fun fun k ↦ ?_)
  set e : ℕ := k * (k + 1) / 2
  have hdt : HasDerivAt (triangularWeightedTerm n k)
      ((-1 : ℂ) ^ k * (2 * (k : ℂ) + 1) ^ (n + 1) * ((e : ℂ) * q ^ (e - 1))) q :=
    ((hasDerivAt_pow e q).const_mul _).congr_deriv (by ring)
  rw [hdt.deriv]
  have hqe : (e : ℂ) * (q * q ^ (e - 1)) = (e : ℂ) * q ^ e := by
    rcases k with _ | m
    · simp [e]
    · rw [← pow_succ', Nat.sub_add_cancel (lt_of_lt_of_le (Nat.succ_pos m) (nat_le_tri (m + 1)))]
  calc
    8 * q * ((-1 : ℂ) ^ k * (2 * (k : ℂ) + 1) ^ (n + 1) * ((e : ℂ) * q ^ (e - 1)))
        = (-1 : ℂ) ^ k * (2 * (k : ℂ) + 1) ^ (n + 1) * (8 * ((e : ℂ) * (q * q ^ (e - 1)))) := by
          ring
    _ = (-1 : ℂ) ^ k * (2 * (k : ℂ) + 1) ^ (n + 1) * (8 * (e : ℂ)) * q ^ e := by rw [hqe]; ring
    _ = (-1 : ℂ) ^ k * (2 * (k : ℂ) + 1) ^ (n + 1) * ((2 * (k : ℂ) + 1) ^ 2 - 1) * q ^ e := by
          rw [eight_mul_tri k]
    _ = triangularWeightedTerm (n + 2) k q - triangularWeightedTerm n k q := by
          dsimp only [triangularWeightedTerm, e]
          rw [show n + 2 + 1 = (n + 1) + 2 by omega, pow_add]; ring

/-- Base identity $F_2(q) = P(q)\,F_0(q)$ for $\lVert q \rVert < 1$. -/
theorem triangularWeightedSeries_two_eq_mul {q : ℂ} (hq : ‖q‖ < 1) :
    triangularWeightedSeries 2 q = ramanujanP q * triangularWeightedSeries 0 q := by
  have hev : triangularWeightedSeries 0 =ᶠ[𝓝 q] fun w ↦ ramanujanT 0 w ^ 3 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hq)] with w hw
    exact triangularWeightedSeries_zero_eq_ramanujanT_zero_cube (mem_ball_zero_iff.mp hw)
  have hd : deriv (triangularWeightedSeries 0) q =
      3 * ramanujanT 0 q ^ 2 * deriv (ramanujanT 0) q := by
    rw [hev.deriv_eq, deriv_fun_pow (differentiableAt_ramanujanT 0 hq) 3]; norm_num
  have hrecF := eight_mul_q_mul_deriv_triangularWeightedSeries 0 hq
  have hrecT := twentyfour_mul_q_mul_deriv_ramanujanT 0 hq
  rw [zero_add] at hrecF hrecT; rw [hd] at hrecF
  linear_combination -hrecF + ramanujanT 0 q ^ 2 * hrecT +
    ramanujanT 0 q ^ 2 * ramanujanT_one_eq_mul hq +
    triangularWeightedSeries_zero_eq_ramanujanT_zero_cube hq -
    ramanujanP q * triangularWeightedSeries_zero_eq_ramanujanT_zero_cube hq

private lemma triangularWeightedSeries_add_two_eq_of_eqOn {n : ℕ} {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) 1))
    (hF : ∀ w : ℂ, ‖w‖ < 1 → triangularWeightedSeries n w = h w * triangularWeightedSeries 0 w)
    {q : ℂ} (hq : ‖q‖ < 1) :
    triangularWeightedSeries (n + 2) q =
      (8 * q * deriv h q + h q * ramanujanP q) * triangularWeightedSeries 0 q := by
  have hev : triangularWeightedSeries n =ᶠ[𝓝 q]
      fun w ↦ h w * triangularWeightedSeries 0 w := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hq)] with w hw
    exact hF w (mem_ball_zero_iff.mp hw)
  have hh_at := hh.differentiableAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hq))
  have hd : deriv (triangularWeightedSeries n) q =
      deriv h q * triangularWeightedSeries 0 q + h q * deriv (triangularWeightedSeries 0) q := by
    rw [hev.deriv_eq, deriv_fun_mul hh_at (differentiableAt_triangularWeightedSeries 0 hq)]
  have hrec_n := eight_mul_q_mul_deriv_triangularWeightedSeries n hq
  have hrec_0 := eight_mul_q_mul_deriv_triangularWeightedSeries 0 hq
  rw [zero_add] at hrec_0; rw [hd] at hrec_n
  linear_combination -hrec_n + h q * hrec_0 + hF q hq + h q * triangularWeightedSeries_two_eq_mul hq

/-- Division-free identity $F_4(q) = \frac{1}{3}(5 P(q)^2 - 2 Q(q))\,F_0(q)$ for
$\lVert q \rVert < 1$. -/
theorem triangularWeightedSeries_four_eq_mul {q : ℂ} (hq : ‖q‖ < 1) :
    triangularWeightedSeries 4 q =
      ((5 * ramanujanP q ^ 2 - 2 * ramanujanQ q) / 3) * triangularWeightedSeries 0 q := by
  have hdiff : DifferentiableOn ℂ ramanujanP (Metric.ball (0 : ℂ) 1) := fun w hw ↦
    (differentiableAt_ramanujanP (mem_ball_zero_iff.mp hw)).differentiableWithinAt
  rw [triangularWeightedSeries_add_two_eq_of_eqOn hdiff
    (fun w hw ↦ triangularWeightedSeries_two_eq_mul hw) hq]
  linear_combination (8 * triangularWeightedSeries 0 q) * mul_deriv_ramanujanP hq

/-- Division-free identity
$F_6(q) = \frac{1}{9}(35 P(q)^3 - 42 P(q) Q(q) + 16 R(q))\,F_0(q)$ for $\lVert q \rVert < 1$. -/
theorem triangularWeightedSeries_six_eq_mul {q : ℂ} (hq : ‖q‖ < 1) :
    triangularWeightedSeries 6 q =
      ((35 * ramanujanP q ^ 3 - 42 * ramanujanP q * ramanujanQ q + 16 * ramanujanR q) / 9) *
        triangularWeightedSeries 0 q := by
  let h : ℂ → ℂ := fun w ↦ (5 * ramanujanP w ^ 2 - 2 * ramanujanQ w) / 3
  have hh : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) 1) := fun w hw ↦ by
    have hP := differentiableAt_ramanujanP (mem_ball_zero_iff.mp hw)
    have hQ := differentiableAt_ramanujanQ (mem_ball_zero_iff.mp hw)
    exact ((((hP.fun_pow 2).const_mul 5).fun_sub
      (hQ.const_mul 2)).div_const 3).differentiableWithinAt
  have hP := differentiableAt_ramanujanP hq
  have hQ := differentiableAt_ramanujanQ hq
  have hd : deriv h q = (10 * ramanujanP q * deriv ramanujanP q - 2 * deriv ramanujanQ q) / 3 := by
    dsimp only [h]
    rw [deriv_div_const, deriv_fun_sub ((hP.fun_pow 2).const_mul 5) (hQ.const_mul 2),
      deriv_const_mul _ (hP.fun_pow 2), deriv_const_mul _ hQ, deriv_fun_pow hP 2]
    norm_num; ring
  rw [triangularWeightedSeries_add_two_eq_of_eqOn hh
    (fun w hw ↦ triangularWeightedSeries_four_eq_mul hw) hq, hd]
  dsimp only [h]
  linear_combination (80 / 3 * ramanujanP q * triangularWeightedSeries 0 q) *
      mul_deriv_ramanujanP hq -
    (16 / 3 * triangularWeightedSeries 0 q) * mul_deriv_ramanujanQ hq

/-- Division-free identity
$F_8(q) = \frac{1}{3}(35 P(q)^4 - 84 P(q)^2 Q(q) - 12 Q(q)^2 + 64 P(q) R(q))\,F_0(q)$ for
$\lVert q \rVert < 1$. -/
theorem triangularWeightedSeries_eight_eq_mul {q : ℂ} (hq : ‖q‖ < 1) :
    triangularWeightedSeries 8 q =
      ((35 * ramanujanP q ^ 4 - 84 * ramanujanP q ^ 2 * ramanujanQ q - 12 * ramanujanQ q ^ 2 +
          64 * ramanujanP q * ramanujanR q) / 3) *
        triangularWeightedSeries 0 q := by
  let h : ℂ → ℂ := fun w ↦
    (35 * ramanujanP w ^ 3 - 42 * (ramanujanP w * ramanujanQ w) + 16 * ramanujanR w) / 9
  have hh : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) 1) := fun w hw ↦ by
    have hP := differentiableAt_ramanujanP (mem_ball_zero_iff.mp hw)
    have hQ := differentiableAt_ramanujanQ (mem_ball_zero_iff.mp hw)
    have hR := differentiableAt_ramanujanR (mem_ball_zero_iff.mp hw)
    exact (((((hP.fun_pow 3).const_mul 35).fun_sub
      ((hP.fun_mul hQ).const_mul 42)).fun_add
      (hR.const_mul 16)).div_const 9).differentiableWithinAt
  have hP := differentiableAt_ramanujanP hq
  have hQ := differentiableAt_ramanujanQ hq
  have hR := differentiableAt_ramanujanR hq
  have hd : deriv h q =
      (105 * ramanujanP q ^ 2 * deriv ramanujanP q -
        42 * (deriv ramanujanP q * ramanujanQ q + ramanujanP q * deriv ramanujanQ q) +
        16 * deriv ramanujanR q) / 9 := by
    dsimp only [h]
    rw [deriv_div_const,
      deriv_fun_add (((hP.fun_pow 3).const_mul 35).fun_sub ((hP.fun_mul hQ).const_mul 42))
        (hR.const_mul 16),
      deriv_fun_sub ((hP.fun_pow 3).const_mul 35) ((hP.fun_mul hQ).const_mul 42),
      deriv_const_mul _ (hP.fun_pow 3), deriv_const_mul _ (hP.fun_mul hQ),
      deriv_const_mul _ hR, deriv_fun_pow hP 3, deriv_fun_mul hP hQ]
    norm_num; ring
  rw [triangularWeightedSeries_add_two_eq_of_eqOn hh (fun w hw ↦ by
      simpa only [mul_assoc] using triangularWeightedSeries_six_eq_mul hw) hq, hd]
  dsimp only [h]
  linear_combination
    ((280 / 3 * ramanujanP q ^ 2 - 112 / 3 * ramanujanQ q) *
      triangularWeightedSeries 0 q) * mul_deriv_ramanujanP hq -
    (112 / 3 * ramanujanP q * triangularWeightedSeries 0 q) * mul_deriv_ramanujanQ hq +
    (128 / 9 * triangularWeightedSeries 0 q) * mul_deriv_ramanujanR hq

/-- Quotient identity $F_2(q) / F_0(q) = P(q)$ for $\lVert q \rVert < 1$. -/
theorem triangularWeightedSeries_two_div_zero {q : ℂ} (hq : ‖q‖ < 1) :
    triangularWeightedSeries 2 q / triangularWeightedSeries 0 q = ramanujanP q :=
  div_eq_of_eq_mul (triangularWeightedSeries_zero_ne_zero hq)
    (triangularWeightedSeries_two_eq_mul hq)

/-- Quotient identity $F_4(q) / F_0(q) = \frac{1}{3}(5 P(q)^2 - 2 Q(q))$ for
$\lVert q \rVert < 1$. -/
theorem triangularWeightedSeries_four_div_zero {q : ℂ} (hq : ‖q‖ < 1) :
    triangularWeightedSeries 4 q / triangularWeightedSeries 0 q =
      (5 * ramanujanP q ^ 2 - 2 * ramanujanQ q) / 3 :=
  div_eq_of_eq_mul (triangularWeightedSeries_zero_ne_zero hq)
    (triangularWeightedSeries_four_eq_mul hq)

/-- Quotient identity $F_6(q) / F_0(q) = \frac{1}{9}(35 P(q)^3 - 42 P(q) Q(q) + 16 R(q))$ for
$\lVert q \rVert < 1$. -/
theorem triangularWeightedSeries_six_div_zero {q : ℂ} (hq : ‖q‖ < 1) :
    triangularWeightedSeries 6 q / triangularWeightedSeries 0 q =
      (35 * ramanujanP q ^ 3 - 42 * ramanujanP q * ramanujanQ q + 16 * ramanujanR q) / 9 :=
  div_eq_of_eq_mul (triangularWeightedSeries_zero_ne_zero hq)
    (triangularWeightedSeries_six_eq_mul hq)

/-- Quotient identity
$F_8(q) / F_0(q) = \frac{1}{3}(35 P(q)^4 - 84 P(q)^2 Q(q) - 12 Q(q)^2 + 64 P(q) R(q))$ for
$\lVert q \rVert < 1$. -/
theorem triangularWeightedSeries_eight_div_zero {q : ℂ} (hq : ‖q‖ < 1) :
    triangularWeightedSeries 8 q / triangularWeightedSeries 0 q =
      (35 * ramanujanP q ^ 4 - 84 * ramanujanP q ^ 2 * ramanujanQ q - 12 * ramanujanQ q ^ 2 +
        64 * ramanujanP q * ramanujanR q) / 3 :=
  div_eq_of_eq_mul (triangularWeightedSeries_zero_ne_zero hq)
    (triangularWeightedSeries_eight_eq_mul hq)

/-- **Theorem `\label{t2}`**: Ramanujan's $F_{2n}/F_0$ polynomial formulas for $n = 1, 2, 3, 4$ on
$\lVert q \rVert < 1$. -/
theorem triangularWeightedSeries_div_zero_identities {q : ℂ} (hq : ‖q‖ < 1) :
    triangularWeightedSeries 2 q / triangularWeightedSeries 0 q = ramanujanP q ∧
      triangularWeightedSeries 4 q / triangularWeightedSeries 0 q =
        (5 * ramanujanP q ^ 2 - 2 * ramanujanQ q) / 3 ∧
      triangularWeightedSeries 6 q / triangularWeightedSeries 0 q =
        (35 * ramanujanP q ^ 3 - 42 * ramanujanP q * ramanujanQ q + 16 * ramanujanR q) / 9 ∧
      triangularWeightedSeries 8 q / triangularWeightedSeries 0 q =
        (35 * ramanujanP q ^ 4 - 84 * ramanujanP q ^ 2 * ramanujanQ q - 12 * ramanujanQ q ^ 2 +
          64 * ramanujanP q * ramanujanR q) / 3 :=
  ⟨triangularWeightedSeries_two_div_zero hq, triangularWeightedSeries_four_div_zero hq,
    triangularWeightedSeries_six_div_zero hq, triangularWeightedSeries_eight_div_zero hq⟩

end Papers.arxiv_2304_13978

end
