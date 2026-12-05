module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
R. M. Khakimov, M. T. Makhammadaliev, and F. H. Haydarov, "New class of Gibbs measures for two
state Hard-Core model on a Cayley tree", arXiv:2306.03429 (v1), https://arxiv.org/abs/2306.03429.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Order.IntermediateValue

/-!
# Alternating Fixed-Point System for the Two-State Hard-Core Model

This module formalizes the core algebraic fixed-point system for alternating Gibbs measures of
the two-state Hard-Core model on a Cayley tree of order `k`, together with uniqueness in the
high-sum regime `m + r ≥ k - 1`, the polynomial ratio factorization `altRatioPoly`, and the
symmetric case `m = r`.

## Main declarations

- `Papers.arxiv_2306_03429.AltSol`, `Papers.arxiv_2306_03429.TiFixedEq`,
  `Papers.arxiv_2306_03429.tiSol`: the alternating fixed-point system, the
  translation-invariant equation, and its unique positive solution.
- `Papers.arxiv_2306_03429.altSol_swap`, `Papers.arxiv_2306_03429.altSol_symm_of_eq`,
  `Papers.arxiv_2306_03429.symm_system_swap`: swap symmetries of the alternating and
  symmetric systems.
- `Papers.arxiv_2306_03429.altSol_ratio_le`, `Papers.arxiv_2306_03429.altSol_ratio_ge`:
  ratio identities.
- `Papers.arxiv_2306_03429.altSol_eq_of_add_ge_sub_one`,
  `Papers.arxiv_2306_03429.altSolSet_eq_singleton_of_add_ge_sub_one`,
  `Papers.arxiv_2306_03429.add_le_sub_two_of_exists_altSol_ne`: uniqueness for `m + r ≥ k - 1`
  and its necessary condition `m + r ≤ k - 2` for non-diagonal solutions.
- `Papers.arxiv_2306_03429.altRatioPoly`, `Papers.arxiv_2306_03429.sub_mul_altRatioPoly`,
  `Papers.arxiv_2306_03429.existsUnique_pos_altRatioPoly_eq_zero`,
  `Papers.arxiv_2306_03429.altRatioPoly_diag`,
  `Papers.arxiv_2306_03429.altRatioPoly_diag_eq`: polynomial factorization of the ratio
  equation.
- `Papers.arxiv_2306_03429.not_exists_altSol_ne_two_zero_zero_one`,
  `Papers.arxiv_2306_03429.exists_altSol_ne_of_gt_threshold`: small-`λ` counterexample and
  threshold existence theorem for non-diagonal solutions when `m + r ≤ k - 2`.
- `Papers.arxiv_2306_03429.thm5CritLambda`, `Papers.arxiv_2306_03429.symmInvMap`,
  `Papers.arxiv_2306_03429.symmInvMap_lt_zero_of_one_lt`,
  `Papers.arxiv_2306_03429.deriv_symmInvMap_tiSol_lt_neg_one_iff`,
  `Papers.arxiv_2306_03429.symmReducedMap`,
  `Papers.arxiv_2306_03429.deriv_symmReducedMap_tiSol_lt_neg_one_iff`,
  `Papers.arxiv_2306_03429.exists_three_altSol_of_eq_of_gt_crit`: derivative criteria and
  existence of three solutions when `m = r` and `2 * m ≤ k - 2`.

## Source correspondence

Formalizes material from `arXiv:2306.03429v1` (`HC-2-AGM.tex`):
- Equations `\label{e4}`, Remark 1,
  and Lemma 1 (`AltSol`, `TiFixedEq`, `tiSol`, `altSol_ratio_le`, `altSol_ratio_ge`,
  `altSol_symm_of_eq`, `symm_system_swap`, `altRatioPoly_diag`).
- Theorem 1 and its Consequence (`altSol_eq_of_add_ge_sub_one`,
  `add_le_sub_two_of_exists_altSol_ne`).
- Statement 1 (`not_exists_altSol_ne_two_zero_zero_one`, `exists_altSol_ne_of_gt_threshold`).
- Section 3 and Theorem 5 (`thm5CritLambda`, `symmInvMap`,
  `symmInvMap_lt_zero_of_one_lt`, `deriv_symmInvMap_tiSol_lt_neg_one_iff`, `symmReducedMap`,
  `deriv_symmReducedMap_tiSol_lt_neg_one_iff`, `exists_three_altSol_of_eq_of_gt_crit`).

## Formalization Notes

Two statement or proof-step discrepancies in `arXiv:2306.03429v1` are resolved formally:
1. Statement 1 asserts the existence of a non-TI solution whenever `m + r ≤ k - 2` without a
   lower bound on `λ`. At `k = 2, m = r = 0, λ = 1` no non-TI solution exists
   (`not_exists_altSol_ne_two_zero_zero_one`); a non-TI solution exists for all
   `λ > ((k - m - r) / (k - m - r - 1)) ^ k / (k - m - r - 1)`
   (`exists_altSol_ne_of_gt_threshold`).
2. In the proof of Theorem 5 (Section 3, eq. `\label{eq9}`), the explicit function `symmInvMap`
   maps `(0, ∞)` onto `(-λ⁻¹, ∞)` rather than `[0, 1]` into `[0, 1]` (in particular, it is
   strictly negative for `x > 1`, `symmInvMap_lt_zero_of_one_lt`), and its derivative at
   `tiSol k lam` satisfies `f' < -1 ↔ lam < thm5CritLambda k m`
   (`deriv_symmInvMap_tiSol_lt_neg_one_iff`). Its inverse `symmReducedMap` maps `[0, 1]` into
   `(0, 1]` and satisfies `g' < -1 ↔ thm5CritLambda k m < lam`
   (`deriv_symmReducedMap_tiSol_lt_neg_one_iff`), confirming Theorem 5 itself.
-/

@[expose] public section

open Filter Topology

namespace Papers.arxiv_2306_03429

/-! ### Section 1: Core algebraic systems and the translation-invariant solution -/

/-- A positive solution `(x, y)` of the `(k, m, r)` alternating Hard-Core fixed-point system
at activity parameter `lam`. -/
def AltSol (k m r : ℕ) (lam x y : ℝ) : Prop :=
  0 < x ∧ 0 < y ∧
    x = (1 + lam * x)⁻¹ ^ m * (1 + lam * y)⁻¹ ^ (k - m) ∧
    y = (1 + lam * y)⁻¹ ^ r * (1 + lam * x)⁻¹ ^ (k - r)

theorem altSol_def (k m r : ℕ) (lam x y : ℝ) :
    AltSol k m r lam x y =
      (0 < x ∧ 0 < y ∧
        x = (1 + lam * x)⁻¹ ^ m * (1 + lam * y)⁻¹ ^ (k - m) ∧
        y = (1 + lam * y)⁻¹ ^ r * (1 + lam * x)⁻¹ ^ (k - r)) :=
  rfl

@[simp, grind =]
theorem altSol_iff (k m r : ℕ) (lam x y : ℝ) :
    AltSol k m r lam x y ↔
      0 < x ∧ 0 < y ∧
        x = (1 + lam * x)⁻¹ ^ m * (1 + lam * y)⁻¹ ^ (k - m) ∧
        y = (1 + lam * y)⁻¹ ^ r * (1 + lam * x)⁻¹ ^ (k - r) :=
  Iff.rfl

/-- A positive solution `x` of the translation-invariant Hard-Core fixed-point equation
`x = (1 + lam * x)⁻¹ ^ k`. -/
def TiFixedEq (k : ℕ) (lam x : ℝ) : Prop :=
  0 < x ∧ x = (1 + lam * x)⁻¹ ^ k

theorem tiFixedEq_def (k : ℕ) (lam x : ℝ) :
    TiFixedEq k lam x = (0 < x ∧ x = (1 + lam * x)⁻¹ ^ k) :=
  rfl

@[simp, grind =]
theorem tiFixedEq_iff (k : ℕ) (lam x : ℝ) :
    TiFixedEq k lam x ↔ 0 < x ∧ x = (1 + lam * x)⁻¹ ^ k :=
  Iff.rfl

private lemma strictMonoOn_mul_one_add_mul_pow (k : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    StrictMonoOn (fun x : ℝ ↦ x * (1 + lam * x) ^ k) (Set.Ici 0) := by
  intro a ha b hb hab
  have ha0 : 0 ≤ a := ha
  have h1 : 0 < 1 + lam * a := by nlinarith
  have h2 : 1 + lam * a ≤ 1 + lam * b := by nlinarith
  have hpow : (1 + lam * a) ^ k ≤ (1 + lam * b) ^ k :=
    pow_le_pow_left₀ h1.le h2 k
  have hpos : 0 < (1 + lam * b) ^ k := pow_pos (lt_of_lt_of_le h1 h2) k
  calc
    a * (1 + lam * a) ^ k ≤ a * (1 + lam * b) ^ k :=
      mul_le_mul_of_nonneg_left hpow ha0
    _ < b * (1 + lam * b) ^ k :=
      mul_lt_mul_of_pos_right hab hpos

lemma existsUnique_pos_mul_one_add_mul_pow (k : ℕ) {lam c : ℝ}
    (hlam : 0 < lam) (hc : 0 < c) :
    ∃! x : ℝ, 0 < x ∧ x * (1 + lam * x) ^ k = c := by
  let g : ℝ → ℝ := fun x ↦ x * (1 + lam * x) ^ k
  have hcont : ContinuousOn g (Set.Icc 0 c) :=
    (continuous_id.mul
      ((continuous_const.add (continuous_const.mul continuous_id)).pow k)).continuousOn
  have hg0 : g 0 = 0 := by simp [g]
  have hgc : c ≤ g c := by
    have h1 : 1 ≤ 1 + lam * c := by nlinarith
    have hpow : 1 ≤ (1 + lam * c) ^ k := one_le_pow₀ h1
    dsimp [g]
    nlinarith
  have hmem : c ∈ Set.Icc (g 0) (g c) := ⟨by linarith, hgc⟩
  obtain ⟨x, hxIcc, hgx⟩ := intermediate_value_Icc hc.le hcont hmem
  have hxpos : 0 < x := by
    rcases eq_or_lt_of_le hxIcc.1 with rfl | hlt
    · exfalso
      linarith [hg0, hgx]
    · exact hlt
  refine ⟨x, ⟨hxpos, hgx⟩, ?_⟩
  intro y ⟨hypos, hgy⟩
  exact (strictMonoOn_mul_one_add_mul_pow k hlam).injOn hypos.le hxpos.le (hgy.trans hgx.symm)

private lemma tiFixedEq_iff_mul_pow_eq_one {k : ℕ} {lam x : ℝ} (hlam : 0 < lam) :
    TiFixedEq k lam x ↔ 0 < x ∧ x * (1 + lam * x) ^ k = 1 := by
  rw [tiFixedEq_iff]
  constructor
  · rintro ⟨hx, hxeq⟩
    have h1 : 0 < 1 + lam * x := by nlinarith
    refine ⟨hx, ?_⟩
    calc
      x * (1 + lam * x) ^ k = (1 + lam * x)⁻¹ ^ k * (1 + lam * x) ^ k := by rw [← hxeq]
      _ = ((1 + lam * x) ^ k)⁻¹ * (1 + lam * x) ^ k := by rw [inv_pow]
      _ = 1 := inv_mul_cancel₀ (pow_ne_zero k h1.ne')
  · rintro ⟨hx, hmul⟩
    refine ⟨hx, ?_⟩
    rw [inv_pow]
    exact eq_inv_of_mul_eq_one_left hmul

/-- For any `k : ℕ` and `lam > 0`, the translation-invariant equation `x = (1 + lam * x)⁻¹ ^ k`
has a unique positive real solution. -/
theorem existsUnique_tiFixedEq {k : ℕ} {lam : ℝ} (hlam : 0 < lam) :
    ∃! x, TiFixedEq k lam x := by
  obtain ⟨x, hx, huniq⟩ := existsUnique_pos_mul_one_add_mul_pow k hlam zero_lt_one
  exact ⟨x, (tiFixedEq_iff_mul_pow_eq_one hlam).mpr hx,
    fun y hy ↦ huniq y ((tiFixedEq_iff_mul_pow_eq_one hlam).mp hy)⟩

/-- The unique positive solution of `x = (1 + lam * x)⁻¹ ^ k` for `lam > 0` (and `0` otherwise). -/
noncomputable def tiSol (k : ℕ) (lam : ℝ) : ℝ :=
  @dite ℝ (0 < lam) (Classical.propDecidable _)
    (fun h ↦ (existsUnique_tiFixedEq (k := k) h).choose)
    (fun _ ↦ 0)

theorem tiSol_def (k : ℕ) (lam : ℝ) :
    tiSol k lam =
      @dite ℝ (0 < lam) (Classical.propDecidable _)
        (fun h ↦ (existsUnique_tiFixedEq (k := k) h).choose)
        (fun _ ↦ 0) :=
  rfl

/-- For `lam > 0`, `tiSol k lam` satisfies `TiFixedEq k lam`. -/
theorem tiSol_tiFixedEq {k : ℕ} {lam : ℝ} (hlam : 0 < lam) :
    TiFixedEq k lam (tiSol k lam) := by
  simp only [tiSol_def, hlam, ↓reduceDIte]
  exact (existsUnique_tiFixedEq (k := k) hlam).choose_spec.1

/-- For `lam > 0`, `tiSol k lam` is strictly positive. -/
theorem tiSol_pos {k : ℕ} {lam : ℝ} (hlam : 0 < lam) :
    0 < tiSol k lam :=
  (tiSol_tiFixedEq hlam).1

/-- For `lam > 0`, `tiSol k lam` satisfies the fixed-point equation. -/
theorem tiSol_eq {k : ℕ} {lam : ℝ} (hlam : 0 < lam) :
    tiSol k lam = (1 + lam * tiSol k lam)⁻¹ ^ k :=
  (tiSol_tiFixedEq hlam).2

/-- Any positive solution of `TiFixedEq k lam` equals `tiSol k lam`. -/
theorem tiSol_unique {k : ℕ} {lam x : ℝ} (hlam : 0 < lam) (hx : TiFixedEq k lam x) :
    x = tiSol k lam := by
  simp only [tiSol_def, hlam, ↓reduceDIte]
  exact (existsUnique_tiFixedEq (k := k) hlam).choose_spec.2 x hx

/-- For `1 ≤ k` and `lam > 0`, the translation-invariant solution satisfies `tiSol k lam < 1`. -/
theorem tiSol_lt_one {k : ℕ} {lam : ℝ} (hk : 1 ≤ k) (hlam : 0 < lam) :
    tiSol k lam < 1 := by
  have hxpos : 0 < tiSol k lam := tiSol_pos hlam
  have hgt : 1 < 1 + lam * tiSol k lam := by nlinarith
  have hinv : (1 + lam * tiSol k lam)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
  have hinv_pos : 0 ≤ (1 + lam * tiSol k lam)⁻¹ := by positivity
  rw [tiSol_eq hlam]
  exact pow_lt_one₀ hinv_pos hinv (by omega)

/-- At `lam = 2 ^ k`, the unique translation-invariant solution is `2⁻¹ ^ k`. -/
theorem tiSol_two_pow (k : ℕ) :
    tiSol k (2 ^ k) = (2 : ℝ)⁻¹ ^ k := by
  have hlam : (0 : ℝ) < 2 ^ k := by positivity
  symm
  apply tiSol_unique hlam
  rw [tiFixedEq_iff]
  refine ⟨by positivity, ?_⟩
  have hmul : (2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
  rw [hmul]
  norm_num

/-- Diagonal pairs `(x, x)` solve `AltSol k m r lam` if and only if `x` solves `TiFixedEq k lam`. -/
theorem altSol_diag_iff {k m r : ℕ} {lam x : ℝ} (hm : m ≤ k) (hr : r ≤ k) :
    AltSol k m r lam x x ↔ TiFixedEq k lam x := by
  rw [altSol_iff, tiFixedEq_iff]
  have h1 : (1 + lam * x)⁻¹ ^ m * (1 + lam * x)⁻¹ ^ (k - m) = (1 + lam * x)⁻¹ ^ k := by
    rw [← pow_add, Nat.add_sub_of_le hm]
  have h2 : (1 + lam * x)⁻¹ ^ r * (1 + lam * x)⁻¹ ^ (k - r) = (1 + lam * x)⁻¹ ^ k := by
    rw [← pow_add, Nat.add_sub_of_le hr]
  rw [h1, h2]
  tauto

/-- For `lam > 0`, diagonal pairs `(x, x)` solve `AltSol k m r lam` iff `x = tiSol k lam`. -/
theorem altSol_diag_iff_eq_tiSol {k m r : ℕ} {lam x : ℝ}
    (hm : m ≤ k) (hr : r ≤ k) (hlam : 0 < lam) :
    AltSol k m r lam x x ↔ x = tiSol k lam := by
  rw [altSol_diag_iff hm hr]
  exact ⟨tiSol_unique hlam, fun h ↦ h ▸ tiSol_tiFixedEq hlam⟩

/-- Swapping `(x, y)` exchanges the parameters `m` and `r` in `AltSol`. -/
theorem altSol_swap {k m r : ℕ} {lam x y : ℝ} :
    AltSol k m r lam x y ↔ AltSol k r m lam y x := by
  rw [altSol_iff, altSol_iff]
  tauto

/-- In the symmetric case `m = r`, swapping the coordinates of a solution yields a solution. -/
theorem altSol_symm_of_eq {k m : ℕ} {lam x y : ℝ} (h : AltSol k m m lam x y) :
    AltSol k m m lam y x :=
  altSol_swap.mp h

/-- Symmetry of the two-equation system `x = (1 + lam * y)⁻¹ ^ k`, `y = (1 + lam * x)⁻¹ ^ k`. -/
theorem symm_system_swap {k : ℕ} {lam x y : ℝ}
    (hx : x = (1 + lam * y)⁻¹ ^ k) (hy : y = (1 + lam * x)⁻¹ ^ k) :
    y = (1 + lam * x)⁻¹ ^ k ∧ x = (1 + lam * y)⁻¹ ^ k :=
  ⟨hy, hx⟩

private lemma altSol_mul_eq_one {k m r : ℕ} {lam x y : ℝ} (hlam : 0 < lam)
    (h : AltSol k m r lam x y) :
    x * (1 + lam * x) ^ m * (1 + lam * y) ^ (k - m) = 1 ∧
      y * (1 + lam * y) ^ r * (1 + lam * x) ^ (k - r) = 1 := by
  rcases h with ⟨hxpos, hypos, hx, hy⟩
  have hax : 0 < 1 + lam * x := by nlinarith
  have hay : 0 < 1 + lam * y := by nlinarith
  set A := 1 + lam * x
  set B := 1 + lam * y
  constructor
  · calc
      x * A ^ m * B ^ (k - m)
          = (A⁻¹ ^ m * B⁻¹ ^ (k - m)) * A ^ m * B ^ (k - m) := by rw [← hx]
      _ = (A⁻¹ ^ m * A ^ m) * (B⁻¹ ^ (k - m) * B ^ (k - m)) := by ring
      _ = 1 := by
            rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero m hax.ne'),
              inv_pow, inv_mul_cancel₀ (pow_ne_zero (k - m) hay.ne'), mul_one]
  · calc
      y * B ^ r * A ^ (k - r)
          = (B⁻¹ ^ r * A⁻¹ ^ (k - r)) * B ^ r * A ^ (k - r) := by rw [← hy]
      _ = (B⁻¹ ^ r * B ^ r) * (A⁻¹ ^ (k - r) * A ^ (k - r)) := by ring
      _ = 1 := by
            rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero r hay.ne'),
              inv_pow, inv_mul_cancel₀ (pow_ne_zero (k - r) hax.ne'), mul_one]

/-- Ratio identity for `AltSol` in the regime `m + r ≤ k`. -/
theorem altSol_ratio_le {k m r : ℕ} {lam x y : ℝ}
    (hm : m ≤ k) (hr : r ≤ k) (hmr : m + r ≤ k) (hlam : 0 < lam)
    (h : AltSol k m r lam x y) :
    x * (1 + lam * y) ^ (k - m - r) = y * (1 + lam * x) ^ (k - m - r) := by
  obtain ⟨hx1, hy1⟩ := altSol_mul_eq_one hlam h
  rcases h with ⟨hxpos, hypos, _, _⟩
  have hax : 0 < 1 + lam * x := by nlinarith
  have hay : 0 < 1 + lam * y := by nlinarith
  have heq : x * (1 + lam * x) ^ m * (1 + lam * y) ^ (k - m) =
      y * (1 + lam * y) ^ r * (1 + lam * x) ^ (k - r) := hx1.trans hy1.symm
  have hkm : (1 + lam * y) ^ (k - m) = (1 + lam * y) ^ r * (1 + lam * y) ^ (k - m - r) := by
    rw [← pow_add, show r + (k - m - r) = k - m by omega]
  have hkr : (1 + lam * x) ^ (k - r) = (1 + lam * x) ^ m * (1 + lam * x) ^ (k - m - r) := by
    rw [← pow_add, show m + (k - m - r) = k - r by omega]
  rw [hkm, hkr] at heq
  have hfac : ((1 + lam * x) ^ m * (1 + lam * y) ^ r) * (x * (1 + lam * y) ^ (k - m - r)) =
      ((1 + lam * x) ^ m * (1 + lam * y) ^ r) * (y * (1 + lam * x) ^ (k - m - r)) := by
    linarith
  exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero m hax.ne') (pow_ne_zero r hay.ne')) hfac

/-- Ratio identity for `AltSol` in the regime `k ≤ m + r`. -/
theorem altSol_ratio_ge {k m r : ℕ} {lam x y : ℝ}
    (hm : m ≤ k) (hr : r ≤ k) (hmr : k ≤ m + r) (hlam : 0 < lam)
    (h : AltSol k m r lam x y) :
    x * (1 + lam * x) ^ (m + r - k) = y * (1 + lam * y) ^ (m + r - k) := by
  obtain ⟨hx1, hy1⟩ := altSol_mul_eq_one hlam h
  rcases h with ⟨hxpos, hypos, _, _⟩
  have hax : 0 < 1 + lam * x := by nlinarith
  have hay : 0 < 1 + lam * y := by nlinarith
  have heq : x * (1 + lam * x) ^ m * (1 + lam * y) ^ (k - m) =
      y * (1 + lam * y) ^ r * (1 + lam * x) ^ (k - r) := hx1.trans hy1.symm
  have hm_pow : (1 + lam * x) ^ m = (1 + lam * x) ^ (k - r) * (1 + lam * x) ^ (m + r - k) := by
    rw [← pow_add, show (k - r) + (m + r - k) = m by omega]
  have hr_pow : (1 + lam * y) ^ r = (1 + lam * y) ^ (k - m) * (1 + lam * y) ^ (m + r - k) := by
    rw [← pow_add, show (k - m) + (m + r - k) = r by omega]
  rw [hm_pow, hr_pow] at heq
  have hfac : ((1 + lam * x) ^ (k - r) * (1 + lam * y) ^ (k - m)) *
        (x * (1 + lam * x) ^ (m + r - k)) =
      ((1 + lam * x) ^ (k - r) * (1 + lam * y) ^ (k - m)) *
        (y * (1 + lam * y) ^ (m + r - k)) := by
    linarith
  exact mul_left_cancel₀
    (mul_ne_zero (pow_ne_zero (k - r) hax.ne') (pow_ne_zero (k - m) hay.ne')) hfac

/-- Any ordered non-diagonal solution `(x, y)` with `x < y` straddles `tiSol k lam`. -/
theorem altSol_lt_tiSol_lt {k m r : ℕ} {lam x y : ℝ}
    (hm : m < k) (hr : r < k) (hlam : 0 < lam)
    (h : AltSol k m r lam x y) (hxy : x < y) :
    x < tiSol k lam ∧ tiSol k lam < y := by
  rcases h with ⟨hxpos, hypos, hx, hy⟩
  set t := tiSol k lam
  have htpos : 0 < t := tiSol_pos hlam
  have hteq : t = (1 + lam * t)⁻¹ ^ k := tiSol_eq hlam
  have hat : 0 < 1 + lam * t := by nlinarith
  have hax : 0 < 1 + lam * x := by nlinarith
  have hay : 0 < 1 + lam * y := by nlinarith
  constructor
  · by_contra hle
    push Not at hle
    have h1 : (1 + lam * x)⁻¹ ≤ (1 + lam * t)⁻¹ :=
      inv_anti₀ hat (by nlinarith)
    have h2 : (1 + lam * y)⁻¹ < (1 + lam * t)⁻¹ :=
      inv_strictAnti₀ hat (by nlinarith)
    have hp1 : (1 + lam * x)⁻¹ ^ m ≤ (1 + lam * t)⁻¹ ^ m :=
      pow_le_pow_left₀ (inv_nonneg.mpr hax.le) h1 m
    have hp2 : (1 + lam * y)⁻¹ ^ (k - m) < (1 + lam * t)⁻¹ ^ (k - m) :=
      pow_lt_pow_left₀ h2 (inv_nonneg.mpr hay.le) (by omega)
    have hmul : (1 + lam * x)⁻¹ ^ m * (1 + lam * y)⁻¹ ^ (k - m) <
        (1 + lam * t)⁻¹ ^ m * (1 + lam * t)⁻¹ ^ (k - m) := by
      calc
        (1 + lam * x)⁻¹ ^ m * (1 + lam * y)⁻¹ ^ (k - m)
            ≤ (1 + lam * t)⁻¹ ^ m * (1 + lam * y)⁻¹ ^ (k - m) :=
          mul_le_mul_of_nonneg_right hp1 (pow_nonneg (inv_nonneg.mpr hay.le) _)
        _ < (1 + lam * t)⁻¹ ^ m * (1 + lam * t)⁻¹ ^ (k - m) :=
          mul_lt_mul_of_pos_left hp2 (pow_pos (inv_pos.mpr hat) m)
    rw [← pow_add, Nat.add_sub_of_le hm.le, ← hteq, ← hx] at hmul
    linarith
  · by_contra hle
    push Not at hle
    have h1 : (1 + lam * t)⁻¹ ≤ (1 + lam * y)⁻¹ :=
      inv_anti₀ hay (by nlinarith)
    have h2 : (1 + lam * t)⁻¹ < (1 + lam * x)⁻¹ :=
      inv_strictAnti₀ hax (by nlinarith)
    have hp1 : (1 + lam * t)⁻¹ ^ r ≤ (1 + lam * y)⁻¹ ^ r :=
      pow_le_pow_left₀ (inv_nonneg.mpr hat.le) h1 r
    have hp2 : (1 + lam * t)⁻¹ ^ (k - r) < (1 + lam * x)⁻¹ ^ (k - r) :=
      pow_lt_pow_left₀ h2 (inv_nonneg.mpr hat.le) (by omega)
    have hmul : (1 + lam * t)⁻¹ ^ r * (1 + lam * t)⁻¹ ^ (k - r) <
        (1 + lam * y)⁻¹ ^ r * (1 + lam * x)⁻¹ ^ (k - r) := by
      calc
        (1 + lam * t)⁻¹ ^ r * (1 + lam * t)⁻¹ ^ (k - r)
            ≤ (1 + lam * y)⁻¹ ^ r * (1 + lam * t)⁻¹ ^ (k - r) :=
          mul_le_mul_of_nonneg_right hp1 (pow_nonneg (inv_nonneg.mpr hat.le) _)
        _ < (1 + lam * y)⁻¹ ^ r * (1 + lam * x)⁻¹ ^ (k - r) :=
          mul_lt_mul_of_pos_left hp2 (pow_pos (inv_pos.mpr hay) r)
    rw [← pow_add, Nat.add_sub_of_le hr.le, ← hteq, ← hy] at hmul
    linarith

/-! ### Section 2: Uniqueness when `m + r ≥ k - 1` -/

/-- When `m + r ≥ k - 1`, every positive solution of the alternating system coincides with the
unique translation-invariant solution. -/
theorem altSol_eq_of_add_ge_sub_one {k m r : ℕ} {lam x y : ℝ}
    (hm : m ≤ k) (hr : r ≤ k) (hkmr : k - 1 ≤ m + r) (hlam : 0 < lam)
    (h : AltSol k m r lam x y) :
    x = y ∧ x = tiSol k lam := by
  have hxy : x = y := by
    by_cases hle : m + r ≤ k
    · have hrat := altSol_ratio_le hm hr hle hlam h
      have hsub : k - m - r = 0 ∨ k - m - r = 1 := by omega
      rcases hsub with h0 | h1
      · rw [h0, pow_zero, pow_zero, mul_one, mul_one] at hrat
        exact hrat
      · rw [h1, pow_one, pow_one] at hrat
        linarith
    · have hge : k ≤ m + r := by omega
      have hrat := altSol_ratio_ge hm hr hge hlam h
      exact (strictMonoOn_mul_one_add_mul_pow (m + r - k) hlam).injOn h.1.le h.2.1.le hrat
  refine ⟨hxy, ?_⟩
  rw [← altSol_diag_iff_eq_tiSol hm hr hlam]
  rw [← hxy] at h
  exact h

/-- Set form of uniqueness when `m + r ≥ k - 1`. -/
theorem altSolSet_eq_singleton_of_add_ge_sub_one {k m r : ℕ} {lam : ℝ}
    (hm : m ≤ k) (hr : r ≤ k) (hkmr : k - 1 ≤ m + r) (hlam : 0 < lam) :
    {p : ℝ × ℝ | AltSol k m r lam p.1 p.2} = {(tiSol k lam, tiSol k lam)} := by
  ext ⟨x, y⟩
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · intro h
    obtain ⟨hxy, hx⟩ := altSol_eq_of_add_ge_sub_one hm hr hkmr hlam h
    exact ⟨hx, hxy.symm.trans hx⟩
  · rintro ⟨rfl, rfl⟩
    exact (altSol_diag_iff_eq_tiSol hm hr hlam).mpr rfl

/-- If a non-diagonal solution of `AltSol k m r lam` exists, then `m + r ≤ k - 2` (and `2 ≤ k`). -/
theorem add_le_sub_two_of_exists_altSol_ne {k m r : ℕ} {lam : ℝ}
    (hm : m ≤ k) (hr : r ≤ k) (hlam : 0 < lam)
    (hex : ∃ x y, AltSol k m r lam x y ∧ x ≠ y) :
    m + r ≤ k - 2 := by
  obtain ⟨x, y, hsol, hne⟩ := hex
  by_contra hlt
  have hkmr : k - 1 ≤ m + r := by omega
  exact hne (altSol_eq_of_add_ge_sub_one hm hr hkmr hlam hsol).1

/-! ### Section 3: Polynomial factorization `altRatioPoly` and threshold existence -/

/-- The symmetric polynomial factor in `x * (1 + lam * y) ^ n - y * (1 + lam * x) ^ n`. -/
def altRatioPoly (n : ℕ) (lam x y : ℝ) : ℝ :=
  (∑ j ∈ Finset.Icc 2 n,
    (n.choose j : ℝ) * lam ^ j * x * y *
      ∑ i ∈ Finset.range (j - 1), x ^ i * y ^ (j - 2 - i)) - 1

theorem altRatioPoly_def (n : ℕ) (lam x y : ℝ) :
    altRatioPoly n lam x y =
      (∑ j ∈ Finset.Icc 2 n,
        (n.choose j : ℝ) * lam ^ j * x * y *
          ∑ i ∈ Finset.range (j - 1), x ^ i * y ^ (j - 2 - i)) - 1 :=
  rfl

/-- `altRatioPoly n lam x y` is symmetric in `x` and `y`. -/
theorem altRatioPoly_symm (n : ℕ) (lam x y : ℝ) :
    altRatioPoly n lam x y = altRatioPoly n lam y x := by
  rw [altRatioPoly_def, altRatioPoly_def]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
  have hinner :
      ∑ i ∈ Finset.range (j - 1), x ^ i * y ^ (j - 2 - i) =
        ∑ i ∈ Finset.range (j - 1), y ^ i * x ^ (j - 2 - i) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i < j - 1 := Finset.mem_range.mp hi
    have h1 : j - 1 - 1 - i = j - 2 - i := by omega
    have h2 : j - 2 - (j - 1 - 1 - i) = i := by omega
    rw [h2, h1, mul_comm]
  rw [hinner]
  ring

/-- Exact polynomial factorization of the ratio difference
`x * (1 + lam * y) ^ n - y * (1 + lam * x) ^ n = (y - x) * altRatioPoly n lam x y`. -/
theorem sub_mul_altRatioPoly (n : ℕ) (lam x y : ℝ) :
    x * (1 + lam * y) ^ n - y * (1 + lam * x) ^ n =
      (y - x) * altRatioPoly n lam x y := by
  have hbin : ∀ t : ℝ, (1 + lam * t) ^ n =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * lam ^ j * t ^ j := by
    intro t
    rw [add_comm 1 (lam * t), add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [one_pow, mul_one, mul_pow]
    ring
  rw [hbin y, hbin x, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hterm :
      ∑ j ∈ Finset.range (n + 1),
        (x * ((n.choose j : ℝ) * lam ^ j * y ^ j) -
          y * ((n.choose j : ℝ) * lam ^ j * x ^ j)) =
      (x - y) + ∑ j ∈ Finset.Icc 2 n,
        (n.choose j : ℝ) * lam ^ j * (x * y ^ j - y * x ^ j) := by
    cases n with
    | zero => simp
    | succ m =>
      rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one]
      cases m with
      | zero =>
        rw [Finset.sum_range_one]
        have hIcc : Finset.Icc 2 1 = ∅ := by decide
        rw [hIcc, Finset.sum_empty]
        simp
        ring
      | succ p =>
        rw [Finset.sum_range_succ']
        simp only [zero_add, pow_one, Nat.choose_one_right]
        have h1 : x * (((p + 2 : ℕ) : ℝ) * lam * y) - y * (((p + 2 : ℕ) : ℝ) * lam * x) = 0 := by
          ring
        rw [h1, add_zero, add_comm]
        congr 1
        refine Finset.sum_bij (fun j _ ↦ j + 2) ?_ ?_ ?_ ?_
        · intro j hj
          have hj' : j < p + 1 := Finset.mem_range.mp hj
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro a _ b _ hab
          omega
        · intro b hb
          rcases Finset.mem_Icc.mp hb with ⟨hb2, hbn⟩
          exact ⟨b - 2, Finset.mem_range.mpr (by omega), by omega⟩
        · intro j _
          ring
  rw [hterm, altRatioPoly_def, mul_sub, mul_one, Finset.mul_sum]
  have hsum :
      ∑ j ∈ Finset.Icc 2 n,
        (n.choose j : ℝ) * lam ^ j * (x * y ^ j - y * x ^ j) =
      ∑ j ∈ Finset.Icc 2 n,
        (y - x) * ((n.choose j : ℝ) * lam ^ j * x * y *
          ∑ i ∈ Finset.range (j - 1), x ^ i * y ^ (j - 2 - i)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    have hgeom : (y - x) * ∑ i ∈ Finset.range (j - 1), x ^ i * y ^ (j - 2 - i) =
        y ^ (j - 1) - x ^ (j - 1) := by
      have hg := (Commute.all y x).geom_sum₂_mul (j - 1)
      have hre : ∑ i ∈ Finset.range (j - 1), y ^ i * x ^ (j - 1 - 1 - i) =
          ∑ i ∈ Finset.range (j - 1), x ^ i * y ^ (j - 2 - i) := by
        rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi' : i < j - 1 := Finset.mem_range.mp hi
        have h1 : j - 1 - 1 - (j - 1 - 1 - i) = i := by omega
        have h2 : j - 1 - 1 - i = j - 2 - i := by omega
        rw [h1, h2, mul_comm]
      rw [hre] at hg
      linarith
    have hpowy : y * y ^ (j - 1) = y ^ j := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ j)]
    have hpowx : x * x ^ (j - 1) = x ^ j := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ j)]
    calc
      (n.choose j : ℝ) * lam ^ j * (x * y ^ j - y * x ^ j)
          = (n.choose j : ℝ) * lam ^ j * x * y * (y ^ (j - 1) - x ^ (j - 1)) := by
            rw [← hpowy, ← hpowx]; ring
      _ = (y - x) * ((n.choose j : ℝ) * lam ^ j * x * y *
            ∑ i ∈ Finset.range (j - 1), x ^ i * y ^ (j - 2 - i)) := by
            rw [← hgeom]; ring
  rw [hsum]
  ring

/-- Explicit form of `altRatioPoly` at `n = 2`. -/
theorem altRatioPoly_two (lam x y : ℝ) :
    altRatioPoly 2 lam x y = lam ^ 2 * x * y - 1 := by
  rw [altRatioPoly_def]
  have hIcc : Finset.Icc 2 2 = {2} := by decide
  rw [hIcc, Finset.sum_singleton]
  norm_num

/-- Explicit form of `altRatioPoly` at `n = 3`. -/
theorem altRatioPoly_three (lam x y : ℝ) :
    altRatioPoly 3 lam x y = lam ^ 2 * x * y * (3 + lam * (x + y)) - 1 := by
  rw [altRatioPoly_def]
  have hIcc : Finset.Icc 2 3 = {2, 3} := by decide
  rw [hIcc, Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)]
  have hr1 : Finset.range 1 = {0} := by decide
  have hr2 : Finset.range 2 = {0, 1} := by decide
  norm_num [hr1, hr2, Nat.choose]
  ring

/-- Diagonal expansion of `altRatioPoly n lam x x`. -/
theorem altRatioPoly_diag (n : ℕ) (lam x : ℝ) :
    altRatioPoly n lam x x =
      (∑ j ∈ Finset.Icc 2 n, ((j - 1 : ℕ) : ℝ) * (n.choose j : ℝ) * lam ^ j * x ^ j) - 1 := by
  rw [altRatioPoly_def]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
  have hinner : ∑ i ∈ Finset.range (j - 1), x ^ i * x ^ (j - 2 - i) =
      ((j - 1 : ℕ) : ℝ) * x ^ (j - 2) := by
    have hconst : ∀ i ∈ Finset.range (j - 1), x ^ i * x ^ (j - 2 - i) = x ^ (j - 2) := by
      intro i hi
      have hi' : i < j - 1 := Finset.mem_range.mp hi
      rw [← pow_add, show i + (j - 2 - i) = j - 2 by omega]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hinner]
  have hpow : x * x * x ^ (j - 2) = x ^ j := by
    calc
      x * x * x ^ (j - 2) = x ^ 2 * x ^ (j - 2) := by ring
      _ = x ^ (2 + (j - 2)) := by rw [← pow_add]
      _ = x ^ j := by rw [Nat.add_sub_of_le hj2]
  calc
    (n.choose j : ℝ) * lam ^ j * x * x * (((j - 1 : ℕ) : ℝ) * x ^ (j - 2))
        = ((j - 1 : ℕ) : ℝ) * (n.choose j : ℝ) * lam ^ j * (x * x * x ^ (j - 2)) := by ring
    _ = ((j - 1 : ℕ) : ℝ) * (n.choose j : ℝ) * lam ^ j * x ^ j := by rw [hpow]

private lemma differentiable_altRatioPoly_left (n : ℕ) (lam y : ℝ) :
    Differentiable ℝ (fun x ↦ altRatioPoly n lam x y) := by
  unfold altRatioPoly
  refine Differentiable.sub ?_ (differentiable_const 1)
  refine Differentiable.fun_sum fun j _ ↦ ?_
  refine Differentiable.mul ?_ ?_
  · fun_prop
  · refine Differentiable.fun_sum fun i _ ↦ ?_
    fun_prop

/-- Closed form of the diagonal polynomial `altRatioPoly n lam x x` for `1 ≤ n`. -/
theorem altRatioPoly_diag_eq {n : ℕ} (hn : 1 ≤ n) (lam x : ℝ) :
    altRatioPoly n lam x x =
      (((n - 1 : ℕ) : ℝ) * lam * x - 1) * (1 + lam * x) ^ (n - 1) := by
  have hd1 : HasDerivAt (fun t : ℝ ↦ t * (1 + lam * x) ^ n - x * (1 + lam * t) ^ n)
      ((1 + lam * x) ^ n - x * (n * (1 + lam * x) ^ (n - 1) * lam)) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t * (1 + lam * x) ^ n) ((1 + lam * x) ^ n) x := by
      simpa using (hasDerivAt_id x).mul_const ((1 + lam * x) ^ n)
    have h2 : HasDerivAt (fun t : ℝ ↦ 1 + lam * t) lam x := by
      have hmul : HasDerivAt (fun t : ℝ ↦ lam * t) lam x := by
        simpa using (hasDerivAt_id x).const_mul lam
      simpa using hmul.const_add (1 : ℝ)
    have h3 : HasDerivAt (fun t : ℝ ↦ (1 + lam * t) ^ n)
        ((n : ℝ) * (1 + lam * x) ^ (n - 1) * lam) x := h2.pow n
    exact h1.sub (h3.const_mul x)
  have hd2 : HasDerivAt (fun t : ℝ ↦ (x - t) * altRatioPoly n lam t x)
      (-altRatioPoly n lam x x) x := by
    have hsub : HasDerivAt (fun t : ℝ ↦ x - t) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub x
    have hpoly : HasDerivAt (fun t : ℝ ↦ altRatioPoly n lam t x)
        (deriv (fun t : ℝ ↦ altRatioPoly n lam t x) x) x :=
      (differentiable_altRatioPoly_left n lam x x).hasDerivAt
    have hmul := hsub.mul hpoly
    have hval : (-1 : ℝ) * altRatioPoly n lam x x +
        (x - x) * deriv (fun t : ℝ ↦ altRatioPoly n lam t x) x =
        -altRatioPoly n lam x x := by ring
    rwa [hval] at hmul
  have hfun : (fun t : ℝ ↦ t * (1 + lam * x) ^ n - x * (1 + lam * t) ^ n) =
      (fun t : ℝ ↦ (x - t) * altRatioPoly n lam t x) := by
    funext t
    exact sub_mul_altRatioPoly n lam t x
  rw [hfun] at hd1
  have huniq := hd1.unique hd2
  have hpow : (1 + lam * x) ^ n = (1 + lam * x) * (1 + lam * x) ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  have hcast : (((n - 1 : ℕ) : ℝ)) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  rw [hcast]
  rw [hpow] at huniq
  linarith

/-- For `2 ≤ n` and `lam > 0`, `altRatioPoly n lam x x = 0` has the unique positive root
`x = 1 / (lam * (n - 1))`. -/
theorem existsUnique_pos_altRatioPoly_diag_eq_zero {n : ℕ} {lam : ℝ}
    (hn : 2 ≤ n) (hlam : 0 < lam) :
    ∃! x : ℝ, 0 < x ∧ altRatioPoly n lam x x = 0 := by
  have hn1 : 1 ≤ n := by omega
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
    have : 0 < n - 1 := by omega
    exact_mod_cast this
  refine ⟨1 / (lam * ((n - 1 : ℕ) : ℝ)), ?_, ?_⟩
  · refine ⟨by positivity, ?_⟩
    rw [altRatioPoly_diag_eq hn1]
    have hzero : ((n - 1 : ℕ) : ℝ) * lam * (1 / (lam * ((n - 1 : ℕ) : ℝ))) - 1 = 0 := by
      field_simp [hlam.ne', hn1_pos.ne']
      ring
    rw [hzero, zero_mul]
  · rintro x ⟨hxpos, hxeq⟩
    rw [altRatioPoly_diag_eq hn1] at hxeq
    have hpow_pos : (0 : ℝ) < (1 + lam * x) ^ (n - 1) := pow_pos (by nlinarith) (n - 1)
    have hlin : ((n - 1 : ℕ) : ℝ) * lam * x - 1 = 0 :=
      (mul_eq_zero.mp hxeq).resolve_right hpow_pos.ne'
    field_simp [hlam.ne', hn1_pos.ne']
    linarith

private lemma strictMonoOn_altRatioPoly_left {n : ℕ} {lam y : ℝ}
    (hn : 2 ≤ n) (hlam : 0 < lam) (hy : 0 < y) :
    StrictMonoOn (fun x : ℝ ↦ altRatioPoly n lam x y) (Set.Ici 0) := by
  intro a ha b hb hab
  have ha0 : 0 ≤ a := ha
  have hb0 : 0 ≤ b := hb
  dsimp only
  rw [altRatioPoly_def, altRatioPoly_def]
  apply sub_lt_sub_right
  refine Finset.sum_lt_sum ?_ ?_
  · intro j hj
    have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    have hcoeff : 0 ≤ (n.choose j : ℝ) * lam ^ j * y := by positivity
    have hinner :
        a * ∑ i ∈ Finset.range (j - 1), a ^ i * y ^ (j - 2 - i) ≤
          b * ∑ i ∈ Finset.range (j - 1), b ^ i * y ^ (j - 2 - i) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hpa : a * (a ^ i * y ^ (j - 2 - i)) = a ^ (i + 1) * y ^ (j - 2 - i) := by
        rw [pow_succ']; ring
      have hpb : b * (b ^ i * y ^ (j - 2 - i)) = b ^ (i + 1) * y ^ (j - 2 - i) := by
        rw [pow_succ']; ring
      rw [hpa, hpb]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha0 hab.le (i + 1)) (pow_nonneg hy.le _)
    calc
      (n.choose j : ℝ) * lam ^ j * a * y * ∑ i ∈ Finset.range (j - 1), a ^ i * y ^ (j - 2 - i)
          = ((n.choose j : ℝ) * lam ^ j * y) *
              (a * ∑ i ∈ Finset.range (j - 1), a ^ i * y ^ (j - 2 - i)) := by ring
      _ ≤ ((n.choose j : ℝ) * lam ^ j * y) *
              (b * ∑ i ∈ Finset.range (j - 1), b ^ i * y ^ (j - 2 - i)) :=
            mul_le_mul_of_nonneg_left hinner hcoeff
      _ = (n.choose j : ℝ) * lam ^ j * b * y *
              ∑ i ∈ Finset.range (j - 1), b ^ i * y ^ (j - 2 - i) := by ring
  · refine ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩, ?_⟩
    have hr1 : Finset.range (2 - 1) = {0} := by decide
    rw [hr1, Finset.sum_singleton, Finset.sum_singleton]
    have hch : 0 < (n.choose 2 : ℝ) := by
      exact_mod_cast Nat.choose_pos hn
    have hcoeff : 0 < (n.choose 2 : ℝ) * lam ^ 2 * y := by positivity
    simp only [Nat.sub_self, pow_zero, mul_one]
    nlinarith

/-- For `2 ≤ n`, `lam > 0`, and `y > 0`, `altRatioPoly n lam x y = 0` has a unique positive
root `x`. -/
theorem existsUnique_pos_altRatioPoly_eq_zero {n : ℕ} {lam y : ℝ}
    (hn : 2 ≤ n) (hlam : 0 < lam) (hy : 0 < y) :
    ∃! x : ℝ, 0 < x ∧ altRatioPoly n lam x y = 0 := by
  have hch : 0 < (n.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hn
  have hc2 : 0 < (n.choose 2 : ℝ) * lam ^ 2 * y := by positivity
  let M : ℝ := 1 / ((n.choose 2 : ℝ) * lam ^ 2 * y) + 1
  have hMpos : 0 < M := by positivity
  have hcont : ContinuousOn (fun x : ℝ ↦ altRatioPoly n lam x y) (Set.Icc 0 M) :=
    (differentiable_altRatioPoly_left n lam y).continuous.continuousOn
  have h0 : altRatioPoly n lam 0 y = -1 := by
    rw [altRatioPoly_def]
    simp
  have hM : 0 ≤ altRatioPoly n lam M y := by
    rw [altRatioPoly_def]
    have h2mem : (2 : ℕ) ∈ Finset.Icc 2 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
    have hnonneg : ∀ j ∈ Finset.Icc 2 n,
        0 ≤ (n.choose j : ℝ) * lam ^ j * M * y *
          ∑ i ∈ Finset.range (j - 1), M ^ i * y ^ (j - 2 - i) := by
      intro j _
      refine mul_nonneg (by positivity) ?_
      exact Finset.sum_nonneg fun i _ ↦ by positivity
    have hle := Finset.single_le_sum hnonneg h2mem
    have hr1 : Finset.range (2 - 1) = {0} := by decide
    rw [hr1, Finset.sum_singleton] at hle
    have hsimp : (n.choose 2 : ℝ) * lam ^ 2 * M * y * (M ^ 0 * y ^ (2 - 2 - 0)) =
        1 + (n.choose 2 : ℝ) * lam ^ 2 * y := by
      simp only [Nat.sub_self, pow_zero, mul_one]
      dsimp [M]
      field_simp [hc2.ne']
    rw [hsimp] at hle
    linarith
  have hmem : (0 : ℝ) ∈ Set.Icc (altRatioPoly n lam 0 y) (altRatioPoly n lam M y) :=
    ⟨by linarith, hM⟩
  obtain ⟨x, hxIcc, hgx⟩ := intermediate_value_Icc hMpos.le hcont hmem
  have hxpos : 0 < x := by
    rcases eq_or_lt_of_le hxIcc.1 with rfl | hlt
    · exfalso; linarith [h0, hgx]
    · exact hlt
  refine ⟨x, ⟨hxpos, hgx⟩, ?_⟩
  intro x' ⟨hx'pos, hgx'⟩
  exact (strictMonoOn_altRatioPoly_left hn hlam hy).injOn hx'pos.le hxpos.le (hgx'.trans hgx.symm)

/-- Counterexample showing that `m + r ≤ k - 2` alone does not guarantee a non-diagonal solution
at arbitrary `lam > 0`: for `k = 2, m = 0, r = 0, lam = 1`, every solution is diagonal. -/
theorem not_exists_altSol_ne_two_zero_zero_one :
    ∀ x y : ℝ, AltSol 2 0 0 1 x y → x = y := by
  intro x y h
  by_contra hne
  have hrat := altSol_ratio_le (by omega : 0 ≤ 2) (by omega : 0 ≤ 2) (by omega : 0 + 0 ≤ 2)
    zero_lt_one h
  have hfac : (y - x) * (x * y - 1) = 0 := by
    have hsub := sub_mul_altRatioPoly 2 1 x y
    rw [altRatioPoly_two] at hsub
    have h0 : x * (1 + 1 * y) ^ 2 - y * (1 + 1 * x) ^ 2 = 0 := sub_eq_zero.mpr hrat
    linarith
  have hxy1 : x * y = 1 := by
    have := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr (Ne.symm hne))
    linarith
  rcases h with ⟨hxpos, hypos, hx, hy⟩
  have hx1 : x < 1 := by
    rw [hx, pow_zero, one_mul, show 2 - 0 = 2 by rfl]
    exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ (by linarith)) two_ne_zero
  have hy1 : y < 1 := by
    rw [hy, pow_zero, one_mul, show 2 - 0 = 2 by rfl]
    exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ (by linarith)) two_ne_zero
  nlinarith

private noncomputable def ratioBranch (n : ℕ) (lam y : ℝ) : ℝ :=
  @dite ℝ (2 ≤ n ∧ 0 < lam ∧ 0 < y) (Classical.propDecidable _)
    (fun h ↦ (existsUnique_pos_altRatioPoly_eq_zero h.1 h.2.1 h.2.2).choose)
    (fun _ ↦ 0)

private lemma ratioBranch_spec {n : ℕ} {lam y : ℝ}
    (hn : 2 ≤ n) (hlam : 0 < lam) (hy : 0 < y) :
    0 < ratioBranch n lam y ∧ altRatioPoly n lam (ratioBranch n lam y) y = 0 := by
  simp only [ratioBranch, hn, hlam, hy, and_self, ↓reduceDIte]
  exact (existsUnique_pos_altRatioPoly_eq_zero hn hlam hy).choose_spec.1

private lemma ratioBranch_unique {n : ℕ} {lam x y : ℝ}
    (hn : 2 ≤ n) (hlam : 0 < lam) (hy : 0 < y)
    (hx : 0 < x) (hzero : altRatioPoly n lam x y = 0) :
    x = ratioBranch n lam y := by
  simp only [ratioBranch, hn, hlam, hy, and_self, ↓reduceDIte]
  exact (existsUnique_pos_altRatioPoly_eq_zero hn hlam hy).choose_spec.2 x ⟨hx, hzero⟩

private lemma ratioBranch_involutive {n : ℕ} {lam y : ℝ}
    (hn : 2 ≤ n) (hlam : 0 < lam) (hy : 0 < y) :
    ratioBranch n lam (ratioBranch n lam y) = y := by
  obtain ⟨hxpos, hzero⟩ := ratioBranch_spec hn hlam hy
  symm
  exact ratioBranch_unique hn hlam hxpos hy (by rw [altRatioPoly_symm]; exact hzero)

private lemma ratioBranch_strictAntiOn {n : ℕ} {lam : ℝ}
    (hn : 2 ≤ n) (hlam : 0 < lam) :
    StrictAntiOn (ratioBranch n lam) (Set.Ioi 0) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  obtain ⟨hx₁, hz₁⟩ := ratioBranch_spec hn hlam hy₁
  obtain ⟨hx₂, hz₂⟩ := ratioBranch_spec hn hlam hy₂
  have hinc : altRatioPoly n lam (ratioBranch n lam y₁) y₁ <
      altRatioPoly n lam (ratioBranch n lam y₁) y₂ := by
    rw [altRatioPoly_symm n lam _ y₁, altRatioPoly_symm n lam _ y₂]
    exact strictMonoOn_altRatioPoly_left hn hlam hx₁ hy₁.le hy₂.le hlt
  have hgt : altRatioPoly n lam (ratioBranch n lam y₂) y₂ <
      altRatioPoly n lam (ratioBranch n lam y₁) y₂ := by
    linarith
  by_contra hle
  push Not at hle
  have := (strictMonoOn_altRatioPoly_left hn hlam hy₂).monotoneOn hx₁.le hx₂.le hle
  linarith

private lemma continuousOn_ratioBranch {n : ℕ} {lam : ℝ}
    (hn : 2 ≤ n) (hlam : 0 < lam) :
    ContinuousOn (ratioBranch n lam) (Set.Ioi 0) := by
  rw [Metric.continuousOn_iff]
  intro y hy ε hε
  have hanti := ratioBranch_strictAntiOn hn hlam
  obtain ⟨hφy_pos, _⟩ := ratioBranch_spec hn hlam hy
  set a : ℝ := max (ratioBranch n lam y - ε) (ratioBranch n lam y / 2)
  set b : ℝ := ratioBranch n lam y + ε
  have ha_pos : 0 < a := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hb_pos : 0 < b := by linarith
  have ha_lt : a < ratioBranch n lam y := max_lt (by linarith) (by linarith)
  have hb_gt : ratioBranch n lam y < b := by linarith
  have hφb_lt : ratioBranch n lam b < y := by
    have := hanti hφy_pos hb_pos hb_gt
    rwa [ratioBranch_involutive hn hlam hy] at this
  have hy_lt_φa : y < ratioBranch n lam a := by
    have := hanti ha_pos hφy_pos ha_lt
    rwa [ratioBranch_involutive hn hlam hy] at this
  let δ : ℝ := min (y - ratioBranch n lam b) (ratioBranch n lam a - y)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  refine ⟨δ, hδ, fun t ht hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have htb : ratioBranch n lam b < t := by
    have : |t - y| < y - ratioBranch n lam b := lt_of_lt_of_le hdist (min_le_left _ _)
    linarith [(abs_lt.mp this).1]
  have hta : t < ratioBranch n lam a := by
    have : |t - y| < ratioBranch n lam a - y := lt_of_lt_of_le hdist (min_le_right _ _)
    linarith [(abs_lt.mp this).2]
  have hφb_pos : 0 < ratioBranch n lam b := (ratioBranch_spec hn hlam hb_pos).1
  have hφa_pos : 0 < ratioBranch n lam a := (ratioBranch_spec hn hlam ha_pos).1
  have hlow : a < ratioBranch n lam t := by
    have := hanti ht hφa_pos hta
    rwa [ratioBranch_involutive hn hlam ha_pos] at this
  have hhigh : ratioBranch n lam t < b := by
    have := hanti hφb_pos ht htb
    rwa [ratioBranch_involutive hn hlam hb_pos] at this
  have ha_ge : ratioBranch n lam y - ε ≤ a := le_max_left _ _
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- When `2 ≤ k` and `m + r ≤ k - 2`, letting `n := k - m - r`, there exists an ordered
non-diagonal solution `x < y` of `AltSol k m r lam x y` for every
`lam > (n / (n - 1)) ^ k / (n - 1)`. -/
theorem exists_altSol_ne_of_gt_threshold {k m r : ℕ} {lam : ℝ}
    (hk : 2 ≤ k) (hmr : m + r ≤ k - 2)
    (hlam : ((k - m - r : ℝ) / (k - m - r - 1 : ℝ)) ^ k / (k - m - r - 1 : ℝ) < lam) :
    ∃ x y : ℝ, x < y ∧ AltSol k m r lam x y := by
  set n : ℕ := k - m - r
  have hn2 : 2 ≤ n := by omega
  have hn_cast : (n : ℝ) = (k : ℝ) - m - r := by
    have hle1 : m ≤ k := by omega
    have hle2 : r ≤ k - m := by omega
    simp only [n]
    rw [Nat.cast_sub hle2, Nat.cast_sub hle1]
  have hn1_cast : ((n - 1 : ℕ) : ℝ) = (k : ℝ) - m - r - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, hn_cast]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith
    linarith
  have hthresh_pos : 0 < ((k - m - r : ℝ) / (k - m - r - 1 : ℝ)) ^ k / (k - m - r - 1 : ℝ) := by
    rw [← hn_cast]
    have hsub : (n : ℝ) - 1 = (k : ℝ) - m - r - 1 := by linarith
    have h1 : (0 : ℝ) < (k : ℝ) - m - r - 1 := by linarith
    positivity
  have hlam_pos : 0 < lam := lt_trans hthresh_pos hlam
  let y₀ : ℝ := 1 / (lam * ((n - 1 : ℕ) : ℝ))
  have hy₀_pos : 0 < y₀ := by
    have : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by rw [hn1_cast]; linarith
    positivity
  have hφy₀ : ratioBranch n lam y₀ = y₀ := by
    symm
    apply ratioBranch_unique hn2 hlam_pos hy₀_pos hy₀_pos
    rw [altRatioPoly_diag_eq (by omega : 1 ≤ n)]
    have hpos1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by rw [hn1_cast]; linarith
    have hzero : ((n - 1 : ℕ) : ℝ) * lam * y₀ - 1 = 0 := by
      dsimp [y₀]
      field_simp [hlam_pos.ne', hpos1.ne']
      ring
    rw [hzero, zero_mul]
  let H : ℝ → ℝ := fun y ↦
    ratioBranch n lam y * (1 + lam * ratioBranch n lam y) ^ m * (1 + lam * y) ^ (k - m)
  have hHy₀ : H y₀ < 1 := by
    have h1 : 1 + lam * y₀ = (k - m - r : ℝ) / (k - m - r - 1 : ℝ) := by
      dsimp [y₀]
      rw [hn1_cast]
      have hden : (k : ℝ) - m - r - 1 ≠ 0 := by linarith
      field_simp [hlam_pos.ne', hden]
      ring
    have hval : H y₀ =
        (((k - m - r : ℝ) / (k - m - r - 1 : ℝ)) ^ k / (k - m - r - 1 : ℝ)) / lam := by
      dsimp [H]
      rw [hφy₀, mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega : m ≤ k), h1]
      dsimp [y₀]
      rw [hn1_cast]
      have hden : (k : ℝ) - m - r - 1 ≠ 0 := by linarith
      field_simp [hlam_pos.ne', hden]
    rw [hval, div_lt_one hlam_pos]
    exact hlam
  have hH_symm : ∀ y : ℝ, 0 < y →
      H y = y * (1 + lam * y) ^ r * (1 + lam * ratioBranch n lam y) ^ (k - r) := by
    intro y hy
    obtain ⟨hxpos, hzero⟩ := ratioBranch_spec hn2 hlam_pos hy
    have hsub := sub_mul_altRatioPoly n lam (ratioBranch n lam y) y
    rw [hzero, mul_zero] at hsub
    have hrat : ratioBranch n lam y * (1 + lam * y) ^ n =
        y * (1 + lam * ratioBranch n lam y) ^ n := sub_eq_zero.mp hsub
    have hkm : k - m = r + n := by omega
    have hkr : k - r = m + n := by omega
    dsimp [H]
    rw [hkm, hkr, pow_add, pow_add]
    calc
      ratioBranch n lam y * (1 + lam * ratioBranch n lam y) ^ m *
          ((1 + lam * y) ^ r * (1 + lam * y) ^ n)
          = (ratioBranch n lam y * (1 + lam * y) ^ n) *
              (1 + lam * ratioBranch n lam y) ^ m * (1 + lam * y) ^ r := by ring
      _ = (y * (1 + lam * ratioBranch n lam y) ^ n) *
              (1 + lam * ratioBranch n lam y) ^ m * (1 + lam * y) ^ r := by rw [hrat]
      _ = y * (1 + lam * y) ^ r *
              ((1 + lam * ratioBranch n lam y) ^ m * (1 + lam * ratioBranch n lam y) ^ n) := by
            ring
  let y₁ : ℝ := max (y₀ + 1) 2
  have hy₀_lt_y₁ : y₀ < y₁ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hy₁_ge : 2 ≤ y₁ := le_max_right _ _
  have hy₁_pos : 0 < y₁ := by linarith
  have hHy₁ : 1 ≤ H y₁ := by
    rw [hH_symm y₁ hy₁_pos]
    obtain ⟨hxpos, _⟩ := ratioBranch_spec hn2 hlam_pos hy₁_pos
    have ha1 : 1 ≤ (1 + lam * y₁) ^ r := one_le_pow₀ (by nlinarith)
    have ha2 : 1 ≤ (1 + lam * ratioBranch n lam y₁) ^ (k - r) := one_le_pow₀ (by nlinarith)
    have hmul : 1 ≤ (1 + lam * y₁) ^ r * (1 + lam * ratioBranch n lam y₁) ^ (k - r) :=
      one_le_mul_of_one_le_of_one_le ha1 ha2
    nlinarith
  have hcont_φ : ContinuousOn (ratioBranch n lam) (Set.Icc y₀ y₁) :=
    (continuousOn_ratioBranch hn2 hlam_pos).mono fun t ht ↦ lt_of_lt_of_le hy₀_pos ht.1
  have hcont_H : ContinuousOn H (Set.Icc y₀ y₁) :=
    (hcont_φ.mul ((continuousOn_const.add (continuousOn_const.mul hcont_φ)).pow m)).mul
      ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).pow (k - m))
  have hmem : (1 : ℝ) ∈ Set.Icc (H y₀) (H y₁) := ⟨hHy₀.le, hHy₁⟩
  obtain ⟨y, hyIcc, hHy⟩ := intermediate_value_Icc hy₀_lt_y₁.le hcont_H hmem
  have hy₀_lt_y : y₀ < y := by
    rcases eq_or_lt_of_le hyIcc.1 with rfl | hlt
    · exfalso; linarith [hHy₀, hHy]
    · exact hlt
  have hy_pos : 0 < y := lt_trans hy₀_pos hy₀_lt_y
  set x : ℝ := ratioBranch n lam y
  have hx_pos : 0 < x := (ratioBranch_spec hn2 hlam_pos hy_pos).1
  have hx_lt_y₀ : x < y₀ := by
    have := ratioBranch_strictAntiOn hn2 hlam_pos hy₀_pos hy_pos hy₀_lt_y
    rwa [hφy₀] at this
  have hxy : x < y := lt_trans hx_lt_y₀ hy₀_lt_y
  have hax : 0 < 1 + lam * x := by nlinarith
  have hay : 0 < 1 + lam * y := by nlinarith
  have h1 : x * (1 + lam * x) ^ m * (1 + lam * y) ^ (k - m) = 1 := hHy
  have h2 : y * (1 + lam * y) ^ r * (1 + lam * x) ^ (k - r) = 1 := by
    rw [← hH_symm y hy_pos]; exact hHy
  refine ⟨x, y, hxy, hx_pos, hy_pos, ?_, ?_⟩
  · have hden : (1 + lam * x) ^ m * (1 + lam * y) ^ (k - m) ≠ 0 :=
      mul_ne_zero (pow_ne_zero m hax.ne') (pow_ne_zero (k - m) hay.ne')
    rw [inv_pow, inv_pow, ← mul_inv]
    exact eq_inv_of_mul_eq_one_left (by linarith)
  · have hden : (1 + lam * y) ^ r * (1 + lam * x) ^ (k - r) ≠ 0 :=
      mul_ne_zero (pow_ne_zero r hay.ne') (pow_ne_zero (k - r) hax.ne')
    rw [inv_pow, inv_pow, ← mul_inv]
    exact eq_inv_of_mul_eq_one_left (by linarith)

/-! ### Section 4: The symmetric case `m = r`, `2 * m ≤ k - 2` -/

/-- Critical activity threshold for the symmetric case `m = r`, `2 * m ≤ k - 2`. -/
noncomputable def thm5CritLambda (k m : ℕ) : ℝ :=
  ((k - 2 * m : ℝ) / (k - 2 * m - 1 : ℝ)) ^ k / (k - 2 * m - 1 : ℝ)

theorem thm5CritLambda_def (k m : ℕ) :
    thm5CritLambda k m =
      ((k - 2 * m : ℝ) / (k - 2 * m - 1 : ℝ)) ^ k / (k - 2 * m - 1 : ℝ) :=
  rfl

/-- The explicit inverse map `f(x) = lam⁻¹ * ((x * (1 + lam * x) ^ m)⁻¹ ^ ((k - m)⁻¹) - 1)`
appearing in the reduced symmetric system. -/
noncomputable def symmInvMap (k m : ℕ) (lam x : ℝ) : ℝ :=
  lam⁻¹ * (x * (1 + lam * x) ^ m)⁻¹ ^ (((k - m : ℕ) : ℝ)⁻¹) - lam⁻¹

theorem symmInvMap_def (k m : ℕ) (lam x : ℝ) :
    symmInvMap k m lam x =
      lam⁻¹ * (x * (1 + lam * x) ^ m)⁻¹ ^ (((k - m : ℕ) : ℝ)⁻¹) - lam⁻¹ :=
  rfl

/-- For `m < k`, `lam > 0`, and `1 < x`, `symmInvMap k m lam x` is strictly negative, showing
that `symmInvMap` takes negative values above `1`. -/
theorem symmInvMap_lt_zero_of_one_lt {k m : ℕ} {lam x : ℝ}
    (hm : m < k) (hlam : 0 < lam) (hx : 1 < x) :
    symmInvMap k m lam x < 0 := by
  have hkm_pos : (0 : ℝ) < ((k - m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - m)
  have h1 : 1 ≤ (1 + lam * x) ^ m := one_le_pow₀ (by nlinarith)
  have hprod : 1 < x * (1 + lam * x) ^ m :=
    lt_of_lt_of_le hx (le_mul_of_one_le_right (by linarith) h1)
  have hinv_pos : 0 < (x * (1 + lam * x) ^ m)⁻¹ := inv_pos.mpr (by linarith)
  have hinv_lt : (x * (1 + lam * x) ^ m)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hprod
  have hrpow : (x * (1 + lam * x) ^ m)⁻¹ ^ (((k - m : ℕ) : ℝ)⁻¹) < 1 :=
    Real.rpow_lt_one hinv_pos.le hinv_lt (inv_pos.mpr hkm_pos)
  rw [symmInvMap_def, sub_lt_zero]
  have hmul : lam⁻¹ * (x * (1 + lam * x) ^ m)⁻¹ ^ (((k - m : ℕ) : ℝ)⁻¹) < lam⁻¹ * 1 :=
    mul_lt_mul_of_pos_left hrpow (inv_pos.mpr hlam)
  rwa [mul_one] at hmul

/-- The unique positive solution `x` of `x * (1 + lam * x) ^ m = (1 + lam * y)⁻¹ ^ (k - m)`
for `lam > 0` and `y ≥ 0` (and `0` otherwise). This is the inverse of `symmInvMap` on `(0, 1]`. -/
noncomputable def symmReducedMap (k m : ℕ) (lam y : ℝ) : ℝ :=
  @dite ℝ (0 < lam ∧ 0 ≤ y) (Classical.propDecidable _)
    (fun h ↦
      (existsUnique_pos_mul_one_add_mul_pow m h.1
        (pow_pos (inv_pos.mpr (show 0 < 1 + lam * y by nlinarith [h.1, h.2])) (k - m))).choose)
    (fun _ ↦ 0)

theorem symmReducedMap_def (k m : ℕ) (lam y : ℝ) :
    symmReducedMap k m lam y =
      @dite ℝ (0 < lam ∧ 0 ≤ y) (Classical.propDecidable _)
        (fun h ↦
          (existsUnique_pos_mul_one_add_mul_pow m h.1
            (pow_pos (inv_pos.mpr (show 0 < 1 + lam * y by nlinarith [h.1, h.2]))
              (k - m))).choose)
        (fun _ ↦ 0) :=
  rfl

/-- Characterization of `symmReducedMap k m lam y` for `lam > 0` and `y ≥ 0`. -/
theorem symmReducedMap_spec {k m : ℕ} {lam y : ℝ} (hlam : 0 < lam) (hy : 0 ≤ y) :
    0 < symmReducedMap k m lam y ∧
      symmReducedMap k m lam y * (1 + lam * symmReducedMap k m lam y) ^ m =
        (1 + lam * y)⁻¹ ^ (k - m) := by
  simp only [symmReducedMap_def, hlam, hy, and_self, ↓reduceDIte]
  exact (existsUnique_pos_mul_one_add_mul_pow m hlam
    (pow_pos (inv_pos.mpr (show 0 < 1 + lam * y by nlinarith)) (k - m))).choose_spec.1

/-- Uniqueness of `symmReducedMap k m lam y`. -/
theorem symmReducedMap_unique {k m : ℕ} {lam x y : ℝ} (hlam : 0 < lam) (hy : 0 ≤ y)
    (hx : 0 < x) (heq : x * (1 + lam * x) ^ m = (1 + lam * y)⁻¹ ^ (k - m)) :
    x = symmReducedMap k m lam y := by
  simp only [symmReducedMap_def, hlam, hy, and_self, ↓reduceDIte]
  exact (existsUnique_pos_mul_one_add_mul_pow m hlam
    (pow_pos (inv_pos.mpr (show 0 < 1 + lam * y by nlinarith)) (k - m))).choose_spec.2 x ⟨hx, heq⟩

/-- `symmReducedMap` fixes `tiSol k lam`. -/
theorem symmReducedMap_tiSol {k m : ℕ} {lam : ℝ} (hm : m ≤ k) (hlam : 0 < lam) :
    symmReducedMap k m lam (tiSol k lam) = tiSol k lam := by
  symm
  have htpos : 0 < tiSol k lam := tiSol_pos hlam
  refine symmReducedMap_unique hlam htpos.le htpos ?_
  have hat : 0 < 1 + lam * tiSol k lam := by nlinarith
  have hti : tiSol k lam * (1 + lam * tiSol k lam) ^ k = 1 :=
    ((tiFixedEq_iff_mul_pow_eq_one hlam).mp (tiSol_tiFixedEq hlam)).2
  have hsplit : (1 + lam * tiSol k lam) ^ k =
      (1 + lam * tiSol k lam) ^ m * (1 + lam * tiSol k lam) ^ (k - m) := by
    rw [← pow_add, Nat.add_sub_of_le hm]
  rw [hsplit] at hti
  rw [inv_pow]
  exact eq_inv_of_mul_eq_one_left (by linarith)

/-- `symmInvMap` is a left inverse to `symmReducedMap` for `m < k`, `lam > 0`, `y ≥ 0`. -/
theorem symmInvMap_symmReducedMap {k m : ℕ} {lam y : ℝ}
    (hm : m < k) (hlam : 0 < lam) (hy : 0 ≤ y) :
    symmInvMap k m lam (symmReducedMap k m lam y) = y := by
  obtain ⟨hxpos, hspec⟩ := symmReducedMap_spec (k := k) (m := m) hlam hy
  have hay : 0 < 1 + lam * y := by nlinarith
  have hkm_pos : (0 : ℝ) < ((k - m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - m)
  rw [symmInvMap_def, hspec]
  have hinv : ((1 + lam * y)⁻¹ ^ (k - m))⁻¹ = (1 + lam * y) ^ (k - m) := by
    rw [inv_pow, inv_inv]
  rw [hinv, ← Real.rpow_natCast, ← Real.rpow_mul hay.le,
    mul_inv_cancel₀ hkm_pos.ne', Real.rpow_one]
  field_simp [hlam.ne']
  ring

/-- Derivative of `symmInvMap k m lam` at any `x > 0`. -/
theorem hasDerivAt_symmInvMap {k m : ℕ} {lam x : ℝ}
    (hm : m < k) (hlam : 0 < lam) (hx : 0 < x) :
    HasDerivAt (symmInvMap k m lam)
      (-((1 + lam * ((m : ℝ) + 1) * x) /
        (lam * ((k - m : ℕ) : ℝ) * x * (1 + lam * x) *
          (x * (1 + lam * x) ^ m) ^ (((k - m : ℕ) : ℝ)⁻¹)))) x := by
  have hax : 0 < 1 + lam * x := by nlinarith
  have hPpos : 0 < x * (1 + lam * x) ^ m := mul_pos hx (pow_pos hax m)
  have hkm_pos : (0 : ℝ) < ((k - m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - m)
  set α : ℝ := ((k - m : ℕ) : ℝ)⁻¹
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + lam * t) lam x := by
    have hmul : HasDerivAt (fun t : ℝ ↦ lam * t) lam x := by
      simpa using (hasDerivAt_id x).const_mul lam
    simpa using hmul.const_add (1 : ℝ)
  have h2 : HasDerivAt (fun t : ℝ ↦ (1 + lam * t) ^ m)
      ((m : ℝ) * (1 + lam * x) ^ (m - 1) * lam) x := h1.pow m
  have hP : HasDerivAt (fun t : ℝ ↦ t * (1 + lam * t) ^ m)
      ((1 + lam * x) ^ m + x * ((m : ℝ) * (1 + lam * x) ^ (m - 1) * lam)) x := by
    simpa [Pi.mul_def] using HasDerivAt.mul (hasDerivAt_id x) h2
  have hP' : (1 + lam * x) ^ m + x * ((m : ℝ) * (1 + lam * x) ^ (m - 1) * lam) =
      (1 + lam * x) ^ m * (1 + lam * ((m : ℝ) + 1) * x) / (1 + lam * x) := by
    cases m with
    | zero =>
      simp only [pow_zero, Nat.cast_zero, zero_mul, mul_zero, add_zero, zero_add, one_mul]
      field_simp [hax.ne']
    | succ m' =>
      rw [Nat.add_sub_cancel, pow_succ]
      field_simp [hax.ne']
      ring
  have hrpow : HasDerivAt (fun t : ℝ ↦ lam⁻¹ * (t * (1 + lam * t) ^ m) ^ (-α) - lam⁻¹)
      (lam⁻¹ * ((((1 + lam * x) ^ m + x * ((m : ℝ) * (1 + lam * x) ^ (m - 1) * lam)) * (-α)) *
        (x * (1 + lam * x) ^ m) ^ (-α - 1))) x :=
    (((hP.rpow_const (Or.inl hPpos.ne')).const_mul lam⁻¹).sub_const lam⁻¹)
  have hev : (fun t : ℝ ↦ lam⁻¹ * (t * (1 + lam * t) ^ m) ^ (-α) - lam⁻¹) =ᶠ[𝓝 x]
      symmInvMap k m lam := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    have ht_pos : 0 < t := ht
    have hPt : 0 ≤ t * (1 + lam * t) ^ m := by positivity
    rw [symmInvMap_def, Real.inv_rpow hPt, ← Real.rpow_neg hPt]
  have hderiv := hrpow.congr_of_eventuallyEq hev.symm
  have hval :
      lam⁻¹ * ((((1 + lam * x) ^ m + x * ((m : ℝ) * (1 + lam * x) ^ (m - 1) * lam)) * (-α)) *
        (x * (1 + lam * x) ^ m) ^ (-α - 1)) =
      -((1 + lam * ((m : ℝ) + 1) * x) /
        (lam * ((k - m : ℕ) : ℝ) * x * (1 + lam * x) *
          (x * (1 + lam * x) ^ m) ^ α)) := by
    rw [hP', show (-α - 1 : ℝ) = -α - 1 from rfl,
      Real.rpow_sub hPpos (-α) 1, Real.rpow_one, Real.rpow_neg hPpos.le]
    have hpow_ne : (x * (1 + lam * x) ^ m) ^ α ≠ 0 := (Real.rpow_pos_of_pos hPpos α).ne'
    dsimp only [α]
    field_simp [hlam.ne', hkm_pos.ne', hx.ne', hax.ne', hpow_ne]
  rwa [hval] at hderiv

/-- Exact derivative of `symmInvMap k m lam` at `tiSol k lam`. -/
theorem hasDerivAt_symmInvMap_tiSol {k m : ℕ} {lam : ℝ}
    (hm : m < k) (hlam : 0 < lam) :
    HasDerivAt (symmInvMap k m lam)
      (-((1 + ((m : ℝ) + 1) * lam * tiSol k lam) /
        (((k - m : ℕ) : ℝ) * lam * tiSol k lam))) (tiSol k lam) := by
  have hxpos : 0 < tiSol k lam := tiSol_pos hlam
  have hax : 0 < 1 + lam * tiSol k lam := by nlinarith
  have hkm_pos : (0 : ℝ) < ((k - m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - m)
  have hderiv := hasDerivAt_symmInvMap hm hlam hxpos
  have hP_eq : tiSol k lam * (1 + lam * tiSol k lam) ^ m =
      (1 + lam * tiSol k lam)⁻¹ ^ (k - m) := by
    have hti : tiSol k lam * (1 + lam * tiSol k lam) ^ k = 1 :=
      ((tiFixedEq_iff_mul_pow_eq_one hlam).mp (tiSol_tiFixedEq hlam)).2
    have hsplit : (1 + lam * tiSol k lam) ^ k =
        (1 + lam * tiSol k lam) ^ m * (1 + lam * tiSol k lam) ^ (k - m) := by
      rw [← pow_add, Nat.add_sub_of_le hm.le]
    rw [hsplit] at hti
    rw [inv_pow]
    exact eq_inv_of_mul_eq_one_left (by linarith)
  have hrpow_eq : (tiSol k lam * (1 + lam * tiSol k lam) ^ m) ^ (((k - m : ℕ) : ℝ)⁻¹) =
      (1 + lam * tiSol k lam)⁻¹ := by
    rw [hP_eq, inv_pow, Real.inv_rpow (pow_nonneg hax.le _), ← Real.rpow_natCast,
      ← Real.rpow_mul hax.le, mul_inv_cancel₀ hkm_pos.ne', Real.rpow_one]
  have hsimp :
      -((1 + lam * ((m : ℝ) + 1) * tiSol k lam) /
        (lam * ((k - m : ℕ) : ℝ) * tiSol k lam * (1 + lam * tiSol k lam) *
          (tiSol k lam * (1 + lam * tiSol k lam) ^ m) ^ (((k - m : ℕ) : ℝ)⁻¹))) =
      -((1 + ((m : ℝ) + 1) * lam * tiSol k lam) /
        (((k - m : ℕ) : ℝ) * lam * tiSol k lam)) := by
    rw [hrpow_eq]
    field_simp [hlam.ne', hkm_pos.ne', hxpos.ne', hax.ne']
  rwa [hsimp] at hderiv

/-- Derivative criterion for `symmInvMap` at the translation-invariant fixed point:
`deriv (symmInvMap k m lam) (tiSol k lam) < -1 ↔ lam < thm5CritLambda k m`. -/
theorem deriv_symmInvMap_tiSol_lt_neg_one_iff {k m : ℕ} {lam : ℝ}
    (hk : 2 ≤ k) (hm : 2 * m ≤ k - 2) (hlam : 0 < lam) :
    deriv (symmInvMap k m lam) (tiSol k lam) < -1 ↔ lam < thm5CritLambda k m := by
  have hm_lt : m < k := by omega
  have hderiv := (hasDerivAt_symmInvMap_tiSol hm_lt hlam).deriv
  set u : ℝ := lam * tiSol k lam
  have hu_pos : 0 < u := mul_pos hlam (tiSol_pos hlam)
  have hkm_ge : (2 * m + 2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 * m + 2 ≤ k)
  have hdiff_pos : (0 : ℝ) < (k : ℝ) - 2 * m - 1 := by linarith
  have hkm_cast : ((k - m : ℕ) : ℝ) = (k : ℝ) - (m : ℝ) := by exact_mod_cast Nat.cast_sub hm_lt.le
  have hden_pos : 0 < ((k : ℝ) - m) * u := by
    have hkm_sub_pos : (0 : ℝ) < (k : ℝ) - m := by linarith
    exact mul_pos hkm_sub_pos hu_pos
  have hstep1 : deriv (symmInvMap k m lam) (tiSol k lam) < -1 ↔
      u < ((k : ℝ) - 2 * m - 1)⁻¹ := by
    rw [hderiv, show ((k - m : ℕ) : ℝ) * lam * tiSol k lam = ((k : ℝ) - m) * u by
        rw [hkm_cast]; ring,
      show 1 + ((m : ℝ) + 1) * lam * tiSol k lam = 1 + ((m : ℝ) + 1) * u by ring]
    rw [neg_lt_neg_iff, one_lt_div hden_pos]
    constructor
    · intro h
      have h1 : ((k : ℝ) - 2 * m - 1) * u < 1 := by linarith
      rw [← one_div]
      exact (lt_div_iff₀' hdiff_pos).mpr h1
    · intro h
      rw [← one_div] at h
      have h1 : ((k : ℝ) - 2 * m - 1) * u < 1 := (lt_div_iff₀' hdiff_pos).mp h
      linarith
  have huti : u * (1 + u) ^ k = lam := by
    have hti : tiSol k lam * (1 + lam * tiSol k lam) ^ k = 1 :=
      ((tiFixedEq_iff_mul_pow_eq_one hlam).mp (tiSol_tiFixedEq hlam)).2
    calc
      u * (1 + u) ^ k = lam * (tiSol k lam * (1 + lam * tiSol k lam) ^ k) := by
        dsimp only [u]; ring
      _ = lam := by rw [hti, mul_one]
  have hcrit : (((k : ℝ) - 2 * m - 1)⁻¹) * (1 + ((k : ℝ) - 2 * m - 1)⁻¹) ^ k =
      thm5CritLambda k m := by
    rw [thm5CritLambda_def]
    have h1 : 1 + ((k : ℝ) - 2 * m - 1)⁻¹ = ((k : ℝ) - 2 * m) / ((k : ℝ) - 2 * m - 1) := by
      field_simp [hdiff_pos.ne']
      ring
    rw [h1]
    ring
  have hmono : StrictMonoOn (fun t : ℝ ↦ t * (1 + t) ^ k) (Set.Ici 0) := by
    have h := strictMonoOn_mul_one_add_mul_pow k zero_lt_one
    simp only [one_mul] at h
    exact h
  have hstep2 : u < ((k : ℝ) - 2 * m - 1)⁻¹ ↔ lam < thm5CritLambda k m := by
    rw [← hcrit, ← huti]
    have ha : u ∈ Set.Ici (0 : ℝ) := hu_pos.le
    have hb : ((k : ℝ) - 2 * m - 1)⁻¹ ∈ Set.Ici (0 : ℝ) := (inv_pos.mpr hdiff_pos).le
    exact (hmono.lt_iff_lt ha hb).symm
  exact hstep1.trans hstep2

private lemma continuousAt_symmReducedMap_tiSol {k m : ℕ} {lam : ℝ}
    (hm : m < k) (hlam : 0 < lam) :
    ContinuousAt (symmReducedMap k m lam) (tiSol k lam) := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  set x₀ : ℝ := tiSol k lam
  have hx₀_pos : 0 < x₀ := tiSol_pos hlam
  set ε' : ℝ := min ε (x₀ / 2)
  have hε'_pos : 0 < ε' := lt_min hε (half_pos hx₀_pos)
  have hlo_pos : 0 < x₀ - ε' := by linarith [min_le_right ε (x₀ / 2)]
  set F : ℝ → ℝ := fun x ↦ x * (1 + lam * x) ^ m
  set G : ℝ → ℝ := fun y ↦ (1 + lam * y)⁻¹ ^ (k - m)
  have hF_mono : StrictMonoOn F (Set.Ici 0) := strictMonoOn_mul_one_add_mul_pow m hlam
  have hFx₀ : F x₀ = G x₀ := by
    have hfix := symmReducedMap_tiSol (k := k) (m := m) hm.le hlam
    have hspec := (symmReducedMap_spec (k := k) (m := m) hlam hx₀_pos.le).2
    rw [hfix] at hspec
    exact hspec
  have hFlo : F (x₀ - ε') < G x₀ := by
    rw [← hFx₀]
    exact hF_mono hlo_pos.le hx₀_pos.le (by linarith)
  have hFhi : G x₀ < F (x₀ + ε') := by
    rw [← hFx₀]
    exact hF_mono hx₀_pos.le (show (0 : ℝ) ≤ x₀ + ε' by linarith) (show x₀ < x₀ + ε' by linarith)
  have hG_cont : ContinuousAt G x₀ := by
    have hden : 1 + lam * x₀ ≠ 0 := by nlinarith
    exact (((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).inv₀ hden).pow _)
  have hG_ev : ∀ᶠ y in 𝓝 x₀, F (x₀ - ε') < G y ∧ G y < F (x₀ + ε') :=
    (hG_cont.eventually (Ioi_mem_nhds hFlo)).and (hG_cont.eventually (Iio_mem_nhds hFhi))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hG_ev.and (Ioi_mem_nhds hx₀_pos))
  refine ⟨δ, hδ_pos, fun {y} hy ↦ ?_⟩
  obtain ⟨⟨hlo_y, hhi_y⟩, hy_pos⟩ := hδ hy
  obtain ⟨hgy_pos, hgy_eq⟩ := symmReducedMap_spec (k := k) (m := m) hlam hy_pos.le
  have hlo_F : F (x₀ - ε') < F (symmReducedMap k m lam y) := by
    dsimp only [F]
    rw [hgy_eq]
    exact hlo_y
  have hhi_F : F (symmReducedMap k m lam y) < F (x₀ + ε') := by
    dsimp only [F]
    rw [hgy_eq]
    exact hhi_y
  have hgy_lo : x₀ - ε' < symmReducedMap k m lam y :=
    (hF_mono.lt_iff_lt hlo_pos.le hgy_pos.le).mp hlo_F
  have hgy_hi : symmReducedMap k m lam y < x₀ + ε' :=
    (hF_mono.lt_iff_lt hgy_pos.le (show (0 : ℝ) ≤ x₀ + ε' by linarith)).mp hhi_F
  rw [symmReducedMap_tiSol hm.le hlam, Real.dist_eq, abs_lt]
  exact ⟨by linarith [min_le_left ε (x₀ / 2)], by linarith [min_le_left ε (x₀ / 2)]⟩

/-- Exact derivative of `symmReducedMap k m lam` at `tiSol k lam`. -/
theorem hasDerivAt_symmReducedMap_tiSol {k m : ℕ} {lam : ℝ}
    (hm : m < k) (hlam : 0 < lam) :
    HasDerivAt (symmReducedMap k m lam)
      (-((((k - m : ℕ) : ℝ) * lam * tiSol k lam) /
        (1 + ((m : ℝ) + 1) * lam * tiSol k lam))) (tiSol k lam) := by
  have hxpos : 0 < tiSol k lam := tiSol_pos hlam
  have hkm_pos : (0 : ℝ) < ((k - m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - m)
  have hden_pos : 0 < 1 + ((m : ℝ) + 1) * lam * tiSol k lam := by positivity
  set f' : ℝ := -((1 + ((m : ℝ) + 1) * lam * tiSol k lam) /
    (((k - m : ℕ) : ℝ) * lam * tiSol k lam))
  have hf'_ne : f' ≠ 0 := by
    dsimp only [f']
    exact neg_ne_zero.mpr (div_pos hden_pos (by positivity)).ne'
  have hf : HasDerivAt (symmInvMap k m lam) f' (symmReducedMap k m lam (tiSol k lam)) := by
    rw [symmReducedMap_tiSol hm.le hlam]
    exact hasDerivAt_symmInvMap_tiSol hm hlam
  have hg : ContinuousAt (symmReducedMap k m lam) (tiSol k lam) :=
    continuousAt_symmReducedMap_tiSol hm hlam
  have hfg : ∀ᶠ y in 𝓝 (tiSol k lam), symmInvMap k m lam (symmReducedMap k m lam y) = y := by
    filter_upwards [Ioi_mem_nhds hxpos] with y hy
    exact symmInvMap_symmReducedMap hm hlam hy.le
  have hinv := HasDerivAt.of_local_left_inverse hg hf hf'_ne hfg
  have hf'_inv : f'⁻¹ = -((((k - m : ℕ) : ℝ) * lam * tiSol k lam) /
      (1 + ((m : ℝ) + 1) * lam * tiSol k lam)) := by
    dsimp only [f']
    rw [inv_neg, inv_div]
  rwa [hf'_inv] at hinv

/-- Derivative instability criterion at the translation-invariant fixed point:
`deriv (symmReducedMap k m lam) (tiSol k lam) < -1 ↔ thm5CritLambda k m < lam`. -/
theorem deriv_symmReducedMap_tiSol_lt_neg_one_iff {k m : ℕ} {lam : ℝ}
    (hk : 2 ≤ k) (hm : 2 * m ≤ k - 2) (hlam : 0 < lam) :
    deriv (symmReducedMap k m lam) (tiSol k lam) < -1 ↔ thm5CritLambda k m < lam := by
  have hm_lt : m < k := by omega
  have hderiv := (hasDerivAt_symmReducedMap_tiSol hm_lt hlam).deriv
  set u : ℝ := lam * tiSol k lam
  have hu_pos : 0 < u := mul_pos hlam (tiSol_pos hlam)
  have hden_pos : 0 < 1 + ((m : ℝ) + 1) * u := by positivity
  have hkm_ge : (2 * m + 2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 * m + 2 ≤ k)
  have hdiff_pos : (0 : ℝ) < (k : ℝ) - 2 * m - 1 := by linarith
  have hkm_cast : ((k - m : ℕ) : ℝ) = (k : ℝ) - (m : ℝ) := by exact_mod_cast Nat.cast_sub hm_lt.le
  have hstep1 : deriv (symmReducedMap k m lam) (tiSol k lam) < -1 ↔
      ((k : ℝ) - 2 * m - 1)⁻¹ < u := by
    rw [hderiv, show ((k - m : ℕ) : ℝ) * lam * tiSol k lam = ((k : ℝ) - m) * u by
        rw [hkm_cast]; ring,
      show 1 + ((m : ℝ) + 1) * lam * tiSol k lam = 1 + ((m : ℝ) + 1) * u by ring]
    rw [neg_lt_neg_iff, one_lt_div hden_pos]
    constructor
    · intro h
      have h1 : 1 < ((k : ℝ) - 2 * m - 1) * u := by linarith
      exact (inv_lt_iff_one_lt_mul₀' hdiff_pos).mpr h1
    · intro h
      have h1 : 1 < ((k : ℝ) - 2 * m - 1) * u := (inv_lt_iff_one_lt_mul₀' hdiff_pos).mp h
      linarith
  have huti : u * (1 + u) ^ k = lam := by
    have hti : tiSol k lam * (1 + lam * tiSol k lam) ^ k = 1 :=
      ((tiFixedEq_iff_mul_pow_eq_one hlam).mp (tiSol_tiFixedEq hlam)).2
    calc
      u * (1 + u) ^ k = lam * (tiSol k lam * (1 + lam * tiSol k lam) ^ k) := by
        dsimp only [u]; ring
      _ = lam := by rw [hti, mul_one]
  have hcrit : (((k : ℝ) - 2 * m - 1)⁻¹) * (1 + ((k : ℝ) - 2 * m - 1)⁻¹) ^ k =
      thm5CritLambda k m := by
    rw [thm5CritLambda_def]
    have h1 : 1 + ((k : ℝ) - 2 * m - 1)⁻¹ = ((k : ℝ) - 2 * m) / ((k : ℝ) - 2 * m - 1) := by
      field_simp [hdiff_pos.ne']
      ring
    rw [h1]
    ring
  have hmono : StrictMonoOn (fun t : ℝ ↦ t * (1 + t) ^ k) (Set.Ici 0) := by
    simpa only [one_mul] using strictMonoOn_mul_one_add_mul_pow k zero_lt_one
  have hstep2 : ((k : ℝ) - 2 * m - 1)⁻¹ < u ↔ thm5CritLambda k m < lam := by
    rw [← hcrit, ← huti]
    have ha : ((k : ℝ) - 2 * m - 1)⁻¹ ∈ Set.Ici (0 : ℝ) := (inv_pos.mpr hdiff_pos).le
    have hb : u ∈ Set.Ici (0 : ℝ) := hu_pos.le
    exact (hmono.lt_iff_lt ha hb).symm
  exact hstep1.trans hstep2

/-- For `2 ≤ k`, `2 * m ≤ k - 2`, and `lam > thm5CritLambda k m`, the symmetric system
`AltSol k m m lam` has at least three pairwise distinct positive solutions: `(x, y)`,
`(tiSol k lam, tiSol k lam)`, and `(y, x)` with `x < tiSol k lam < y`. -/
theorem exists_three_altSol_of_eq_of_gt_crit {k m : ℕ} {lam : ℝ}
    (hk : 2 ≤ k) (hm : 2 * m ≤ k - 2) (hlam : thm5CritLambda k m < lam) :
    ∃ x y : ℝ, x < y ∧ x ≠ tiSol k lam ∧ y ≠ tiSol k lam ∧
      AltSol k m m lam x y ∧ AltSol k m m lam y x ∧
      AltSol k m m lam (tiSol k lam) (tiSol k lam) := by
  have hmr : m + m ≤ k - 2 := by omega
  have hcast : ((k - m - m : ℝ) / (k - m - m - 1 : ℝ)) ^ k / (k - m - m - 1 : ℝ) =
      thm5CritLambda k m := by
    rw [thm5CritLambda_def]
    have h2 : (k : ℝ) - m - m = (k : ℝ) - 2 * m := by ring
    rw [h2]
  have hlam' : ((k - m - m : ℝ) / (k - m - m - 1 : ℝ)) ^ k / (k - m - m - 1 : ℝ) < lam := by
    rwa [hcast]
  obtain ⟨x, y, hxy, hsol⟩ := exists_altSol_ne_of_gt_threshold hk hmr hlam'
  have hlam_pos : 0 < lam := by
    have hpos : 0 < thm5CritLambda k m := by
      rw [thm5CritLambda_def]
      have h1 : (2 : ℝ) ≤ (k : ℝ) - 2 * m := by
        have : 2 * m + 2 ≤ k := by omega
        have : (2 * m + 2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast this
        linarith
      have hden : (0 : ℝ) < (k : ℝ) - 2 * m - 1 := by linarith
      have hnum : (0 : ℝ) < (k : ℝ) - 2 * m := by linarith
      positivity
    exact lt_trans hpos hlam
  obtain ⟨hx_lt, hlt_y⟩ :=
    altSol_lt_tiSol_lt (by omega : m < k) (by omega : m < k) hlam_pos hsol hxy
  exact ⟨x, y, hxy, hx_lt.ne, hlt_y.ne', hsol, altSol_symm_of_eq hsol,
    (altSol_diag_iff_eq_tiSol (by omega) (by omega) hlam_pos).mpr rfl⟩

end Papers.arxiv_2306_03429
