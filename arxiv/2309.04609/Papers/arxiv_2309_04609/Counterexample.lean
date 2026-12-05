/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Migorski, JC. Yao, SD. Zeng, "A class of
   elliptic quasi-variational-hemivariational inequalities with applications", arXiv:2309.04609,
   https://arxiv.org/abs/2309.04609, DOI: https://doi.org/10.1016/j.cam.2022.114871. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2309_04609.QuasiVariational

/-!
# Infinite-Dimensional `ℓ²(ℕ)` Counterexample for Section 4 Theorem 1 Without `BddAbove (φ '' Q)`

Companion sharpness counterexample for `Theorem 1` (`\label{Theorem1}`, Section 4, lines 817–832
and 956–967) of *A Class of Elliptic Quasi--Variational--Hemivariational Inequalities with
Applications* (`main.tex`, `arXiv:2309.04609v1`):

In Step 2 of the proof of `Theorem 1`, the paper bounds `|\varphi(z_0)|` uniformly for
`z_0 \in K(u) \cap Q` using only that `Q \subset V` is bounded and `\varphi : V \to \mathbb{R}` is
convex and lower semicontinuous. In an infinite-dimensional reflexive Banach space such as
`V = \ell^2(\mathbb{N})`, a continuous convex functional can be unbounded above on the closed unit
ball `Q`, causing the a priori estimate and `Theorem 1` itself to fail unless
`BddAbove (\varphi '' Q)` is assumed.

## Main declarations

* `Papers.arxiv_2309_04609.not_exists_isQVHVISol_lp_two_counterexample`.

## Source correspondence

* `main.tex` (`arXiv:2309.04609v1`), Section 4, `Theorem 1`
  (`\label{Theorem1}`, lines 817–832 and 956–967).

## Formalization Notes

* Demonstrates that `Theorem 1` in `arXiv:2309.04609v1` requires the
  additional hypothesis `BddAbove (\varphi '' Q)` (which holds automatically when `closure Q` is
  compact, e.g., `Q = \{0\}` as in Section 5).
-/

@[expose] public section

noncomputable section

open Bornology Filter Function Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace lp

namespace Papers.arxiv_2309_04609

section Counterexample

/-- Real square-summable sequence space `ℓ²(ℕ)` used as the reflexive Banach carrier `V`. -/
abbrev LpTwo := lp (fun _ : ℕ ↦ ℝ) 2

/-- Standard `n`-th canonical unit basis vector `e_n ∈ ℓ²(ℕ)`. -/
def eBasis (n : ℕ) : LpTwo := lp.single 2 n (1 : ℝ)

lemma norm_eBasis (n : ℕ) : ‖eBasis n‖ = 1 := by
  change ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)‖ = 1
  rw [lp.norm_single two_pos, norm_one]

lemma inner_eBasis_apply (n : ℕ) (x : LpTwo) : ⟪eBasis n, x⟫_ℝ = x n := by
  rw [eBasis, lp.inner_single_left]; simp

lemma inner_eBasis_eBasis (m n : ℕ) : ⟪eBasis m, eBasis n⟫_ℝ = if m = n then 1 else 0 := by
  rw [inner_eBasis_apply]; simp [eBasis, lp.single_apply, Pi.single_apply]

lemma eBasis_apply (i j : ℕ) : eBasis i j = if i = j then 1 else 0 := by
  simp [eBasis, lp.single_apply, Pi.single_apply, eq_comm]

/-- Large scale constant `C_w = 10¹⁵` used in the quadratic barrier `counterPhi`. -/
abbrev counterWeight : ℝ := 1000000000000000

lemma counterWeight_def : counterWeight = 1000000000000000 := rfl

/-- `n`-th quadratic coordinate penalty term `C_w (n + 1)² max(0, 1600 |x_{n+1}| - 7)`. -/
def counterPhiTerm (n : ℕ) (x : LpTwo) : ℝ :=
  counterWeight * ((n : ℝ) + 1) ^ 2 * max 0 (1600 * |x (n + 1)| - 7)

lemma counterPhiTerm_nonneg (n : ℕ) (x : LpTwo) : 0 ≤ counterPhiTerm n x := by
  dsimp [counterPhiTerm]; positivity

lemma convexOn_counterPhiTerm (n : ℕ) : ConvexOn ℝ Set.univ (counterPhiTerm n) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  dsimp [counterPhiTerm]
  have hmax : max (0 : ℝ) (1600 * |(a • x + b • y) (n + 1)| - 7) ≤
      a * max 0 (1600 * |x (n + 1)| - 7) + b * max 0 (1600 * |y (n + 1)| - 7) := by
    refine max_le
      (add_nonneg (mul_nonneg ha (le_max_left _ _)) (mul_nonneg hb (le_max_left _ _))) ?_
    have habs : |(a • x + b • y) (n + 1)| ≤ a * |x (n + 1)| + b * |y (n + 1)| := by
      simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact (abs_add_le _ _).trans (add_le_add
        (by rw [abs_mul, abs_of_nonneg ha]) (by rw [abs_mul, abs_of_nonneg hb]))
    have h1 : (7 : ℝ) = a * 7 + b * 7 := by linarith
    linarith [mul_le_mul_of_nonneg_left (le_max_right (0 : ℝ) (1600 * |x (n + 1)| - 7)) ha,
      mul_le_mul_of_nonneg_left (le_max_right (0 : ℝ) (1600 * |y (n + 1)| - 7)) hb]
  calc counterWeight * ((n : ℝ) + 1) ^ 2 * max 0 (1600 * |(a • x + b • y) (n + 1)| - 7)
      ≤ counterWeight * ((n : ℝ) + 1) ^ 2 *
          (a * max 0 (1600 * |x (n + 1)| - 7) + b * max 0 (1600 * |y (n + 1)| - 7)) :=
        mul_le_mul_of_nonneg_left hmax (by positivity)
    _ = a * (counterWeight * ((n : ℝ) + 1) ^ 2 * max 0 (1600 * |x (n + 1)| - 7)) +
          b * (counterWeight * ((n : ℝ) + 1) ^ 2 * max 0 (1600 * |y (n + 1)| - 7)) := by ring

lemma continuous_counterPhiTerm (n : ℕ) : Continuous (counterPhiTerm n) := by
  have heval : Continuous (fun x : LpTwo ↦ x (n + 1)) := by
    have h : (fun x : LpTwo ↦ x (n + 1)) = fun x : LpTwo ↦ innerSL ℝ (eBasis (n + 1)) x :=
      funext fun x ↦ (inner_eBasis_apply (n + 1) x).symm
    rw [h]; exact (innerSL ℝ (eBasis (n + 1))).continuous
  exact continuous_const.mul
    (continuous_const.max ((continuous_const.mul heval.abs).sub continuous_const))

lemma summable_counterPhiTerm (x : LpTwo) : Summable (fun n ↦ counterPhiTerm n x) := by
  have hmem := lp.memℓp x
  have hsum_sq : Summable (fun n : ℕ ↦ ‖x n‖ ^ 2) := by
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofNat] using hmem.summable two_pos
  have htend : Tendsto (fun n : ℕ ↦ ‖x n‖ ^ 2) atTop (𝓝 0) := hsum_sq.tendsto_atTop_zero
  obtain ⟨N, hN⟩ :=
    eventually_atTop.1 (htend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < (1 / 1600) ^ 2)))
  refine summable_of_ne_finset_zero (s := Finset.range N) fun n hn ↦ ?_
  rw [Finset.mem_range, not_lt] at hn
  have hsq : |x (n + 1)| ^ 2 < (1 / 1600) ^ 2 := by
    simpa [Real.norm_eq_abs] using hN (n + 1) (by omega)
  have habs : |x (n + 1)| ≤ 1 / 1600 := by nlinarith [abs_nonneg (x (n + 1))]
  dsimp [counterPhiTerm]
  rw [max_eq_left (by linarith), mul_zero]

/-- Convex, lower semicontinuous quadratic-growth functional `Φ(x) = ∑' n, counterPhiTerm n x`
on `ℓ²(ℕ)` used to define the moving constraint set `counterK`. -/
def counterPhi (x : LpTwo) : ℝ := ∑' n : ℕ, counterPhiTerm n x

lemma counterPhi_eq_iSup (x : LpTwo) :
    counterPhi x = ⨆ N : ℕ, ∑ n ∈ Finset.range N, counterPhiTerm n x := by
  have hbdd : BddAbove (range fun N : ℕ ↦ ∑ n ∈ Finset.range N, counterPhiTerm n x) :=
    ⟨counterPhi x, by
      rintro _ ⟨N, rfl⟩
      exact (summable_counterPhiTerm x).sum_le_tsum (Finset.range N)
        fun k _ ↦ counterPhiTerm_nonneg k x⟩
  refine le_antisymm ?_ (ciSup_le fun N ↦ (summable_counterPhiTerm x).sum_le_tsum
    (Finset.range N) fun k _ ↦ counterPhiTerm_nonneg k x)
  exact le_of_tendsto' (summable_counterPhiTerm x).hasSum.tendsto_sum_nat fun N ↦ le_ciSup hbdd N

lemma convexOn_counterPhi : ConvexOn ℝ Set.univ counterPhi := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  rw [counterPhi_eq_iSup]
  refine ciSup_le fun N ↦ ?_
  have hsum_conv : ∀ s : Finset ℕ,
      ConvexOn ℝ Set.univ (fun z : LpTwo ↦ ∑ n ∈ s, counterPhiTerm n z) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using (convexOn_const (0 : ℝ) convex_univ)
    | @insert k s hk ih =>
      have heq : (fun z : LpTwo ↦ ∑ n ∈ insert k s, counterPhiTerm n z) =
          (fun z : LpTwo ↦ counterPhiTerm k z + ∑ n ∈ s, counterPhiTerm n z) := by
        ext z; rw [Finset.sum_insert hk]
      rw [heq]; exact (convexOn_counterPhiTerm k).add ih
  have hle := (hsum_conv (Finset.range N)).2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [smul_eq_mul] at hle
  exact hle.trans (add_le_add
    (mul_le_mul_of_nonneg_left ((summable_counterPhiTerm x).sum_le_tsum (Finset.range N)
      fun k _ ↦ counterPhiTerm_nonneg k x) ha)
    (mul_le_mul_of_nonneg_left ((summable_counterPhiTerm y).sum_le_tsum (Finset.range N)
      fun k _ ↦ counterPhiTerm_nonneg k y) hb))

lemma lowerSemicontinuous_counterPhi : LowerSemicontinuous counterPhi := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro r
  have heq : counterPhi ⁻¹' Ioi r =
      ⋃ N : ℕ, (fun x : LpTwo ↦ ∑ n ∈ Finset.range N, counterPhiTerm n x) ⁻¹' Ioi r := by
    ext x
    simp only [mem_preimage, mem_Ioi, mem_iUnion, counterPhi_eq_iSup]
    have hbdd : BddAbove (range fun N : ℕ ↦ ∑ n ∈ Finset.range N, counterPhiTerm n x) :=
      ⟨counterPhi x, by
        rintro _ ⟨N, rfl⟩
        exact (summable_counterPhiTerm x).sum_le_tsum (Finset.range N)
          fun k _ ↦ counterPhiTerm_nonneg k x⟩
    exact lt_ciSup_iff hbdd
  rw [heq]
  refine isOpen_iUnion fun N ↦ isOpen_Ioi.preimage ?_
  induction (Finset.range N) using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert k s hk ih =>
    have hsum : (fun x : LpTwo ↦ ∑ n ∈ insert k s, counterPhiTerm n x) =
        (fun x : LpTwo ↦ counterPhiTerm k x + ∑ n ∈ s, counterPhiTerm n x) := by
      ext x; rw [Finset.sum_insert hk]
    rw [hsum]; exact (continuous_counterPhiTerm k).add ih

/-- Tail sum `∑' n, counterPhiTerm (n + 10) x` supported on coordinates `≥ 11`. -/
def counterPhiTail (x : LpTwo) : ℝ := ∑' n : ℕ, counterPhiTerm (n + 10) x

lemma summable_counterPhiTail (x : LpTwo) :
    Summable (fun n ↦ counterPhiTerm (n + 10) x) :=
  (summable_counterPhiTerm x).comp_injective (add_left_injective 10)

lemma counterPhiTail_nonneg (x : LpTwo) : 0 ≤ counterPhiTail x :=
  tsum_nonneg fun n ↦ counterPhiTerm_nonneg (n + 10) x

lemma counterPhiTail_eq_iSup (x : LpTwo) :
    counterPhiTail x = ⨆ N : ℕ, ∑ n ∈ Finset.range N, counterPhiTerm (n + 10) x := by
  have hbdd : BddAbove (range fun N : ℕ ↦ ∑ n ∈ Finset.range N, counterPhiTerm (n + 10) x) :=
    ⟨counterPhiTail x, by
      rintro _ ⟨N, rfl⟩
      exact (summable_counterPhiTail x).sum_le_tsum (Finset.range N)
        fun k _ ↦ counterPhiTerm_nonneg (k + 10) x⟩
  refine le_antisymm ?_ (ciSup_le fun N ↦ (summable_counterPhiTail x).sum_le_tsum
    (Finset.range N) fun k _ ↦ counterPhiTerm_nonneg (k + 10) x)
  exact le_of_tendsto' (summable_counterPhiTail x).hasSum.tendsto_sum_nat fun N ↦ le_ciSup hbdd N

lemma convexOn_counterPhiTail : ConvexOn ℝ Set.univ counterPhiTail := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  rw [counterPhiTail_eq_iSup]
  refine ciSup_le fun N ↦ ?_
  have hsum_conv : ∀ s : Finset ℕ,
      ConvexOn ℝ Set.univ (fun z : LpTwo ↦ ∑ n ∈ s, counterPhiTerm (n + 10) z) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using (convexOn_const (0 : ℝ) convex_univ)
    | @insert k s hk ih =>
      have heq : (fun z : LpTwo ↦ ∑ n ∈ insert k s, counterPhiTerm (n + 10) z) =
          (fun z : LpTwo ↦ counterPhiTerm (k + 10) z + ∑ n ∈ s, counterPhiTerm (n + 10) z) := by
        ext z; rw [Finset.sum_insert hk]
      rw [heq]; exact (convexOn_counterPhiTerm (k + 10)).add ih
  have hle := (hsum_conv (Finset.range N)).2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [smul_eq_mul] at hle
  exact hle.trans (add_le_add
    (mul_le_mul_of_nonneg_left ((summable_counterPhiTail x).sum_le_tsum (Finset.range N)
      fun k _ ↦ counterPhiTerm_nonneg (k + 10) x) ha)
    (mul_le_mul_of_nonneg_left ((summable_counterPhiTail y).sum_le_tsum (Finset.range N)
      fun k _ ↦ counterPhiTerm_nonneg (k + 10) y) hb))

lemma lowerSemicontinuous_counterPhiTail : LowerSemicontinuous counterPhiTail := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro r
  have heq : counterPhiTail ⁻¹' Ioi r =
      ⋃ N : ℕ, (fun x : LpTwo ↦ ∑ n ∈ Finset.range N, counterPhiTerm (n + 10) x) ⁻¹' Ioi r := by
    ext x
    simp only [mem_preimage, mem_Ioi, mem_iUnion, counterPhiTail_eq_iSup]
    have hbdd : BddAbove (range fun N : ℕ ↦ ∑ n ∈ Finset.range N, counterPhiTerm (n + 10) x) :=
      ⟨counterPhiTail x, by
        rintro _ ⟨N, rfl⟩
        exact (summable_counterPhiTail x).sum_le_tsum (Finset.range N)
          fun k _ ↦ counterPhiTerm_nonneg (k + 10) x⟩
    exact lt_ciSup_iff hbdd
  rw [heq]
  refine isOpen_iUnion fun N ↦ isOpen_Ioi.preimage ?_
  induction (Finset.range N) using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert k s hk ih =>
    have hsum : (fun x : LpTwo ↦ ∑ n ∈ insert k s, counterPhiTerm (n + 10) x) =
        (fun x : LpTwo ↦ counterPhiTerm (k + 10) x + ∑ n ∈ s, counterPhiTerm (n + 10) x) := by
      ext x; rw [Finset.sum_insert hk]
    rw [hsum]; exact (continuous_counterPhiTerm (k + 10)).add ih

lemma counterPhiTail_sub_smul_le {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (x : LpTwo) :
    counterPhiTail x - counterPhiTail (a • x) ≤ counterPhi x - counterPhi (a • x) := by
  have hx := ((summable_counterPhiTerm x).sum_add_tsum_nat_add 10).symm
  have hax := ((summable_counterPhiTerm (a • x)).sum_add_tsum_nat_add 10).symm
  have hhead : ∑ n ∈ Finset.range 10, counterPhiTerm n (a • x) ≤
      ∑ n ∈ Finset.range 10, counterPhiTerm n x := by
    refine Finset.sum_le_sum fun n _ ↦ ?_
    dsimp [counterPhiTerm]
    simp only [abs_mul, abs_of_nonneg ha0]
    refine mul_le_mul_of_nonneg_left (max_le_max_left 0 ?_) (by positivity)
    have h1 : a * |x (n + 1)| ≤ 1 * |x (n + 1)| :=
      mul_le_mul_of_nonneg_right ha1 (abs_nonneg _)
    linarith
  change ∑' n : ℕ, counterPhiTerm (n + 10) x - ∑' n : ℕ, counterPhiTerm (n + 10) (a • x) ≤
    ∑' i : ℕ, counterPhiTerm i x - ∑' i : ℕ, counterPhiTerm i (a • x)
  linarith

lemma counterPhiTerm_le_counterPhi (n : ℕ) (x : LpTwo) :
    counterPhiTerm n x ≤ counterPhi x :=
  (summable_counterPhiTerm x).le_tsum n fun k _ ↦ counterPhiTerm_nonneg k x

lemma counterPhi_smul_le_of_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (x : LpTwo) :
    counterPhi (a • x) ≤ counterPhi (b • x) := by
  refine (summable_counterPhiTerm (a • x)).tsum_le_tsum (fun n ↦ ?_) (summable_counterPhiTerm _)
  dsimp [counterPhiTerm]
  simp only [abs_mul, abs_of_nonneg ha, abs_of_nonneg (ha.trans hab)]
  refine mul_le_mul_of_nonneg_left (max_le_max_left 0 ?_) (by positivity)
  have h1 : a * |x (n + 1)| ≤ b * |x (n + 1)| :=
    mul_le_mul_of_nonneg_right hab (abs_nonneg _)
  linarith

/-- Piecewise-affine path `P_unit : ℝ → ℓ²(ℕ)` interpolating between `e_{n+10}` and `e_{n+11}`. -/
def counterPUnit (t : ℝ) : LpTwo :=
  if t ≤ 0 then eBasis 10
  else
    let n : ℕ := Nat.floor t
    (((n : ℝ) + 1 - t)) • eBasis (n + 10) + ((t - (n : ℝ))) • eBasis (n + 11)

/-- Scaled continuous path `P(t) = (1 / 100) • P_unit(t)` in `ℓ²(ℕ)`. -/
def counterP (t : ℝ) : LpTwo := (1 / 100 : ℝ) • counterPUnit t

private lemma counterP_floor_decomp {t : ℝ} (ht : 0 < t) (n : ℕ) (hn : n = Nat.floor t) :
    0 ≤ (n : ℝ) + 1 - t ∧ 0 ≤ t - (n : ℝ) ∧ t < (n : ℝ) + 1 ∧
      counterP t =
        (1 / 100 : ℝ) •
          (((n : ℝ) + 1 - t) • eBasis (n + 10) + (t - (n : ℝ)) • eBasis (n + 11)) := by
  subst hn
  have hn1 : ((Nat.floor t : ℕ) : ℝ) ≤ t := Nat.floor_le ht.le
  have hn2 : t < ((Nat.floor t : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one t
  refine ⟨by linarith, by linarith, hn2, ?_⟩
  dsimp only [counterP, counterPUnit]
  rw [ite_eq_right (not_le.2 ht)]

lemma norm_counterPUnit_le_one (t : ℝ) : ‖counterPUnit t‖ ≤ 1 := by
  dsimp only [counterPUnit]; split_ifs with ht
  · rw [norm_eBasis]
  · push Not at ht
    let n : ℕ := Nat.floor t
    have hn1 : (n : ℝ) ≤ t := Nat.floor_le ht.le
    have hn2 : t < (n : ℝ) + 1 := Nat.lt_floor_add_one t
    calc ‖((n : ℝ) + 1 - t) • eBasis (n + 10) + (t - (n : ℝ)) • eBasis (n + 11)‖
        ≤ ‖((n : ℝ) + 1 - t) • eBasis (n + 10)‖ + ‖(t - (n : ℝ)) • eBasis (n + 11)‖ :=
          norm_add_le _ _
      _ = ((n : ℝ) + 1 - t) + (t - (n : ℝ)) := by
          simp only [norm_smul, norm_eBasis, mul_one,
            Real.norm_of_nonneg (by linarith : 0 ≤ (n : ℝ) + 1 - t),
            Real.norm_of_nonneg (by linarith : 0 ≤ t - (n : ℝ))]
      _ = 1 := by ring

lemma norm_counterP_le (t : ℝ) : ‖counterP t‖ ≤ 1 / 100 := by
  dsimp only [counterP]; rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  linarith [norm_counterPUnit_le_one t]

private lemma abs_counterP_apply_le (t : ℝ) (k : ℕ) : |counterP t k| ≤ 1 / 100 := by
  have h1 : |counterP t k| ≤ ‖counterP t‖ := by
    simpa [Real.norm_eq_abs] using
      lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (counterP t) k
  exact h1.trans (norm_counterP_le t)

lemma inner_e0_counterP (t : ℝ) : ⟪eBasis 0, counterP t⟫_ℝ = 0 := by
  dsimp only [counterP, counterPUnit]; rw [real_inner_smul_right]; split_ifs with ht
  · rw [inner_eBasis_eBasis, ite_eq_right (by omega), mul_zero]
  · let n : ℕ := Nat.floor t
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      inner_eBasis_eBasis, inner_eBasis_eBasis,
      ite_eq_right (by omega : 0 ≠ n + 10), ite_eq_right (by omega : 0 ≠ n + 11)]
    ring

lemma continuous_counterPUnit : Continuous counterPUnit := by
  rw [continuous_iff_continuousAt]; intro t₀
  rcases lt_trichotomy t₀ 0 with ht₀ | rfl | ht₀
  · refine (continuousAt_const (y := eBasis 10)).congr ?_
    filter_upwards [Iio_mem_nhds ht₀] with t ht; simp [counterPUnit, ht.le]
  · rw [Metric.continuousAt_iff]; intro ε hε
    refine ⟨min (1 / 2) (ε / 2), lt_min (by norm_num) (half_pos hε), fun {t} ht ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at ht
    rcases le_or_gt t 0 with ht0 | ht0
    · simp [counterPUnit, ht0, dist_self, hε]
    · have hfl : Nat.floor t = 0 :=
        (Nat.floor_eq_iff ht0.le).2 ⟨by exact_mod_cast ht0.le,
          by push_cast; linarith [(abs_lt.1 ht).2, min_le_left (1 / 2 : ℝ) (ε / 2)]⟩
      have hdiff : counterPUnit t - counterPUnit 0 = t • (eBasis 11 - eBasis 10) := by
        simp only [counterPUnit, ht0.not_ge, ↓reduceIte, le_rfl, hfl, Nat.cast_zero, zero_add,
          sub_zero]; module
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg ht0.le]
      have ht_lt : t < ε / 2 := (abs_lt.1 ht).2.trans_le (min_le_right _ _)
      calc t * ‖eBasis 11 - eBasis 10‖ ≤ t * (‖eBasis 11‖ + ‖eBasis 10‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le _ _) ht0.le
        _ = 2 * t := by simp [norm_eBasis]; ring
        _ < ε := by linarith
  · let n : ℕ := Nat.floor t₀
    have hn_le : (n : ℝ) ≤ t₀ := Nat.floor_le ht₀.le
    have hn_lt : t₀ < (n : ℝ) + 1 := Nat.lt_floor_add_one t₀
    rcases hn_le.eq_or_lt with h_eq | h_gt
    · rw [Metric.continuousAt_iff]; intro ε hε
      refine ⟨min (1 / 2) (ε / 2), lt_min (by norm_num) (half_pos hε), fun {t} ht ↦ ?_⟩
      rw [Real.dist_eq] at ht
      have hp_t₀ : counterPUnit t₀ = eBasis (n + 10) := by
        dsimp only [counterPUnit]; rw [ite_eq_right (not_le.2 ht₀)]
        change ((n : ℝ) + 1 - t₀) • eBasis (n + 10) + (t₀ - (n : ℝ)) • eBasis (n + 11) = _
        rw [h_eq]; module
      rcases le_or_gt t (n : ℝ) with ht_le_n | ht_gt_n
      · by_cases hn0 : n = 0
        · have ht_le_zero : t ≤ 0 := by simpa [hn0] using ht_le_n
          have hp_t : counterPUnit t = eBasis 10 := by simp [counterPUnit, ht_le_zero]
          have hp_t₀' : counterPUnit t₀ = eBasis 10 := by simpa [hn0] using hp_t₀
          rw [dist_eq_norm, hp_t, hp_t₀', sub_self, norm_zero]; exact hε
        · have hn_ge : 1 ≤ n := by omega
          have ht_pos : 0 < t := by
            have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
            linarith [(abs_lt.1 ht).1, min_le_left (1 / 2 : ℝ) (ε / 2)]
          rcases ht_le_n.eq_or_lt with rfl | ht_lt_n
          · rw [dist_eq_norm, h_eq, sub_self, norm_zero]; exact hε
          · have hsub := Nat.cast_sub (R := ℝ) hn_ge; push_cast at hsub
            have hfl_pred : Nat.floor t = n - 1 :=
              (Nat.floor_eq_iff ht_pos.le).2
                ⟨(by linarith [(abs_lt.1 ht).1, min_le_left (1 / 2 : ℝ) (ε / 2)]), by linarith⟩
            have hdiff : counterPUnit t - counterPUnit t₀ =
                ((n : ℝ) - t) • (eBasis (n + 9) - eBasis (n + 10)) := by
              rw [hp_t₀]; dsimp only [counterPUnit]; rw [ite_eq_right (not_le.2 ht_pos)]
              change ((Nat.floor t : ℝ) + 1 - t) • eBasis (Nat.floor t + 10) +
                (t - (Nat.floor t : ℝ)) • eBasis (Nat.floor t + 11) - eBasis (n + 10) = _
              rw [hfl_pred, show n - 1 + 10 = n + 9 by omega,
                show n - 1 + 11 = n + 10 by omega, hsub]; module
            rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (by linarith)]
            have hlt_sub : (n : ℝ) - t < ε / 2 := by
              have h1 : t₀ - t < min (1 / 2) (ε / 2) := by linarith [(abs_lt.1 ht).1]
              rw [← h_eq] at h1
              exact h1.trans_le (min_le_right _ _)
            calc ((n : ℝ) - t) * ‖eBasis (n + 9) - eBasis (n + 10)‖
                ≤ ((n : ℝ) - t) * (‖eBasis (n + 9)‖ + ‖eBasis (n + 10)‖) :=
                  mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by linarith)
              _ = 2 * ((n : ℝ) - t) := by simp [norm_eBasis]; ring
              _ < ε := by linarith
      · have ht_pos : 0 < t := (Nat.cast_nonneg n).trans_lt ht_gt_n
        have hfl_eq : Nat.floor t = n :=
          (Nat.floor_eq_iff ht_pos.le).2
            ⟨ht_gt_n.le, by linarith [(abs_lt.1 ht).2, min_le_left (1 / 2 : ℝ) (ε / 2)]⟩
        have hdiff : counterPUnit t - counterPUnit t₀ =
            (t - (n : ℝ)) • (eBasis (n + 11) - eBasis (n + 10)) := by
          rw [hp_t₀]; dsimp only [counterPUnit]; rw [ite_eq_right (not_le.2 ht_pos)]
          change ((Nat.floor t : ℝ) + 1 - t) • eBasis (Nat.floor t + 10) +
            (t - (Nat.floor t : ℝ)) • eBasis (Nat.floor t + 11) - eBasis (n + 10) = _
          rw [hfl_eq]; module
        rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (by linarith)]
        have hlt_sub : t - (n : ℝ) < ε / 2 := by
          rw [← h_eq] at ht; exact (abs_lt.1 ht).2.trans_le (min_le_right _ _)
        calc (t - (n : ℝ)) * ‖eBasis (n + 11) - eBasis (n + 10)‖
            ≤ (t - (n : ℝ)) * (‖eBasis (n + 11)‖ + ‖eBasis (n + 10)‖) :=
              mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by linarith)
          _ = 2 * (t - (n : ℝ)) := by simp [norm_eBasis]; ring
          _ < ε := by linarith
    · let f_aff : ℝ → LpTwo := fun t ↦
        ((n : ℝ) + 1 - t) • eBasis (n + 10) + (t - (n : ℝ)) • eBasis (n + 11)
      have hf_cont : Continuous f_aff := by dsimp only [f_aff]; fun_prop
      refine hf_cont.continuousAt.congr ?_
      filter_upwards [Ioo_mem_nhds h_gt hn_lt] with t ⟨ht1, ht2⟩
      have ht_pos : 0 < t := (Nat.cast_nonneg n).trans_lt ht1
      have hfl : Nat.floor t = n := (Nat.floor_eq_iff ht_pos.le).2 ⟨ht1.le, ht2⟩
      dsimp only [counterPUnit, f_aff]; rw [ite_eq_right (not_le.2 ht_pos)]; simp [hfl]

lemma continuous_counterP : Continuous counterP := by
  have h : counterP = fun t : ℝ ↦ (1 / 100 : ℝ) • counterPUnit t := rfl
  rw [h]; exact (continuous_const (y := (1 / 100 : ℝ))).smul continuous_counterPUnit

lemma counterPhi_counterP_ge (t : ℝ) :
    counterWeight * (max 0 t + 9) ^ 2 ≤ counterPhi (counterP t) := by
  rcases le_or_gt t 0 with ht | ht
  · dsimp only [counterP, counterPUnit]; rw [ite_eq_left ht]
    have hmax : max 0 t = 0 := max_eq_left ht
    rw [hmax]
    have hterm := counterPhiTerm_le_counterPhi 9 ((1 / 100 : ℝ) • eBasis 10)
    dsimp only [counterPhiTerm] at hterm
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, eBasis_apply] at hterm
    norm_num at hterm ⊢; linarith
  · let n : ℕ := Nat.floor t
    have hmax : max 0 t = t := max_eq_right ht.le
    rw [hmax]
    set a : ℝ := (n : ℝ) + 1 - t
    set b : ℝ := t - (n : ℝ)
    obtain ⟨ha_nonneg, hb_nonneg, hn2, hp_eq⟩ := counterP_floor_decomp ht n rfl
    have ht_lt : t + 9 < (n : ℝ) + 10 := by linarith
    have hsq_le : counterWeight * (t + 9) ^ 2 ≤ counterWeight * ((n : ℝ) + 10) ^ 2 := by nlinarith
    rcases le_or_gt (1 / 2 : ℝ) a with ha | ha
    · have hterm := counterPhiTerm_le_counterPhi (n + 9) (counterP t)
      have hcoord : |counterP t (n + 9 + 1)| = (1 / 100) * a := by
        rw [hp_eq]
        simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          eBasis_apply, ite_eq_right (by omega : n + 11 ≠ n + 9 + 1), ite_true,
          mul_one, mul_zero, add_zero]
        rw [abs_of_nonneg (by positivity)]
      dsimp only [counterPhiTerm] at hterm
      rw [hcoord] at hterm
      simp only [Nat.cast_add, Nat.cast_ofNat] at hterm
      have hmax1 : (1 : ℝ) ≤ max 0 (1600 * ((1 / 100) * a) - 7) :=
        (show (1 : ℝ) ≤ 1600 * ((1 / 100) * a) - 7 by linarith).trans (le_max_right _ _)
      have hmul : counterWeight * ((n : ℝ) + 10) ^ 2 ≤
          counterWeight * ((n : ℝ) + 9 + 1) ^ 2 * max 0 (1600 * ((1 / 100) * a) - 7) := by
        nlinarith
      linarith
    · have hb : 1 / 2 ≤ b := by dsimp [a, b] at *; linarith
      have hterm := counterPhiTerm_le_counterPhi (n + 10) (counterP t)
      have hcoord : |counterP t (n + 10 + 1)| = (1 / 100) * b := by
        rw [hp_eq]
        simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          eBasis_apply, ite_eq_right (by omega : n + 10 ≠ n + 10 + 1), ite_true,
          mul_zero, zero_add, mul_one]
        rw [abs_of_nonneg (by positivity)]
      dsimp only [counterPhiTerm] at hterm
      rw [hcoord] at hterm
      simp only [Nat.cast_add, Nat.cast_ofNat] at hterm
      have hmax1 : (1 : ℝ) ≤ max 0 (1600 * ((1 / 100) * b) - 7) :=
        (show (1 : ℝ) ≤ 1600 * ((1 / 100) * b) - 7 by linarith).trans (le_max_right _ _)
      have hmul : counterWeight * ((n : ℝ) + 10) ^ 2 ≤
          counterWeight * ((n : ℝ) + 10 + 1) ^ 2 * max 0 (1600 * ((1 / 100) * b) - 7) := by
        nlinarith
      linarith

lemma counterPhi_smul_counterP_zero (a : ℝ) (ha : 7 / 16 ≤ a) :
    counterPhi (a • counterP 0) = 100 * counterWeight * (16 * a - 7) := by
  have hp0 : counterP 0 = (1 / 100 : ℝ) • eBasis 10 := by simp [counterP, counterPUnit]
  rw [hp0, counterPhi, tsum_eq_single 9 (fun m hm ↦ by
    dsimp [counterPhiTerm]
    simp only [eBasis_apply, ite_eq_right (by omega : 10 ≠ m + 1), mul_zero, abs_zero]
    rw [max_eq_left (by norm_num), mul_zero])]
  dsimp [counterPhiTerm]
  simp only [eBasis_apply, ite_true, mul_one,
    abs_mul, abs_of_nonneg (by linarith : 0 ≤ a), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 100)]
  rw [max_eq_right (by linarith)]; norm_num; ring

lemma counterPhi_smul_le_zero_of_le_seven_sixteenths {a : ℝ} (ha0 : 0 ≤ a)
    (ha1 : a ≤ 7 / 16) (t : ℝ) : counterPhi (a • counterP t) = 0 := by
  have hzero : ∀ n : ℕ, counterPhiTerm n (a • counterP t) = 0 := fun n ↦ by
    simp only [counterPhiTerm, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, abs_mul,
      abs_of_nonneg ha0]
    have hcoord : |counterP t (n + 1)| ≤ ‖counterP t‖ := by
      simpa [Real.norm_eq_abs] using
        lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (counterP t) (n + 1)
    have h1 : |counterP t (n + 1)| ≤ 1 / 100 := hcoord.trans (norm_counterP_le t)
    have habs : a * |counterP t (n + 1)| ≤ 7 / 1600 := by
      nlinarith [abs_nonneg (counterP t (n + 1))]
    rw [max_eq_left (by linarith), mul_zero]
  simp [counterPhi, hzero]

lemma counterPhi_sub_smul_counterP_le {t a : ℝ} (ht : 0 ≤ t) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    counterPhi (counterP t) - counterPhi (a • counterP t) ≤
      48 * (1 - a) * counterPhi (counterP t) := by
  let N : ℕ := if t ≤ 0 then 9 else Nat.floor t + 9
  have hsupp : ∀ n : ℕ, n ∉ ({N, N + 1} : Finset ℕ) → counterP t (n + 1) = 0 := by
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    dsimp only [N, counterP, counterPUnit] at hn ⊢
    split_ifs with ht0
    · simp only [ht0, ↓reduceIte] at hn
      simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, eBasis_apply,
        ite_eq_right (by omega : 10 ≠ n + 1), mul_zero]
    · simp only [ht0, ↓reduceIte] at hn
      simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        eBasis_apply, ite_eq_right (by omega : Nat.floor t + 10 ≠ n + 1),
        ite_eq_right (by omega : Nat.floor t + 11 ≠ n + 1), mul_zero, add_zero]
  have hN_bound : (N : ℝ) + 2 ≤ t + 11 := by
    dsimp only [N]; split_ifs with ht0
    · have : t = 0 := le_antisymm ht0 ht; push_cast; linarith
    · have : (Nat.floor t : ℝ) ≤ t := Nat.floor_le ht; push_cast; linarith
  have hterm_le : ∀ n ∈ ({N, N + 1} : Finset ℕ),
      counterPhiTerm n (counterP t) - counterPhiTerm n (a • counterP t) ≤
        16 * (1 - a) * (counterWeight * (t + 11) ^ 2) := by
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    have hn_le : (n : ℝ) + 1 ≤ t + 11 := by
      rcases hn with rfl | rfl <;> push_cast <;> linarith
    have hy_le : |counterP t (n + 1)| ≤ 1 / 100 := abs_counterP_apply_le t (n + 1)
    dsimp only [counterPhiTerm]
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ha0]
    have hmax_diff :
        max 0 (1600 * |counterP t (n + 1)| - 7) -
          max 0 (1600 * (a * |counterP t (n + 1)|) - 7) ≤ 16 * (1 - a) := by
      have h1 : 1600 * (1 - a) * |counterP t (n + 1)| ≤ 16 * (1 - a) := by
        nlinarith [abs_nonneg (counterP t (n + 1))]
      have h2 : max 0 (1600 * |counterP t (n + 1)| - 7) ≤
          max 0 (1600 * (a * |counterP t (n + 1)|) - 7) + 16 * (1 - a) := by
        rw [max_le_iff]
        refine ⟨by positivity, ?_⟩
        have h3 := le_max_right (0 : ℝ) (1600 * (a * |counterP t (n + 1)|) - 7)
        linarith
      linarith
    have hsq : ((n : ℝ) + 1) ^ 2 ≤ (t + 11) ^ 2 := by nlinarith
    have hw_nn : 0 ≤ counterWeight * ((n : ℝ) + 1) ^ 2 := by positivity
    calc counterWeight * ((n : ℝ) + 1) ^ 2 * max 0 (1600 * |counterP t (n + 1)| - 7) -
          counterWeight * ((n : ℝ) + 1) ^ 2 * max 0 (1600 * (a * |counterP t (n + 1)|) - 7)
        = counterWeight * ((n : ℝ) + 1) ^ 2 *
            (max 0 (1600 * |counterP t (n + 1)| - 7) -
              max 0 (1600 * (a * |counterP t (n + 1)|) - 7)) := by ring
      _ ≤ counterWeight * ((n : ℝ) + 1) ^ 2 * (16 * (1 - a)) :=
            mul_le_mul_of_nonneg_left hmax_diff hw_nn
      _ ≤ counterWeight * (t + 11) ^ 2 * (16 * (1 - a)) := by nlinarith
      _ = 16 * (1 - a) * (counterWeight * (t + 11) ^ 2) := by ring
  have htsum_eq :
      counterPhi (counterP t) - counterPhi (a • counterP t) =
        ∑ n ∈ ({N, N + 1} : Finset ℕ),
          (counterPhiTerm n (counterP t) - counterPhiTerm n (a • counterP t)) := by
    rw [counterPhi, counterPhi,
      ← (summable_counterPhiTerm _).tsum_sub (summable_counterPhiTerm _)]
    refine tsum_eq_sum fun n hn ↦ ?_
    have hz := hsupp n hn
    simp [counterPhiTerm, hz]
  have hsum_bound :
      counterPhi (counterP t) - counterPhi (a • counterP t) ≤
        32 * (1 - a) * (counterWeight * (t + 11) ^ 2) := by
    rw [htsum_eq, Finset.sum_insert (by simp), Finset.sum_singleton]
    have h1 := hterm_le N (by simp)
    have h2 := hterm_le (N + 1) (by simp)
    linarith
  have hquad_ratio : counterWeight * (t + 11) ^ 2 ≤ (3 / 2) * counterPhi (counterP t) := by
    have hge := counterPhi_counterP_ge t
    rw [max_eq_right ht] at hge
    have hpoly : (t + 11) ^ 2 ≤ (3 / 2) * (t + 9) ^ 2 := by nlinarith
    nlinarith
  calc counterPhi (counterP t) - counterPhi (a • counterP t)
      ≤ 32 * (1 - a) * (counterWeight * (t + 11) ^ 2) := hsum_bound
    _ ≤ 32 * (1 - a) * ((3 / 2) * counterPhi (counterP t)) :=
          mul_le_mul_of_nonneg_left hquad_ratio (by linarith)
    _ = 48 * (1 - a) * counterPhi (counterP t) := by ring

/-- Positive shift constant `C_s = 9 · 10²²` ensuring strict positivity of the ray radius. -/
def counterShift : ℝ := 90000000000000000000000

/-- Positive scaling constant `C_λ = 10¹⁰` multiplying
`counterPhiTail (counterP t) + counterShift`. -/
def counterScale : ℝ := 10000000000

lemma counterScale_def : counterScale = 10000000000 := rfl

/-- Baseline radius `R₀ = counterScale * counterShift = 9 · 10³²`. -/
def counterR0 : ℝ := 900000000000000000000000000000000

lemma counterR0_def : counterR0 = 900000000000000000000000000000000 := rfl

lemma counterShift_nonneg : 0 ≤ counterShift := by norm_num [counterShift]
lemma counterScale_pos : 0 < counterScale := by norm_num [counterScale]
lemma counterR0_pos : 0 < counterR0 := by norm_num [counterR0]
lemma counterR0_gt_ten : (10 : ℝ) < counterR0 := by norm_num [counterR0]
lemma counterR0_gt_thousand : (1000 : ℝ) < counterR0 := by norm_num [counterR0]

lemma ten_mul_counterWeight_mul_nine_hundred :
    10 * (counterWeight * 900) ≤ counterShift := by norm_num [counterShift]

lemma counterScale_mul_counterShift : counterScale * counterShift = counterR0 := by
  norm_num [counterScale, counterShift, counterR0]

/-- State-dependent closed convex wedge `K(u) ⊂ ℓ²(ℕ)` whose ray extent along `e_0` grows
quadratically with `t = ⟪e_0, u⟫`. -/
def counterK (u : LpTwo) : Set LpTwo :=
  {x : LpTwo | ∃ θ a : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ 1 - (1 / 10 : ℝ) * θ ≤ a ∧ a ≤ 1 ∧
    x = a • counterP ⟪eBasis 0, u⟫_ℝ +
      (θ * (counterScale * (counterPhiTail (counterP ⟪eBasis 0, u⟫_ℝ) + counterShift))) • eBasis 0}

lemma mem_counterK_left (u : LpTwo) : counterP ⟪eBasis 0, u⟫_ℝ ∈ counterK u :=
  ⟨0, 1, le_rfl, zero_le_one, by norm_num, le_rfl, by module⟩

lemma counterP_apply_fourteen_fifteen_of_four_le_lt {t : ℝ} (ht4 : 4 ≤ t) (ht5 : t < 5) :
    counterP t 14 = (1 / 100 : ℝ) * (5 - t) ∧
      counterP t 15 = (1 / 100 : ℝ) * (t - 4) := by
  have ht_pos : 0 < t := by linarith
  have hfl : Nat.floor t = 4 :=
    (Nat.floor_eq_iff ht_pos.le).2 ⟨by norm_num; linarith, by norm_num; linarith⟩
  dsimp only [counterP, counterPUnit]
  rw [ite_eq_right (not_le.2 ht_pos)]
  simp only [hfl, Nat.cast_ofNat, lp.coeFn_smul, lp.coeFn_add, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul, eBasis_apply, ite_true]
  refine ⟨?_, ?_⟩
  · rw [ite_eq_right (by omega : 15 ≠ 14)]; ring
  · rw [ite_eq_right (by omega : 14 ≠ 15)]; ring

lemma counterPhiTail_counterP_le_small_of_four_le_lt {t : ℝ} (ht4 : 4 ≤ t) (ht5 : t < 5) :
    counterPhiTail (counterP t) ≤ (1 / 1000 : ℝ) * counterShift := by
  have ht_pos : 0 < t := by linarith
  have hfl : Nat.floor t = 4 :=
    (Nat.floor_eq_iff ht_pos.le).2 ⟨by norm_num; linarith, by norm_num; linarith⟩
  have hsupp : ∀ k : ℕ, k ∉ ({3, 4} : Finset ℕ) → counterP t (k + 10 + 1) = 0 := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rcases hk with ⟨hk3, hk4⟩
    have h14 : 14 ≠ k + 10 + 1 := by omega
    have h15 : 15 ≠ k + 10 + 1 := by omega
    dsimp only [counterP, counterPUnit]
    rw [ite_eq_right (not_le.2 ht_pos)]
    simp only [hfl, Nat.cast_ofNat, lp.coeFn_smul, lp.coeFn_add, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul, eBasis_apply, ite_eq_right h14, ite_eq_right h15, mul_zero, add_zero]
  have htsum : counterPhiTail (counterP t) =
      ∑ k ∈ ({3, 4} : Finset ℕ), counterPhiTerm (k + 10) (counterP t) := by
    rw [counterPhiTail]
    refine tsum_eq_sum fun k hk ↦ ?_
    simp [counterPhiTerm, hsupp k hk]
  have hterm : ∀ k ∈ ({3, 4} : Finset ℕ),
      counterPhiTerm (k + 10) (counterP t) ≤ counterWeight * 2304 := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    have hk_le : ((k + 10 : ℕ) : ℝ) + 1 ≤ 16 := by rcases hk with rfl | rfl <;> norm_num
    have hpoly : (((k + 10 : ℕ) : ℝ) + 1) ^ 2 * 9 ≤ 2304 := by
      have hnn : 0 ≤ ((k + 10 : ℕ) : ℝ) + 1 := by positivity
      nlinarith only [hk_le, hnn]
    have hy_le : |counterP t (k + 10 + 1)| ≤ 1 / 100 := by
      have h1 : |counterP t (k + 10 + 1)| ≤ ‖counterP t‖ := by
        simpa [Real.norm_eq_abs] using
          lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (counterP t) (k + 10 + 1)
      exact h1.trans (norm_counterP_le t)
    have hmax : max 0 (1600 * |counterP t (k + 10 + 1)| - 7) ≤ 9 := by
      rw [max_le_iff]; refine ⟨by norm_num, ?_⟩; linarith only [hy_le]
    dsimp [counterPhiTerm]
    have hcw_nn : 0 ≤ counterWeight := by norm_num
    have hw_nn : 0 ≤ counterWeight * (((k + 10 : ℕ) : ℝ) + 1) ^ 2 := mul_nonneg hcw_nn (sq_nonneg _)
    calc counterWeight * (((k + 10 : ℕ) : ℝ) + 1) ^ 2 * max 0 (1600 * |counterP t (k + 10 + 1)| - 7)
        ≤ counterWeight * (((k + 10 : ℕ) : ℝ) + 1) ^ 2 * 9 := mul_le_mul_of_nonneg_left hmax hw_nn
      _ = counterWeight * ((((k + 10 : ℕ) : ℝ) + 1) ^ 2 * 9) := by ring
      _ ≤ counterWeight * 2304 := mul_le_mul_of_nonneg_left hpoly hcw_nn
  rw [htsum, Finset.sum_insert (by simp), Finset.sum_singleton]
  have h1 := hterm 3 (by simp)
  have h2 := hterm 4 (by simp)
  have hbound : 2 * (counterWeight * 2304) ≤ (1 / 1000 : ℝ) * counterShift := by
    norm_num [counterShift]
  linarith only [h1, h2, hbound]

lemma counterK_closed_convex_mosco :
    (∀ u : LpTwo, IsClosed (counterK u)) ∧
      (∀ u : LpTwo, Convex ℝ (counterK u)) ∧
      (∀ {v : ℕ → LpTwo} {v₀ : LpTwo},
        Tendsto (fun n ↦ toWeakSpace ℝ LpTwo (v n)) atTop
          (𝓝 (toWeakSpace ℝ LpTwo v₀)) →
        Variational.SetTendstoMosco (fun n ↦ counterK (v n)) (counterK v₀)) := by
  let Δ : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 1 - (1 / 10 : ℝ) * p.1 ≤ p.2 ∧ p.2 ≤ 1}
  have hΔ_cpt : IsCompact Δ := by
    refine IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.prod
      (isCompact_Icc (a := (0 : ℝ)) (b := 1))) ?_ fun p ⟨hp1, hp2, hp3, hp4⟩ ↦ ?_
    · have hΔ_eq : Δ = (({p : ℝ × ℝ | 0 ≤ p.1} ∩ {p : ℝ × ℝ | p.1 ≤ 1}) ∩
          {p : ℝ × ℝ | 1 - (1 / 10 : ℝ) * p.1 ≤ p.2}) ∩ {p : ℝ × ℝ | p.2 ≤ 1} := by
        ext p; simp [Δ, and_assoc]
      rw [hΔ_eq]
      exact (((isClosed_le (continuous_const (y := (0 : ℝ))) continuous_fst).inter
        (isClosed_le continuous_fst (continuous_const (y := (1 : ℝ))))).inter
        (isClosed_le ((continuous_const (y := (1 : ℝ))).sub
          ((continuous_const (y := (1 / 10 : ℝ))).mul continuous_fst)) continuous_snd)).inter
        (isClosed_le continuous_snd (continuous_const (y := (1 : ℝ))))
    · exact ⟨⟨hp1, hp2⟩, ⟨by linarith, hp4⟩⟩
  refine ⟨fun u ↦ ?_, fun u ↦ ?_, fun {v} {v₀} hv_weak ↦ ?_⟩
  · let g : ℝ × ℝ → LpTwo := fun p ↦
      p.2 • counterP ⟪eBasis 0, u⟫_ℝ +
        (p.1 * (counterScale * (counterPhiTail (counterP ⟪eBasis 0, u⟫_ℝ) + counterShift))) •
          eBasis 0
    have heq : counterK u = g '' Δ := by
      ext x; simp only [counterK, Δ, mem_ofPred_eq, mem_image, Prod.exists]
      exact ⟨fun ⟨θ, a, h1, h2, h3, h4, hx⟩ ↦ ⟨θ, a, ⟨h1, h2, h3, h4⟩, hx.symm⟩,
        fun ⟨θ, a, ⟨h1, h2, h3, h4⟩, hx⟩ ↦ ⟨θ, a, h1, h2, h3, h4, hx.symm⟩⟩
    rw [heq]; exact (hΔ_cpt.image (by dsimp only [g]; fun_prop)).isClosed
  · rintro x ⟨θ₁, a₁, h1a, h1b, h1c, h1d, rfl⟩ y ⟨θ₂, a₂, h2a, h2b, h2c, h2d, rfl⟩ α β hα hβ hαβ
    have hmul_lo := add_le_add (mul_le_mul_of_nonneg_left h1c hα) (mul_le_mul_of_nonneg_left h2c hβ)
    refine ⟨α * θ₁ + β * θ₂, α * a₁ + β * a₂, by positivity, by nlinarith,
      by nlinarith, by nlinarith, ?_⟩
    module
  · have htail_cont : Continuous counterPhiTail :=
      Variational.continuous_of_convexOn_univ_of_lowerSemicontinuous
        convexOn_counterPhiTail lowerSemicontinuous_counterPhiTail
    have ht_lim : Tendsto (fun n ↦ ⟪eBasis 0, v n⟫_ℝ) atTop (𝓝 ⟪eBasis 0, v₀⟫_ℝ) :=
      ((WeakBilin.eval_continuous (topDualPairing ℝ LpTwo).flip
        (innerSL ℝ (E := LpTwo) (eBasis 0))).tendsto (toWeakSpace ℝ LpTwo v₀)).comp hv_weak
    have hp_lim : Tendsto (fun n ↦ counterP ⟪eBasis 0, v n⟫_ℝ) atTop
        (𝓝 (counterP ⟪eBasis 0, v₀⟫_ℝ)) := (continuous_counterP.tendsto _).comp ht_lim
    let r : ℝ → ℝ := fun s ↦ counterScale * (counterPhiTail (counterP s) + counterShift)
    have hr_cont : Continuous r :=
      continuous_const.mul ((htail_cont.comp continuous_counterP).add continuous_const)
    have hr_lim : Tendsto (fun n ↦ r ⟪eBasis 0, v n⟫_ℝ) atTop (𝓝 (r ⟪eBasis 0, v₀⟫_ℝ)) :=
      (hr_cont.tendsto _).comp ht_lim
    rw [Variational.setTendstoMosco_iff]
    refine ⟨fun φs hφs z z₀ hz hzw ↦ ?_, fun z₀ hz₀ ↦ ?_⟩
    · have hz' : ∀ k, ∃ p ∈ Δ,
          p.2 • counterP ⟪eBasis 0, v (φs k)⟫_ℝ +
            (p.1 * r ⟪eBasis 0, v (φs k)⟫_ℝ) • eBasis 0 = z k := fun k ↦ by
        rcases hz k with ⟨θ, a, h1, h2, h3, h4, hzeq⟩
        exact ⟨(θ, a), ⟨h1, h2, h3, h4⟩, hzeq.symm⟩
      choose p hp_mem hzeq using hz'
      obtain ⟨p₀, hp₀_mem, ψ, hψ, hp_lim'⟩ := hΔ_cpt.tendsto_subseq hp_mem
      have hθ_lim : Tendsto (fun k ↦ (p (ψ k)).1) atTop (𝓝 p₀.1) :=
        continuous_fst.continuousAt.tendsto.comp hp_lim'
      have ha_lim : Tendsto (fun k ↦ (p (ψ k)).2) atTop (𝓝 p₀.2) :=
        continuous_snd.continuousAt.tendsto.comp hp_lim'
      have hz_norm : Tendsto (fun k ↦ z (ψ k)) atTop
          (𝓝 (p₀.2 • counterP ⟪eBasis 0, v₀⟫_ℝ +
            (p₀.1 * r ⟪eBasis 0, v₀⟫_ℝ) • eBasis 0)) := by
        rw [show (fun k ↦ z (ψ k)) = fun k ↦
            (p (ψ k)).2 • counterP ⟪eBasis 0, v (φs (ψ k))⟫_ℝ +
              ((p (ψ k)).1 * r ⟪eBasis 0, v (φs (ψ k))⟫_ℝ) • eBasis 0 from
          funext fun k ↦ (hzeq (ψ k)).symm]
        exact (ha_lim.smul (hp_lim.comp (hφs.comp hψ).tendsto_atTop)).add
          ((hθ_lim.mul (hr_lim.comp (hφs.comp hψ).tendsto_atTop)).smul tendsto_const_nhds)
      have hz₀_eq : z₀ = p₀.2 • counterP ⟪eBasis 0, v₀⟫_ℝ +
          (p₀.1 * r ⟪eBasis 0, v₀⟫_ℝ) • eBasis 0 :=
        (toWeakSpace ℝ LpTwo).injective <| tendsto_nhds_unique (hzw.comp hψ.tendsto_atTop)
          (((toWeakSpaceCLM ℝ LpTwo).continuous.tendsto _).comp hz_norm)
      exact ⟨p₀.1, p₀.2, hp₀_mem.1, hp₀_mem.2.1, hp₀_mem.2.2.1, hp₀_mem.2.2.2, hz₀_eq⟩
    · rcases hz₀ with ⟨θ₀, a₀, h1, h2, h3, h4, rfl⟩
      refine ⟨fun n ↦ a₀ • counterP ⟪eBasis 0, v n⟫_ℝ +
          (θ₀ * r ⟪eBasis 0, v n⟫_ℝ) • eBasis 0,
        fun n ↦ ⟨θ₀, a₀, h1, h2, h3, h4, rfl⟩, ?_⟩
      exact (tendsto_const_nhds.smul hp_lim).add
        ((tendsto_const_nhds.mul hr_lim).smul tendsto_const_nhds)

/-- `n`-th sextic coordinate penalty term `R₀ (n + 1)⁶ max(0, 1600 |x_{n+1}| - 7)` used in `φ`. -/
def counterSexticTerm (n : ℕ) (x : LpTwo) : ℝ :=
  counterR0 * ((n : ℝ) + 1) ^ 6 * max 0 (1600 * |x (n + 1)| - 7)

lemma counterSexticTerm_def (n : ℕ) (x : LpTwo) :
    counterSexticTerm n x = counterR0 * ((n : ℝ) + 1) ^ 6 * max 0 (1600 * |x (n + 1)| - 7) := rfl

lemma counterSexticTerm_nonneg (n : ℕ) (x : LpTwo) : 0 ≤ counterSexticTerm n x := by
  dsimp [counterSexticTerm]
  exact mul_nonneg (mul_nonneg counterR0_pos.le (by positivity)) (le_max_left _ _)

lemma convexOn_counterSexticTerm (n : ℕ) : ConvexOn ℝ Set.univ (counterSexticTerm n) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  dsimp [counterSexticTerm]
  have hmax : max (0 : ℝ) (1600 * |(a • x + b • y) (n + 1)| - 7) ≤
      a * max 0 (1600 * |x (n + 1)| - 7) + b * max 0 (1600 * |y (n + 1)| - 7) := by
    refine max_le
      (add_nonneg (mul_nonneg ha (le_max_left _ _)) (mul_nonneg hb (le_max_left _ _))) ?_
    have habs : |(a • x + b • y) (n + 1)| ≤ a * |x (n + 1)| + b * |y (n + 1)| := by
      simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact (abs_add_le _ _).trans (add_le_add
        (by rw [abs_mul, abs_of_nonneg ha]) (by rw [abs_mul, abs_of_nonneg hb]))
    have h1 : (7 : ℝ) = a * 7 + b * 7 := by linarith
    linarith [mul_le_mul_of_nonneg_left (le_max_right (0 : ℝ) (1600 * |x (n + 1)| - 7)) ha,
      mul_le_mul_of_nonneg_left (le_max_right (0 : ℝ) (1600 * |y (n + 1)| - 7)) hb]
  calc counterR0 * ((n : ℝ) + 1) ^ 6 * max 0 (1600 * |(a • x + b • y) (n + 1)| - 7)
      ≤ counterR0 * ((n : ℝ) + 1) ^ 6 *
          (a * max 0 (1600 * |x (n + 1)| - 7) + b * max 0 (1600 * |y (n + 1)| - 7)) :=
        mul_le_mul_of_nonneg_left hmax (mul_nonneg counterR0_pos.le (by positivity))
    _ = a * (counterR0 * ((n : ℝ) + 1) ^ 6 * max 0 (1600 * |x (n + 1)| - 7)) +
          b * (counterR0 * ((n : ℝ) + 1) ^ 6 * max 0 (1600 * |y (n + 1)| - 7)) := by ring

lemma continuous_counterSexticTerm (n : ℕ) : Continuous (counterSexticTerm n) := by
  have heval : Continuous (fun x : LpTwo ↦ x (n + 1)) := by
    have h : (fun x : LpTwo ↦ x (n + 1)) = fun x : LpTwo ↦ innerSL ℝ (eBasis (n + 1)) x :=
      funext fun x ↦ (inner_eBasis_apply (n + 1) x).symm
    rw [h]; exact (innerSL ℝ (eBasis (n + 1))).continuous
  exact continuous_const.mul
    (continuous_const.max ((continuous_const.mul heval.abs).sub continuous_const))

lemma summable_counterSexticTerm (x : LpTwo) : Summable (fun n ↦ counterSexticTerm n x) := by
  have hmem := lp.memℓp x
  have hsum_sq : Summable (fun n : ℕ ↦ ‖x n‖ ^ 2) := by
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofNat] using hmem.summable two_pos
  have htend : Tendsto (fun n : ℕ ↦ ‖x n‖ ^ 2) atTop (𝓝 0) := hsum_sq.tendsto_atTop_zero
  obtain ⟨N, hN⟩ :=
    eventually_atTop.1 (htend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < (1 / 1600) ^ 2)))
  refine summable_of_ne_finset_zero (s := Finset.range N) fun n hn ↦ ?_
  rw [Finset.mem_range, not_lt] at hn
  have hsq : |x (n + 1)| ^ 2 < (1 / 1600) ^ 2 := by
    simpa [Real.norm_eq_abs] using hN (n + 1) (by omega)
  have habs : |x (n + 1)| ≤ 1 / 1600 := by nlinarith [abs_nonneg (x (n + 1))]
  dsimp [counterSexticTerm]
  rw [max_eq_left (by linarith), mul_zero]

/-- Proper, convex, lower semicontinuous sextic-growth functional
`φ(x) = ∑' n, counterSexticTerm n x` on `ℓ²(ℕ)` that diverges faster than the quadratic
energy along the moving rays of `counterK`. -/
def counterPhiSextic (x : LpTwo) : ℝ := ∑' n : ℕ, counterSexticTerm n x

lemma counterPhiSextic_def (x : LpTwo) :
    counterPhiSextic x = ∑' n : ℕ, counterSexticTerm n x := rfl

lemma counterPhiSextic_nonneg (x : LpTwo) : 0 ≤ counterPhiSextic x :=
  tsum_nonneg fun n ↦ counterSexticTerm_nonneg n x

lemma counterPhiSextic_eq_iSup (x : LpTwo) :
    counterPhiSextic x = ⨆ N : ℕ, ∑ n ∈ Finset.range N, counterSexticTerm n x := by
  have hbdd : BddAbove (range fun N : ℕ ↦ ∑ n ∈ Finset.range N, counterSexticTerm n x) :=
    ⟨counterPhiSextic x, by
      rintro _ ⟨N, rfl⟩
      exact (summable_counterSexticTerm x).sum_le_tsum (Finset.range N)
        fun k _ ↦ counterSexticTerm_nonneg k x⟩
  refine le_antisymm ?_ (ciSup_le fun N ↦ (summable_counterSexticTerm x).sum_le_tsum
    (Finset.range N) fun k _ ↦ counterSexticTerm_nonneg k x)
  exact le_of_tendsto' (summable_counterSexticTerm x).hasSum.tendsto_sum_nat fun N ↦ le_ciSup hbdd N

lemma convexOn_counterPhiSextic : ConvexOn ℝ Set.univ counterPhiSextic := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  rw [counterPhiSextic_eq_iSup]
  refine ciSup_le fun N ↦ ?_
  have hsum_conv : ∀ s : Finset ℕ,
      ConvexOn ℝ Set.univ (fun z : LpTwo ↦ ∑ n ∈ s, counterSexticTerm n z) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using (convexOn_const (0 : ℝ) convex_univ)
    | @insert k s hk ih =>
      have heq : (fun z : LpTwo ↦ ∑ n ∈ insert k s, counterSexticTerm n z) =
          (fun z : LpTwo ↦ counterSexticTerm k z + ∑ n ∈ s, counterSexticTerm n z) := by
        ext z; rw [Finset.sum_insert hk]
      rw [heq]; exact (convexOn_counterSexticTerm k).add ih
  have hle := (hsum_conv (Finset.range N)).2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [smul_eq_mul] at hle
  exact hle.trans (add_le_add
    (mul_le_mul_of_nonneg_left ((summable_counterSexticTerm x).sum_le_tsum (Finset.range N)
      fun k _ ↦ counterSexticTerm_nonneg k x) ha)
    (mul_le_mul_of_nonneg_left ((summable_counterSexticTerm y).sum_le_tsum (Finset.range N)
      fun k _ ↦ counterSexticTerm_nonneg k y) hb))

lemma lowerSemicontinuous_counterPhiSextic : LowerSemicontinuous counterPhiSextic := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro r
  have heq : counterPhiSextic ⁻¹' Ioi r =
      ⋃ N : ℕ, (fun x : LpTwo ↦ ∑ n ∈ Finset.range N, counterSexticTerm n x) ⁻¹' Ioi r := by
    ext x
    simp only [mem_preimage, mem_Ioi, mem_iUnion, counterPhiSextic_eq_iSup]
    have hbdd : BddAbove (range fun N : ℕ ↦ ∑ n ∈ Finset.range N, counterSexticTerm n x) :=
      ⟨counterPhiSextic x, by
        rintro _ ⟨N, rfl⟩
        exact (summable_counterSexticTerm x).sum_le_tsum (Finset.range N)
          fun k _ ↦ counterSexticTerm_nonneg k x⟩
    exact lt_ciSup_iff hbdd
  rw [heq]
  refine isOpen_iUnion fun N ↦ isOpen_Ioi.preimage ?_
  induction (Finset.range N) using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert k s hk ih =>
    have hsum : (fun x : LpTwo ↦ ∑ n ∈ insert k s, counterSexticTerm n x) =
        (fun x : LpTwo ↦ counterSexticTerm k x + ∑ n ∈ s, counterSexticTerm n x) := by
      ext x; rw [Finset.sum_insert hk]
    rw [hsum]; exact (continuous_counterSexticTerm k).add ih

lemma counterSexticTerm_le_counterPhiSextic (n : ℕ) (x : LpTwo) :
    counterSexticTerm n x ≤ counterPhiSextic x :=
  (summable_counterSexticTerm x).le_tsum n fun k _ ↦ counterSexticTerm_nonneg k x

lemma counterSexticTerm_smul_le {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (n : ℕ) (x : LpTwo) :
    counterSexticTerm n (a • x) ≤ counterSexticTerm n x := by
  dsimp [counterSexticTerm]
  simp only [abs_mul, abs_of_nonneg ha0]
  have habs : a * |x (n + 1)| ≤ |x (n + 1)| :=
    mul_le_of_le_one_left (abs_nonneg _) ha1
  have hmax : max (0 : ℝ) (1600 * (a * |x (n + 1)|) - 7) ≤ max (0 : ℝ) (1600 * |x (n + 1)| - 7) :=
    max_le_max_left (0 : ℝ) (by linarith only [habs])
  exact mul_le_mul_of_nonneg_left hmax (mul_nonneg counterR0_pos.le (by positivity))

lemma counterPhiSextic_counterP_ge_of_four_le {t : ℝ} (ht : 4 ≤ t) :
    counterR0 * (t + 9) ^ 6 ≤ counterPhiSextic (counterP t) := by
  have ht_pos : 0 < t := by linarith
  let n : ℕ := Nat.floor t
  set a : ℝ := (n : ℝ) + 1 - t
  set b : ℝ := t - (n : ℝ)
  obtain ⟨ha_nonneg, hb_nonneg, hn2, hp_eq⟩ := counterP_floor_decomp ht_pos n rfl
  have ht_lt : t + 9 < (n : ℝ) + 10 := by linarith
  have hpow_le : counterR0 * (t + 9) ^ 6 ≤ counterR0 * ((n : ℝ) + 10) ^ 6 := by
    have h1 : (t + 9) ^ 6 ≤ ((n : ℝ) + 10) ^ 6 := pow_le_pow_left₀ (by linarith) ht_lt.le 6
    exact mul_le_mul_of_nonneg_left h1 counterR0_pos.le
  rcases le_or_gt (1 / 2 : ℝ) a with ha | ha
  · have hterm := counterSexticTerm_le_counterPhiSextic (n + 9) (counterP t)
    have hcoord : |counterP t (n + 9 + 1)| = (1 / 100) * a := by
      rw [hp_eq]
      simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        eBasis_apply, ite_eq_right (by omega : n + 11 ≠ n + 9 + 1), ite_true,
        mul_one, mul_zero, add_zero]
      rw [abs_of_nonneg (by positivity)]
    dsimp only [counterSexticTerm] at hterm
    rw [hcoord] at hterm
    simp only [Nat.cast_add, Nat.cast_ofNat] at hterm
    have hmax1 : (1 : ℝ) ≤ max 0 (1600 * ((1 / 100) * a) - 7) :=
      (show (1 : ℝ) ≤ 1600 * ((1 / 100) * a) - 7 by linarith).trans (le_max_right _ _)
    have hmul : counterR0 * ((n : ℝ) + 10) ^ 6 ≤
        counterR0 * ((n : ℝ) + 9 + 1) ^ 6 * max 0 (1600 * ((1 / 100) * a) - 7) := by
      have hring : ((n : ℝ) + 9 + 1) ^ 6 = ((n : ℝ) + 10) ^ 6 := by ring
      rw [hring]
      exact le_mul_of_one_le_right (mul_nonneg counterR0_pos.le (by positivity)) hmax1
    linarith [hpow_le, hmul, hterm]
  · have hb : 1 / 2 ≤ b := by dsimp [a, b] at *; linarith
    have hterm := counterSexticTerm_le_counterPhiSextic (n + 10) (counterP t)
    have hcoord : |counterP t (n + 10 + 1)| = (1 / 100) * b := by
      rw [hp_eq]
      simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        eBasis_apply, ite_eq_right (by omega : n + 10 ≠ n + 10 + 1), ite_true,
        mul_zero, zero_add, mul_one]
      rw [abs_of_nonneg (by positivity)]
    dsimp only [counterSexticTerm] at hterm
    rw [hcoord] at hterm
    simp only [Nat.cast_add, Nat.cast_ofNat] at hterm
    have hmax1 : (1 : ℝ) ≤ max 0 (1600 * ((1 / 100) * b) - 7) :=
      (show (1 : ℝ) ≤ 1600 * ((1 / 100) * b) - 7 by linarith).trans (le_max_right _ _)
    have hmul : counterR0 * ((n : ℝ) + 10) ^ 6 ≤
        counterR0 * ((n : ℝ) + 10 + 1) ^ 6 * max 0 (1600 * ((1 / 100) * b) - 7) := by
      have hpow : ((n : ℝ) + 10) ^ 6 ≤ ((n : ℝ) + 10 + 1) ^ 6 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 6
      calc counterR0 * ((n : ℝ) + 10) ^ 6
          ≤ counterR0 * ((n : ℝ) + 10 + 1) ^ 6 := mul_le_mul_of_nonneg_left hpow counterR0_pos.le
        _ ≤ counterR0 * ((n : ℝ) + 10 + 1) ^ 6 * max 0 (1600 * ((1 / 100) * b) - 7) :=
            le_mul_of_one_le_right (mul_nonneg counterR0_pos.le (by positivity)) hmax1
    linarith [hpow_le, hmul, hterm]

lemma counterPhiSextic_sub_smul_counterP_le {t a : ℝ} (ht : 4 ≤ t) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    counterPhiSextic (counterP t) - counterPhiSextic (a • counterP t) ≤
      128 * (1 - a) * counterPhiSextic (counterP t) := by
  have ht_pos : 0 < t := by linarith
  let N : ℕ := Nat.floor t + 9
  have hsupp : ∀ n : ℕ, n ∉ ({N, N + 1} : Finset ℕ) → counterP t (n + 1) = 0 := by
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    dsimp only [N, counterP, counterPUnit] at hn ⊢
    rw [ite_eq_right (not_le.2 ht_pos)]
    simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      eBasis_apply, ite_eq_right (by omega : Nat.floor t + 10 ≠ n + 1),
      ite_eq_right (by omega : Nat.floor t + 11 ≠ n + 1), mul_zero, add_zero]
  have hN_bound : (N : ℝ) + 2 ≤ t + 11 := by
    dsimp only [N]; have : (Nat.floor t : ℝ) ≤ t := Nat.floor_le ht_pos.le; push_cast; linarith
  have hterm_le : ∀ n ∈ ({N, N + 1} : Finset ℕ),
      counterSexticTerm n (counterP t) - counterSexticTerm n (a • counterP t) ≤
        16 * (1 - a) * (counterR0 * (t + 11) ^ 6) := by
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    have hn_le : (n : ℝ) + 1 ≤ t + 11 := by
      rcases hn with rfl | rfl <;> push_cast <;> linarith
    have hy_le : |counterP t (n + 1)| ≤ 1 / 100 := abs_counterP_apply_le t (n + 1)
    dsimp only [counterSexticTerm]
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ha0]
    have hmax_diff :
        max 0 (1600 * |counterP t (n + 1)| - 7) -
          max 0 (1600 * (a * |counterP t (n + 1)|) - 7) ≤ 16 * (1 - a) := by
      have h1 : 1600 * (1 - a) * |counterP t (n + 1)| ≤ 16 * (1 - a) := by
        nlinarith [abs_nonneg (counterP t (n + 1))]
      have h2 : max 0 (1600 * |counterP t (n + 1)| - 7) ≤
          max 0 (1600 * (a * |counterP t (n + 1)|) - 7) + 16 * (1 - a) := by
        rw [max_le_iff]
        refine ⟨by positivity, ?_⟩
        have h3 := le_max_right (0 : ℝ) (1600 * (a * |counterP t (n + 1)|) - 7)
        linarith
      linarith
    have hpow : ((n : ℝ) + 1) ^ 6 ≤ (t + 11) ^ 6 := pow_le_pow_left₀ (by positivity) hn_le 6
    calc counterR0 * ((n : ℝ) + 1) ^ 6 * max 0 (1600 * |counterP t (n + 1)| - 7) -
          counterR0 * ((n : ℝ) + 1) ^ 6 * max 0 (1600 * (a * |counterP t (n + 1)|) - 7)
        = counterR0 * ((n : ℝ) + 1) ^ 6 *
            (max 0 (1600 * |counterP t (n + 1)| - 7) -
              max 0 (1600 * (a * |counterP t (n + 1)|) - 7)) := by ring
      _ ≤ counterR0 * ((n : ℝ) + 1) ^ 6 * (16 * (1 - a)) :=
            mul_le_mul_of_nonneg_left hmax_diff (mul_nonneg counterR0_pos.le (by positivity))
      _ ≤ counterR0 * (t + 11) ^ 6 * (16 * (1 - a)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow counterR0_pos.le) (by linarith)
      _ = 16 * (1 - a) * (counterR0 * (t + 11) ^ 6) := by ring
  have htsum_eq :
      counterPhiSextic (counterP t) - counterPhiSextic (a • counterP t) =
        ∑ n ∈ ({N, N + 1} : Finset ℕ),
          (counterSexticTerm n (counterP t) - counterSexticTerm n (a • counterP t)) := by
    rw [counterPhiSextic, counterPhiSextic,
      ← (summable_counterSexticTerm _).tsum_sub (summable_counterSexticTerm _)]
    refine tsum_eq_sum fun n hn ↦ ?_
    have hz : counterP t (n + 1) = 0 := hsupp n hn
    simp [counterSexticTerm, hz]
  have hsum_bound :
      counterPhiSextic (counterP t) - counterPhiSextic (a • counterP t) ≤
        32 * (1 - a) * (counterR0 * (t + 11) ^ 6) := by
    rw [htsum_eq, Finset.sum_insert (by simp), Finset.sum_singleton]
    have h1 := hterm_le N (by simp)
    have h2 := hterm_le (N + 1) (by simp)
    linarith
  have hpow_ratio : counterR0 * (t + 11) ^ 6 ≤ 4 * counterPhiSextic (counterP t) := by
    have hge := counterPhiSextic_counterP_ge_of_four_le ht
    have hpoly : (t + 11) ^ 6 ≤ 4 * (t + 9) ^ 6 := by
      have hexpand :
          4 * (t + 9) ^ 6 - (t + 11) ^ 6 =
            3 * t ^ 6 + 150 * t ^ 5 + 3045 * t ^ 4 + 31700 * t ^ 3 +
              174045 * t ^ 2 + 450870 * t + 354203 := by ring
      have hpos : 0 ≤ 3 * t ^ 6 + 150 * t ^ 5 + 3045 * t ^ 4 + 31700 * t ^ 3 +
          174045 * t ^ 2 + 450870 * t + 354203 := by positivity
      linarith
    have h1 : counterR0 * (t + 11) ^ 6 ≤ counterR0 * (4 * (t + 9) ^ 6) :=
      mul_le_mul_of_nonneg_left hpoly counterR0_pos.le
    linarith
  calc counterPhiSextic (counterP t) - counterPhiSextic (a • counterP t)
      ≤ 32 * (1 - a) * (counterR0 * (t + 11) ^ 6) := hsum_bound
    _ ≤ 32 * (1 - a) * (4 * counterPhiSextic (counterP t)) :=
          mul_le_mul_of_nonneg_left hpow_ratio (by linarith)
    _ = 128 * (1 - a) * counterPhiSextic (counterP t) := by ring

lemma counterPhiSextic_counterP_sub_nine_tenths_ge {t : ℝ} (ht : 4 ≤ t) :
    (8 / 10 : ℝ) * counterR0 * t ^ 6 ≤
      counterPhiSextic (counterP t) - counterPhiSextic ((9 / 10 : ℝ) • counterP t) := by
  have ht_pos : 0 < t := by linarith
  let n : ℕ := Nat.floor t
  set a : ℝ := (n : ℝ) + 1 - t
  set b : ℝ := t - (n : ℝ)
  obtain ⟨ha_nonneg, hb_nonneg, hn2, hp_eq⟩ := counterP_floor_decomp ht_pos n rfl
  have hsingle : ∀ m : ℕ, t ≤ (m : ℝ) + 1 → (1 / 200 : ℝ) ≤ |counterP t (m + 1)| →
      (8 / 10 : ℝ) * counterR0 * t ^ 6 ≤
        counterSexticTerm m (counterP t) - counterSexticTerm m ((9 / 10 : ℝ) • counterP t) := by
    intro m hm_ge hy
    have hpow : t ^ 6 ≤ ((m : ℝ) + 1) ^ 6 := pow_le_pow_left₀ ht_pos.le hm_ge 6
    have hmax_sub : (8 / 10 : ℝ) ≤
        max 0 (1600 * |counterP t (m + 1)| - 7) -
          max 0 (1600 * |((9 / 10 : ℝ) • counterP t) (m + 1)| - 7) := by
      simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 10)]
      have h1 : (1 : ℝ) ≤ 1600 * |counterP t (m + 1)| - 7 := by linarith
      rw [max_eq_right (by linarith)]
      rcases le_or_gt (1600 * ((9 / 10) * |counterP t (m + 1)|) - 7) 0 with hle | hgt
      · rw [max_eq_left hle]; linarith
      · rw [max_eq_right hgt.le]; linarith
    dsimp only [counterSexticTerm]
    calc (8 / 10 : ℝ) * counterR0 * t ^ 6
        ≤ counterR0 * ((m : ℝ) + 1) ^ 6 * (8 / 10) := by
          have h1 : counterR0 * t ^ 6 ≤ counterR0 * ((m : ℝ) + 1) ^ 6 :=
            mul_le_mul_of_nonneg_left hpow counterR0_pos.le
          linarith
      _ ≤ counterR0 * ((m : ℝ) + 1) ^ 6 *
            (max 0 (1600 * |counterP t (m + 1)| - 7) -
              max 0 (1600 * |((9 / 10 : ℝ) • counterP t) (m + 1)| - 7)) :=
          mul_le_mul_of_nonneg_left hmax_sub (mul_nonneg counterR0_pos.le (by positivity))
      _ = counterR0 * ((m : ℝ) + 1) ^ 6 * max 0 (1600 * |counterP t (m + 1)| - 7) -
            counterR0 * ((m : ℝ) + 1) ^ 6 *
              max 0 (1600 * |((9 / 10 : ℝ) • counterP t) (m + 1)| - 7) := by ring
  have htsum_ge : ∀ m : ℕ,
      counterSexticTerm m (counterP t) - counterSexticTerm m ((9 / 10 : ℝ) • counterP t) ≤
        counterPhiSextic (counterP t) - counterPhiSextic ((9 / 10 : ℝ) • counterP t) := by
    intro m
    rw [counterPhiSextic, counterPhiSextic,
      ← (summable_counterSexticTerm _).tsum_sub (summable_counterSexticTerm _)]
    exact ((summable_counterSexticTerm _).sub (summable_counterSexticTerm _)).le_tsum m
      fun k _ ↦ sub_nonneg.2 (counterSexticTerm_smul_le (by norm_num) (by norm_num) k _)
  rcases le_or_gt (1 / 2 : ℝ) a with ha | ha
  · refine (hsingle (n + 9) (by push_cast; linarith) ?_).trans (htsum_ge (n + 9))
    rw [hp_eq]
    simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      eBasis_apply, ite_eq_right (by omega : n + 11 ≠ n + 9 + 1), ite_true,
      mul_one, mul_zero, add_zero]
    rw [abs_of_nonneg (by positivity)]; linarith
  · have hb : 1 / 2 ≤ b := by dsimp [a, b] at *; linarith
    refine (hsingle (n + 10) (by push_cast; linarith) ?_).trans (htsum_ge (n + 10))
    rw [hp_eq]
    simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      eBasis_apply, ite_eq_right (by omega : n + 10 ≠ n + 10 + 1), ite_true,
      mul_zero, zero_add, mul_one]
    rw [abs_of_nonneg (by positivity)]; linarith

lemma counterPhiSextic_counterP_le_of_four_le {t : ℝ} (ht : 4 ≤ t) :
    counterPhiSextic (counterP t) ≤ 73728 * counterR0 * t ^ 6 := by
  have ht_pos : 0 < t := by linarith
  let N : ℕ := Nat.floor t + 9
  have hsupp : ∀ n : ℕ, n ∉ ({N, N + 1} : Finset ℕ) → counterP t (n + 1) = 0 := by
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    dsimp only [N, counterP, counterPUnit] at hn ⊢
    rw [ite_eq_right (not_le.2 ht_pos)]
    simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      eBasis_apply, ite_eq_right (by omega : Nat.floor t + 10 ≠ n + 1),
      ite_eq_right (by omega : Nat.floor t + 11 ≠ n + 1), mul_zero, add_zero]
  have hN_bound : (N : ℝ) + 2 ≤ t + 11 := by
    dsimp only [N]; have : (Nat.floor t : ℝ) ≤ t := Nat.floor_le ht_pos.le; push_cast; linarith
  have hterm : ∀ n : ℕ, n = N ∨ n = N + 1 →
      counterSexticTerm n (counterP t) ≤ 36864 * counterR0 * t ^ 6 := by
    intro n hn
    have hn_le : (n : ℝ) + 1 ≤ 4 * t := by
      have h1 : (n : ℝ) + 1 ≤ t + 11 := by rcases hn with rfl | rfl <;> push_cast <;> linarith
      linarith
    have hpow : ((n : ℝ) + 1) ^ 6 ≤ 4096 * t ^ 6 := by
      have h1 : ((n : ℝ) + 1) ^ 6 ≤ (4 * t) ^ 6 := pow_le_pow_left₀ (by positivity) hn_le 6
      linarith [show (4 * t) ^ 6 = 4096 * t ^ 6 by ring]
    have hy_le : |counterP t (n + 1)| ≤ 1 / 100 := abs_counterP_apply_le t (n + 1)
    have hmax : max 0 (1600 * |counterP t (n + 1)| - 7) ≤ 9 := by
      rw [max_le_iff]; refine ⟨by norm_num, ?_⟩; linarith
    dsimp [counterSexticTerm]
    calc counterR0 * ((n : ℝ) + 1) ^ 6 * max 0 (1600 * |counterP t (n + 1)| - 7)
        ≤ counterR0 * (4096 * t ^ 6) * 9 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow counterR0_pos.le) hmax
            (le_max_left _ _) (mul_nonneg counterR0_pos.le (by positivity))
      _ = 36864 * counterR0 * t ^ 6 := by ring
  rw [counterPhiSextic, tsum_eq_sum fun n hn ↦ by dsimp [counterSexticTerm]; rw [hsupp n hn]; simp,
    Finset.sum_insert (by simp), Finset.sum_singleton]
  have h1 := hterm N (Or.inl rfl)
  have h2 := hterm (N + 1) (Or.inr rfl)
  linarith

lemma counterPhiTail_counterP_le_of_four_le {t : ℝ} (ht : 4 ≤ t) :
    counterPhiTail (counterP t) ≤ 288 * counterWeight * t ^ 2 := by
  have ht_pos : 0 < t := by linarith
  let N : ℕ := Nat.floor t
  have hN_ge : 4 ≤ N := (Nat.le_floor_iff ht_pos.le).2 (by norm_num; linarith)
  have hsupp : ∀ k : ℕ, k ∉ ({N - 1, N} : Finset ℕ) → counterP t (k + 10 + 1) = 0 := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rcases hk with ⟨hk1, hk2⟩
    dsimp only [N] at hk1 hk2
    dsimp only [counterP, counterPUnit]
    rw [ite_eq_right (not_le.2 ht_pos)]
    simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      eBasis_apply, ite_eq_right (by omega : Nat.floor t + 10 ≠ k + 10 + 1),
      ite_eq_right (by omega : Nat.floor t + 11 ≠ k + 10 + 1), mul_zero, add_zero]
  have hN_le : (N : ℝ) ≤ t := Nat.floor_le ht_pos.le
  have hterm : ∀ k : ℕ, k = N - 1 ∨ k = N →
      counterPhiTerm (k + 10) (counterP t) ≤ 144 * counterWeight * t ^ 2 := by
    intro k hk
    have hk_le : ((k + 10 : ℕ) : ℝ) + 1 ≤ 4 * t := by
      rcases hk with rfl | rfl
      · have h1 : ((N - 1 + 10 : ℕ) : ℝ) ≤ (N : ℝ) + 10 := by
          exact_mod_cast (by omega : N - 1 + 10 ≤ N + 10)
        linarith
      · push_cast; linarith
    have hpow : (((k + 10 : ℕ) : ℝ) + 1) ^ 2 ≤ 16 * t ^ 2 := by
      nlinarith [show 0 ≤ ((k + 10 : ℕ) : ℝ) + 1 by positivity]
    have hy_le : |counterP t (k + 10 + 1)| ≤ 1 / 100 := by
      have h1 : |counterP t (k + 10 + 1)| ≤ ‖counterP t‖ := by
        simpa [Real.norm_eq_abs] using
          lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (counterP t) (k + 10 + 1)
      exact h1.trans (norm_counterP_le t)
    have hmax : max 0 (1600 * |counterP t (k + 10 + 1)| - 7) ≤ 9 := by
      rw [max_le_iff]; refine ⟨by norm_num, ?_⟩; linarith
    dsimp [counterPhiTerm]
    calc counterWeight * (((k + 10 : ℕ) : ℝ) + 1) ^ 2 * max 0 (1600 * |counterP t (k + 10 + 1)| - 7)
        ≤ counterWeight * (16 * t ^ 2) * 9 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow (by norm_num)) hmax
            (le_max_left _ _) (by positivity)
      _ = 144 * counterWeight * t ^ 2 := by ring
  rw [counterPhiTail, tsum_eq_sum fun k hk ↦ by dsimp [counterPhiTerm]; rw [hsupp k hk]; simp,
    Finset.sum_insert (by simp [show N - 1 ≠ N by omega]), Finset.sum_singleton]
  have h1 := hterm (N - 1) (Or.inl rfl)
  have h2 := hterm N (Or.inr rfl)
  linarith

lemma counterWeight_mul_sq_le_counterPhiTail_add_shift {t : ℝ} (ht : 4 ≤ t) :
    counterWeight * t ^ 2 ≤ counterPhiTail (counterP t) + counterShift := by
  rcases lt_or_ge t 10 with ht10 | ht10
  · have h1 : counterWeight * t ^ 2 ≤ counterShift := by
      have hsq : t ^ 2 ≤ 100 := by nlinarith
      have h2 : counterWeight * 100 ≤ counterShift := by norm_num [counterShift]
      nlinarith
    linarith [counterPhiTail_nonneg (counterP t)]
  · have hphi := counterPhi_counterP_ge t
    rw [max_eq_right (by linarith)] at hphi
    have hhead : ∑ n ∈ Finset.range 10, counterPhiTerm n (counterP t) = 0 := by
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      have hn_lt : n < 10 := Finset.mem_range.1 hn
      have ht_pos : 0 < t := by linarith
      have hfl_ge : 10 ≤ Nat.floor t := (Nat.le_floor_iff ht_pos.le).2 (by norm_num; linarith)
      have hzero : counterP t (n + 1) = 0 := by
        dsimp only [counterP, counterPUnit]; rw [ite_eq_right (not_le.2 ht_pos)]
        simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          eBasis_apply, ite_eq_right (by omega : Nat.floor t + 10 ≠ n + 1),
          ite_eq_right (by omega : Nat.floor t + 11 ≠ n + 1), mul_zero, add_zero]
      simp [counterPhiTerm, hzero]
    have hdecomp := (summable_counterPhiTerm (counterP t)).sum_add_tsum_nat_add 10
    rw [hhead, zero_add] at hdecomp
    have htail_eq : counterPhiTail (counterP t) = counterPhi (counterP t) := by
      rw [counterPhiTail, counterPhi, ← hdecomp]
    have hsq : counterWeight * t ^ 2 ≤ counterWeight * (t + 9) ^ 2 := by nlinarith
    linarith [counterShift_nonneg]

end Counterexample

end Papers.arxiv_2309_04609
