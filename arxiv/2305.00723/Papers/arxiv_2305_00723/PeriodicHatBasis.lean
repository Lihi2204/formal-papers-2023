module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Celledoni, James Jackaman, Davide
   Murari, Brynjulf Owren, "Predictions Based on Pixel Data: Insights from PDEs and Finite
   Differences", arXiv:2305.00723, https://arxiv.org/abs/2305.00723. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00723.PeriodicFEMDefs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Periodic `1D` Hat Basis Regularity, Integration, and Skew-Adjointness

This module establishes endpoint periodicity, continuity, piecewise-constant cell derivatives,
Lebesgue interval integrability, zero-mean (`∫₀¹ φ_i' dx = 0`), and `1D` skew-adjointness
(`∫₀¹ u_x u dx = 0`) identities for the periodic `1D` hat basis used in Appendix A of Celledoni,
Jackaman, Murari, and Owren (`arXiv:2305.00723`).

## Main declarations

- `continuous_finset_sum`, `intervalIntegral_finset_sum`
- `periodicHat1D_unit_endpoints`, `periodicHat1D_node_eq`, `periodicQ1Eval_node_eq`
- `periodicHat1D_continuous`, `periodicHat1D_cell_deriv`
- `intervalIntegrable_periodicHatDeriv1D`, `intervalIntegrable_periodicHatDeriv1D_mul`
- `integral_periodicHatDeriv1D_eq_zero`, `integral_q1_deriv_mul_self_eq_zero`
-/

public section

namespace Papers.arxiv_2305_00723

lemma continuous_finset_sum {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) MeasureTheory.volume a b := by
  have h := IntervalIntegrable.sum s hf
  convert h using 1
  ext x
  simp

lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hsum_int : IntervalIntegrable (fun x ↦ ∑ j ∈ s, f j x) MeasureTheory.volume a b :=
      intervalIntegrable_finset_sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s)) hsum_int,
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma intervalIntegrable_nat_cells (f : ℝ → ℝ) (h : ℝ) (n : ℕ)
    (hf : ∀ k < n,
      IntervalIntegrable f MeasureTheory.volume ((k : ℝ) * h) (((k + 1 : ℕ) : ℝ) * h)) :
    IntervalIntegrable f MeasureTheory.volume 0 ((n : ℝ) * h) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprev := ih fun k hk ↦ hf k (Nat.lt_succ_of_lt hk)
    have hlast := hf n (Nat.lt_succ_self n)
    exact hprev.trans hlast

/-! ### Periodic 1D Hat Basis Regularity and Integration Lemmas -/

lemma periodicHat1D_unit_endpoints {p : ℕ} (i : Fin p) :
    periodicHat1D p i 1 = periodicHat1D p i 0 := by
  simp only [periodicHat1D_def]
  have h1 : (1 : ℝ) - (i.1 : ℝ) * (1 / (p : ℝ)) -
      (Int.floor ((1 : ℝ) - (i.1 : ℝ) * (1 / (p : ℝ))) : ℝ) =
      (0 : ℝ) - (i.1 : ℝ) * (1 / (p : ℝ)) -
      (Int.floor ((0 : ℝ) - (i.1 : ℝ) * (1 / (p : ℝ))) : ℝ) := by
    have hshift :
        (1 : ℝ) - (i.1 : ℝ) * (1 / (p : ℝ)) =
          ((0 : ℝ) - (i.1 : ℝ) * (1 / (p : ℝ))) + (1 : ℤ) := by
      push_cast
      ring
    rw [hshift, Int.floor_add_intCast]
    push_cast
    ring
  simp only [h1]

lemma periodicHat1D_continuous {p : ℕ} (hp : 2 ≤ p) (i : Fin p) :
    Continuous (periodicHat1D p i) := by
  let h : ℝ := 1 / (p : ℝ)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hh_pos : 0 < h := one_div_pos.mpr hp_pos
  have hh_le : h ≤ 1 / 2 := by
    dsimp [h]
    rw [one_div_le_one_div hp_pos (by norm_num : (0 : ℝ) < 2)]
    exact_mod_cast hp
  let φ₀ : ℝ → ℝ := fun y ↦
    max (max 0 (1 - (y - Int.floor y) / h)) (max 0 (((y - Int.floor y) - (1 - h)) / h))
  have heq_φ₀ (x : ℝ) : periodicHat1D p i x = φ₀ (x - (i.1 : ℝ) * h) := by
    simp only [periodicHat1D_def, φ₀, h]
    set d : ℝ := x - (i.1 : ℝ) * (1 / (p : ℝ))
    set dPer : ℝ := d - (Int.floor d : ℝ)
    split_ifs with h1 h2
    · have hleft : max (0 : ℝ) (1 - dPer / (1 / (p : ℝ))) = 1 - dPer / (1 / (p : ℝ)) :=
        max_eq_right (sub_nonneg.mpr ((div_le_one hh_pos).mpr h1))
      have hright_neg : (dPer - (1 - 1 / (p : ℝ))) / (1 / (p : ℝ)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hh_pos)
      have hright : max (0 : ℝ) ((dPer - (1 - 1 / (p : ℝ))) / (1 / (p : ℝ))) = 0 :=
        max_eq_left hright_neg
      rw [hleft, hright, max_eq_left (sub_nonneg.mpr ((div_le_one hh_pos).mpr h1))]
    · have hleft_neg : 1 - dPer / (1 / (p : ℝ)) ≤ 0 :=
        sub_nonpos.mpr ((one_le_div hh_pos).mpr (le_of_not_ge h1))
      have hleft : max (0 : ℝ) (1 - dPer / (1 / (p : ℝ))) = 0 := max_eq_left hleft_neg
      have hright_pos : 0 ≤ (dPer - (1 - 1 / (p : ℝ))) / (1 / (p : ℝ)) :=
        div_nonneg (by linarith) (le_of_lt hh_pos)
      have hright :
          max (0 : ℝ) ((dPer - (1 - 1 / (p : ℝ))) / (1 / (p : ℝ))) =
            (dPer - (1 - 1 / (p : ℝ))) / (1 / (p : ℝ)) :=
        max_eq_right hright_pos
      rw [hleft, hright, max_eq_right hright_pos]
    · have hleft_neg : 1 - dPer / (1 / (p : ℝ)) ≤ 0 :=
        sub_nonpos.mpr ((one_le_div hh_pos).mpr (le_of_not_ge h1))
      have hright_neg : (dPer - (1 - 1 / (p : ℝ))) / (1 / (p : ℝ)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith [not_le.mp h2]) (le_of_lt hh_pos)
      rw [max_eq_left hleft_neg, max_eq_left hright_neg, max_self]
  have hφ₀_per (y : ℝ) : φ₀ (y + 1) = φ₀ y := by
    simp only [φ₀]
    have hfl : y + 1 - (Int.floor (y + 1) : ℝ) = y - (Int.floor y : ℝ) := by
      have h1 : y + 1 = y + (1 : ℤ) := by norm_num
      rw [h1, Int.floor_add_intCast]
      push_cast
      ring
    simp only [hfl]
  let ψ : ℝ → ℝ := fun y ↦ max (max 0 (1 - y / h)) (max 0 ((y - (1 - h)) / h))
  have hψ_cont : Continuous ψ := by
    dsimp [ψ]
    fun_prop
  have hφ₀_Icc (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) : φ₀ y = ψ y := by
    rcases eq_or_lt_of_le hy.2 with rfl | hy_lt
    · simp only [φ₀, ψ, Int.floor_one, Int.cast_one, sub_self, zero_div, sub_zero]
      have h0_le : max (0 : ℝ) (1 - 1 / h) = 0 := by
        refine max_eq_left (sub_nonpos.mpr ?_)
        rw [one_le_div hh_pos]
        linarith
      have h1_ge : max (0 : ℝ) ((1 - (1 - h)) / h) = 1 := by
        have hsub : (1 - (1 - h)) / h = 1 := by field_simp [ne_of_gt hh_pos]; ring
        rw [hsub]
        norm_num
      have hneg : max (0 : ℝ) ((0 - (1 - h)) / h) = 0 :=
        max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hh_pos))
      rw [h0_le, h1_ge, hneg]
      norm_num
    · have hfl : Int.floor y = 0 := Int.floor_eq_zero_iff.mpr ⟨hy.1, hy_lt⟩
      simp only [φ₀, ψ, hfl, Int.cast_zero, sub_zero]
  have hshift_int (n : ℤ) (z : ℝ) : φ₀ (z - (n : ℝ)) = φ₀ z := by
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have h1 : z - ((n : ℤ) + 1 : ℝ) + 1 = z - ((n : ℤ) : ℝ) := by ring
      have h2 : (((n : ℤ) + 1 : ℤ) : ℝ) = ((n : ℤ) : ℝ) + 1 := by push_cast; ring
      rw [h2, ← hφ₀_per (z - ((n : ℤ) + 1 : ℝ)), h1, ih]
    | pred n ih =>
      have h1 : ((-(n : ℤ) - 1 : ℤ) : ℝ) = ((-(n : ℤ) : ℤ) : ℝ) - 1 := by
        rw [Int.cast_sub, Int.cast_one]
      have h2 : z - (((-(n : ℤ) : ℤ) : ℝ) - 1) = (z - ((-(n : ℤ) : ℤ) : ℝ)) + 1 := by ring
      rw [h1, h2, hφ₀_per (z - ((-(n : ℤ) : ℤ) : ℝ)), ih]
  have hφ₀_cont : Continuous φ₀ := by
    rw [continuous_iff_continuousAt]
    intro y
    let k : ℤ := Int.floor y
    have hy0 : (0 : ℝ) ≤ y - (k : ℝ) := sub_nonneg.mpr (Int.floor_le y)
    have hy1 : y - (k : ℝ) < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one y)
    rcases eq_or_lt_of_le hy0 with hzero | hpos
    · have hyk : y = (k : ℝ) := by linarith
      rw [hyk, continuousAt_iff_continuous_left'_right']
      refine ⟨?_, ?_⟩
      · have hev : ∀ᶠ z in nhdsWithin (k : ℝ) (Set.Iio (k : ℝ)),
            φ₀ z = ψ (z - ((k - 1 : ℤ) : ℝ)) := by
          have hnhds : Set.Iio (k : ℝ) ∩ Set.Ioo ((k - 1 : ℤ) : ℝ) ((k : ℝ) + 1) ∈
              nhdsWithin (k : ℝ) (Set.Iio (k : ℝ)) :=
            inter_mem_nhdsWithin (Set.Iio (k : ℝ))
              (Ioo_mem_nhds (by simp only [Int.cast_sub, Int.cast_one]; linarith)
                (by linarith))
          filter_upwards [hnhds] with z hz
          have hz_mem : z - ((k - 1 : ℤ) : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
            simp only [Int.cast_sub, Int.cast_one, Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioo,
              Set.mem_Icc] at hz ⊢
            exact ⟨by linarith, by linarith⟩
          rw [← hshift_int (k - 1) z, hφ₀_Icc _ hz_mem]
        have hval : φ₀ (k : ℝ) = ψ ((k : ℝ) - ((k - 1 : ℤ) : ℝ)) := by
          rw [← hshift_int (k - 1) (k : ℝ), hφ₀_Icc _ (by
            simp only [Int.cast_sub, Int.cast_one, Set.mem_Icc]
            exact ⟨by linarith, by linarith⟩)]
        have hcomp_cont : Continuous (fun z : ℝ ↦ ψ (z - ((k - 1 : ℤ) : ℝ))) :=
          hψ_cont.comp (continuous_id.sub continuous_const)
        exact hcomp_cont.continuousWithinAt.congr_of_eventuallyEq hev hval
      · have hev : ∀ᶠ z in nhdsWithin (k : ℝ) (Set.Ioi (k : ℝ)),
            φ₀ z = ψ (z - (k : ℝ)) := by
          have hnhds : Set.Ioi (k : ℝ) ∩ Set.Ioo ((k : ℝ) - 1) ((k : ℝ) + 1) ∈
              nhdsWithin (k : ℝ) (Set.Ioi (k : ℝ)) :=
            inter_mem_nhdsWithin (Set.Ioi (k : ℝ))
              (Ioo_mem_nhds (by linarith) (by linarith))
          filter_upwards [hnhds] with z hz
          have hz_mem : z - (k : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
            simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioo, Set.mem_Icc] at hz ⊢
            exact ⟨by linarith, by linarith⟩
          rw [← hshift_int k z, hφ₀_Icc _ hz_mem]
        have hval : φ₀ (k : ℝ) = ψ ((k : ℝ) - (k : ℝ)) := by
          rw [← hshift_int k (k : ℝ),
            hφ₀_Icc _ (by simp only [Set.mem_Icc]; exact ⟨by linarith, by linarith⟩)]
        have hcomp_cont : Continuous (fun z : ℝ ↦ ψ (z - (k : ℝ))) :=
          hψ_cont.comp (continuous_id.sub continuous_const)
        exact hcomp_cont.continuousWithinAt.congr_of_eventuallyEq hev hval
    · have hev : ∀ᶠ z in nhds y, φ₀ z = ψ (z - (k : ℝ)) := by
        filter_upwards
          [Ioo_mem_nhds (by linarith : (k : ℝ) < y) (by linarith : y < (k : ℝ) + 1)] with z hz
        have hz_mem : z - (k : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨by linarith [hz.1], by linarith [hz.2]⟩
        rw [← hshift_int k z, hφ₀_Icc _ hz_mem]
      exact (hψ_cont.comp (continuous_id.sub continuous_const)).continuousAt.congr_of_eventuallyEq
        hev
  have heq_fn : periodicHat1D p i = fun x ↦ φ₀ (x - (i.1 : ℝ) * h) := funext heq_φ₀
  rw [heq_fn]
  exact hφ₀_cont.comp (continuous_id.sub continuous_const)

lemma periodicHat1D_cell_deriv {p : ℕ} (hp : 2 ≤ p) (i k : Fin p) :
    let h : ℝ := 1 / (p : ℝ)
    let c : ℝ := periodicHatDeriv1D p i (((k.1 : ℝ) * h + ((k.1 + 1 : ℕ) : ℝ) * h) / 2)
    (∀ x ∈ Set.Ioo ((k.1 : ℝ) * h) (((k.1 + 1 : ℕ) : ℝ) * h),
      HasDerivAt (periodicHat1D p i) c x) ∧
    (∀ x ∈ Set.Ioo ((k.1 : ℝ) * h) (((k.1 + 1 : ℕ) : ℝ) * h),
      periodicHatDeriv1D p i x = c) := by
  intro h c
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hh_pos : 0 < h := one_div_pos.mpr hp_pos
  have hh_le : h ≤ 1 - h := by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hmul : h * 2 ≤ h * (p : ℝ) := mul_le_mul_of_nonneg_left hp2 (le_of_lt hh_pos)
    have hone : h * (p : ℝ) = 1 := one_div_mul_cancel (ne_of_gt hp_pos)
    linarith
  have hk_le_p : (((k.1 + 1 : ℕ) : ℝ)) * h ≤ 1 := by
    dsimp [h]
    rw [mul_one_div, div_le_one hp_pos]
    exact_mod_cast k.2
  have hcell_formula (x : ℝ) (hx : x ∈ Set.Ioo ((k.1 : ℝ) * h) (((k.1 + 1 : ℕ) : ℝ) * h)) :
      (i.1 = k.1 ∧ periodicHat1D p i x = 1 - (x - (i.1 : ℝ) * h) / h ∧
        periodicHatDeriv1D p i x = -(1 / h)) ∨
      (i.1 = 0 ∧ k.1 + 1 = p ∧ periodicHat1D p i x = ((x - (i.1 : ℝ) * h) - (1 - h)) / h ∧
        periodicHatDeriv1D p i x = 1 / h) ∨
      (k.1 + 1 = i.1 ∧ periodicHat1D p i x = ((x - (i.1 : ℝ) * h + 1) - (1 - h)) / h ∧
        periodicHatDeriv1D p i x = 1 / h) ∨
      ((i.1 ≠ k.1 ∧ ¬(i.1 = 0 ∧ k.1 + 1 = p) ∧ k.1 + 1 ≠ i.1) ∧
        periodicHat1D p i x = 0 ∧ periodicHatDeriv1D p i x = 0) := by
    by_cases hik : i.1 ≤ k.1
    · have hd_lo : 0 < x - (i.1 : ℝ) * h := by
        have hi_le : (i.1 : ℝ) * h ≤ (k.1 : ℝ) * h := by gcongr
        linarith [hx.1]
      have hd_hi : x - (i.1 : ℝ) * h < 1 := by
        have hi0 : 0 ≤ (i.1 : ℝ) * h := by positivity
        linarith [hx.2, hk_le_p]
      have hfl : Int.floor (x - (i.1 : ℝ) * h) = 0 :=
        Int.floor_eq_zero_iff.mpr ⟨le_of_lt hd_lo, hd_hi⟩
      have hflR : ((Int.floor (x - (i.1 : ℝ) * h) : ℤ) : ℝ) = 0 := by exact_mod_cast hfl
      by_cases heq : i.1 = k.1
      · left
        have hd_lt_h : x - (i.1 : ℝ) * h < h := by
          rw [heq]
          push_cast at hx
          linarith [hx.2]
        refine ⟨heq, ?_, ?_⟩
        · simp only [periodicHat1D_def, h, hflR, sub_zero]
          split_ifs <;> linarith
        · simp only [periodicHatDeriv1D_def, h, hflR, sub_zero]
          split_ifs <;> linarith
      · have hik_lt : i.1 + 1 ≤ k.1 := by omega
        have hd_gt_h : h < x - (i.1 : ℝ) * h := by
          have hi1 : ((i.1 + 1 : ℕ) : ℝ) * h ≤ (k.1 : ℝ) * h := by gcongr
          push_cast at hi1
          linarith [hx.1]
        by_cases hwrap : i.1 = 0 ∧ k.1 + 1 = p
        · right; left
          have hd_gt_1h : 1 - h < x - (i.1 : ℝ) * h := by
            rcases hwrap with ⟨hi0, hkp⟩
            have hk_eq : (k.1 : ℝ) * h = 1 - h := by
              have h1 : ((k.1 + 1 : ℕ) : ℝ) * h = 1 := by
                rw [hkp]
                dsimp [h]
                exact mul_one_div_cancel (ne_of_gt hp_pos)
              push_cast at h1
              linarith
            simp only [hi0, Nat.cast_zero, zero_mul, sub_zero]
            linarith [hx.1, hk_eq]
          refine ⟨hwrap.1, hwrap.2, ?_, ?_⟩
          · simp only [periodicHat1D_def, h, hflR, sub_zero]
            split_ifs <;> linarith
          · simp only [periodicHatDeriv1D_def, h, hflR, sub_zero]
            split_ifs <;> linarith
        · right; right; right
          have hd_lt_1h : x - (i.1 : ℝ) * h < 1 - h := by
            by_cases hi0 : i.1 = 0
            · have hkp : k.1 + 2 ≤ p := by
                have hk_lt_p := k.2
                omega
              have h1 : (((k.1 + 2 : ℕ) : ℝ)) * h ≤ 1 := by
                dsimp [h]
                rw [mul_one_div, div_le_one hp_pos]
                exact_mod_cast hkp
              have hx2 := hx.2
              push_cast at h1 hx2
              simp only [hi0, Nat.cast_zero, zero_mul, sub_zero]
              linarith
            · have hi_ge1 : (1 : ℝ) ≤ (i.1 : ℝ) := by
                have : 1 ≤ i.1 := by omega
                exact_mod_cast this
              have hi_ge_h : h ≤ (i.1 : ℝ) * h := by nlinarith
              linarith [hx.2, hk_le_p]
          refine ⟨⟨heq, hwrap, by omega⟩, ?_, ?_⟩
          · simp only [periodicHat1D_def, h, hflR, sub_zero]
            split_ifs <;> linarith
          · simp only [periodicHatDeriv1D_def, h, hflR, sub_zero]
            split_ifs <;> linarith
    · have hki : k.1 + 1 ≤ i.1 := by omega
      have hi_le_1h : (i.1 : ℝ) * h ≤ 1 - h := by
        have hip : i.1 + 1 ≤ p := i.2
        have h1 : (((i.1 + 1 : ℕ) : ℝ)) * h ≤ 1 := by
          dsimp [h]
          rw [mul_one_div, div_le_one hp_pos]
          exact_mod_cast hip
        push_cast at h1
        linarith
      have hd_lo : -1 < x - (i.1 : ℝ) * h := by
        have hk0 : 0 ≤ (k.1 : ℝ) * h := by positivity
        linarith [hx.1]
      have hd_hi : x - (i.1 : ℝ) * h < 0 := by
        have hi_ge : (((k.1 + 1 : ℕ) : ℝ)) * h ≤ (i.1 : ℝ) * h := by gcongr
        linarith [hx.2]
      have hfl : Int.floor (x - (i.1 : ℝ) * h) = -1 :=
        Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
      have hflR : ((Int.floor (x - (i.1 : ℝ) * h) : ℤ) : ℝ) = -1 := by exact_mod_cast hfl
      by_cases hsucc : k.1 + 1 = i.1
      · right; right; left
        have hd_gt_1h : 1 - h < x - (i.1 : ℝ) * h + 1 := by
          have hi_eq : (i.1 : ℝ) * h = (k.1 : ℝ) * h + h := by
            rw [← hsucc]
            push_cast
            ring
          linarith [hx.1, hi_eq]
        refine ⟨hsucc, ?_, ?_⟩
        · simp only [periodicHat1D_def, h, hflR]
          have hsub : x - (i.1 : ℝ) * h - (-1 : ℝ) = x - (i.1 : ℝ) * h + 1 := by ring
          rw [hsub]
          dsimp [h] at *
          split_ifs <;> linarith
        · simp only [periodicHatDeriv1D_def, h, hflR]
          have hsub : x - (i.1 : ℝ) * h - (-1 : ℝ) = x - (i.1 : ℝ) * h + 1 := by ring
          rw [hsub]
          dsimp [h] at *
          split_ifs <;> linarith
      · right; right; right
        have hki2 : k.1 + 2 ≤ i.1 := by omega
        have hd_lt_1h : x - (i.1 : ℝ) * h + 1 < 1 - h := by
          have hi_ge : (((k.1 + 2 : ℕ) : ℝ)) * h ≤ (i.1 : ℝ) * h := by gcongr
          push_cast at hi_ge hx
          linarith [hx.2]
        have hd_gt_h : h < x - (i.1 : ℝ) * h + 1 := by
          have hk0 : 0 ≤ (k.1 : ℝ) * h := by positivity
          linarith [hx.1]
        have hsub : x - (i.1 : ℝ) * h - (-1 : ℝ) = x - (i.1 : ℝ) * h + 1 := by ring
        refine ⟨⟨by omega, by omega, hsucc⟩, ?_, ?_⟩
        · simp only [periodicHat1D_def, h, hflR, hsub]
          split_ifs <;> linarith
        · simp only [periodicHatDeriv1D_def, h, hflR, hsub]
          split_ifs <;> linarith
  have hmid :
      (((k.1 : ℝ) * h + ((k.1 + 1 : ℕ) : ℝ) * h) / 2) ∈
        Set.Ioo ((k.1 : ℝ) * h) (((k.1 + 1 : ℕ) : ℝ) * h) := by
    push_cast
    exact ⟨by linarith, by linarith⟩
  have hmid_case := hcell_formula _ hmid
  refine ⟨?_, ?_⟩
  · intro x hx
    rcases hcell_formula x hx with
      ⟨heq, _, _⟩ | ⟨hi0, hkp, _, _⟩ | ⟨hsucc, _, _⟩ | ⟨⟨hne1, hne2, hne3⟩, _, _⟩
    · have hc_val : c = -(1 / h) := by
        rcases hmid_case with
          ⟨_, _, hc⟩ | ⟨hi0', hkp', _, _⟩ | ⟨hsucc', _, _⟩ | ⟨⟨hne1', _, _⟩, _, _⟩
        · exact hc
        · omega
        · omega
        · omega
      rw [hc_val]
      have hev : periodicHat1D p i =ᶠ[nhds x] fun z ↦ 1 - (z - (i.1 : ℝ) * h) / h := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz
        rcases hcell_formula z hz with
          ⟨_, hfz, _⟩ | ⟨hi0', hkp', _, _⟩ | ⟨hsucc', _, _⟩ | ⟨⟨hne1', _, _⟩, _, _⟩
        · exact hfz
        · omega
        · omega
        · omega
      refine HasDerivAt.congr_of_eventuallyEq ?_ hev
      have hd1 : HasDerivAt (fun z ↦ z - (i.1 : ℝ) * h) 1 x :=
        (hasDerivAt_id x).sub_const ((i.1 : ℝ) * h)
      convert (HasDerivAt.div_const hd1 h).const_sub (1 : ℝ) using 1
    · have hc_val : c = 1 / h := by
        rcases hmid_case with
          ⟨heq', _, _⟩ | ⟨_, _, _, hc⟩ | ⟨hsucc', _, _⟩ | ⟨⟨_, hne2', _⟩, _, _⟩
        · omega
        · exact hc
        · omega
        · exact absurd ⟨hi0, hkp⟩ hne2'
      rw [hc_val]
      have hev : periodicHat1D p i =ᶠ[nhds x] fun z ↦ ((z - (i.1 : ℝ) * h) - (1 - h)) / h := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz
        rcases hcell_formula z hz with
          ⟨heq', _, _⟩ | ⟨_, _, hfz, _⟩ | ⟨hsucc', _, _⟩ | ⟨⟨_, hne2', _⟩, _, _⟩
        · omega
        · exact hfz
        · omega
        · exact absurd ⟨hi0, hkp⟩ hne2'
      refine HasDerivAt.congr_of_eventuallyEq ?_ hev
      have hd1 : HasDerivAt (fun z ↦ z - (i.1 : ℝ) * h - (1 - h)) 1 x :=
        ((hasDerivAt_id x).sub_const ((i.1 : ℝ) * h)).sub_const (1 - h)
      convert HasDerivAt.div_const hd1 h using 1
    · have hc_val : c = 1 / h := by
        rcases hmid_case with
          ⟨heq', _, _⟩ | ⟨hi0', hkp', _, _⟩ | ⟨_, _, hc⟩ | ⟨⟨_, _, hne3'⟩, _, _⟩
        · omega
        · omega
        · exact hc
        · omega
      rw [hc_val]
      have hev : periodicHat1D p i =ᶠ[nhds x] fun z ↦ ((z - (i.1 : ℝ) * h + 1) - (1 - h)) / h := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz
        rcases hcell_formula z hz with
          ⟨heq', _, _⟩ | ⟨hi0', hkp', _, _⟩ | ⟨_, hfz, _⟩ | ⟨⟨_, _, hne3'⟩, _, _⟩
        · omega
        · omega
        · exact hfz
        · omega
      refine HasDerivAt.congr_of_eventuallyEq ?_ hev
      have hd1 : HasDerivAt (fun z ↦ z - (i.1 : ℝ) * h + 1 - (1 - h)) 1 x :=
        (((hasDerivAt_id x).sub_const ((i.1 : ℝ) * h)).add_const 1).sub_const (1 - h)
      convert HasDerivAt.div_const hd1 h using 1
    · have hc_val : c = 0 := by
        rcases hmid_case with
          ⟨heq', _, _⟩ | ⟨hi0', hkp', _, _⟩ | ⟨hsucc', _, _⟩ | ⟨_, _, hc⟩
        · omega
        · exact absurd ⟨hi0', hkp'⟩ hne2
        · omega
        · exact hc
      rw [hc_val]
      have hev : periodicHat1D p i =ᶠ[nhds x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz
        rcases hcell_formula z hz with
          ⟨heq', _, _⟩ | ⟨hi0', hkp', _, _⟩ | ⟨hsucc', _, _⟩ | ⟨_, hfz, _⟩
        · omega
        · exact absurd ⟨hi0', hkp'⟩ hne2
        · omega
        · exact hfz
      exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  · intro x hx
    rcases hcell_formula x hx with
      ⟨heq, _, hdx⟩ | ⟨hi0, hkp, _, hdx⟩ | ⟨hsucc, _, hdx⟩ | ⟨⟨hne1, hne2, hne3⟩, _, hdx⟩
    · rcases hmid_case with
        ⟨_, _, hc⟩ | ⟨hi0', hkp', _, _⟩ | ⟨hsucc', _, _⟩ | ⟨⟨hne1', _, _⟩, _, _⟩
      · exact hdx.trans hc.symm
      · omega
      · omega
      · omega
    · rcases hmid_case with
        ⟨heq', _, _⟩ | ⟨_, _, _, hc⟩ | ⟨hsucc', _, _⟩ | ⟨⟨_, hne2', _⟩, _, _⟩
      · omega
      · exact hdx.trans hc.symm
      · omega
      · exact absurd ⟨hi0, hkp⟩ hne2'
    · rcases hmid_case with
        ⟨heq', _, _⟩ | ⟨hi0', hkp', _, _⟩ | ⟨_, _, hc⟩ | ⟨⟨_, _, hne3'⟩, _, _⟩
      · omega
      · omega
      · exact hdx.trans hc.symm
      · omega
    · rcases hmid_case with
        ⟨heq', _, _⟩ | ⟨hi0', hkp', _, _⟩ | ⟨hsucc', _, _⟩ | ⟨_, _, hc⟩
      · omega
      · exact absurd ⟨hi0', hkp'⟩ hne2
      · omega
      · exact hdx.trans hc.symm

lemma intervalIntegrable_periodicHatDeriv1D {p : ℕ} (hp : 2 ≤ p) (i : Fin p) :
    IntervalIntegrable (periodicHatDeriv1D p i) MeasureTheory.volume 0 1 := by
  let h : ℝ := 1 / (p : ℝ)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hp_mul_h : (p : ℝ) * h = 1 := mul_one_div_cancel (ne_of_gt hp_pos)
  rw [← hp_mul_h]
  refine intervalIntegrable_nat_cells (periodicHatDeriv1D p i) h p fun k hk ↦ ?_
  set a : ℝ := (k : ℝ) * h
  set b : ℝ := ((k + 1 : ℕ) : ℝ) * h
  set c : ℝ := periodicHatDeriv1D p i ((a + b) / 2)
  have hab : a ≤ b := by dsimp [a, b, h]; gcongr; omega
  have hae_eq : ∀ᵐ x, x ∈ Set.uIoc a b → periodicHatDeriv1D p i x = c := by
    rcases periodicHat1D_cell_deriv hp i ⟨k, hk⟩ with ⟨_, hconst⟩
    filter_upwards [MeasureTheory.compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton b)] with
      x hxb hx
    rw [Set.uIoc_of_le hab] at hx
    exact hconst x ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩
  exact intervalIntegrable_const.congr_ae
    ((MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr
      (hae_eq.mono fun _ hx hmem ↦ (hx hmem).symm))

lemma intervalIntegrable_periodicHatDeriv1D_mul {p : ℕ} (hp : 2 ≤ p)
    (i i' : Fin p) :
    IntervalIntegrable (fun x ↦ periodicHatDeriv1D p i x * periodicHatDeriv1D p i' x)
      MeasureTheory.volume 0 1 := by
  let h : ℝ := 1 / (p : ℝ)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hp_mul_h : (p : ℝ) * h = 1 := mul_one_div_cancel (ne_of_gt hp_pos)
  rw [← hp_mul_h]
  refine intervalIntegrable_nat_cells
    (fun x ↦ periodicHatDeriv1D p i x * periodicHatDeriv1D p i' x) h p fun k hk ↦ ?_
  set a : ℝ := (k : ℝ) * h
  set b : ℝ := ((k + 1 : ℕ) : ℝ) * h
  set c : ℝ := periodicHatDeriv1D p i ((a + b) / 2) * periodicHatDeriv1D p i' ((a + b) / 2)
  have hab : a ≤ b := by dsimp [a, b, h]; gcongr; omega
  have hae_eq :
      ∀ᵐ x, x ∈ Set.uIoc a b → periodicHatDeriv1D p i x * periodicHatDeriv1D p i' x = c := by
    rcases periodicHat1D_cell_deriv hp i ⟨k, hk⟩ with ⟨_, hc1⟩
    rcases periodicHat1D_cell_deriv hp i' ⟨k, hk⟩ with ⟨_, hc2⟩
    filter_upwards [MeasureTheory.compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton b)] with
      x hxb hx
    rw [Set.uIoc_of_le hab] at hx
    have hx_oo : x ∈ Set.Ioo a b := ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩
    rw [hc1 x hx_oo, hc2 x hx_oo]
  exact intervalIntegrable_const.congr_ae
    ((MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr
      (hae_eq.mono fun _ hx hmem ↦ (hx hmem).symm))

lemma integral_periodicHatDeriv1D_eq_zero {p : ℕ} (hp : 2 ≤ p) (i : Fin p) :
    (∫ x in (0 : ℝ)..1, periodicHatDeriv1D p i x) = 0 := by
  let h : ℝ := 1 / (p : ℝ)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hcell (k : ℕ) (hk : k < p) :
      (∫ x in ((k : ℝ) * h)..(((k + 1 : ℕ) : ℝ) * h), periodicHatDeriv1D p i x) =
        periodicHat1D p i (((k + 1 : ℕ) : ℝ) * h) - periodicHat1D p i ((k : ℝ) * h) := by
    rcases periodicHat1D_cell_deriv hp i ⟨k, hk⟩ with ⟨hderiv, hconst⟩
    set a : ℝ := (k : ℝ) * h
    set b : ℝ := ((k + 1 : ℕ) : ℝ) * h
    set c : ℝ := periodicHatDeriv1D p i ((a + b) / 2)
    have hab : a ≤ b := by dsimp [a, b, h]; gcongr; omega
    have hab_lt : a < b := by dsimp [a, b, h]; gcongr; omega
    have hconst_int : (∫ _ in a..b, c) = periodicHat1D p i b - periodicHat1D p i a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
        hab_lt
        (fun x hx ↦ hderiv x hx)
        intervalIntegrable_const
        (periodicHat1D_continuous hp i).continuousAt.continuousWithinAt
        (periodicHat1D_continuous hp i).continuousAt.continuousWithinAt
    have hae_eq : ∀ᵐ x, x ∈ Set.uIoc a b → periodicHatDeriv1D p i x = c := by
      filter_upwards [MeasureTheory.compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton b)] with
        x hxb hx
      rw [Set.uIoc_of_le hab] at hx
      exact hconst x ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩
    rw [intervalIntegral.integral_congr_ae hae_eq, hconst_int]
  have hsum_cells :
      (∑ k ∈ Finset.range p,
        ∫ x in ((k : ℝ) * h)..(((k + 1 : ℕ) : ℝ) * h), periodicHatDeriv1D p i x) =
      ∫ x in ((0 : ℕ) : ℝ) * h..((p : ℕ) : ℝ) * h, periodicHatDeriv1D p i x := by
    refine intervalIntegral.sum_integral_adjacent_intervals fun k hk ↦ ?_
    set a : ℝ := (k : ℝ) * h
    set b : ℝ := ((k + 1 : ℕ) : ℝ) * h
    set c : ℝ := periodicHatDeriv1D p i ((a + b) / 2)
    have hab : a ≤ b := by dsimp [a, b, h]; gcongr; omega
    have hae_eq : ∀ᵐ x, x ∈ Set.uIoc a b → periodicHatDeriv1D p i x = c := by
      rcases periodicHat1D_cell_deriv hp i ⟨k, hk⟩ with ⟨_, hconst⟩
      filter_upwards [MeasureTheory.compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton b)] with
        x hxb hx
      rw [Set.uIoc_of_le hab] at hx
      exact hconst x ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩
    exact intervalIntegrable_const.congr_ae
      ((MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr
        (hae_eq.mono fun _ hx hmem ↦ (hx hmem).symm))
  have htelescope :
      (∑ k ∈ Finset.range p,
        (periodicHat1D p i (((k + 1 : ℕ) : ℝ) * h) - periodicHat1D p i ((k : ℝ) * h))) =
      periodicHat1D p i ((p : ℝ) * h) - periodicHat1D p i ((0 : ℕ) * h) :=
    Finset.sum_range_sub (fun k ↦ periodicHat1D p i ((k : ℝ) * h)) p
  have hp_mul_h : (p : ℝ) * h = 1 := mul_one_div_cancel (ne_of_gt hp_pos)
  calc
    (∫ x in (0 : ℝ)..1, periodicHatDeriv1D p i x)
      = ∫ x in ((0 : ℕ) : ℝ) * h..((p : ℕ) : ℝ) * h, periodicHatDeriv1D p i x := by
        simp [hp_mul_h]
    _ = ∑ k ∈ Finset.range p,
          ∫ x in ((k : ℝ) * h)..(((k + 1 : ℕ) : ℝ) * h), periodicHatDeriv1D p i x :=
        hsum_cells.symm
    _ = ∑ k ∈ Finset.range p,
          (periodicHat1D p i (((k + 1 : ℕ) : ℝ) * h) - periodicHat1D p i ((k : ℝ) * h)) :=
        Finset.sum_congr rfl fun k hk ↦ hcell k (Finset.mem_range.mp hk)
    _ = periodicHat1D p i ((p : ℝ) * h) - periodicHat1D p i ((0 : ℕ) * h) := htelescope
    _ = periodicHat1D p i 1 - periodicHat1D p i 0 := by simp [hp_mul_h]
    _ = 0 := sub_eq_zero.mpr (periodicHat1D_unit_endpoints i)

lemma integral_q1_deriv_mul_self_eq_zero {p : ℕ} (hp : 2 ≤ p)
    (w : Fin p → ℝ) :
    (∫ x in (0 : ℝ)..1,
      (∑ i : Fin p, w i * periodicHatDeriv1D p i x) *
        (∑ j : Fin p, w j * periodicHat1D p j x)) = 0 := by
  let h : ℝ := 1 / (p : ℝ)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  let f : ℝ → ℝ := fun x ↦ ∑ i : Fin p, w i * periodicHat1D p i x
  let df : ℝ → ℝ := fun x ↦ ∑ i : Fin p, w i * periodicHatDeriv1D p i x
  have hf_cont : Continuous f :=
    continuous_finset_sum Finset.univ (fun i x ↦ w i * periodicHat1D p i x) fun i _ ↦
      (continuous_const (y := w i)).mul (periodicHat1D_continuous hp i)
  have hcell (k : ℕ) (hk : k < p) :
      (∫ x in ((k : ℝ) * h)..(((k + 1 : ℕ) : ℝ) * h), 2 * (df x * f x)) =
        (f (((k + 1 : ℕ) : ℝ) * h)) ^ 2 - (f ((k : ℝ) * h)) ^ 2 := by
    set a : ℝ := (k : ℝ) * h
    set b : ℝ := ((k + 1 : ℕ) : ℝ) * h
    let c : ℝ := ∑ i : Fin p, w i * periodicHatDeriv1D p i ((a + b) / 2)
    have hab : a ≤ b := by dsimp [a, b, h]; gcongr; omega
    have hab_lt : a < b := by dsimp [a, b, h]; gcongr; omega
    have hderiv_cell : ∀ x ∈ Set.Ioo a b, HasDerivAt (fun z ↦ (f z) ^ 2) (2 * (c * f x)) x := by
      intro x hx
      have hfd : HasDerivAt f c x := by
        dsimp [f, c]
        refine HasDerivAt.fun_sum fun i _ ↦ ?_
        rcases periodicHat1D_cell_deriv hp i ⟨k, hk⟩ with ⟨hdi, _⟩
        exact HasDerivAt.const_mul (w i) (hdi x hx)
      convert HasDerivAt.mul hfd hfd using 1
      · ext z
        simp [sq]
      · ring
    have hae_eq : ∀ᵐ x, x ∈ Set.uIoc a b → 2 * (df x * f x) = 2 * (c * f x) := by
      filter_upwards [MeasureTheory.compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton b)] with
        x hxb hx
      rw [Set.uIoc_of_le hab] at hx
      have hx_oo : x ∈ Set.Ioo a b := ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩
      have hdf_eq : df x = c := by
        dsimp [df, c]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rcases periodicHat1D_cell_deriv hp i ⟨k, hk⟩ with ⟨_, hci⟩
        rw [hci x hx_oo]
      rw [hdf_eq]
    have hint_c : IntervalIntegrable (fun x ↦ 2 * (c * f x)) MeasureTheory.volume a b :=
      (continuous_const.mul (continuous_const.mul hf_cont)).intervalIntegrable a b
    have hftc : (∫ x in a..b, 2 * (c * f x)) = (f b) ^ 2 - (f a) ^ 2 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
        hab_lt
        hderiv_cell
        hint_c
        (hf_cont.pow 2).continuousAt.continuousWithinAt
        (hf_cont.pow 2).continuousAt.continuousWithinAt
    rw [intervalIntegral.integral_congr_ae hae_eq, hftc]
  have hsum_cells :
      (∑ k ∈ Finset.range p,
        ∫ x in ((k : ℝ) * h)..(((k + 1 : ℕ) : ℝ) * h), 2 * (df x * f x)) =
      ∫ x in ((0 : ℕ) : ℝ) * h..((p : ℕ) : ℝ) * h, 2 * (df x * f x) := by
    refine intervalIntegral.sum_integral_adjacent_intervals fun k hk ↦ ?_
    set a : ℝ := (k : ℝ) * h
    set b : ℝ := ((k + 1 : ℕ) : ℝ) * h
    let c : ℝ := ∑ i : Fin p, w i * periodicHatDeriv1D p i ((a + b) / 2)
    have hab : a ≤ b := by dsimp [a, b, h]; gcongr; omega
    have hae_eq : ∀ᵐ x, x ∈ Set.uIoc a b → 2 * (df x * f x) = 2 * (c * f x) := by
      filter_upwards [MeasureTheory.compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton b)] with
        x hxb hx
      rw [Set.uIoc_of_le hab] at hx
      have hx_oo : x ∈ Set.Ioo a b := ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩
      have hdf_eq : df x = c := by
        dsimp [df, c]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rcases periodicHat1D_cell_deriv hp i ⟨k, hk⟩ with ⟨_, hci⟩
        rw [hci x hx_oo]
      rw [hdf_eq]
    have hint_c : IntervalIntegrable (fun x ↦ 2 * (c * f x)) MeasureTheory.volume a b :=
      (continuous_const.mul (continuous_const.mul hf_cont)).intervalIntegrable a b
    exact hint_c.congr_ae
      ((MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr
        (hae_eq.mono fun _ hx hmem ↦ (hx hmem).symm))
  have htelescope :
      (∑ k ∈ Finset.range p,
        ((f (((k + 1 : ℕ) : ℝ) * h)) ^ 2 - (f ((k : ℝ) * h)) ^ 2)) =
      (f ((p : ℝ) * h)) ^ 2 - (f ((0 : ℕ) * h)) ^ 2 :=
    Finset.sum_range_sub (fun k ↦ (f ((k : ℝ) * h)) ^ 2) p
  have hp_mul_h : (p : ℝ) * h = 1 := mul_one_div_cancel (ne_of_gt hp_pos)
  have hf10 : f 1 = f 0 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [periodicHat1D_unit_endpoints i]
  have htwo_zero : (∫ x in (0 : ℝ)..1, 2 * (df x * f x)) = 0 := by
    calc
      (∫ x in (0 : ℝ)..1, 2 * (df x * f x))
        = ∫ x in ((0 : ℕ) : ℝ) * h..((p : ℕ) : ℝ) * h, 2 * (df x * f x) := by simp [hp_mul_h]
      _ = ∑ k ∈ Finset.range p,
            ∫ x in ((k : ℝ) * h)..(((k + 1 : ℕ) : ℝ) * h), 2 * (df x * f x) := hsum_cells.symm
      _ = ∑ k ∈ Finset.range p,
            ((f (((k + 1 : ℕ) : ℝ) * h)) ^ 2 - (f ((k : ℝ) * h)) ^ 2) :=
          Finset.sum_congr rfl fun k hk ↦ hcell k (Finset.mem_range.mp hk)
      _ = (f ((p : ℝ) * h)) ^ 2 - (f ((0 : ℕ) * h)) ^ 2 := htelescope
      _ = (f 1) ^ 2 - (f 0) ^ 2 := by simp [hp_mul_h]
      _ = 0 := by rw [hf10, sub_self]
  rw [intervalIntegral.integral_const_mul] at htwo_zero
  dsimp [df, f] at htwo_zero
  exact (mul_eq_zero.mp htwo_zero).resolve_left (by norm_num)

lemma periodicHat1D_node_eq {p : ℕ} (hp : 2 ≤ p) (i j : Fin p) :
    periodicHat1D p i ((j.1 : ℝ) * (1 / (p : ℝ))) = if i = j then 1 else 0 := by
  let h : ℝ := 1 / (p : ℝ)
  have hh_pos : 0 < h := one_div_pos.mpr (by positivity)
  have hh_le_1h : h ≤ 1 - h := by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hone : h * (p : ℝ) = 1 := one_div_mul_cancel (by positivity); nlinarith
  have hp1_eq : ((p - 1 : ℕ) : ℝ) * h = 1 - h := by
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    have hone : (p : ℝ) * h = 1 := mul_one_div_cancel (by positivity); linarith
  simp only [periodicHat1D_def]
  by_cases hij : i = j
  · subst hij; simp only [sub_self, Int.floor_zero, Int.cast_zero, zero_div, ↓reduceIte, sub_zero]
    exact ite_eq_left_iff.mpr fun h_not ↦ absurd (le_of_lt hh_pos) h_not
  · rw [ite_eq_right_iff.mpr fun h_eq ↦ absurd h_eq hij]
    have hbnd :
        h ≤ ((j.1 : ℝ) * h - (i.1 : ℝ) * h) - Int.floor ((j.1 : ℝ) * h - (i.1 : ℝ) * h) ∧
        ((j.1 : ℝ) * h - (i.1 : ℝ) * h) - Int.floor ((j.1 : ℝ) * h - (i.1 : ℝ) * h) ≤ 1 - h := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · have h1 : (1 : ℝ) ≤ ((j.1 - i.1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
        have h2 : ((j.1 - i.1 : ℕ) : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
        have hd : (j.1 : ℝ) * h - (i.1 : ℝ) * h = ((j.1 - i.1 : ℕ) : ℝ) * h := by
          rw [Nat.cast_sub (le_of_lt hlt)]; ring
        rw [Int.floor_eq_zero_iff.mpr ⟨by rw [hd]; positivity, by rw [hd]; nlinarith⟩,
          Int.cast_zero, sub_zero, hd]; exact ⟨by nlinarith, by nlinarith⟩
      · have h1 : (1 : ℝ) ≤ ((i.1 - j.1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
        have h2 : ((i.1 - j.1 : ℕ) : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
        have hd : (j.1 : ℝ) * h - (i.1 : ℝ) * h = -(((i.1 - j.1 : ℕ) : ℝ) * h) := by
          rw [Nat.cast_sub (le_of_lt hgt)]; ring
        have hfl : Int.floor ((j.1 : ℝ) * h - (i.1 : ℝ) * h) = -1 :=
          Int.floor_eq_iff.mpr ⟨by push_cast; rw [hd]; nlinarith, by push_cast; rw [hd]; nlinarith⟩
        rw [hfl, Int.cast_neg, Int.cast_one, sub_neg_eq_add, hd]; exact ⟨by nlinarith, by nlinarith⟩
    split_ifs with c1 c2
    · rw [le_antisymm c1 hbnd.1, div_self (ne_of_gt hh_pos), sub_self]
    · rw [le_antisymm hbnd.2 c2, sub_self, zero_div]
    · rfl

lemma periodicQ1Eval_node_eq {p : ℕ} (hp : 2 ≤ p)
    (U : Matrix (Fin p) (Fin p) ℝ) (i j : Fin p) :
    periodicQ1Eval U ((i.1 : ℝ) * (1 / (p : ℝ))) ((j.1 : ℝ) * (1 / (p : ℝ))) = U i j := by
  simp only [periodicQ1Eval_def, periodicHat1D_node_eq hp, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

end Papers.arxiv_2305_00723
