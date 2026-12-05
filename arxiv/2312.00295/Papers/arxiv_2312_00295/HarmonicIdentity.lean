/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shekhar Suman, "On irrationality of Euler's
   constant and related asymptotic formulas", arXiv:2312.00295 (v1),
   https://arxiv.org/abs/2312.00295. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Papers.arxiv_2312_00295.Defs

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Papers.arxiv_2312_00295.BetaIntegral
import Papers.arxiv_2312_00295.PartialFractions

/-!
# Harmonic-Binomial Formula and Sondow's Identity for `arXiv:2312.00295v1`

This module proves Lemma 3 (Equations `(26)`–`(37)`) and Sondow's exact identity `(4)`
expressing `I_n` in terms of Euler's constant `γ`, `L_n`, and `A_n` in Shekhar Suman,
*On irrationality of Euler's constant and related asymptotic formulas* (`arXiv:2312.00295v1`).

## Main declarations

* `Papers.arxiv_2312_00295.sondowIntegral_eq_centralBinom_mul_gamma_sub`: Lemma 3 (Equation
  `(26)`), expressing `I_n` as
  `\binom{2n}{n} γ - ∑_{j=0}^n \binom{n}{j}^2 (2 (H_{n-j} - H_j) log ((n + j)!) + H_{n+j})`.
* `Papers.arxiv_2312_00295.sondowIntegral_eq_centralBinom_mul_gamma_add_sub`: Sondow's identity
  `(4)`, `I_n = \binom{2n}{n} γ + L_n - A_n` for `1 ≤ n`.

## Source correspondence

* `main.tex` lines 49–50 (Section 1, equation `(4)`).
* `main.tex` lines 121–160 (Section 2, Lemma 3, equations
  `(26)`–`(37)`).

## Formalization Notes

None for the results formalized in this module.
-/

public section

open scoped BigOperators Nat Topology

open Filter MeasureTheory Set

namespace Papers.arxiv_2312_00295

private lemma integrableOn_finset_sum_Ioi {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, IntegrableOn (f i) (Ioi (0 : ℝ))) :
    IntegrableOn (fun t ↦ ∑ i ∈ s, f i t) (Ioi (0 : ℝ)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_Ioi {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, IntegrableOn (f i) (Ioi (0 : ℝ))) :
    ∫ t in Ioi (0 : ℝ), ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in Ioi (0 : ℝ), f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrableOn_finset_sum_Ioi s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma tendsto_finset_sum_atTop {ι : Type*} (s : Finset ι)
    (f : ι → ℕ → ℝ) (L : ι → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds (L i))) :
    Tendsto (fun r : ℕ ↦ ∑ i ∈ s, f i r) atTop (nhds (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma sum_choose_sq_harmonic_sub_symm (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1),
      (n.choose j : ℝ) ^ 2 * ((harmonic j : ℝ) - (harmonic (n - j) : ℝ)) = 0 := by
  let g : ℕ → ℝ := fun j ↦
    (n.choose j : ℝ) ^ 2 * ((harmonic j : ℝ) - (harmonic (n - j) : ℝ))
  change ∑ j ∈ Finset.range (n + 1), g j = 0
  have hreflect : ∑ j ∈ Finset.range (n + 1), g (n - j) = ∑ j ∈ Finset.range (n + 1), g j :=
    Finset.sum_range_reflect g (n + 1)
  have hneg : ∀ j ∈ Finset.range (n + 1), g (n - j) = -g j := by
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [g, Nat.sub_sub_self hjn, Nat.choose_symm hjn]
    ring
  have hsum_neg : ∑ j ∈ Finset.range (n + 1), g (n - j) = -∑ j ∈ Finset.range (n + 1), g j := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl hneg
  linarith

private lemma realBeta_sq_eq_sum (n k : ℕ) {t : ℝ} (ht : 0 < t) :
    (realBeta (t + (n : ℝ) + ((k + 1 : ℕ) : ℝ)) (n + 1)) ^ 2 =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) ^ 2 *
          (2 * ((harmonic j : ℝ) - (harmonic (n - j) : ℝ)) /
              (t + ((n + j + k + 1 : ℕ) : ℝ)) +
            1 / (t + ((n + j + k + 1 : ℕ) : ℝ)) ^ 2) := by
  have hu : 0 < t + (n : ℝ) + ((k + 1 : ℕ) : ℝ) := by positivity
  rw [realBeta_nat_add_one_right hu n, div_pow, ← mul_one_div ((n ! : ℝ) ^ 2)]
  have hne : ∀ j ∈ Finset.range (n + 1), (t + (n : ℝ) + ((k + 1 : ℕ) : ℝ)) + (j : ℝ) ≠ 0 := by
    intro j _
    positivity
  rw [inv_prod_sq_eq_partial_fractions (K := ℝ) n hne, mul_add, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hchoose : (n.choose j : ℝ) * ((j ! * (n - j)!) : ℝ) = (n ! : ℝ) := by
    have hnat : n.choose j * (j ! * (n - j)!) = n ! := by
      simpa [mul_assoc] using Nat.choose_mul_factorial_mul_factorial hjn
    exact_mod_cast hnat
  have hfact_ne : ((j ! * (n - j)!) : ℝ) ≠ 0 := by positivity
  have hshift : (t + (n : ℝ) + ((k + 1 : ℕ) : ℝ)) + (j : ℝ) =
      t + ((n + j + k + 1 : ℕ) : ℝ) := by
    simp only [Nat.cast_add, Nat.cast_one]
    ring
  rw [partialFractionA_def, partialFractionB_def]
  push_cast at hshift ⊢
  rw [← hchoose, hshift]
  field_simp [hfact_ne]

private lemma integrableOn_Ioi_add_one_inv_sq :
    IntegrableOn (fun t : ℝ ↦ (t + 1)⁻¹ ^ 2) (Ioi (0 : ℝ)) := by
  have hint : IntegrableOn (fun x : ℝ ↦ x ^ (-2 : ℝ)) (Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  have hshift : IntegrableOn (fun t : ℝ ↦ (t + 1) ^ (-2 : ℝ)) (Ioi (0 : ℝ)) := by
    rw [← integrable_indicator_iff measurableSet_Ioi] at hint ⊢
    have hind : (Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ (t + 1) ^ (-2 : ℝ)) =
        fun t ↦ (Ioi (1 : ℝ)).indicator (fun x : ℝ ↦ x ^ (-2 : ℝ)) (t + 1) := by
      ext t
      simp only [indicator, mem_Ioi]
      split_ifs with h1 h2 h2 <;> [rfl; linarith; linarith; rfl]
    rw [hind]
    exact hint.comp_add_right 1
  refine hshift.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  dsimp only
  have hpos : 0 < t + 1 := add_pos ht zero_lt_one
  rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hpos.le, Real.rpow_two, inv_pow]

private lemma integrableOn_partialFraction_term (c : ℝ) {m : ℝ} (hm : 1 ≤ m) :
    IntegrableOn (fun t : ℝ ↦ c * ((t + m)⁻¹ - (t + 1)⁻¹) + (t + m)⁻¹ ^ 2) (Ioi (0 : ℝ)) := by
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ c * ((t + m)⁻¹ - (t + 1)⁻¹) + (t + m)⁻¹ ^ 2)
      (volume.restrict (Ioi (0 : ℝ))) := by
    refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
    have ht0 : 0 < t := ht
    have htm : t + m ≠ 0 := by linarith
    have ht1 : t + 1 ≠ 0 := by linarith
    refine ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.add ?_ ?_
    · refine continuousAt_const.mul (ContinuousAt.sub ?_ ?_)
      · exact (continuousAt_id.add continuousAt_const).inv₀ htm
      · exact (continuousAt_id.add continuousAt_const).inv₀ ht1
    · exact ((continuousAt_id.add continuousAt_const).inv₀ htm).pow 2
  refine (integrableOn_Ioi_add_one_inv_sq.const_mul (|c| * |1 - m| + 1)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := ht
  have ht1 : 0 < t + 1 := by linarith
  have htm : 0 < t + m := by linarith
  have hdiff : (t + m)⁻¹ - (t + 1)⁻¹ = (1 - m) * ((t + m)⁻¹ * (t + 1)⁻¹) := by
    field_simp [htm.ne', ht1.ne']
    ring
  have hinv_le : (t + m)⁻¹ ≤ (t + 1)⁻¹ := inv_anti₀ ht1 (by linarith)
  have h1 : ‖c * ((t + m)⁻¹ - (t + 1)⁻¹)‖ ≤ |c| * |1 - m| * (t + 1)⁻¹ ^ 2 := by
    rw [hdiff, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_pos (inv_pos.mpr htm), abs_of_pos (inv_pos.mpr ht1), sq]
    have hprod : (t + m)⁻¹ * (t + 1)⁻¹ ≤ (t + 1)⁻¹ * (t + 1)⁻¹ :=
      mul_le_mul_of_nonneg_right hinv_le (inv_nonneg.mpr ht1.le)
    calc
      |c| * (|1 - m| * ((t + m)⁻¹ * (t + 1)⁻¹))
          = |c| * |1 - m| * ((t + m)⁻¹ * (t + 1)⁻¹) := by ring
      _ ≤ |c| * |1 - m| * ((t + 1)⁻¹ * (t + 1)⁻¹) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
  have h2 : ‖(t + m)⁻¹ ^ 2‖ ≤ (t + 1)⁻¹ ^ 2 := by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (inv_nonneg.mpr htm.le) hinv_le 2
  calc
    ‖c * ((t + m)⁻¹ - (t + 1)⁻¹) + (t + m)⁻¹ ^ 2‖
        ≤ ‖c * ((t + m)⁻¹ - (t + 1)⁻¹)‖ + ‖(t + m)⁻¹ ^ 2‖ := norm_add_le _ _
    _ ≤ |c| * |1 - m| * (t + 1)⁻¹ ^ 2 + (t + 1)⁻¹ ^ 2 := add_le_add h1 h2
    _ = (|c| * |1 - m| + 1) * (t + 1)⁻¹ ^ 2 := by ring

private lemma integral_partialFraction_term (c : ℝ) {m : ℝ} (hm : 1 ≤ m) :
    ∫ t in Ioi (0 : ℝ), (c * ((t + m)⁻¹ - (t + 1)⁻¹) + (t + m)⁻¹ ^ 2) =
      (-c) * Real.log m + 1 / m := by
  let F : ℝ → ℝ := fun t ↦ c * Real.log ((t + m) / (t + 1)) - (t + m)⁻¹
  have hderiv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt F (c * ((t + m)⁻¹ - (t + 1)⁻¹) + (t + m)⁻¹ ^ 2) t := by
    intro t ht
    have ht0 : 0 ≤ t := ht
    have ht1 : 0 < t + 1 := by linarith
    have htm : 0 < t + m := by linarith
    have hlog : HasDerivAt (fun s : ℝ ↦ Real.log ((s + m) / (s + 1)))
        ((t + m)⁻¹ - (t + 1)⁻¹) t := by
      have hsub : ∀ s ∈ Ioi (-1 : ℝ),
          Real.log ((s + m) / (s + 1)) = Real.log (s + m) - Real.log (s + 1) := by
        intro s hs
        have hs1 : 0 < s + 1 := by linarith [mem_Ioi.mp hs]
        have hsm : 0 < s + m := by linarith
        exact Real.log_div hsm.ne' hs1.ne'
      have hev : (fun s : ℝ ↦ Real.log ((s + m) / (s + 1))) =ᶠ[nhds t]
          (fun s : ℝ ↦ Real.log (s + m) - Real.log (s + 1)) :=
        Filter.eventuallyEq_of_mem (Ioi_mem_nhds (by linarith : (-1 : ℝ) < t)) hsub
      refine HasDerivAt.congr_of_eventuallyEq ?_ hev
      have hd1 : HasDerivAt (fun s : ℝ ↦ Real.log (s + m)) (t + m)⁻¹ t := by
        simpa using ((hasDerivAt_id t).add_const m).log htm.ne'
      have hd2 : HasDerivAt (fun s : ℝ ↦ Real.log (s + 1)) (t + 1)⁻¹ t := by
        simpa using ((hasDerivAt_id t).add_const (1 : ℝ)).log ht1.ne'
      exact hd1.sub hd2
    have hinv : HasDerivAt (fun s : ℝ ↦ (s + m)⁻¹) (-((t + m)⁻¹ ^ 2)) t := by
      refine (((hasDerivAt_id t).add_const m).inv htm.ne').congr_deriv ?_
      field_simp [htm.ne']
      simp only [id_eq]
    exact ((hlog.const_mul c).sub hinv).congr_deriv (by ring)
  have htend : Tendsto F atTop (nhds 0) := by
    have hrat : Tendsto (fun t : ℝ ↦ (t + m) / (t + 1)) atTop (nhds 1) := by
      have hrew : ∀ t ∈ Ioi (0 : ℝ), 1 + (m - 1) * (t + 1)⁻¹ = (t + m) / (t + 1) := by
        intro t ht
        have ht1 : t + 1 ≠ 0 := by linarith [mem_Ioi.mp ht]
        field_simp [ht1]
        ring
      have h1 : Tendsto (fun t : ℝ ↦ t + 1) atTop atTop :=
        tendsto_atTop_add_const_right atTop 1 tendsto_id
      have h2 : Tendsto (fun t : ℝ ↦ 1 + (m - 1) * (t + 1)⁻¹) atTop (nhds 1) := by
        simpa using tendsto_const_nhds.add
          (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp h1))
      exact h2.congr' (Filter.eventuallyEq_of_mem (Ioi_mem_atTop 0) hrew)
    have hlog_tend : Tendsto (fun t : ℝ ↦ Real.log ((t + m) / (t + 1))) atTop (nhds 0) := by
      simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp hrat
    have hinv_tend : Tendsto (fun t : ℝ ↦ (t + m)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop m tendsto_id)
    simpa [F] using (tendsto_const_nhds.mul hlog_tend).sub hinv_tend
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_partialFraction_term c hm) htend]
  simp only [F, zero_add, div_one, zero_sub, neg_sub, one_div]
  ring

private lemma integral_realBeta_sq_eq_sum (n k : ℕ) :
    ∫ t in Ioi (0 : ℝ), (realBeta (t + (n : ℝ) + ((k + 1 : ℕ) : ℝ)) (n + 1)) ^ 2 =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) ^ 2 *
          (2 * ((harmonic (n - j) : ℝ) - (harmonic j : ℝ)) *
              Real.log ((n + j + k + 1 : ℕ) : ℝ) +
            1 / ((n + j + k + 1 : ℕ) : ℝ)) := by
  have hcongr : EqOn (fun t : ℝ ↦ (realBeta (t + (n : ℝ) + ((k + 1 : ℕ) : ℝ)) (n + 1)) ^ 2)
      (fun t : ℝ ↦ ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) ^ 2 *
          (2 * ((harmonic j : ℝ) - (harmonic (n - j) : ℝ)) *
              ((t + ((n + j + k + 1 : ℕ) : ℝ))⁻¹ - (t + 1)⁻¹) +
            (t + ((n + j + k + 1 : ℕ) : ℝ))⁻¹ ^ 2))
      (Ioi (0 : ℝ)) := by
    intro t ht
    dsimp only
    rw [realBeta_sq_eq_sum n k ht]
    have hzero : ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) ^ 2 * (2 * ((harmonic j : ℝ) - (harmonic (n - j) : ℝ)) * (t + 1)⁻¹) =
        0 := by
      have hfactor : ∀ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) ^ 2 * (2 * ((harmonic j : ℝ) - (harmonic (n - j) : ℝ)) * (t + 1)⁻¹) =
          (2 * (t + 1)⁻¹) *
            ((n.choose j : ℝ) ^ 2 * ((harmonic j : ℝ) - (harmonic (n - j) : ℝ))) :=
        fun _ _ ↦ by ring
      rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum, sum_choose_sq_harmonic_sub_symm n,
        mul_zero]
    rw [← sub_zero (∑ j ∈ Finset.range (n + 1), _), ← hzero, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    simp only [div_eq_mul_inv, one_mul, inv_pow]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_finset_sum_Ioi]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hm : (1 : ℝ) ≤ ((n + j + k + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ n + j + k + 1)
    rw [integral_const_mul,
      integral_partialFraction_term (2 * ((harmonic j : ℝ) - (harmonic (n - j) : ℝ))) hm]
    ring
  · intro j _
    have hm : (1 : ℝ) ≤ ((n + j + k + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ n + j + k + 1)
    exact (integrableOn_partialFraction_term
      (2 * ((harmonic j : ℝ) - (harmonic (n - j) : ℝ))) hm).const_mul _

private lemma sum_log_range_eq (m r : ℕ) :
    ∑ k ∈ Finset.range r, Real.log ((m + k + 1 : ℕ) : ℝ) =
      Real.log ((m + r)! : ℝ) - Real.log (m ! : ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih, show m + (r + 1) = (m + r) + 1 by omega,
      Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    simp only [Nat.cast_add, Nat.cast_one]
    ring

private lemma sum_inv_range_eq (m r : ℕ) :
    ∑ k ∈ Finset.range r, (1 : ℝ) / ((m + k + 1 : ℕ) : ℝ) =
      (harmonic (m + r) : ℝ) - (harmonic m : ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih, show m + (r + 1) = (m + r) + 1 by omega,
      harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, one_div]
    simp only [Nat.cast_add, Nat.cast_one]
    ring

private lemma sum_integral_realBeta_sq_eq (n r : ℕ) :
    ∑ k ∈ Finset.range r,
        ∫ t in Ioi (0 : ℝ), (realBeta (t + (n : ℝ) + ((k + 1 : ℕ) : ℝ)) (n + 1)) ^ 2 =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) ^ 2 *
          (2 * ((harmonic (n - j) : ℝ) - (harmonic j : ℝ)) *
              (Real.log ((n + j + r)! : ℝ) - Real.log ((n + j)! : ℝ)) +
            ((harmonic (n + j + r) : ℝ) - (harmonic (n + j) : ℝ))) := by
  simp_rw [integral_realBeta_sq_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  congr 1
  have hlog_sum :
      (∑ k ∈ Finset.range r,
        2 * ((harmonic (n - j) : ℝ) - (harmonic j : ℝ)) * Real.log ((n + j + k + 1 : ℕ) : ℝ)) =
      2 * ((harmonic (n - j) : ℝ) - (harmonic j : ℝ)) *
        (Real.log ((n + j + r)! : ℝ) - Real.log ((n + j)! : ℝ)) := by
    rw [← Finset.mul_sum, sum_log_range_eq]
  rw [hlog_sum, sum_inv_range_eq]

private lemma tendsto_log_nat_add_sub_log (c : ℕ) :
    Tendsto (fun r : ℕ ↦ Real.log ((c + r : ℕ) : ℝ) - Real.log (r : ℝ)) atTop (nhds 0) := by
  have hrat : Tendsto (fun r : ℕ ↦ ((c + r : ℕ) : ℝ) / (r : ℝ)) atTop (nhds 1) := by
    have hrew : ∀ r ∈ Ici (1 : ℕ), (c : ℝ) * (r : ℝ)⁻¹ + 1 = ((c + r : ℕ) : ℝ) / (r : ℝ) := by
      intro r hr
      have hr1 : 1 ≤ r := mem_Ici.mp hr
      have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [Nat.cast_add]
      field_simp [hr0]
    have h1 : Tendsto (fun r : ℕ ↦ (c : ℝ) * (r : ℝ)⁻¹ + 1) atTop (nhds ((c : ℝ) * 0 + 1)) :=
      (tendsto_const_nhds.mul
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).add tendsto_const_nhds
    have h1' : Tendsto (fun r : ℕ ↦ (c : ℝ) * (r : ℝ)⁻¹ + 1) atTop (nhds 1) := by
      simpa using h1
    exact h1'.congr' (Filter.eventuallyEq_of_mem (Ici_mem_atTop 1) hrew)
  have hlog_tend : Tendsto (fun r : ℕ ↦ Real.log (((c + r : ℕ) : ℝ) / (r : ℝ))) atTop (nhds 0) := by
    simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp hrat
  have hsub : ∀ r ∈ Ici (1 : ℕ),
      Real.log (((c + r : ℕ) : ℝ) / (r : ℝ)) = Real.log ((c + r : ℕ) : ℝ) - Real.log (r : ℝ) := by
    intro r hr
    have hr1 : 1 ≤ r := mem_Ici.mp hr
    have hr0 : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcr0 : (0 : ℝ) < ((c + r : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    exact Real.log_div hcr0.ne' hr0.ne'
  exact hlog_tend.congr' (Filter.eventuallyEq_of_mem (Ici_mem_atTop 1) hsub)

private lemma log_factorial_add_sub_of_le {a b : ℕ} (hab : a ≤ b) (r : ℕ) :
    Real.log ((b + r)! : ℝ) - Real.log ((a + r)! : ℝ) =
      ∑ m ∈ Finset.range (b - a), Real.log ((a + m + 1 + r : ℕ) : ℝ) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have hsub : b + 1 - a = (b - a) + 1 := by omega
    rw [hsub, Finset.sum_range_succ, ← ih, show b + 1 + r = (b + r) + 1 by omega,
      Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
      show a + (b - a) + 1 + r = (b + r) + 1 by omega]
    ring

private lemma tendsto_log_factorial_diff_of_le {a b : ℕ} (hab : a ≤ b) :
    Tendsto
      (fun r : ℕ ↦
        Real.log ((b + r)! : ℝ) - Real.log ((a + r)! : ℝ) - ((b - a : ℕ) : ℝ) * Real.log (r : ℝ))
      atTop (nhds 0) := by
  have hrew : ∀ r : ℕ,
      Real.log ((b + r)! : ℝ) - Real.log ((a + r)! : ℝ) - ((b - a : ℕ) : ℝ) * Real.log (r : ℝ) =
      ∑ m ∈ Finset.range (b - a), (Real.log ((a + m + 1 + r : ℕ) : ℝ) - Real.log (r : ℝ)) := by
    intro r
    rw [log_factorial_add_sub_of_le hab r, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
  simp_rw [hrew]
  simpa using tendsto_finset_sum_atTop (Finset.range (b - a)) _ (fun _ ↦ 0) fun m _ ↦
    tendsto_log_nat_add_sub_log (a + m + 1)

private lemma tendsto_log_factorial_pair {n j : ℕ} (hjn : j ≤ n) :
    Tendsto
      (fun r : ℕ ↦
        Real.log ((n + j + r)! : ℝ) - Real.log ((2 * n - j + r)! : ℝ) -
          (2 * (j : ℝ) - (n : ℝ)) * Real.log (r : ℝ))
      atTop (nhds 0) := by
  by_cases hle : n + j ≤ 2 * n - j
  · have hcast : ((2 * n - j - (n + j) : ℕ) : ℝ) = (n : ℝ) - 2 * (j : ℝ) := by
      have hnat : (2 * n - j - (n + j)) + 2 * j = n := by omega
      have hreal : ((2 * n - j - (n + j) : ℕ) : ℝ) + 2 * (j : ℝ) = (n : ℝ) := by
        exact_mod_cast hnat
      linarith
    have h0 := (tendsto_log_factorial_diff_of_le hle).neg
    have heq : ∀ r : ℕ,
        -(Real.log ((2 * n - j + r)! : ℝ) - Real.log ((n + j + r)! : ℝ) -
          ((2 * n - j - (n + j) : ℕ) : ℝ) * Real.log (r : ℝ)) =
        Real.log ((n + j + r)! : ℝ) - Real.log ((2 * n - j + r)! : ℝ) -
          (2 * (j : ℝ) - (n : ℝ)) * Real.log (r : ℝ) := by
      intro r
      rw [hcast]
      ring
    simp_rw [heq] at h0
    simpa using h0
  · have hle' : 2 * n - j ≤ n + j := by omega
    have hcast : ((n + j - (2 * n - j) : ℕ) : ℝ) = 2 * (j : ℝ) - (n : ℝ) := by
      have hnat : (n + j - (2 * n - j)) + n = 2 * j := by omega
      have hreal : ((n + j - (2 * n - j) : ℕ) : ℝ) + (n : ℝ) = 2 * (j : ℝ) := by
        exact_mod_cast hnat
      linarith
    have h0 := tendsto_log_factorial_diff_of_le hle'
    simp_rw [hcast] at h0
    exact h0

private lemma sum_choose_sq_harmonic_sub_real_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Finset.range (n + 1),
      (n.choose j : ℝ) ^ 2 *
        (2 * ((harmonic (n - j) : ℝ) - (harmonic j : ℝ)) * (2 * (j : ℝ) - (n : ℝ)) + 2) = 0 := by
  have hrat :
      ((∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℚ) ^ 2 * (2 * (j : ℚ) * (harmonic (n - j) - harmonic j) + 1) : ℚ) : ℝ) =
      0 := by
    rw [sum_choose_sq_harmonic_sub_eq_zero hn, Rat.cast_zero]
  push_cast at hrat
  have hsym := sum_choose_sq_harmonic_sub_symm n
  have hlin : (∑ j ∈ Finset.range (n + 1),
      (n.choose j : ℝ) ^ 2 *
        (2 * ((harmonic (n - j) : ℝ) - (harmonic j : ℝ)) * (2 * (j : ℝ) - (n : ℝ)) + 2)) =
      2 * (∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) ^ 2 * (2 * (j : ℝ) * ((harmonic (n - j) : ℝ) - (harmonic j : ℝ)) + 1)) +
      (2 * (n : ℝ)) * (∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) ^ 2 * ((harmonic j : ℝ) - (harmonic (n - j) : ℝ))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hlin, hrat, hsym]
  ring

private lemma tendsto_remainder_sum_zero {n : ℕ} (hn : 1 ≤ n) :
    Tendsto
      (fun r : ℕ ↦ ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) ^ 2 *
          (2 * ((harmonic (n - j) : ℝ) - (harmonic j : ℝ)) * Real.log ((n + j + r)! : ℝ) +
            Real.log ((n + j + r : ℕ) : ℝ)))
      atTop (nhds 0) := by
  let S : ℕ → ℝ := fun r ↦ ∑ j ∈ Finset.range (n + 1),
    (n.choose j : ℝ) ^ 2 *
      (2 * ((harmonic (n - j) : ℝ) - (harmonic j : ℝ)) * Real.log ((n + j + r)! : ℝ) +
        Real.log ((n + j + r : ℕ) : ℝ))
  have htwo : ∀ r : ℕ, 2 * S r =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) ^ 2 *
          (2 * ((harmonic (n - j) : ℝ) - (harmonic j : ℝ)) *
              (Real.log ((n + j + r)! : ℝ) - Real.log ((2 * n - j + r)! : ℝ) -
                (2 * (j : ℝ) - (n : ℝ)) * Real.log (r : ℝ)) +
            ((Real.log ((n + j + r : ℕ) : ℝ) - Real.log (r : ℝ)) +
              (Real.log ((2 * n - j + r : ℕ) : ℝ) - Real.log (r : ℝ)))) := by
    intro r
    let f : ℕ → ℝ := fun j ↦
      (n.choose j : ℝ) ^ 2 *
        (2 * ((harmonic (n - j) : ℝ) - (harmonic j : ℝ)) * Real.log ((n + j + r)! : ℝ) +
          Real.log ((n + j + r : ℕ) : ℝ))
    have hrefl : ∑ j ∈ Finset.range (n + 1), f (n - j) = ∑ j ∈ Finset.range (n + 1), f j :=
      Finset.sum_range_reflect f (n + 1)
    have h2S : 2 * S r = ∑ j ∈ Finset.range (n + 1), (f j + f (n - j)) := by
      calc
        2 * S r = ∑ j ∈ Finset.range (n + 1), f j + ∑ j ∈ Finset.range (n + 1), f j :=
          two_mul (∑ j ∈ Finset.range (n + 1), f j)
        _ = ∑ j ∈ Finset.range (n + 1), f j + ∑ j ∈ Finset.range (n + 1), f (n - j) := by
          rw [← hrefl]
        _ = ∑ j ∈ Finset.range (n + 1), (f j + f (n - j)) := Finset.sum_add_distrib.symm
    have hzero : (Real.log (r : ℝ)) *
        (∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) ^ 2 *
            (2 * ((harmonic (n - j) : ℝ) - (harmonic j : ℝ)) * (2 * (j : ℝ) - (n : ℝ)) + 2)) =
        0 := by
      rw [sum_choose_sq_harmonic_sub_real_eq_zero hn, mul_zero]
    rw [h2S, ← sub_zero (∑ j ∈ Finset.range (n + 1), (f j + f (n - j))), ← hzero,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hadd_eq : n + (n - j) + r = 2 * n - j + r := by omega
    simp only [f, Nat.sub_sub_self hjn, Nat.choose_symm hjn, hadd_eq]
    ring
  have htend2 : Tendsto (fun r : ℕ ↦ 2 * S r) atTop (nhds 0) := by
    simp_rw [htwo]
    have hterm : ∀ j ∈ Finset.range (n + 1),
        Tendsto
          (fun r : ℕ ↦ (n.choose j : ℝ) ^ 2 *
            (2 * ((harmonic (n - j) : ℝ) - (harmonic j : ℝ)) *
                (Real.log ((n + j + r)! : ℝ) - Real.log ((2 * n - j + r)! : ℝ) -
                  (2 * (j : ℝ) - (n : ℝ)) * Real.log (r : ℝ)) +
              ((Real.log ((n + j + r : ℕ) : ℝ) - Real.log (r : ℝ)) +
                (Real.log ((2 * n - j + r : ℕ) : ℝ) - Real.log (r : ℝ)))))
          atTop (nhds 0) := by
      intro j hj
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have h1 := tendsto_log_factorial_pair hjn
      have h2 := tendsto_log_nat_add_sub_log (n + j)
      have h3 := tendsto_log_nat_add_sub_log (2 * n - j)
      simpa using tendsto_const_nhds.mul
        ((tendsto_const_nhds.mul h1).add (h2.add h3))
    simpa using tendsto_finset_sum_atTop (Finset.range (n + 1)) _ (fun _ ↦ 0) hterm
  have hhalf : S = (fun r : ℕ ↦ (2 : ℝ)⁻¹ * (2 * S r)) := funext fun r ↦ by ring
  change Tendsto S atTop (nhds 0)
  rw [hhalf]
  have hmul : Tendsto (fun r : ℕ ↦ (2 : ℝ)⁻¹ * (2 * S r)) atTop (nhds ((2 : ℝ)⁻¹ * 0)) :=
    tendsto_const_nhds.mul htend2
  simpa only [mul_zero] using hmul

/-- **Lemma 3** (Equation `(26)`): for `1 ≤ n`, Sondow's double integral `I_n` equals
`\binom{2n}{n} γ - ∑_{j=0}^n \binom{n}{j}^2 (2 (H_{n-j} - H_j) log ((n + j)!) + H_{n+j})`. -/
theorem sondowIntegral_eq_centralBinom_mul_gamma_sub {n : ℕ} (hn : 1 ≤ n) :
    sondowIntegral n =
      ((2 * n).choose n : ℝ) * Real.eulerMascheroniConstant -
        ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) ^ 2 *
            (2 * ((harmonic (n - j) : ℝ) - (harmonic j : ℝ)) * Real.log ((n + j)! : ℝ) +
              (harmonic (n + j) : ℝ)) := by
  have hsum := (hasSum_integral_realBeta_sq hn).tendsto_sum_nat
  have hlim : Tendsto
      (fun r : ℕ ↦ ∑ k ∈ Finset.range r,
        ∫ t in Ioi (0 : ℝ), (realBeta (t + (n : ℝ) + ((k + 1 : ℕ) : ℝ)) (n + 1)) ^ 2)
      atTop
      (nhds (((2 * n).choose n : ℝ) * Real.eulerMascheroniConstant -
        ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) ^ 2 *
            (2 * ((harmonic (n - j) : ℝ) - (harmonic j : ℝ)) * Real.log ((n + j)! : ℝ) +
              (harmonic (n + j) : ℝ)))) := by
    simp_rw [sum_integral_realBeta_sq_eq]
    have hsplit : ∀ r : ℕ,
        (∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) ^ 2 *
            (2 * ((harmonic (n - j) : ℝ) - (harmonic j : ℝ)) *
                (Real.log ((n + j + r)! : ℝ) - Real.log ((n + j)! : ℝ)) +
              ((harmonic (n + j + r) : ℝ) - (harmonic (n + j) : ℝ)))) =
        (∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) ^ 2 *
            ((harmonic (n + j + r) : ℝ) - Real.log ((n + j + r : ℕ) : ℝ))) +
        (∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) ^ 2 *
            (2 * ((harmonic (n - j) : ℝ) - (harmonic j : ℝ)) * Real.log ((n + j + r)! : ℝ) +
              Real.log ((n + j + r : ℕ) : ℝ))) -
        (∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) ^ 2 *
            (2 * ((harmonic (n - j) : ℝ) - (harmonic j : ℝ)) * Real.log ((n + j)! : ℝ) +
              (harmonic (n + j) : ℝ))) := by
      intro r
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hsplit]
    have hgamma_sum : Tendsto
        (fun r : ℕ ↦ ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) ^ 2 * ((harmonic (n + j + r) : ℝ) - Real.log ((n + j + r : ℕ) : ℝ)))
        atTop (nhds (((2 * n).choose n : ℝ) * Real.eulerMascheroniConstant)) := by
      have hterm : ∀ j ∈ Finset.range (n + 1),
          Tendsto
            (fun r : ℕ ↦ (n.choose j : ℝ) ^ 2 *
              ((harmonic (n + j + r) : ℝ) - Real.log ((n + j + r : ℕ) : ℝ)))
            atTop (nhds ((n.choose j : ℝ) ^ 2 * Real.eulerMascheroniConstant)) := by
        intro j _
        have hshift : Tendsto (fun r : ℕ ↦ n + j + r) atTop atTop :=
          tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun r hr ↦ by omega⟩
        exact tendsto_const_nhds.mul (Real.tendsto_harmonic_sub_log.comp hshift)
      have hchoose_sq : (∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) ^ 2) =
          ((2 * n).choose n : ℝ) := by
        exact_mod_cast Nat.sum_range_choose_sq n
      simpa [← Finset.sum_mul, hchoose_sq] using
        tendsto_finset_sum_atTop (Finset.range (n + 1)) _ _ hterm
    simpa using (hgamma_sum.add (tendsto_remainder_sum_zero hn)).sub tendsto_const_nhds
  exact tendsto_nhds_unique hsum hlim

/-- **Equation `(4)`**: Sondow's identity `I_n = \binom{2n}{n} γ + L_n - A_n` for `1 ≤ n`. -/
theorem sondowIntegral_eq_centralBinom_mul_gamma_add_sub {n : ℕ} (hn : 1 ≤ n) :
    sondowIntegral n =
      ((2 * n).choose n : ℝ) * Real.eulerMascheroniConstant + sondowL n - sondowA n := by
  rw [sondowIntegral_eq_centralBinom_mul_gamma_sub hn,
    sondowL_eq_neg_sum_harmonic_log_factorial, sondowA_def]
  have hsum :
      (∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) ^ 2 *
          (2 * ((harmonic (n - j) : ℝ) - (harmonic j : ℝ)) * Real.log ((n + j)! : ℝ) +
            (harmonic (n + j) : ℝ))) =
      (∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) ^ 2 *
          (2 * ((harmonic (n - j) : ℝ) - (harmonic j : ℝ)) * Real.log ((n + j)! : ℝ))) +
      (∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) ^ 2 * (harmonic (n + j) : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]
  ring

end Papers.arxiv_2312_00295
