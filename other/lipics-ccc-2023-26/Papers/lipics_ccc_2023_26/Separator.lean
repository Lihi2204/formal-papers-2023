/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emanuele Viola, "New Sampling Lower Bounds
   via the Separator", lipics-ccc-2023-26, DOI: https://doi.org/10.4230/LIPIcs.CCC.2023.26.
   Original paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2023_26.Defs
public import Papers.lipics_ccc_2023_26.EntropyAndComets
public import Papers.lipics_ccc_2023_26.FixedSet
public import Papers.lipics_ccc_2023_26.SeparatorTrees

import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Cell-Probe Sampling Separator (Iterative Restriction and Separator Theorems)

This module formalizes Lemma 17 (`lemma_17`), Theorem 16 (`theorem_16`), and the full
Cell-Probe Sampling Separator Theorem 14 (`theorem_14`) from Section 3 of Emanuele Viola's
CCC 2023 paper, building on `SeparatorTrees`.
-/

public section

namespace Papers.lipics_ccc_2023_26

open scoped BigOperators Cslib.Probability.PMF
open PaperLib.CellProbe Cslib.Probability.PMF

/-! ### 3. Iterative Restriction (Lemma 17) and Separator Theorems (Theorems 16 and 14) -/

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  rw [Real.exp_neg] at h1
  have hpos : (0 : ℝ) < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hmul := mul_le_mul_of_nonneg_left h1 hpos.le
    rw [mul_inv_cancel₀ hpos.ne'] at hmul; linarith
  have h3 := Real.log_le_log hpos h2
  rwa [Real.log_exp] at h3

private lemma logb_two_le_two_mul {x : ℝ} (hx : 0 < x) : Real.logb 2 x ≤ 2 * x := by
  rw [Real.logb, div_le_iff₀ (by linarith [half_le_log_two])]
  have hlog : Real.log x ≤ x := by linarith [Real.log_le_sub_one_of_pos hx]
  nlinarith [half_le_log_two, hx]

private lemma logb_two_le_four_sqrt {x : ℝ} (hx : 0 < x) : Real.logb 2 x ≤ 4 * Real.sqrt x := by
  have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hlog_eq : Real.logb 2 x = 2 * Real.logb 2 (Real.sqrt x) := by
    conv_lhs => rw [← Real.mul_self_sqrt hx.le]
    rw [Real.logb_mul hs_pos.ne' hs_pos.ne']; ring
  rw [hlog_eq]; linarith [logb_two_le_two_mul hs_pos]

private lemma step_entropy_budget {q w : ℕ} (hq : 1 ≤ q) (hw : 1 ≤ w)
    {α tk1 tk : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1 / (4096 : ℝ))
    (htk1_nn : 0 ≤ tk1) (htk_gt : 1 < tk)
    (hgrow : tk1 * ((4096 : ℝ) * (q : ℝ) * (w : ℝ) / α) ≤ tk) :
    (tk1 * ((q : ℝ) * (w : ℝ) / α) ^ 2 + (w : ℝ) * tk * (q : ℝ) +
        6 + Real.logb 2 (q : ℝ) + 2 * Real.logb 2 (1 / α)) *
      ((w : ℝ) * ((2 * q : ℕ) : ℝ) / α + 1) ≤
      tk * ((q : ℝ) * (w : ℝ) / α) ^ 2 := by
  have hq_ge : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hw_ge : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hinv_ge : (4096 : ℝ) ≤ 1 / α := by
    rw [le_div_iff₀ hα_pos]; linarith [(le_div_iff₀ (by norm_num : (0 : ℝ) < 4096)).mp hα_le]
  let U : ℝ := (q : ℝ) * (w : ℝ) / α
  have hinv_le_U : 1 / α ≤ U := by
    simpa [U, div_eq_mul_inv] using
      mul_le_mul_of_nonneg_right (by nlinarith : (1 : ℝ) ≤ (q : ℝ) * (w : ℝ))
        (by positivity : (0 : ℝ) ≤ 1 / α)
  have hU_ge : (4096 : ℝ) ≤ U := hinv_ge.trans hinv_le_U
  have hU_pos : 0 < U := by linarith
  have htkU_ge : U ≤ tk * U := by nlinarith
  have hfactor : (w : ℝ) * ((2 * q : ℕ) : ℝ) / α + 1 ≤ 3 * U := by
    push_cast; have : (w : ℝ) * (2 * (q : ℝ)) / α = 2 * U := by simp [U]; ring
    linarith
  have hterm1 : 3 * (tk1 * U ^ 2) ≤ (3 / 4096 : ℝ) * (tk * U) := by
    have hgrow' : tk1 * (4096 * U) ≤ tk := by simpa [U, mul_div_assoc, mul_assoc] using hgrow
    nlinarith [mul_le_mul_of_nonneg_right hgrow' hU_pos.le]
  have hterm2 : 3 * ((w : ℝ) * tk * (q : ℝ)) ≤ (3 / 4096 : ℝ) * (tk * U) := by
    have heq : (w : ℝ) * tk * (q : ℝ) = α * (tk * U) := by simp [U]; field_simp [hα_pos.ne']
    rw [heq]; nlinarith
  have hterm3 : (18 : ℝ) ≤ (18 / 4096 : ℝ) * (tk * U) := by nlinarith
  have hterm4 : 3 * Real.logb 2 (q : ℝ) ≤ (6 / 4096 : ℝ) * (tk * U) := by
    have hlogq := logb_two_le_two_mul (by linarith : (0 : ℝ) < q)
    have hq_le : (q : ℝ) ≤ (1 / 4096 : ℝ) * U := by
      have h1 : (4096 : ℝ) ≤ (w : ℝ) * (1 / α) := by nlinarith
      have h2 : (q : ℝ) * (w : ℝ) * (1 / α) = U := by simp [U, div_eq_mul_inv]
      nlinarith
    nlinarith
  have hterm5 : 6 * Real.logb 2 (1 / α) ≤ (3 / 8 : ℝ) * (tk * U) := by
    have hlogα := logb_two_le_four_sqrt (by positivity : (0 : ℝ) < 1 / α)
    have h64 : (64 : ℝ) ≤ Real.sqrt (1 / α) := by
      have hsq : (64 : ℝ) ^ 2 ≤ 1 / α := by linarith [show (64 : ℝ) ^ 2 = 4096 by norm_num]
      calc (64 : ℝ) = Real.sqrt ((64 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt (1 / α) := Real.sqrt_le_sqrt hsq
    have hsqrt_le : Real.sqrt (1 / α) ≤ (1 / 64 : ℝ) * (1 / α) := by
      have hmul := mul_le_mul_of_nonneg_right h64 (Real.sqrt_nonneg (1 / α))
      rw [Real.mul_self_sqrt (by positivity)] at hmul; linarith
    nlinarith
  have hsum_nn : 0 ≤ tk1 * U ^ 2 + (w : ℝ) * tk * (q : ℝ) +
      6 + Real.logb 2 (q : ℝ) + 2 * Real.logb 2 (1 / α) := by
    have h1 := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hq_ge
    have h2 := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by linarith : (1 : ℝ) ≤ 1 / α)
    have h3 : 0 ≤ tk1 * U ^ 2 := mul_nonneg htk1_nn (sq_nonneg _)
    have h4 : 0 ≤ (w : ℝ) * tk * (q : ℝ) := by positivity
    linarith
  have h3b : 3 * (tk1 * U ^ 2 + (w : ℝ) * tk * (q : ℝ) +
      6 + Real.logb 2 (q : ℝ) + 2 * Real.logb 2 (1 / α)) ≤ tk * U := by linarith
  calc
    (tk1 * U ^ 2 + (w : ℝ) * tk * (q : ℝ) + 6 + Real.logb 2 (q : ℝ) + 2 * Real.logb 2 (1 / α)) *
      ((w : ℝ) * ((2 * q : ℕ) : ℝ) / α + 1)
      ≤ (tk1 * U ^ 2 + (w : ℝ) * tk * (q : ℝ) + 6 + Real.logb 2 (q : ℝ) +
          2 * Real.logb 2 (1 / α)) * (3 * U) := mul_le_mul_of_nonneg_left hfactor hsum_nn
    _ = (3 * (tk1 * U ^ 2 + (w : ℝ) * tk * (q : ℝ) + 6 + Real.logb 2 (q : ℝ) +
          2 * Real.logb 2 (1 / α))) * U := by ring
    _ ≤ (tk * U) * U := mul_le_mul_of_nonneg_right h3b hU_pos.le
    _ = tk * U ^ 2 := by ring

private lemma exists_good_trace_fiber {m s w q : ℕ} {Out : Type*}
    (f : FiniteForest m s w Out q)
    (D_k : Finset (Fin s → Word w)) (hD_k : D_k.Nonempty)
    (S : Finset (Fin m)) {α : ℝ} (hα_pos : 0 < α) (hm_pos : 0 < m)
    (hI_avg : (α * (m : ℝ) / 2) * (D_k.card : ℝ) ≤
      ∑ x ∈ D_k, ∑ i : Fin m,
        if ∃ j ∈ S, treesIntersect (dtreeSimplify D_k (f.trees i))
            (dtreeSimplify D_k (f.trees j)) x = true then (1 : ℝ) else 0) :
    let Y : (Fin s → Word w) → (S → Fin q → Word w) :=
      fun x j => dtreeAnswerVec q (dtreeSimplify D_k (f.trees j.1)) x
    ∃ y : S → Fin q → Word w,
      let D_y := D_k.filter fun x => Y x = y
      D_y.Nonempty ∧
      (D_k.card : ℝ) * α / (8 * ((2 ^ w : ℝ) ^ (S.card * q))) ≤ (D_y.card : ℝ) ∧
      (α * (m : ℝ) / 4) * (D_y.card : ℝ) ≤
        ∑ x ∈ D_y, ∑ i : Fin m,
          if ∃ j ∈ S, treesIntersect (dtreeSimplify D_k (f.trees i))
              (dtreeSimplify D_k (f.trees j)) x = true then (1 : ℝ) else 0 := by
  classical
  intro Y
  let Ω := S → Fin q → Word w
  let I_sum : (Fin s → Word w) → ℝ := fun x =>
    ∑ i : Fin m, if ∃ j ∈ S, treesIntersect (dtreeSimplify D_k (f.trees i))
      (dtreeSimplify D_k (f.trees j)) x = true then (1 : ℝ) else 0
  let D_of : Ω → Finset (Fin s → Word w) := fun y => D_k.filter fun x => Y x = y
  have hpart : ∀ g : (Fin s → Word w) → ℝ,
      ∑ x ∈ D_k, g x = ∑ y : Ω, ∑ x ∈ D_of y, g x := fun g => by
    have hu : D_k = Finset.univ.biUnion D_of := by ext x; simp [D_of]
    have hdisj : ((Finset.univ : Finset Ω) : Set Ω).PairwiseDisjoint D_of := fun _ _ _ _ hne => by
      rw [Function.onFun, Finset.disjoint_left]; intro x hx₁ hx₂
      simp only [D_of, Finset.mem_filter] at hx₁ hx₂; exact hne (hx₁.2.symm.trans hx₂.2)
    conv_lhs => rw [hu]
    exact Finset.sum_biUnion hdisj
  have hcard_sum : ∑ y : Ω, ((D_of y).card : ℝ) = (D_k.card : ℝ) := by
    simpa using (hpart fun _ => (1 : ℝ)).symm
  have hI_le_m : ∀ x, I_sum x ≤ (m : ℝ) := fun x =>
    calc I_sum x ≤ ∑ _i : Fin m, (1 : ℝ) :=
          Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
      _ = (m : ℝ) := by simp
  let Good : Finset Ω := Finset.univ.filter fun y =>
    (D_of y).Nonempty ∧ (α * (m : ℝ) / 4) * ((D_of y).card : ℝ) ≤ ∑ x ∈ D_of y, I_sum x
  have hGood_mass : (α / 4) * (D_k.card : ℝ) ≤ ∑ y ∈ Good, ((D_of y).card : ℝ) := by
    have hsplit : ∑ y : Ω, ∑ x ∈ D_of y, I_sum x =
        (∑ y ∈ Good, ∑ x ∈ D_of y, I_sum x) +
        (∑ y ∈ Finset.univ \ Good, ∑ x ∈ D_of y, I_sum x) := by
      rw [← Finset.sum_sdiff (Finset.subset_univ Good), add_comm]
    have hGood_ub : ∑ y ∈ Good, ∑ x ∈ D_of y, I_sum x ≤
        (∑ y ∈ Good, ((D_of y).card : ℝ)) * (m : ℝ) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun _ _ => (Finset.sum_le_sum fun x _ => hI_le_m x).trans_eq (by simp)
    have hBad_ub : ∑ y ∈ Finset.univ \ Good, ∑ x ∈ D_of y, I_sum x ≤
        (α * (m : ℝ) / 4) * (D_k.card : ℝ) := by
      calc
        ∑ y ∈ Finset.univ \ Good, ∑ x ∈ D_of y, I_sum x
          ≤ ∑ y ∈ Finset.univ \ Good, (α * (m : ℝ) / 4) * ((D_of y).card : ℝ) :=
              Finset.sum_le_sum fun y hy => by
                simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Good, Finset.mem_filter,
                  not_and, not_le] at hy
                by_cases hne : (D_of y).Nonempty
                · exact (hy hne).le
                · rw [Finset.not_nonempty_iff_eq_empty] at hne; simp [hne]
        _ ≤ ∑ y : Ω, (α * (m : ℝ) / 4) * ((D_of y).card : ℝ) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
        _ = (α * (m : ℝ) / 4) * (D_k.card : ℝ) := by rw [← Finset.mul_sum, hcard_sum]
    have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    rw [hpart I_sum, hsplit] at hI_avg
    nlinarith
  have hcard_Ω : (Fintype.card Ω : ℝ) = (2 ^ w : ℝ) ^ (S.card * q) := by
    have hnat : Fintype.card Ω = (2 ^ w) ^ (S.card * q) := by
      simp only [Ω, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, Fintype.card_bool,
        ← pow_mul]
      congr 1; ring
    exact_mod_cast hnat
  have hcard_Ω_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by rw [hcard_Ω]; positivity
  let Small : Finset Ω := Finset.univ.filter fun y =>
    ((D_of y).card : ℝ) < (D_k.card : ℝ) * α / (8 * (Fintype.card Ω : ℝ))
  have hSmall_mass : ∑ y ∈ Small, ((D_of y).card : ℝ) ≤ (α / 8) * (D_k.card : ℝ) := by
    calc
      ∑ y ∈ Small, ((D_of y).card : ℝ)
        ≤ ∑ _y ∈ Small, (D_k.card : ℝ) * α / (8 * (Fintype.card Ω : ℝ)) :=
            Finset.sum_le_sum fun y hy => (Finset.mem_filter.mp hy).2.le
      _ = (Small.card : ℝ) * ((D_k.card : ℝ) * α / (8 * (Fintype.card Ω : ℝ))) := by simp
      _ ≤ (Fintype.card Ω : ℝ) * ((D_k.card : ℝ) * α / (8 * (Fintype.card Ω : ℝ))) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ Small) (by positivity)
      _ = (α / 8) * (D_k.card : ℝ) := by field_simp [hcard_Ω_pos.ne']
  have hne_diff : (Good \ Small).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
    have hle : ∑ y ∈ Good, ((D_of y).card : ℝ) ≤ ∑ y ∈ Small, ((D_of y).card : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hempty fun _ _ _ => Nat.cast_nonneg _
    have hDk_pos : (0 : ℝ) < (D_k.card : ℝ) := Nat.cast_pos.mpr hD_k.card_pos
    nlinarith
  obtain ⟨y, hy⟩ := hne_diff
  simp only [Finset.mem_sdiff, Good, Small, Finset.mem_filter, Finset.mem_univ, true_and,
    not_lt] at hy
  exact ⟨y, hy.1.1, by rw [← hcard_Ω]; exact hy.2, hy.1.2⟩

private lemma exists_low_cost_subset {m s w q k : ℕ} {Out : Type*}
    (f : FiniteForest m s w Out q) (hq : 1 ≤ q) (hm_pos : 0 < m) (hk1 : 1 ≤ k)
    {α : ℝ} (hα_pos : 0 < α)
    (D_y : Finset (Fin s → Word w)) (hDy_ne : D_y.Nonempty)
    (hG_sum_Dy : ∑ x ∈ D_y, (forestTotalCost f D_y x : ℝ) ≤
      ((m : ℝ) * ((q : ℝ) - α * ((k - 1 : ℕ) : ℝ) / 8) - α * (m : ℝ) / 4) * (D_y.card : ℝ)) :
    ∃ (D' : Finset (Fin s → Word w)) (_hD'_ne : D'.Nonempty),
      D' ⊆ D_y ∧
      entropyLoss D' D_y ≤ 3 + Real.logb 2 (q : ℝ) + Real.logb 2 (1 / α) ∧
      ∀ x ∈ D', (forestTotalCost f D_y x : ℝ) ≤ (m : ℝ) * ((q : ℝ) - α * (k : ℝ) / 8) := by
  classical
  let thresh : ℝ := (m : ℝ) * ((q : ℝ) - α * (k : ℝ) / 8)
  have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hk_cast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by rw [Nat.cast_sub hk1]; ring
  have hthresh_gap :
      (m : ℝ) * ((q : ℝ) - α * ((k - 1 : ℕ) : ℝ) / 8) - α * (m : ℝ) / 4 +
        (α / 8) * (m : ℝ) = thresh := by
    simp only [thresh, ← hk_cast]; ring
  have hDy_pos : (0 : ℝ) < (D_y.card : ℝ) := Nat.cast_pos.mpr hDy_ne.card_pos
  have hthresh_le : thresh ≤ (m : ℝ) * (q : ℝ) := by
    have : 0 ≤ α * (k : ℝ) / 8 := by positivity
    simp only [thresh]; nlinarith
  let D' : Finset (Fin s → Word w) := D_y.filter fun x => (forestTotalCost f D_y x : ℝ) ≤ thresh
  have hD'_sub : D' ⊆ D_y := Finset.filter_subset _ D_y
  have hD'_card : (α / (8 * (q : ℝ))) * (D_y.card : ℝ) ≤ (D'.card : ℝ) := by
    have hbad : ((D_y \ D').card : ℝ) * thresh ≤ ∑ x ∈ D_y, (forestTotalCost f D_y x : ℝ) := by
      calc
        ((D_y \ D').card : ℝ) * thresh = ∑ _x ∈ D_y \ D', thresh := by simp
        _ ≤ ∑ x ∈ D_y \ D', (forestTotalCost f D_y x : ℝ) := Finset.sum_le_sum fun x hx => by
              simp only [Finset.mem_sdiff, D', Finset.mem_filter, not_and, not_le] at hx
              exact (hx.2 hx.1).le
        _ ≤ ∑ x ∈ D_y, (forestTotalCost f D_y x : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
                fun _ _ _ => Nat.cast_nonneg _
    have hsplit_card : (D_y.card : ℝ) = (D'.card : ℝ) + ((D_y \ D').card : ℝ) := by
      exact_mod_cast (Finset.card_sdiff_add_card_eq_card hD'_sub).symm.trans (add_comm _ _)
    have hrew : ((m : ℝ) * ((q : ℝ) - α * ((k - 1 : ℕ) : ℝ) / 8) - α * (m : ℝ) / 4) *
        (D_y.card : ℝ) = (thresh - (α / 8) * (m : ℝ)) * (D_y.card : ℝ) := by
      rw [← hthresh_gap]; ring
    have h1 : (α / 8) * (m : ℝ) * (D_y.card : ℝ) ≤ (D'.card : ℝ) * thresh := by
      rw [hrew] at hG_sum_Dy
      have hsplit_mul : (D_y.card : ℝ) * thresh =
          (D'.card : ℝ) * thresh + ((D_y \ D').card : ℝ) * thresh := by
        rw [hsplit_card]; ring
      linarith
    have h2 : (D'.card : ℝ) * thresh ≤ (D'.card : ℝ) * ((m : ℝ) * (q : ℝ)) :=
      mul_le_mul_of_nonneg_left hthresh_le (Nat.cast_nonneg _)
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hD'_ne : D'.Nonempty :=
    Finset.card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hD'_card))
  have hD'_pos : (0 : ℝ) < (D'.card : ℝ) := Nat.cast_pos.mpr hD'_ne.card_pos
  have hloss : entropyLoss D' D_y ≤ 3 + Real.logb 2 (q : ℝ) + Real.logb 2 (1 / α) := by
    have hratio : (D_y.card : ℝ) / (D'.card : ℝ) ≤ 8 * (q : ℝ) / α := by
      rw [div_le_div_iff₀ hD'_pos hα_pos]
      have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < 8 * (q : ℝ))).mp
        (show (D_y.card : ℝ) * α / (8 * (q : ℝ)) ≤ (D'.card : ℝ) by
          simpa [div_mul_eq_mul_div, mul_comm] using hD'_card)
      linarith
    have hlog_eq : Real.logb 2 (8 * (q : ℝ) / α) =
        3 + Real.logb 2 (q : ℝ) + Real.logb 2 (1 / α) := by
      have hrew : 8 * (q : ℝ) / α = (2 : ℝ) ^ (3 : ℕ) * (q : ℝ) * (1 / α) := by norm_num; ring
      rw [hrew, Real.logb_mul (by positivity) (by positivity),
        Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]
      norm_num
    rw [← hlog_eq]
    exact entropyLoss_le_logb_of_div_le hD'_ne hDy_ne hratio
  exact ⟨D', hD'_ne, hD'_sub, hloss, fun x hx => (Finset.mem_filter.mp hx).2⟩

private lemma lemma_17_step {m s w q k : ℕ} (hw : 1 ≤ w) (hq : 1 ≤ q) (hm_pos : 0 < m)
    {Out : Type*} (f : FiniteForest m s w Out q)
    {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1 / (4096 : ℝ))
    (t : ℕ → ℝ) (ht_pos : ∀ n, 0 < t n)
    (ht_grow : ∀ i, t i * ((4096 : ℝ) * (q : ℝ) * (w : ℝ) / α) ≤ t (i + 1))
    (hk1 : 1 ≤ k) (htk_half : t k ≤ (m : ℝ) / 2)
    (D_k : Finset (Fin s → Word w)) (hD_k : D_k.Nonempty)
    (hloss : entropyLoss D_k Finset.univ ≤ t (k - 1) * ((q : ℝ) * (w : ℝ) / α) ^ 2)
    (hG : ∀ x ∈ D_k, (forestTotalCost f D_k x : ℝ) ≤
      (m : ℝ) * ((q : ℝ) - α * ((k - 1 : ℕ) : ℝ) / 8))
    (S : Finset (Fin m)) (hS_lt : (S.card : ℝ) < t k) (hS_pos : 1 ≤ S.card)
    (hout_hit : ∀ i : Fin m, i ∉ S →
      ∃ j ∈ S, α < ∑ x ∈ Finset.univ.filter (fun x =>
          treesIntersect (dtreeSimplify D_k (f.trees i))
            (dtreeSimplify D_k (f.trees j)) x = true),
        (uniformOfFinset D_k hD_k x).toReal) :
    ∃ (D_next : Finset (Fin s → Word w)) (hD_next : D_next.Nonempty)
      (F_next : Finset (Fin s)) (vals_next : Fin s → Word w),
      D_next ⊆ D_k ∧
      entropyLoss D_next Finset.univ ≤ t k * ((q : ℝ) * (w : ℝ) / α) ^ 2 ∧
      TreesIndistinguishable (s := s) (w := w) (d := 2 * q)
        (uniformOfFinset D_next hD_next) (partialAssignPMF F_next vals_next) α ∧
      ∀ x ∈ D_next, (forestTotalCost f D_next x : ℝ) ≤ (m : ℝ) * ((q : ℝ) - α * (k : ℝ) / 8) := by
  classical
  have htk_gt1 : 1 < t k := lt_of_le_of_lt (by exact_mod_cast hS_pos) hS_lt
  have hDk_pos : (0 : ℝ) < (D_k.card : ℝ) := Nat.cast_pos.mpr hD_k.card_pos
  have hout_sum : ∀ i : Fin m, i ∉ S → α * (D_k.card : ℝ) ≤
      ∑ x ∈ D_k, if ∃ j ∈ S, treesIntersect (dtreeSimplify D_k (f.trees i))
        (dtreeSimplify D_k (f.trees j)) x = true then (1 : ℝ) else 0 := by
    intro i hiS
    obtain ⟨j, hjS, hgt⟩ := hout_hit i hiS
    have hsum_eq :
        (∑ x ∈ Finset.univ.filter (fun x =>
            treesIntersect (dtreeSimplify D_k (f.trees i))
              (dtreeSimplify D_k (f.trees j)) x = true),
          (uniformOfFinset D_k hD_k x).toReal) =
        ((D_k.filter fun x => treesIntersect (dtreeSimplify D_k (f.trees i))
          (dtreeSimplify D_k (f.trees j)) x = true).card : ℝ) / (D_k.card : ℝ) := by
      rw [Finset.sum_filter]
      have hterm : ∀ x : Fin s → Word w,
          (if treesIntersect (dtreeSimplify D_k (f.trees i))
              (dtreeSimplify D_k (f.trees j)) x = true then
            (uniformOfFinset D_k hD_k x).toReal else 0) =
          if x ∈ D_k.filter (fun x => treesIntersect (dtreeSimplify D_k (f.trees i))
            (dtreeSimplify D_k (f.trees j)) x = true) then (D_k.card : ℝ)⁻¹ else 0 := fun x => by
        by_cases hxD : x ∈ D_k <;>
          by_cases hxI : treesIntersect (dtreeSimplify D_k (f.trees i))
            (dtreeSimplify D_k (f.trees j)) x = true <;> simp [hxD, hxI, uniformOfFinset_apply]
      simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
        div_eq_mul_inv]
    rw [hsum_eq] at hgt
    have hcard_gt := (lt_div_iff₀ hDk_pos).mp hgt
    have hcard_le : ((D_k.filter fun x => treesIntersect (dtreeSimplify D_k (f.trees i))
          (dtreeSimplify D_k (f.trees j)) x = true).card : ℝ) ≤
        ∑ x ∈ D_k, if ∃ j' ∈ S, treesIntersect (dtreeSimplify D_k (f.trees i))
          (dtreeSimplify D_k (f.trees j')) x = true then (1 : ℝ) else 0 := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_le_sum fun x _ => ?_
      split_ifs with h1 h2
      · norm_num
      · exact absurd ⟨j, hjS, h1⟩ h2
      · norm_num
      · norm_num
    exact hcard_gt.le.trans hcard_le
  have hI_avg : (α * (m : ℝ) / 2) * (D_k.card : ℝ) ≤
      ∑ x ∈ D_k, ∑ i : Fin m,
        if ∃ j ∈ S, treesIntersect (dtreeSimplify D_k (f.trees i))
            (dtreeSimplify D_k (f.trees j)) x = true then (1 : ℝ) else 0 := by
    rw [Finset.sum_comm]
    have hcompl : (m : ℝ) / 2 ≤ ((Finset.univ \ S).card : ℝ) := by
      have hsub_card : (Finset.univ \ S).card = m - S.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      have hS_le_m : S.card ≤ m := by simpa using Finset.card_le_univ S
      rw [hsub_card, Nat.cast_sub hS_le_m]; linarith
    have hαD : 0 ≤ α * (D_k.card : ℝ) := by positivity
    calc
      (α * (m : ℝ) / 2) * (D_k.card : ℝ)
        ≤ ((Finset.univ \ S).card : ℝ) * (α * (D_k.card : ℝ)) := by nlinarith
      _ = ∑ _i ∈ Finset.univ \ S, α * (D_k.card : ℝ) := by simp
      _ ≤ ∑ i ∈ Finset.univ \ S, ∑ x ∈ D_k,
            if ∃ j ∈ S, treesIntersect (dtreeSimplify D_k (f.trees i))
              (dtreeSimplify D_k (f.trees j)) x = true then (1 : ℝ) else 0 :=
            Finset.sum_le_sum fun i hi => hout_sum i (Finset.mem_sdiff.mp hi).2
      _ ≤ ∑ i : Fin m, ∑ x ∈ D_k,
            if ∃ j ∈ S, treesIntersect (dtreeSimplify D_k (f.trees i))
              (dtreeSimplify D_k (f.trees j)) x = true then (1 : ℝ) else 0 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.sum_nonneg fun _ _ => by
              split_ifs <;> norm_num
  obtain ⟨y, hDy_ne, hDy_card, hDy_I⟩ :=
    exists_good_trace_fiber f D_k hD_k S hα_pos hm_pos hI_avg
  let Y : (Fin s → Word w) → (S → Fin q → Word w) :=
    fun x j => dtreeAnswerVec q (dtreeSimplify D_k (f.trees j.1)) x
  let D_y : Finset (Fin s → Word w) := D_k.filter fun x => Y x = y
  have hDy_sub : D_y ⊆ D_k := Finset.filter_subset _ D_k
  have hG_drop : ∀ x ∈ D_y, (forestTotalCost f D_y x : ℝ) +
      (∑ i : Fin m, if ∃ j ∈ S, treesIntersect (dtreeSimplify D_k (f.trees i))
        (dtreeSimplify D_k (f.trees j)) x = true then (1 : ℝ) else 0) ≤
      (forestTotalCost f D_k x : ℝ) := by
    intro x hx
    simp only [forestTotalCost, Nat.cast_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hstep := cost_dtreeSimplify_add_inter_le hDy_sub (f.trees i) hx
    split_ifs with hhit
    · obtain ⟨j, hjS, htr⟩ := hhit
      rw [treesIntersect_eq_true_iff, Finset.not_disjoint_iff] at htr
      obtain ⟨c, hci, hcj⟩ := htr
      have hc_const : c ∈ constCoords D_y := by
        rw [mem_constCoords]
        refine ⟨x c, fun x' hx' => ?_⟩
        have heq_j : dtreeAnswerVec q (dtreeSimplify D_k (f.trees j)) x =
            dtreeAnswerVec q (dtreeSimplify D_k (f.trees j)) x' := by
          have h1 := congrFun ((Finset.mem_filter.mp hx).2.trans
            (Finset.mem_filter.mp hx').2.symm) ⟨j, hjS⟩
          simpa [Y] using h1
        exact ((dtreeAnswerVec_eq_imp_probed _
          ((dtreeSimplify_depth_le D_k (f.trees j)).trans (f.depth_le j)) heq_j).2 c hcj).symm
      have hcard1 : 1 ≤ (dtreeProbedCoords (dtreeSimplify D_k (f.trees i)) x ∩
          constCoords D_y).card := Finset.card_pos.mpr ⟨c, Finset.mem_inter.mpr ⟨hci, hc_const⟩⟩
      exact_mod_cast (by omega :
        (dtreeSimplify D_y (f.trees i)).cost x + 1 ≤ (dtreeSimplify D_k (f.trees i)).cost x)
    · have hr : ((dtreeSimplify D_y (f.trees i)).cost x : ℝ) ≤
          ((dtreeSimplify D_k (f.trees i)).cost x : ℝ) := by exact_mod_cast (by omega :
            (dtreeSimplify D_y (f.trees i)).cost x ≤ (dtreeSimplify D_k (f.trees i)).cost x)
      linarith
  have hG_sum_Dy : ∑ x ∈ D_y, (forestTotalCost f D_y x : ℝ) ≤
      ((m : ℝ) * ((q : ℝ) - α * ((k - 1 : ℕ) : ℝ) / 8) - α * (m : ℝ) / 4) * (D_y.card : ℝ) := by
    have h1 := Finset.sum_le_sum fun x hx => (hG_drop x hx).trans (hG x (hDy_sub hx))
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h1
    linarith
  obtain ⟨D', hD'_ne, hD'_sub, hloss_D'_Dy, hG_D'⟩ :=
    exists_low_cost_subset f hq hm_pos hk1 hα_pos D_y hDy_ne hG_sum_Dy
  have hDy_pos : (0 : ℝ) < (D_y.card : ℝ) := Nat.cast_pos.mpr hDy_ne.card_pos
  have hloss_Dy_Dk : entropyLoss D_y D_k ≤ 3 + (w : ℝ) * t k * (q : ℝ) + Real.logb 2 (1 / α) := by
    have hratio : (D_k.card : ℝ) / (D_y.card : ℝ) ≤ 8 * ((2 ^ w : ℝ) ^ (S.card * q)) / α := by
      rw [div_le_div_iff₀ hDy_pos hα_pos]
      have hmul := (div_le_iff₀ (by positivity :
        (0 : ℝ) < 8 * ((2 ^ w : ℝ) ^ (S.card * q)))).mp hDy_card
      linarith
    have hlog_eq : Real.logb 2 (8 * ((2 ^ w : ℝ) ^ (S.card * q)) / α) =
        3 + (w : ℝ) * (S.card : ℝ) * (q : ℝ) + Real.logb 2 (1 / α) := by
      have hrew : 8 * ((2 ^ w : ℝ) ^ (S.card * q)) / α =
          (2 : ℝ) ^ (3 : ℕ) * (2 : ℝ) ^ (w * (S.card * q)) * (1 / α) := by
        rw [pow_mul]; norm_num; ring
      rw [hrew, Real.logb_mul (by positivity) (by positivity),
        Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]
      push_cast; ring
    have hlog_le : entropyLoss D_y D_k ≤
        3 + (w : ℝ) * (S.card : ℝ) * (q : ℝ) + Real.logb 2 (1 / α) := by
      rw [← hlog_eq]
      exact entropyLoss_le_logb_of_div_le hDy_ne hD_k hratio
    have : 0 ≤ (w : ℝ) * (q : ℝ) := by positivity
    nlinarith
  let b' : ℝ := t (k - 1) * ((q : ℝ) * (w : ℝ) / α) ^ 2 + (w : ℝ) * t k * (q : ℝ) +
      6 + Real.logb 2 (q : ℝ) + 2 * Real.logb 2 (1 / α)
  have hloss_D' : entropyLoss D' Finset.univ ≤ b' := by
    rw [entropyLoss_trans hD'_ne hDy_ne Finset.univ_nonempty,
      entropyLoss_trans hDy_ne hD_k Finset.univ_nonempty]
    simp only [b']; linarith
  obtain ⟨D_next, hD_next, F_next, vals_next, hD_next_sub, _, _, _, hloss_next, hind_next⟩ :=
    lemma_19 (d := 2 * q) D' hD'_ne hloss_D' hα_pos (by linarith)
  have hgrow_k : t (k - 1) * ((4096 : ℝ) * (q : ℝ) * (w : ℝ) / α) ≤ t k := by
    have hk_eq : (k - 1) + 1 = k := by omega
    simpa [hk_eq] using ht_grow (k - 1)
  exact ⟨D_next, hD_next, F_next, vals_next, hD_next_sub.trans (hD'_sub.trans hDy_sub),
    hloss_next.trans (step_entropy_budget hq hw hα_pos hα_le (ht_pos (k - 1)).le htk_gt1 hgrow_k),
    hind_next, fun x hx =>
      (Nat.cast_le.mpr (forestTotalCost_mono f (hD_next_sub.trans hD'_sub) hx)).trans
        (hG_D' x (hD_next_sub hx))⟩

private lemma lemma_17_iter {m s w q : ℕ} (hw : 1 ≤ w) (hq : 1 ≤ q)
    {Out : Type*} (f : FiniteForest m s w Out q)
    {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1 / (4096 : ℝ))
    (t : ℕ → ℝ) (ht0 : 0 < t 0)
    (ht_grow : ∀ i, t i * ((4096 : ℝ) * (q : ℝ) * (w : ℝ) / α) ≤ t (i + 1))
    (ht_half : ∀ i : ℕ, 1 ≤ i → (i : ℝ) ≤ 8 * (q : ℝ) / α + 1 → t i ≤ (m : ℝ) / 2)
    (D : Finset (Fin s → Word w)) :
    let N : ℕ := Nat.floor (8 * (q : ℝ) / α) + 2
    ∀ (rem k : ℕ) (D_k : Finset (Fin s → Word w)) (hD_k : D_k.Nonempty)
      (F : Finset (Fin s)) (vals : Fin s → Word w),
      1 ≤ k → k + rem = N → D_k ⊆ D →
      entropyLoss D_k Finset.univ ≤ t (k - 1) * ((q : ℝ) * (w : ℝ) / α) ^ 2 →
      TreesIndistinguishable (s := s) (w := w) (d := 2 * q)
        (uniformOfFinset D_k hD_k) (partialAssignPMF F vals) α →
      (∀ x ∈ D_k, (forestTotalCost f D_k x : ℝ) ≤
        (m : ℝ) * ((q : ℝ) - α * ((k - 1 : ℕ) : ℝ) / 8)) →
      ∃ (k' : ℕ) (D' : Finset (Fin s → Word w)) (hD' : D'.Nonempty)
        (T : Finset (Fin m)) (F' : Finset (Fin s)) (vals' : Fin s → Word w),
        1 ≤ k' ∧ (k' : ℝ) ≤ 8 * (q : ℝ) / α + 1 ∧
        D' ⊆ D ∧ t k' ≤ (T.card : ℝ) ∧
        entropyLoss D' Finset.univ ≤ t (k' - 1) * ((q : ℝ) * (w : ℝ) / α) ^ 2 ∧
        (∀ i ∈ T, ∀ j ∈ T, i ≠ j →
          ∑ x ∈ Finset.univ.filter (fun x =>
              treesIntersect (dtreeSimplify D' (f.trees i))
                (dtreeSimplify D' (f.trees j)) x = true),
            (uniformOfFinset D' hD' x).toReal ≤ α) ∧
        TreesIndistinguishable (s := s) (w := w) (d := 2 * q)
          (uniformOfFinset D' hD') (partialAssignPMF F' vals') α := by
  classical
  intro N
  have ht_pos : ∀ n, 0 < t n := fun n => by
    induction n with
    | zero => exact ht0
    | succ n ihn =>
      have : 0 < t n * ((4096 : ℝ) * (q : ℝ) * (w : ℝ) / α) := by
        have : (0 : ℝ) < q := Nat.cast_pos.mpr hq
        have : (0 : ℝ) < w := Nat.cast_pos.mpr hw
        positivity
      linarith [ht_grow n]
  have hm_pos : 0 < m := by
    have h1 : ((1 : ℕ) : ℝ) ≤ 8 * (q : ℝ) / α + 1 := by
      simp only [Nat.cast_one, le_add_iff_nonneg_left]
      positivity
    have hhalf := ht_half 1 le_rfl h1
    have hm_r : (0 : ℝ) < (m : ℝ) := by linarith [ht_pos 1, hhalf]
    exact Nat.cast_pos.mp hm_r
  have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hk_bound : ∀ {k : ℕ} {D_k : Finset (Fin s → Word w)}, D_k.Nonempty → 1 ≤ k →
      (∀ x ∈ D_k, (forestTotalCost f D_k x : ℝ) ≤
        (m : ℝ) * ((q : ℝ) - α * ((k - 1 : ℕ) : ℝ) / 8)) →
      (k : ℝ) ≤ 8 * (q : ℝ) / α + 1 := fun {k D_k} hne hk1 hG => by
    have ⟨x₀, hx₀⟩ := hne
    have hnn : (0 : ℝ) ≤ (forestTotalCost f D_k x₀ : ℝ) := Nat.cast_nonneg _
    have h1 : (0 : ℝ) ≤ (q : ℝ) - α * ((k - 1 : ℕ) : ℝ) / 8 := by nlinarith [hG x₀ hx₀]
    have hk_le : ((k - 1 : ℕ) : ℝ) ≤ 8 * (q : ℝ) / α := (le_div_iff₀ hα_pos).mpr (by linarith)
    have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by rw [Nat.cast_sub hk1]; ring
    linarith
  intro rem
  induction rem with
  | zero =>
    intro k D_k hD_k _ _ hk1 hsum _ _ _ hG
    have hk_real := hk_bound hD_k hk1 hG
    have hN_gt : 8 * (q : ℝ) / α + 1 < (N : ℝ) := by
      have hlt := Nat.lt_floor_add_one (8 * (q : ℝ) / α)
      simp only [N, Nat.cast_add, Nat.cast_ofNat]; linarith
    have hkN : (k : ℝ) = (N : ℝ) := by exact_mod_cast (by omega : k = N)
    linarith
  | succ rem ih =>
    intro k D_k hD_k F vals hk1 hsum hsub hloss hind hG
    have hk_real := hk_bound hD_k hk1 hG
    let GoodPair : Fin m → Fin m → Prop := fun i j => i ≠ j →
      ∑ x ∈ Finset.univ.filter (fun x =>
          treesIntersect (dtreeSimplify D_k (f.trees i))
            (dtreeSimplify D_k (f.trees j)) x = true),
        (uniformOfFinset D_k hD_k x).toReal ≤ α
    let Valid : Finset (Finset (Fin m)) :=
      Finset.univ.filter fun S => ∀ i ∈ S, ∀ j ∈ S, GoodPair i j
    obtain ⟨S, hS_mem, hS_max⟩ := Finset.exists_max_image Valid Finset.card ⟨∅, by simp [Valid]⟩
    have hS_good : ∀ i ∈ S, ∀ j ∈ S, GoodPair i j := (Finset.mem_filter.mp hS_mem).2
    by_cases hdone : t k ≤ (S.card : ℝ)
    · exact ⟨k, D_k, hD_k, S, F, vals, hk1, hk_real, hsub, hdone, hloss, hS_good, hind⟩
    · push Not at hdone
      have hS_pos : 1 ≤ S.card := by
        let s0 : Finset (Fin m) := {⟨0, hm_pos⟩}
        have hs0 : s0 ∈ Valid := by
          simp only [Valid, Finset.mem_filter, Finset.mem_univ, true_and, s0, Finset.mem_singleton]
          intro i hi j hj hij; exact absurd (hi.trans hj.symm) hij
        simpa [s0] using hS_max s0 hs0
      have hout_hit : ∀ i : Fin m, i ∉ S →
          ∃ j ∈ S, α < ∑ x ∈ Finset.univ.filter (fun x =>
              treesIntersect (dtreeSimplify D_k (f.trees i))
                (dtreeSimplify D_k (f.trees j)) x = true),
            (uniformOfFinset D_k hD_k x).toReal := by
        intro i hiS
        have hnot_valid : insert i S ∉ Valid := fun hmem => by
          have hle := hS_max (insert i S) hmem
          rw [Finset.card_insert_of_notMem hiS] at hle; omega
        simp only [Valid, Finset.mem_filter, Finset.mem_univ, true_and] at hnot_valid
        push Not at hnot_valid
        obtain ⟨a, ha, b, hb, hbad⟩ := hnot_valid
        simp only [GoodPair] at hbad; push Not at hbad
        obtain ⟨hab, hgt⟩ := hbad
        simp only [Finset.mem_insert] at ha hb
        rcases ha with ha_eq | haS <;> rcases hb with hb_eq | hbS
        · exact absurd (ha_eq.trans hb_eq.symm) hab
        · rw [ha_eq] at hgt
          exact ⟨b, hbS, hgt⟩
        · rw [hb_eq] at hgt
          refine ⟨a, haS, ?_⟩
          have hfilt : (Finset.univ.filter fun x =>
              treesIntersect (dtreeSimplify D_k (f.trees a))
                (dtreeSimplify D_k (f.trees i)) x = true) =
              (Finset.univ.filter fun x =>
                treesIntersect (dtreeSimplify D_k (f.trees i))
                  (dtreeSimplify D_k (f.trees a)) x = true) := by
            ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [treesIntersect_comm]
          rwa [← hfilt]
        · exact absurd (hS_good a haS b hbS hab) (not_le.mpr hgt)
      obtain ⟨D_next, hD_next, F_next, vals_next, hsub_next, hloss_next, hind_next, hG_next⟩ :=
        lemma_17_step hw hq hm_pos f hα_pos hα_le t ht_pos ht_grow hk1 (ht_half k hk1 hk_real)
          D_k hD_k hloss hG S hdone hS_pos hout_hit
      exact ih (k + 1) D_next hD_next F_next vals_next (by omega) (by omega)
        (hsub_next.trans hsub) (by simpa [Nat.add_sub_cancel] using hloss_next) hind_next
        (by simpa [Nat.add_sub_cancel] using hG_next)

/-- Lemma 17: Iterative restriction and fixed-set lemma producing a subset `D_k ⊆ D`, a set `T`
of at least `t k` tree indices with low pairwise simplified probe-collision probability, and a
partial-assignment product distribution `partialAssignPMF F vals` indistinguishable from `D_k`
by depth-`2q` decision trees. -/
theorem lemma_17 :
    ∃ c : ℕ, 1 ≤ c ∧
      ∀ {m s w q : ℕ} (_hw : 1 ≤ w) (_hq : 1 ≤ q)
        {Out : Type*} [Fintype Out] (f : FiniteForest m s w Out q)
        {α : ℝ} (_hα_pos : 0 < α) (_hα_le : α ≤ 1 / (c : ℝ))
        (t : ℕ → ℝ) (_ht0 : 0 < t 0)
        (_ht_grow : ∀ i, t i * ((c : ℝ) * (q : ℝ) * (w : ℝ) / α) ≤ t (i + 1))
        (_ht_half : ∀ i : ℕ, 1 ≤ i → (i : ℝ) ≤ 8 * (q : ℝ) / α + 1 → t i ≤ (m : ℝ) / 2)
        (D : Finset (Fin s → Word w)) (_hD : D.Nonempty)
        (_hloss : entropyLoss D Finset.univ ≤ t 0),
        ∃ (k : ℕ) (D_k : Finset (Fin s → Word w)) (hD_k : D_k.Nonempty)
          (T : Finset (Fin m)) (F : Finset (Fin s)) (vals : Fin s → Word w),
          1 ≤ k ∧ (k : ℝ) ≤ 8 * (q : ℝ) / α + 1 ∧
          D_k ⊆ D ∧ t k ≤ (T.card : ℝ) ∧
          entropyLoss D_k Finset.univ ≤ t (k - 1) * ((q : ℝ) * (w : ℝ) / α) ^ 2 ∧
          (∀ i ∈ T, ∀ j ∈ T, i ≠ j →
            ∑ x ∈ Finset.univ.filter (fun x =>
                treesIntersect (dtreeSimplify D_k (f.trees i))
                  (dtreeSimplify D_k (f.trees j)) x = true),
              (uniformOfFinset D_k hD_k x).toReal ≤ α) ∧
          TreesIndistinguishable (s := s) (w := w) (d := 2 * q)
            (uniformOfFinset D_k hD_k) (partialAssignPMF F vals) α := by
  refine ⟨4096, by norm_num, ?_⟩
  intro m s w q hw hq Out _ f α hα_pos hα_le t ht0 ht_grow ht_half D hD hloss
  obtain ⟨D₁, hD₁, F₁, vals₁, hD₁_sub, _, _, _, hloss₁, hind₁⟩ :=
    lemma_19 (d := 2 * q) D hD hloss hα_pos (by linarith)
  have hloss₁' : entropyLoss D₁ Finset.univ ≤ t 0 * ((q : ℝ) * (w : ℝ) / α) ^ 2 := by
    have hq_ge : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hw_ge : (1 : ℝ) ≤ w := by exact_mod_cast hw
    have hinv_ge : (4096 : ℝ) ≤ 1 / α := by
      rw [le_div_iff₀ hα_pos]; linarith [(le_div_iff₀ (by norm_num : (0 : ℝ) < 4096)).mp hα_le]
    let U : ℝ := (q : ℝ) * (w : ℝ) / α
    have hU_ge : (4096 : ℝ) ≤ U := hinv_ge.trans (by
      simpa [U, div_eq_mul_inv] using
        mul_le_mul_of_nonneg_right (by nlinarith : (1 : ℝ) ≤ (q : ℝ) * (w : ℝ))
          (by positivity : (0 : ℝ) ≤ 1 / α))
    have hfactor : (w : ℝ) * ((2 * q : ℕ) : ℝ) / α + 1 ≤ U ^ 2 := by
      push_cast; have : (w : ℝ) * (2 * (q : ℝ)) / α = 2 * U := by simp [U]; ring
      nlinarith
    exact hloss₁.trans (mul_le_mul_of_nonneg_left hfactor ht0.le)
  have hG₁ : ∀ x ∈ D₁, (forestTotalCost f D₁ x : ℝ) ≤
      (m : ℝ) * ((q : ℝ) - α * ((1 - 1 : ℕ) : ℝ) / 8) := fun x _ => by
    simpa using (Nat.cast_le.mpr (forestTotalCost_le_mul f D₁ x) :
      (forestTotalCost f D₁ x : ℝ) ≤ ((m * q : ℕ) : ℝ))
  let N : ℕ := Nat.floor (8 * (q : ℝ) / α) + 2
  exact lemma_17_iter hw hq f hα_pos hα_le t ht0 ht_grow ht_half D (N - 1) 1 D₁ hD₁ F₁ vals₁
    le_rfl (by omega) hD₁_sub hloss₁' hind₁ hG₁

/-- Theorem 16: Finite-input cell-probe sampling separator. Given `D ⊆ W^s` with entropy loss at
most `t 0`, there exist `1 ≤ k ≤ 8q/α + 1`, `D_k ⊆ D` with entropy loss at most
`t (k - 1) * (q * w / α)^2`, and a set `T` of at least `t k` coordinates such that `(f_i, f_j)` is
`5α`-independent over `D_k` for all distinct `i, j ∈ T`. -/
theorem theorem_16 :
    ∃ c : ℕ, 1 ≤ c ∧
      ∀ {m s w q : ℕ} (_hw : 1 ≤ w) (_hq : 1 ≤ q)
        {Out : Type*} [Fintype Out] (f : FiniteForest m s w Out q)
        {α : ℝ} (_hα_pos : 0 < α) (_hα_le : α ≤ 1 / (c : ℝ))
        (t : ℕ → ℝ) (_ht0 : 0 < t 0)
        (_ht_grow : ∀ i, t i * ((c : ℝ) * (q : ℝ) * (w : ℝ) / α) ≤ t (i + 1))
        (_ht_half : ∀ i : ℕ, 1 ≤ i → (i : ℝ) ≤ 8 * (q : ℝ) / α + 1 → t i ≤ (m : ℝ) / 2)
        (D : Finset (Fin s → Word w)) (_hD : D.Nonempty)
        (_hloss : entropyLoss D Finset.univ ≤ t 0),
        ∃ (k : ℕ) (D_k : Finset (Fin s → Word w)) (hD_k : D_k.Nonempty) (T : Finset (Fin m)),
          1 ≤ k ∧ (k : ℝ) ≤ 8 * (q : ℝ) / α + 1 ∧
          D_k ⊆ D ∧ t k ≤ (T.card : ℝ) ∧
          entropyLoss D_k D ≤ t (k - 1) * ((q : ℝ) * (w : ℝ) / α) ^ 2 ∧
          entropyLoss D_k Finset.univ ≤ t (k - 1) * ((q : ℝ) * (w : ℝ) / α) ^ 2 ∧
          ∀ i ∈ T, ∀ j ∈ T, i ≠ j →
            IsEpsIndep ((uniformOfFinset D_k hD_k).map fun x => (f.eval x i, f.eval x j))
              (5 * α) := by
  obtain ⟨c, hc, h17⟩ := lemma_17
  refine ⟨c, hc, ?_⟩
  intro m s w q hw hq Out _ f α hα_pos hα_le t ht0 ht_grow ht_half D hD hloss
  obtain ⟨k, D_k, hD_k, T, F, vals, hk1, hk_le, hsub, hT_card, hloss_univ, hinter, hind⟩ :=
    h17 hw hq f hα_pos hα_le t ht0 ht_grow ht_half D hD hloss
  have hloss_D : entropyLoss D_k D ≤ t (k - 1) * ((q : ℝ) * (w : ℝ) / α) ^ 2 := by
    have hD_nn := entropyLoss_nonneg_of_subset (Finset.subset_univ D) hD
    rw [entropyLoss_trans hD_k hD Finset.univ_nonempty] at hloss_univ; linarith
  have hindep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j →
      IsEpsIndep ((uniformOfFinset D_k hD_k).map fun x => (f.eval x i, f.eval x j)) (5 * α) := by
    have hsimp := lemma_18 (f.simplify D_k) D_k hD_k (partialAssignPMF F vals)
      (isProductDist_partialAssignPMF F vals) T hinter hind
    intro i hi j hj hij
    have hmap_eq :
        ((uniformOfFinset D_k hD_k).map fun x => (f.eval x i, f.eval x j)) =
        ((uniformOfFinset D_k hD_k).map fun x =>
          ((f.simplify D_k).eval x i, (f.simplify D_k).eval x j)) := by
      ext p; rw [PMF.map_apply, PMF.map_apply]
      refine tsum_congr fun x => ?_
      by_cases hx : x ∈ D_k
      · rw [f.simplify_eval_of_mem D_k hx]
      · simp only [uniformOfFinset_apply, hx, ↓reduceIte, ite_self]
    rw [hmap_eq]; exact hsimp i hi j hj hij
  exact ⟨k, D_k, hD_k, T, hk1, hk_le, hsub, hT_card, hloss_D, hloss_univ, hindep⟩

private lemma minEntropy_map_uniformOfFinset_sub_entropyLoss
    {α β : Type*} [Finite α] [Finite β]
    {D' D : Finset α} (hsub : D' ⊆ D) (hD' : D'.Nonempty) (hD : D.Nonempty)
    (g : α → β) :
    minEntropy ((uniformOfFinset D hD).map g) - entropyLoss D' D ≤
      minEntropy ((uniformOfFinset D' hD').map g) := by
  classical
  have := Fintype.ofFinite α; have := Fintype.ofFinite β
  let M : ℝ := minEntropy ((uniformOfFinset D hD).map g)
  rw [le_minEntropy_iff]
  intro y
  have hD'_pos : (0 : ℝ) < (D'.card : ℝ) := Nat.cast_pos.mpr hD'.card_pos
  have hD_pos : (0 : ℝ) < (D.card : ℝ) := Nat.cast_pos.mpr hD.card_pos
  have hratio_pos : 0 < (D.card : ℝ) / (D'.card : ℝ) := div_pos hD_pos hD'_pos
  have hpow : (2 : ℝ) ^ (-(M - entropyLoss D' D)) =
      (2 : ℝ) ^ (-M) * ((D.card : ℝ) / (D'.card : ℝ)) := by
    rw [show -(M - entropyLoss D' D) = -M + entropyLoss D' D by ring,
      Real.rpow_add two_pos, two_rpow_entropyLoss hD' hD]
  rw [hpow]
  have hmap_card : ∀ (A : Finset α) (hA : A.Nonempty),
      (((uniformOfFinset A hA).map g) y).toReal =
        ((A.filter fun x => y = g x).card : ℝ) / (A.card : ℝ) := fun A hA => by
    rw [map_apply_toReal]
    have hterm : ∀ x : α, (if y = g x then (uniformOfFinset A hA x).toReal else 0) =
        if x ∈ A.filter (fun z => y = g z) then (A.card : ℝ)⁻¹ else 0 := fun x => by
      by_cases hxA : x ∈ A <;> by_cases hxy : y = g x <;> simp [hxA, hxy, uniformOfFinset_apply]
    simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      div_eq_mul_inv]
  have hMy : (((uniformOfFinset D hD).map g) y).toReal ≤ (2 : ℝ) ^ (-M) :=
    (le_minEntropy_iff ((uniformOfFinset D hD).map g)).mp le_rfl y
  rw [hmap_card D' hD']; rw [hmap_card D hD] at hMy
  have hfilt_le : ((D'.filter fun x => y = g x).card : ℝ) ≤
      ((D.filter fun x => y = g x).card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ hsub))
  calc
    ((D'.filter fun x => y = g x).card : ℝ) / (D'.card : ℝ)
      ≤ ((D.filter fun x => y = g x).card : ℝ) / (D'.card : ℝ) :=
          div_le_div_of_nonneg_right hfilt_le hD'_pos.le
    _ = (((D.filter fun x => y = g x).card : ℝ) / (D.card : ℝ)) *
          ((D.card : ℝ) / (D'.card : ℝ)) := by field_simp [hD_pos.ne', hD'_pos.ne']
    _ ≤ (2 : ℝ) ^ (-M) * ((D.card : ℝ) / (D'.card : ℝ)) :=
          mul_le_mul_of_nonneg_right hMy hratio_pos.le

/-- Theorem 14 (Cell-probe sampling separator): if a depth-`q` forest `f` with word size `w`
approximates the uniform distribution on `S ⊆ Out^m` within statistical distance `1 - 2^{-t 0}`
(where `2^{-t 0} ≥ √(8 / |S|)` and `t` grows by factor `c q w / α`), then there exist
`1 ≤ k ≤ 8q/α + 1`, a nonempty input subset `D_k ⊆ W^s` (`s = max 1 f.supportBound`), and at least
`t k` output coordinates `T ⊆ Fin m` such that:
- (0) `H_∞(f(D_k)) ≥ log₂|S| - 8 * t (k - 1) * (q * w / α)^2`;
- (1) `f(D_k)` is supported inside `S`;
- (2) `(f_i(D_k), f_j(D_k))` is `5α`-independent for all distinct `i, j ∈ T`. -/
theorem theorem_14 :
    ∃ c : ℕ, 1 ≤ c ∧
      ∀ {m w q : ℕ} (_hw : 1 ≤ w) (_hq : 1 ≤ q)
        {Out : Type*} [Fintype Out] (f : DepthQForest m w Out q)
        {α : ℝ} (_hα_pos : 0 < α) (_hα_le : α ≤ 1 / (c : ℝ))
        (t : ℕ → ℝ) (_ht0 : 1 ≤ t 0)
        (_ht_grow : ∀ i, t i * ((c : ℝ) * (q : ℝ) * (w : ℝ) / α) ≤ t (i + 1))
        (_ht_half : ∀ i : ℕ, 1 ≤ i → (i : ℝ) ≤ 8 * (q : ℝ) / α + 1 → t i ≤ (m : ℝ) / 2)
        (S : Finset (Fin m → Out)) (hS : S.Nonempty)
        (_hε_lb : Real.sqrt (8 / (S.card : ℝ)) ≤ (2 : ℝ) ^ (-t 0))
        (_hdist : dist f.outputPMF (uniformOfFinset S hS) ≤ 1 - (2 : ℝ) ^ (-t 0)),
        let s := max 1 f.supportBound
        ∃ (k : ℕ) (D_k : Finset (Fin s → Word w)) (hD_k : D_k.Nonempty) (T : Finset (Fin m)),
          1 ≤ k ∧ (k : ℝ) ≤ 8 * (q : ℝ) / α + 1 ∧
          t k ≤ (T.card : ℝ) ∧
          Real.logb 2 (S.card : ℝ) - 8 * t (k - 1) * ((q : ℝ) * (w : ℝ) / α) ^ 2 ≤
            minEntropy ((uniformOfFinset D_k hD_k).map fun x =>
              f.eval (extendFin (fun _ => false) x)) ∧
          (∀ x ∈ D_k, f.eval (extendFin (fun _ => false) x) ∈ S) ∧
          ∀ i ∈ T, ∀ j ∈ T, i ≠ j →
            IsEpsIndep ((uniformOfFinset D_k hD_k).map fun x =>
                (f.eval (extendFin (fun _ => false) x) i,
                 f.eval (extendFin (fun _ => false) x) j))
              (5 * α) := by
  classical
  obtain ⟨c16, hc16, h16⟩ := theorem_16
  refine ⟨3 * c16, by omega, ?_⟩
  intro m w q hw hq Out _ f α hα_pos hα_le t ht0 ht_grow ht_half S hS hε_lb hdist s
  have hs_pos : 0 < s := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 f.supportBound)
  have hs_bound : f.supportBound ≤ s := le_max_right 1 f.supportBound
  let ff : FiniteForest m s w Out q := f.toFiniteForest s hs_pos
  have hff_eval : ∀ x : Fin s → Word w, ff.eval x = f.eval (extendFin (fun _ => false) x) :=
    f.toFiniteForest_eval hs_pos hs_bound
  have hout_eq := f.outputPMF_eq_toFiniteForest hs_pos hs_bound
  let ε : ℝ := (2 : ℝ) ^ (-t 0)
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos two_pos _
  obtain ⟨S₀, hS₀_pos, hS₀_sub, _, hS₀_mass, hS₀_minH⟩ :=
    lemma_15 f.outputPMF S hS hε_pos hε_lb hdist
  have hS₀_pos' : 0 < ∑ y ∈ S₀, (((uniformOfFintype (Fin s → Word w)).map ff.eval) y).toReal := by
    rwa [← hout_eq]
  let D : Finset (Fin s → Word w) := Finset.univ.filter fun x => ff.eval x ∈ S₀
  have hD : D.Nonempty := preimage_filter_nonempty ff.eval S₀ hS₀_pos'
  have hD_map : (uniformOfFinset D hD).map ff.eval = condFinsetPMF f.outputPMF S₀ hS₀_pos := by
    simpa only [hout_eq,
      D] using map_uniformOfFinset_preimage_eq_condFinsetPMF ff.eval S₀ hS₀_pos' hD
  have hD_card_div : (D.card : ℝ) / (Fintype.card (Fin s → Word w) : ℝ) =
      ∑ y ∈ S₀, (f.outputPMF y).toReal := by
    simpa only [hout_eq, D] using preimage_filter_card_div ff.eval S₀
  have hD_loss : entropyLoss D Finset.univ ≤ t 0 + 2 := by
    have hD_pos : (0 : ℝ) < (D.card : ℝ) := Nat.cast_pos.mpr hD.card_pos
    have huniv_pos : (0 : ℝ) < (Fintype.card (Fin s → Word w) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hratio : (Fintype.card (Fin s → Word w) : ℝ) / (D.card : ℝ) ≤ 4 / ε := by
      rw [div_le_div_iff₀ hD_pos hε_pos]
      have hmul := (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) huniv_pos).mp
        (by linarith : ε / 4 ≤ (D.card : ℝ) / (Fintype.card (Fin s → Word w) : ℝ))
      linarith
    have hlog4 : Real.logb 2 (4 / ε) = t 0 + 2 := by
      have h4 : (4 : ℝ) / ε = (2 : ℝ) ^ (t 0 + 2) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, Real.rpow_add two_pos]
        simp only [ε, Real.rpow_neg two_pos.le, div_inv_eq_mul, mul_comm]
      rw [h4, Real.logb_rpow two_pos (by norm_num)]
    rw [← hlog4]
    refine entropyLoss_le_logb_of_div_le hD Finset.univ_nonempty ?_
    simpa [Finset.card_univ] using hratio
  have hq_ge : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hw_ge : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hc_ge : (1 : ℝ) ≤ ((3 * c16 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 3 * c16)
  have hα_le1 : α ≤ 1 := hα_le.trans (div_le_one_of_le₀ hc_ge (by positivity))
  have ht_mono : ∀ n, t 0 ≤ t n := fun n => by
    induction n with
    | zero => exact le_rfl
    | succ n ihn =>
      have hqw : (1 : ℝ) ≤ (q : ℝ) * (w : ℝ) := by nlinarith
      have hfac : (1 : ℝ) ≤ ((3 * c16 : ℕ) : ℝ) * (q : ℝ) * (w : ℝ) / α := by
        rw [le_div_iff₀ hα_pos]; nlinarith
      exact ihn.trans ((le_mul_of_one_le_right (by linarith) hfac).trans (ht_grow n))
  let t' : ℕ → ℝ := fun i => if i = 0 then t 0 + 2 else t i
  have hα_le16 : α ≤ 1 / (c16 : ℝ) :=
    hα_le.trans (div_le_div_of_nonneg_left (by norm_num) (Nat.cast_pos.mpr hc16)
      (by exact_mod_cast (by omega : c16 ≤ 3 * c16)))
  have ht'_grow : ∀ i, t' i * ((c16 : ℝ) * (q : ℝ) * (w : ℝ) / α) ≤ t' (i + 1) := fun i => by
    cases i with
    | zero =>
      simp only [t', ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
      calc (t 0 + 2) * ((c16 : ℝ) * (q : ℝ) * (w : ℝ) / α)
        _ ≤ (3 * t 0) * ((c16 : ℝ) * (q : ℝ) * (w : ℝ) / α) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = t 0 * (((3 * c16 : ℕ) : ℝ) * (q : ℝ) * (w : ℝ) / α) := by push_cast; ring
        _ ≤ t 1 := ht_grow 0
    | succ i =>
      simp only [t', Nat.succ_ne_zero, ↓reduceIte]
      have hle : (c16 : ℝ) * (q : ℝ) * (w : ℝ) / α ≤
          ((3 * c16 : ℕ) : ℝ) * (q : ℝ) * (w : ℝ) / α := by
        refine div_le_div_of_nonneg_right ?_ hα_pos.le
        have h1 : (c16 : ℝ) ≤ ((3 * c16 : ℕ) : ℝ) := by exact_mod_cast (by omega : c16 ≤ 3 * c16)
        have : 0 ≤ (q : ℝ) * (w : ℝ) := by positivity
        nlinarith
      exact (mul_le_mul_of_nonneg_left hle (by linarith [ht_mono (i + 1)])).trans (ht_grow (i + 1))
  have ht'_half : ∀ i : ℕ, 1 ≤ i → (i : ℝ) ≤ 8 * (q : ℝ) / α + 1 → t' i ≤ (m : ℝ) / 2 :=
    fun i hi1 hi_le => by
      have hne : i ≠ 0 := by omega
      simpa [t', hne] using ht_half i hi1 hi_le
  obtain ⟨k, D_k, hD_k, T, hk1, hk_le, hsub, hT_card, hloss_D, _, hindep⟩ :=
    h16 hw hq ff hα_pos hα_le16 t' (by simp [t']; linarith) ht'_grow ht'_half D hD
      (by simpa [t'] using hD_loss)
  have hk_ne0 : k ≠ 0 := by omega
  have hminH_Dk :
      Real.logb 2 (S.card : ℝ) - 8 * t (k - 1) * ((q : ℝ) * (w : ℝ) / α) ^ 2 ≤
        minEntropy ((uniformOfFinset D_k hD_k).map fun x =>
          f.eval (extendFin (fun _ => false) x)) := by
    have hmap_ff : ((uniformOfFinset D_k hD_k).map fun x =>
        f.eval (extendFin (fun _ => false) x)) = (uniformOfFinset D_k hD_k).map ff.eval :=
      congrArg (PMF.map · _) (funext fun x => (hff_eval x).symm)
    rw [hmap_ff]
    have hdrop := minEntropy_map_uniformOfFinset_sub_entropyLoss hsub hD_k hD ff.eval
    rw [hD_map] at hdrop
    have hlog8 : Real.logb 2 (8 / ε ^ 2) = 3 + 2 * t 0 := by
      have h8 : (8 : ℝ) / ε ^ 2 = (2 : ℝ) ^ (3 + 2 * t 0) := by
        have hsq : ε ^ 2 = (2 : ℝ) ^ (-(2 * t 0)) := by
          rw [sq, ← Real.rpow_add two_pos]; congr 1; ring
        rw [hsq, show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, Real.rpow_add two_pos,
          Real.rpow_neg two_pos.le, div_inv_eq_mul]
      rw [h8, Real.logb_rpow two_pos (by norm_num)]
    rw [hlog8] at hS₀_minH
    have ht'_le : t' (k - 1) ≤ 3 * t (k - 1) := by
      by_cases h0 : k - 1 = 0 <;> simp only [t', h0, ↓reduceIte] <;> linarith [ht_mono (k - 1)]
    have hU2_ge1 : (1 : ℝ) ≤ ((q : ℝ) * (w : ℝ) / α) ^ 2 := by
      have : (1 : ℝ) ≤ (q : ℝ) * (w : ℝ) / α := by rw [le_div_iff₀ hα_pos]; nlinarith
      nlinarith
    have h32 : 3 + 2 * t 0 ≤ 5 * t (k - 1) * ((q : ℝ) * (w : ℝ) / α) ^ 2 :=
      (by linarith [ht_mono (k - 1)] : 3 + 2 * t 0 ≤ 5 * t (k - 1)).trans
        (le_mul_of_one_le_right (by linarith [ht_mono (k - 1)]) hU2_ge1)
    have hloss_D' : entropyLoss D_k D ≤ 3 * t (k - 1) * ((q : ℝ) * (w : ℝ) / α) ^ 2 :=
      hloss_D.trans (mul_le_mul_of_nonneg_right ht'_le (sq_nonneg _))
    linarith
  refine ⟨k, D_k, hD_k, T, hk1, hk_le, by simpa [t', hk_ne0] using hT_card, hminH_Dk,
    fun x hx => by rw [← hff_eval x]; exact hS₀_sub (Finset.mem_filter.mp (hsub hx)).2,
    fun i hi j hj hij => ?_⟩
  have heq : (fun x : Fin s → Word w =>
      (f.eval (extendFin (fun _ => false) x) i, f.eval (extendFin (fun _ => false) x) j)) =
      fun x => (ff.eval x i, ff.eval x j) := funext fun x => by rw [hff_eval x]
  rw [heq]; exact hindep i hi j hj hij

/-! ### 5. Counterexamples to Literal Unguarded Statements and Non-Vacuity Witnesses -/

/-- Counterexample showing that without an upper bound on the growth sequence `t`, the literal
statement of Theorem 14 (`paper.md:148-153`) fails for every constant `c ≥ 1` (take `m = 10`,
`w = 1`, `q = 1`, `α = 1 / c`, `S = Finset.univ`, `t i = (11 * c ^ 2) ^ i`, and the exact
depth-1 identity forest). -/
theorem theorem_14_counterexample_unbounded_t :
    ∀ c : ℕ, 1 ≤ c →
      ∃ (m w q : ℕ) (_hw : 1 ≤ w) (_hq : 1 ≤ q)
        (f : DepthQForest m w Bool q) (α : ℝ),
        2 ≤ m ∧
        (∃ x y, f.eval x ≠ f.eval y) ∧
        0 < α ∧ α ≤ 1 / (c : ℝ) ∧
        ∃ (t : ℕ → ℕ),
          1 ≤ t 0 ∧
          (∀ i, (t i : ℝ) * ((c : ℝ) * (q : ℝ) * (w : ℝ) / α) ≤ (t (i + 1) : ℝ)) ∧
          ∃ (S : Finset (Fin m → Bool)) (hS : S.Nonempty),
            Real.sqrt (8 / (S.card : ℝ)) ≤ (2 : ℝ) ^ (-(t 0 : ℝ)) ∧
            dist f.outputPMF (uniformOfFinset S hS) ≤ 1 - (2 : ℝ) ^ (-(t 0 : ℝ)) ∧
            ¬ ∃ (k : ℕ) (T : Finset (Fin m)), 1 ≤ k ∧ (t k : ℝ) ≤ (T.card : ℝ) := by
  classical
  intro c hc
  let f : DepthQForest 10 1 Bool 1 :=
    { trees := fun i => DTree.node i.1 fun word => DTree.leaf (word 0)
      depth_le := fun i => by
        simp only [DTree.depth_node]
        have hsup : Finset.univ.sup (fun a : Word 1 =>
            (DTree.leaf (a 0) : DTree ℕ (Word 1) Bool).depth) = 0 := by
          refine le_antisymm (Finset.sup_le fun a _ => by simp) (Nat.zero_le _)
        rw [hsup] }
  let α : ℝ := 1 / (c : ℝ)
  let t : ℕ → ℕ := fun i => (11 * c ^ 2) ^ i
  let S : Finset (Fin 10 → Bool) := Finset.univ
  have hS : S.Nonempty := Finset.univ_nonempty
  have hf_nc : ∃ x y, f.eval x ≠ f.eval y := by
    refine ⟨fun _ _ => false, fun _ _ => true, fun h => ?_⟩
    have h0 := congrFun h 0
    simp [f, DepthQForest.eval_apply] at h0
  refine ⟨10, 1, 1, le_rfl, le_rfl, f, α, by norm_num, hf_nc, by positivity, le_rfl,
    t, by simp [t], ?_, S, hS, ?_, ?_, ?_⟩
  · intro i
    have hstep : (c : ℝ) * ((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / α ≤ ((11 * c ^ 2 : ℕ) : ℝ) := by
      dsimp only [α]
      rw [Nat.cast_one, mul_one, mul_one, div_div_eq_mul_div, div_one, ← sq]
      push_cast
      nlinarith [sq_nonneg (c : ℝ)]
    have hrhs : (t i : ℝ) * ((11 * c ^ 2 : ℕ) : ℝ) = (t (i + 1) : ℝ) := by
      dsimp [t]; push_cast; rw [← pow_succ]
    calc (t i : ℝ) * ((c : ℝ) * (1 : ℕ) * (1 : ℕ) / α)
      _ ≤ (t i : ℝ) * ((11 * c ^ 2 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = (t (i + 1) : ℝ) := hrhs
  · have hcard : (S.card : ℝ) = 1024 := by
      simp [S, Finset.card_univ, Fintype.card_bool, Fintype.card_fin]
    rw [hcard]
    have hsqrt : Real.sqrt (8 / (1024 : ℝ)) ≤ 1 / 2 := by
      rw [Real.sqrt_le_iff]
      constructor <;> norm_num
    have hrpow : (2 : ℝ) ^ (-(t 0 : ℝ)) = 1 / 2 := by simp [t, Real.rpow_neg_one]
    linarith
  · have hout_eq : f.outputPMF = uniformOfFinset S hS := by
      have hsb : f.supportBound ≤ 10 := Finset.sup_le fun i _ => by
        simp only [f, dtreeMaxCoord_node]
        have hsup : Finset.univ.sup (fun a : Word 1 =>
            dtreeMaxCoord (DTree.leaf (a 0) : DTree ℕ (Word 1) Bool)) = 0 := by
          refine le_antisymm (Finset.sup_le fun a _ => by simp) (Nat.zero_le _)
        rw [hsup, Nat.max_zero]
        exact i.2
      rw [f.outputPMF_eq_map_uniform hsb]
      let e : (Fin 10 → Word 1) ≃ (Fin 10 → Bool) :=
        { toFun := fun x i => x i 0
          invFun := fun y i _ => y i
          left_inv := fun x => by
            funext i j; have : j = 0 := Subsingleton.elim _ _; subst this; rfl
          right_inv := fun _ => rfl }
      have hmap : (fun x : Fin 10 → Word 1 => f.eval (extendFin (fun _ => false) x)) = e := by
        funext x i
        simp [f, DepthQForest.eval_apply, e]
      rw [hmap, uniformOfFintype_map_equiv e]
      ext y
      simp [S, uniformOfFinset_apply, uniformOfFintype_apply]
    rw [hout_eq, dist_self]
    have hpow : (2 : ℝ) ^ (-(t 0 : ℝ)) = 1 / 2 := by simp [t, Real.rpow_neg_one]
    linarith
  · rintro ⟨k, T, hk1, hT⟩
    have h11 : (11 : ℝ) ≤ (t 1 : ℝ) := by
      have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
      have : (1 : ℝ) ≤ (c : ℝ) ^ 2 := by nlinarith
      simp only [t, pow_one, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
      nlinarith
    have ht_mono : (t 1 : ℝ) ≤ (t k : ℝ) := by
      dsimp only [t]
      push_cast
      exact pow_le_pow_right₀ (by
        have : 1 ≤ 11 * c ^ 2 := Nat.mul_pos (by norm_num) (pow_pos hc 2)
        exact_mod_cast this) hk1
    have hT_le : (T.card : ℝ) ≤ 10 := by
      exact_mod_cast (T.card_le_univ.trans_eq (Fintype.card_fin 10))
    linarith

/-- Counterexample showing that without an upper bound on `t`, the literal statement of Theorem 16
(`paper.md:224-229`, and hence Lemma 17 `paper.md:262-265`) fails for every `c ≥ 1` (take
`m = 10, s = 10, w = 1, q = 1, D = Finset.univ`, `t i = (11 * c^2)^i`, and the exact depth-1
identity forest). -/
theorem theorem_16_counterexample_unbounded_t :
    ∀ c : ℕ, 1 ≤ c →
      ∃ (m s w q : ℕ) (_hw : 1 ≤ w) (_hq : 1 ≤ q)
        (f : FiniteForest m s w Bool q) (α : ℝ),
        2 ≤ m ∧ 1 ≤ s ∧
        0 < α ∧ α ≤ 1 / (c : ℝ) ∧
        ∃ (t : ℕ → ℕ),
          1 ≤ t 0 ∧
          (∀ i, (t i : ℝ) * ((c : ℝ) * (q : ℝ) * (w : ℝ) / α) ≤ (t (i + 1) : ℝ)) ∧
          ∃ (D : Finset (Fin s → Word w)) (_hD : D.Nonempty),
            (∃ x ∈ D, ∃ y ∈ D, f.eval x ≠ f.eval y) ∧
            entropyLoss D Finset.univ ≤ (t 0 : ℝ) ∧
            ¬ ∃ (k : ℕ) (T : Finset (Fin m)), 1 ≤ k ∧ (t k : ℝ) ≤ (T.card : ℝ) := by
  intro c hc
  let f : FiniteForest 10 10 1 Bool 1 :=
    { trees := fun i => DTree.node i fun word => DTree.leaf (word 0)
      depth_le := fun i => by
        simp only [DTree.depth_node]
        have hsup : Finset.univ.sup (fun a : Word 1 =>
            (DTree.leaf (a 0) : DTree (Fin 10) (Word 1) Bool).depth) = 0 := by
          refine le_antisymm (Finset.sup_le fun a _ => by simp) (Nat.zero_le _)
        rw [hsup] }
  let α : ℝ := 1 / (c : ℝ)
  let t : ℕ → ℕ := fun i => (11 * c ^ 2) ^ i
  let D : Finset (Fin 10 → Word 1) := Finset.univ
  have hf_nc : ∃ x ∈ D, ∃ y ∈ D, f.eval x ≠ f.eval y := by
    refine ⟨fun _ _ => false, Finset.mem_univ _, fun _ _ => true, Finset.mem_univ _, fun h => ?_⟩
    have h0 := congrFun h 0
    simp [f, FiniteForest.eval_apply] at h0
  refine ⟨10, 10, 1, 1, le_rfl, le_rfl, f, α, by norm_num, by norm_num, by positivity, le_rfl,
    t, by simp [t], ?_, D, Finset.univ_nonempty, hf_nc, ?_, ?_⟩
  · intro i
    have hstep : (c : ℝ) * ((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / α ≤ ((11 * c ^ 2 : ℕ) : ℝ) := by
      dsimp only [α]
      rw [Nat.cast_one, mul_one, mul_one, div_div_eq_mul_div, div_one, ← sq]
      push_cast
      nlinarith [sq_nonneg (c : ℝ)]
    have hrhs : (t i : ℝ) * ((11 * c ^ 2 : ℕ) : ℝ) = (t (i + 1) : ℝ) := by
      dsimp [t]; push_cast; rw [← pow_succ]
    calc (t i : ℝ) * ((c : ℝ) * (1 : ℕ) * (1 : ℕ) / α)
      _ ≤ (t i : ℝ) * ((11 * c ^ 2 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = (t (i + 1) : ℝ) := hrhs
  · rw [entropyLoss_self Finset.univ_nonempty]; simp [t]
  · rintro ⟨k, T, hk1, hT⟩
    have h11 : (11 : ℝ) ≤ (t 1 : ℝ) := by
      have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
      have : (1 : ℝ) ≤ (c : ℝ) ^ 2 := by nlinarith
      simp only [t, pow_one, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
      nlinarith
    have ht_mono : (t 1 : ℝ) ≤ (t k : ℝ) := by
      dsimp only [t]
      push_cast
      exact pow_le_pow_right₀ (by
        have : 1 ≤ 11 * c ^ 2 := Nat.mul_pos (by norm_num) (pow_pos hc 2)
        exact_mod_cast this) hk1
    have hT_le : (T.card : ℝ) ≤ 10 := by
      exact_mod_cast (T.card_le_univ.trans_eq (Fintype.card_fin 10))
    linarith

private def Thm14Body (m w q : ℕ) (f : DepthQForest m w Bool q) (α : ℝ) (t : ℕ → ℝ)
    (S : Finset (Fin m → Bool)) : Prop :=
  let s := max 1 f.supportBound
  ∃ (k : ℕ) (D_k : Finset (Fin s → Word w)) (hD_k : D_k.Nonempty) (T : Finset (Fin m)),
    1 ≤ k ∧ (k : ℝ) ≤ 8 * (q : ℝ) / α + 1 ∧ t k ≤ (T.card : ℝ) ∧
    Real.logb 2 (S.card : ℝ) - 8 * t (k - 1) * ((q : ℝ) * (w : ℝ) / α) ^ 2 ≤
      minEntropy ((uniformOfFinset D_k hD_k).map fun x =>
        f.eval (extendFin (fun _ => false) x)) ∧
    (∀ x ∈ D_k, f.eval (extendFin (fun _ => false) x) ∈ S) ∧
    ∀ i ∈ T, ∀ j ∈ T, i ≠ j →
      IsEpsIndep ((uniformOfFinset D_k hD_k).map fun x =>
          (f.eval (extendFin (fun _ => false) x) i,
           f.eval (extendFin (fun _ => false) x) j))
        (5 * α)

private def Thm16Body (m s w q : ℕ) (f : FiniteForest m s w Bool q) (α : ℝ) (t : ℕ → ℝ)
    (D : Finset (Fin s → Word w)) : Prop :=
  ∃ (k : ℕ) (D_k : Finset (Fin s → Word w)) (hD_k : D_k.Nonempty) (T : Finset (Fin m)),
    1 ≤ k ∧ (k : ℝ) ≤ 8 * (q : ℝ) / α + 1 ∧ D_k ⊆ D ∧ t k ≤ (T.card : ℝ) ∧
    entropyLoss D_k D ≤ t (k - 1) * ((q : ℝ) * (w : ℝ) / α) ^ 2 ∧
    entropyLoss D_k Finset.univ ≤ t (k - 1) * ((q : ℝ) * (w : ℝ) / α) ^ 2 ∧
    ∀ i ∈ T, ∀ j ∈ T, i ≠ j →
      IsEpsIndep ((uniformOfFinset D_k hD_k).map fun x => (f.eval x i, f.eval x j)) (5 * α)

/-- Non-degenerate joint-hypothesis witness inhabiting `theorem_14` for its existential
constant `c = Classical.choose theorem_14.{0}`, with `2 ≤ m`, `w = 1`, `q = 1`, `5 * α < 1`,
and a non-constant depth-1 identity forest. -/
private theorem theorem_14_nonvacuous :
    let c := Classical.choose theorem_14.{0}
    ∃ (m w q : ℕ) (f : DepthQForest m w Bool q) (α : ℝ) (t : ℕ → ℝ)
      (S : Finset (Fin m → Bool)) (hS : S.Nonempty),
      1 ≤ c ∧ 2 ≤ m ∧ 1 ≤ w ∧ 1 ≤ q ∧
      0 < α ∧ α ≤ 1 / (c : ℝ) ∧ 5 * α < 1 ∧ 1 ≤ t 0 ∧
      (∃ x y, f.eval x ≠ f.eval y) ∧
      (∀ i, t i * ((c : ℝ) * (q : ℝ) * (w : ℝ) / α) ≤ t (i + 1)) ∧
      (∀ i : ℕ, 1 ≤ i → (i : ℝ) ≤ 8 * (q : ℝ) / α + 1 → t i ≤ (m : ℝ) / 2) ∧
      Real.sqrt (8 / (S.card : ℝ)) ≤ (2 : ℝ) ^ (-t 0) ∧
      dist f.outputPMF (uniformOfFinset S hS) ≤ 1 - (2 : ℝ) ^ (-t 0) ∧
      Thm14Body m w q f α t S := by
  classical
  let c : ℕ := Classical.choose theorem_14.{0}
  have hc_spec := Classical.choose_spec theorem_14.{0}
  have hc : 1 ≤ c := hc_spec.1
  let α : ℝ := 1 / (6 * (c : ℝ))
  let N : ℕ := 48 * c + 1
  let B : ℕ := 6 * c ^ 2
  let m : ℕ := max 10 (2 * B ^ N)
  let t : ℕ → ℝ := fun i => (B : ℝ) ^ i
  let f : DepthQForest m 1 Bool 1 :=
    { trees := fun i => DTree.node i.1 fun word => DTree.leaf (word 0)
      depth_le := fun i => by
        simp only [DTree.depth_node]
        have hsup : Finset.univ.sup (fun a : Word 1 =>
            (DTree.leaf (a 0) : DTree ℕ (Word 1) Bool).depth) = 0 := by
          refine le_antisymm (Finset.sup_le fun a _ => by simp) (Nat.zero_le _)
        rw [hsup] }
  let S : Finset (Fin m → Bool) := Finset.univ
  have hS : S.Nonempty := Finset.univ_nonempty
  have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hα_le : α ≤ 1 / (c : ℝ) := by
    dsimp [α]
    exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  have h5α : 5 * α < 1 := by
    dsimp [α]
    rw [mul_one_div, div_lt_one (by linarith)]
    linarith
  have ht0 : 1 ≤ t 0 := by simp [t]
  have hf_nc : ∃ x y, f.eval x ≠ f.eval y := by
    refine ⟨fun _ _ => false, fun _ _ => true, fun h => ?_⟩
    have h0 := congrFun h ⟨0, by dsimp [m]; omega⟩
    simp [f, DepthQForest.eval_apply] at h0
  have ht_grow : ∀ i, t i * ((c : ℝ) * ((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / α) ≤ t (i + 1) := by
    intro i
    have hstep : (c : ℝ) * ((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / α = (B : ℝ) := by
      dsimp only [α, B]
      rw [Nat.cast_one, mul_one, mul_one, div_div_eq_mul_div, div_one]
      push_cast; ring
    exact le_of_eq <| calc t i * ((c : ℝ) * (1 : ℕ) * (1 : ℕ) / α)
      _ = t i * (B : ℝ) := by rw [hstep]
      _ = t (i + 1) := by dsimp [t]; rw [← pow_succ]
  have ht_half : ∀ i : ℕ, 1 ≤ i → (i : ℝ) ≤ 8 * ((1 : ℕ) : ℝ) / α + 1 → t i ≤ (m : ℝ) / 2 := by
    intro i _ hi_le
    have hi_leN : i ≤ N := by
      have h1 : (i : ℝ) ≤ (N : ℝ) := by
        dsimp only [α, N] at hi_le ⊢
        rw [Nat.cast_one, mul_one, div_div_eq_mul_div, div_one] at hi_le
        push_cast; linarith
      exact_mod_cast h1
    have hB1 : 1 ≤ B := by dsimp [B]; exact Nat.mul_pos (by norm_num) (pow_pos hc 2)
    have hpow : B ^ i ≤ B ^ N := Nat.pow_le_pow_right hB1 hi_leN
    have hm_ge : 2 * B ^ i ≤ m := (Nat.mul_le_mul_left 2 hpow).trans (le_max_right _ _)
    have hmR : (2 : ℝ) * (B : ℝ) ^ i ≤ (m : ℝ) := by exact_mod_cast hm_ge
    dsimp only [t]; linarith
  have hε_lb : Real.sqrt (8 / (S.card : ℝ)) ≤ (2 : ℝ) ^ (-t 0) := by
    have hm10 : 10 ≤ m := le_max_left _ _
    have hcard_ge : (1024 : ℝ) ≤ (S.card : ℝ) := by
      have h2 : 2 ^ 10 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm10
      have hcard : S.card = 2 ^ m := by
        simp [S, Finset.card_univ, Fintype.card_bool, Fintype.card_fin]
      rw [hcard]
      have h1024 : 1024 ≤ 2 ^ m := le_trans (by norm_num) h2
      exact_mod_cast h1024
    have hdiv_le : 8 / (S.card : ℝ) ≤ 8 / (1024 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hcard_ge
    have hsqrt : Real.sqrt (8 / (S.card : ℝ)) ≤ 1 / 2 := by
      refine (Real.sqrt_le_sqrt hdiv_le).trans ?_
      rw [Real.sqrt_le_iff]
      constructor <;> norm_num
    have hrpow : (2 : ℝ) ^ (-t 0) = 1 / 2 := by simp [t, Real.rpow_neg_one]
    linarith
  have hdist : dist f.outputPMF (uniformOfFinset S hS) ≤ 1 - (2 : ℝ) ^ (-t 0) := by
    have hout_eq : f.outputPMF = uniformOfFinset S hS := by
      have hsb : f.supportBound ≤ m := Finset.sup_le fun i _ => by
        simp only [f, dtreeMaxCoord_node]
        have hsup : Finset.univ.sup (fun a : Word 1 =>
            dtreeMaxCoord (DTree.leaf (a 0) : DTree ℕ (Word 1) Bool)) = 0 := by
          refine le_antisymm (Finset.sup_le fun a _ => by simp) (Nat.zero_le _)
        rw [hsup, Nat.max_zero]
        exact i.2
      rw [f.outputPMF_eq_map_uniform hsb]
      let e : (Fin m → Word 1) ≃ (Fin m → Bool) :=
        { toFun := fun x i => x i 0
          invFun := fun y i _ => y i
          left_inv := fun x => by
            funext i j; have : j = 0 := Subsingleton.elim _ _; subst this; rfl
          right_inv := fun _ => rfl }
      have hmap : (fun x : Fin m → Word 1 => f.eval (extendFin (fun _ => false) x)) = e := by
        funext x i
        simp [f, DepthQForest.eval_apply, e]
      rw [hmap, uniformOfFintype_map_equiv e]
      ext y
      simp [S, uniformOfFinset_apply, uniformOfFintype_apply]
    rw [hout_eq, dist_self]
    have hrpow : (2 : ℝ) ^ (-t 0) = 1 / 2 := by simp [t, Real.rpow_neg_one]
    linarith
  have hm_ge2 : 2 ≤ m := le_trans (by norm_num) (le_max_left 10 _)
  have hw_ge1 : 1 ≤ (1 : ℕ) := le_rfl
  have hq_ge1 : 1 ≤ (1 : ℕ) := le_rfl
  have hwit : Thm14Body m 1 1 f α t S :=
    @And.right _ _ hc_spec m 1 1 hw_ge1 hq_ge1 Bool inferInstance f α hα_pos hα_le t ht0
      ht_grow ht_half S hS hε_lb hdist
  exact ⟨m, 1, 1, f, α, t, S, hS, hc, hm_ge2, hw_ge1, hq_ge1, hα_pos, hα_le, h5α, ht0, hf_nc,
    ht_grow, ht_half, hε_lb, hdist, hwit⟩

/-- Non-degenerate joint-hypothesis witness inhabiting `theorem_16` for its existential
constant `c = Classical.choose theorem_16.{0}`, with `2 ≤ m`, `1 ≤ s`, `w = 1`, `q = 1`,
`5 * α < 1`, and an exact depth-1 identity forest non-constant on `D`. -/
private theorem theorem_16_nonvacuous :
    let c := Classical.choose theorem_16.{0}
    ∃ (m s w q : ℕ) (f : FiniteForest m s w Bool q) (α : ℝ) (t : ℕ → ℝ)
      (D : Finset (Fin s → Word w)),
      1 ≤ c ∧ 2 ≤ m ∧ 1 ≤ s ∧ 1 ≤ w ∧ 1 ≤ q ∧
      0 < α ∧ α ≤ 1 / (c : ℝ) ∧ 5 * α < 1 ∧ 0 < t 0 ∧
      (∀ i, t i * ((c : ℝ) * (q : ℝ) * (w : ℝ) / α) ≤ t (i + 1)) ∧
      (∀ i : ℕ, 1 ≤ i → (i : ℝ) ≤ 8 * (q : ℝ) / α + 1 → t i ≤ (m : ℝ) / 2) ∧
      D.Nonempty ∧
      (∃ x ∈ D, ∃ y ∈ D, f.eval x ≠ f.eval y) ∧
      entropyLoss D Finset.univ ≤ t 0 ∧
      Thm16Body m s w q f α t D := by
  let c : ℕ := Classical.choose theorem_16.{0}
  have hc_spec := Classical.choose_spec theorem_16.{0}
  have hc : 1 ≤ c := hc_spec.1
  let α : ℝ := 1 / (6 * (c : ℝ))
  let N : ℕ := 48 * c + 1
  let B : ℕ := 6 * c ^ 2
  let m : ℕ := max 2 (2 * B ^ N)
  let t : ℕ → ℝ := fun i => (B : ℝ) ^ i
  let f : FiniteForest m m 1 Bool 1 :=
    { trees := fun i => DTree.node i fun word => DTree.leaf (word 0)
      depth_le := fun i => by
        simp only [DTree.depth_node]
        have hsup : Finset.univ.sup (fun a : Word 1 =>
            (DTree.leaf (a 0) : DTree (Fin m) (Word 1) Bool).depth) = 0 := by
          refine le_antisymm (Finset.sup_le fun a _ => by simp) (Nat.zero_le _)
        rw [hsup] }
  let D : Finset (Fin m → Word 1) := Finset.univ
  have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hα_le : α ≤ 1 / (c : ℝ) := by
    dsimp [α]
    exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  have h5α : 5 * α < 1 := by
    dsimp [α]
    rw [mul_one_div, div_lt_one (by linarith)]
    linarith
  have ht0 : 0 < t 0 := by simp [t]
  have hf_nc : ∃ x ∈ D, ∃ y ∈ D, f.eval x ≠ f.eval y := by
    refine ⟨fun _ _ => false, Finset.mem_univ _, fun _ _ => true, Finset.mem_univ _, fun h => ?_⟩
    have h0 := congrFun h ⟨0, by dsimp [m]; omega⟩
    simp [f, FiniteForest.eval_apply] at h0
  have ht_grow : ∀ i, t i * ((c : ℝ) * ((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / α) ≤ t (i + 1) := by
    intro i
    have hstep : (c : ℝ) * ((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / α = (B : ℝ) := by
      dsimp only [α, B]
      rw [Nat.cast_one, mul_one, mul_one, div_div_eq_mul_div, div_one]
      push_cast; ring
    exact le_of_eq <| calc t i * ((c : ℝ) * (1 : ℕ) * (1 : ℕ) / α)
      _ = t i * (B : ℝ) := by rw [hstep]
      _ = t (i + 1) := by dsimp [t]; rw [← pow_succ]
  have ht_half : ∀ i : ℕ, 1 ≤ i → (i : ℝ) ≤ 8 * ((1 : ℕ) : ℝ) / α + 1 → t i ≤ (m : ℝ) / 2 := by
    intro i _ hi_le
    have hi_leN : i ≤ N := by
      have h1 : (i : ℝ) ≤ (N : ℝ) := by
        dsimp only [α, N] at hi_le ⊢
        rw [Nat.cast_one, mul_one, div_div_eq_mul_div, div_one] at hi_le
        push_cast; linarith
      exact_mod_cast h1
    have hB1 : 1 ≤ B := by dsimp [B]; exact Nat.mul_pos (by norm_num) (pow_pos hc 2)
    have hpow : B ^ i ≤ B ^ N := Nat.pow_le_pow_right hB1 hi_leN
    have hm_ge : 2 * B ^ i ≤ m := (Nat.mul_le_mul_left 2 hpow).trans (le_max_right _ _)
    have hmR : (2 : ℝ) * (B : ℝ) ^ i ≤ (m : ℝ) := by exact_mod_cast hm_ge
    dsimp only [t]; linarith
  have hloss : entropyLoss D Finset.univ ≤ t 0 := by
    rw [entropyLoss_self Finset.univ_nonempty]; simp [t]
  have hm_ge2 : 2 ≤ m := le_max_left _ _
  have hs_ge1 : 1 ≤ m := le_trans (by norm_num) hm_ge2
  have hw_ge1 : 1 ≤ (1 : ℕ) := le_rfl
  have hq_ge1 : 1 ≤ (1 : ℕ) := le_rfl
  have hwit : Thm16Body m m 1 1 f α t D :=
    @And.right _ _ hc_spec m m 1 1 hw_ge1 hq_ge1 Bool inferInstance f α hα_pos hα_le t ht0
      ht_grow ht_half D Finset.univ_nonempty hloss
  exact ⟨m, m, 1, 1, f, α, t, D, hc, hm_ge2, hs_ge1, hw_ge1, hq_ge1, hα_pos, hα_le, h5α, ht0,
    ht_grow, ht_half, Finset.univ_nonempty, hf_nc, hloss, hwit⟩

end Papers.lipics_ccc_2023_26
