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

import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rank Comet Lemma and Central Binomial Tail Estimates

This module proves the central binomial and uniform Boolean sum bounds
(`choose_two_mul_div_four_pow_le`, `choose_div_two_pow_le`, `uniform_sum_ge_lower`,
`uniform_sum_lt_half_lower`, `uniform_sum_chebyshev`), the conditional entropy block restriction
helper `condEntropy_subinterval_of_block`, and Lemma 23 (`lemma_23`) of Viola's CCC 2023 paper.
-/

public section

namespace Papers.lipics_ccc_2023_26

open scoped BigOperators Cslib.Probability.PMF
open PaperLib.CellProbe Cslib.Probability.PMF

/-! ### 1. Central Binomial Bound and Uniform Boolean Sum Tails -/

/-- Central binomial estimate: `C(2n, n) / 4^n ≤ 1 / √(2n + 1)`. -/
theorem choose_two_mul_div_four_pow_le (n : ℕ) :
    (Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n ≤ 1 / Real.sqrt (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hrec : Nat.choose (2 * (n + 1)) (n + 1) * (n + 1) =
        2 * (2 * n + 1) * Nat.choose (2 * n) n := by
      have h1 : (2 * n + 1) * Nat.choose (2 * n) n =
          Nat.choose (2 * n + 1) (n + 1) * (n + 1) := Nat.add_one_mul_choose_eq (2 * n) n
      have h2 : Nat.choose (2 * n + 1) (n + 1) = Nat.choose (2 * n + 1) n := by
        rw [← Nat.choose_symm (show n ≤ 2 * n + 1 by omega)]
        congr 1; omega
      have h3 : Nat.choose (2 * (n + 1)) (n + 1) =
          Nat.choose (2 * n + 1) n + Nat.choose (2 * n + 1) (n + 1) := by
        rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.choose_succ_succ]
      rw [h3, ← h2]
      linarith
    have hrecR : (Nat.choose (2 * (n + 1)) (n + 1) : ℝ) =
        (2 * (n : ℝ) + 1) / ((n : ℝ) + 1) * (2 * (Nat.choose (2 * n) n : ℝ)) := by
      have hcast : (Nat.choose (2 * (n + 1)) (n + 1) : ℝ) * ((n : ℝ) + 1) =
          2 * (2 * (n : ℝ) + 1) * (Nat.choose (2 * n) n : ℝ) := by exact_mod_cast hrec
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hn1]
      linarith
    have hstep : (Nat.choose (2 * (n + 1)) (n + 1) : ℝ) / (4 : ℝ) ^ (n + 1) =
        ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2)) *
          ((Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n) := by
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have h2n2 : 2 * (n : ℝ) + 2 ≠ 0 := by positivity
      rw [hrecR, pow_succ]
      field_simp [hn1, h2n2]
      ring
    rw [hstep]
    have hle1 : ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2)) *
        ((Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n) ≤
        ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2)) * (1 / Real.sqrt (2 * n + 1)) := by
      gcongr
    refine hle1.trans ?_
    have hpos1 : 0 < 2 * (n : ℝ) + 1 := by positivity
    have hsqrt_le : Real.sqrt (2 * (n : ℝ) + 1) * Real.sqrt (2 * (n : ℝ) + 3) ≤
        2 * (n : ℝ) + 2 := by
      rw [← Real.sqrt_mul hpos1.le]
      calc Real.sqrt ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3))
          ≤ Real.sqrt ((2 * (n : ℝ) + 2) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = 2 * (n : ℝ) + 2 := Real.sqrt_sq (by positivity)
    have h_eq : ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2)) * (1 / Real.sqrt (2 * n + 1)) =
        Real.sqrt (2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2) := by
      have hs1 : Real.sqrt (2 * (n : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr hpos1).ne'
      have h22 : 2 * (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hs1, h22]
      rw [Real.sq_sqrt hpos1.le]
    rw [h_eq]
    push_cast
    rw [div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr (by positivity))]
    simpa [show (2 * ((n : ℝ) + 1) + 1) = 2 * (n : ℝ) + 3 by ring, one_mul] using hsqrt_le

/-- Binomial tail bound: `C(m, k) / 2^m ≤ 1 / √(m + 1)` for all `m k : ℕ`. -/
theorem choose_div_two_pow_le (m k : ℕ) :
    (Nat.choose m k : ℝ) / (2 : ℝ) ^ m ≤ 1 / Real.sqrt (m + 1) := by
  have hmid : (Nat.choose m k : ℝ) ≤ (Nat.choose m (m / 2) : ℝ) := by
    exact_mod_cast Nat.choose_le_middle k m
  refine (div_le_div_of_nonneg_right hmid (by positivity)).trans ?_
  rcases Nat.even_or_odd m with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · have hhalf : (n + n) / 2 = n := by omega
    have hpow : (2 : ℝ) ^ (n + n) = (4 : ℝ) ^ n := by
      rw [show n + n = 2 * n by omega, pow_mul]; norm_num
    rw [hhalf, hpow, show (n + n : ℕ) = 2 * n by omega]
    exact_mod_cast choose_two_mul_div_four_pow_le n
  · have hhalf : (2 * n + 1) / 2 = n := by omega
    have hsymm : Nat.choose (2 * n + 1) (n + 1) = Nat.choose (2 * n + 1) n := by
      rw [← Nat.choose_symm (show n ≤ 2 * n + 1 by omega)]
      congr 1; omega
    have h2 : 2 * Nat.choose (2 * n + 1) n = Nat.choose (2 * (n + 1)) (n + 1) := by
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.choose_succ_succ, hsymm]
      omega
    rw [hhalf]
    have hpow : (2 : ℝ) ^ (2 * n + 1) = (4 : ℝ) ^ n * 2 := by
      rw [pow_succ, pow_mul]; norm_num
    have hrewrite : (Nat.choose (2 * n + 1) n : ℝ) / (2 : ℝ) ^ (2 * n + 1) =
        (Nat.choose (2 * (n + 1)) (n + 1) : ℝ) / (4 : ℝ) ^ (n + 1) := by
      have h2R : (2 : ℝ) * (Nat.choose (2 * n + 1) n : ℝ) =
          (Nat.choose (2 * (n + 1)) (n + 1) : ℝ) := by exact_mod_cast h2
      rw [hpow, pow_succ, ← h2R]
      ring
    rw [hrewrite]
    refine (choose_two_mul_div_four_pow_le (n + 1)).trans ?_
    gcongr
    push_cast
    linarith

private def boolWeight {m : ℕ} (u : Fin m → Bool) : ℕ :=
  (Finset.univ.filter fun k : Fin m => u k = true).card

private theorem sum_ite_bool_eq_boolWeight {m : ℕ} (u : Fin m → Bool) :
    (∑ k : Fin m, if u k then (1 : ℝ) else 0) = (boolWeight u : ℝ) := by
  simp [boolWeight]

private theorem boolWeight_not {m : ℕ} (u : Fin m → Bool) :
    boolWeight (fun k => !(u k)) = m - boolWeight u := by
  have hdisj : Disjoint (Finset.univ.filter fun k : Fin m => u k = true)
      (Finset.univ.filter fun k : Fin m => (!(u k)) = true) := by
    rw [Finset.disjoint_filter]
    intro k _ h1 h2
    simp [h1] at h2
  have hunion : (Finset.univ.filter fun k : Fin m => u k = true) ∪
      (Finset.univ.filter fun k : Fin m => (!(u k)) = true) = Finset.univ := by
    ext k
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases u k <;> simp
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, Fintype.card_fin] at hcard
  change m = boolWeight u + boolWeight (fun k => !(u k)) at hcard
  omega

private theorem card_filter_boolWeight_eq {m k : ℕ} :
    (Finset.univ.filter fun u : Fin m → Bool => boolWeight u = k).card = Nat.choose m k := by
  let e : (Fin m → Bool) ≃ Finset (Fin m) :=
    { toFun := fun u => Finset.univ.filter fun i => u i = true
      invFun := fun s i => decide (i ∈ s)
      left_inv := fun u => by
        funext i
        cases hi : u i <;> simp [hi]
      right_inv := fun s => by
        ext i
        simp }
  have hmap : (Finset.univ.filter fun u : Fin m → Bool => boolWeight u = k).card =
      (Finset.univ.filter fun s : Finset (Fin m) => s.card = k).card := by
    refine Finset.card_bij (fun u _ => e u) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact hu
    · intro u _ v _ huv
      exact e.injective huv
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      refine ⟨e.symm s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply s⟩
      change (e (e.symm s)).card = k
      rwa [e.apply_symm_apply]
  rw [hmap]
  have hpow : (Finset.univ.filter fun s : Finset (Fin m) => s.card = k) =
      Finset.powersetCard k (Finset.univ : Finset (Fin m)) := by
    ext s
    simp [Finset.mem_powersetCard]
  rw [hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private theorem uniform_bool_sum_filter {m : ℕ} (P : (Fin m → Bool) → Prop) [DecidablePred P] :
    ∑ u ∈ Finset.univ.filter P, ((uniformOfFintype (Fin m → Bool) u).toReal) =
      ((Finset.univ.filter P).card : ℝ) / (2 : ℝ) ^ m := by
  have hterm : ∀ u : Fin m → Bool,
      ((uniformOfFintype (Fin m → Bool) u).toReal) = ((2 : ℝ) ^ m)⁻¹ := by
    intro u
    rw [uniformOfFintype_apply]
    simp [Fintype.card_bool, Fintype.card_fin]
  simp_rw [hterm, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

private theorem card_bool_symm {m : ℕ} (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ w ≤ m, (P w ↔ Q (m - w))) :
    (Finset.univ.filter fun u : Fin m → Bool => P (boolWeight u)).card =
      (Finset.univ.filter fun u : Fin m → Bool => Q (boolWeight u)).card := by
  refine Finset.card_bij (fun u _ k => !(u k)) ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    rw [boolWeight_not]
    have hle : boolWeight u ≤ m := by
      simpa [boolWeight, Fintype.card_fin] using
        Finset.card_filter_le (Finset.univ : Finset (Fin m)) (fun k => u k = true)
    exact (hPQ (boolWeight u) hle).mp hu
  · intro u _ v _ huv
    funext k
    have hk := congrFun huv k
    simpa using hk
  · intro v hv
    refine ⟨fun k => !(v k), ?_, funext fun k => by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    have hle : boolWeight v ≤ m := by
      simpa [boolWeight, Fintype.card_fin] using
        Finset.card_filter_le (Finset.univ : Finset (Fin m)) (fun k => v k = true)
    have hsub : m - (m - boolWeight v) = boolWeight v := by omega
    rw [boolWeight_not]
    exact (hPQ (m - boolWeight v) (by omega)).mpr (by simpa [hsub] using hv)

/-- Lower tail bound for uniform Boolean sums above `m / 2 + δ`. -/
theorem uniform_sum_ge_lower (m : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    1 / 2 - (δ + 1) / Real.sqrt (m + 1) ≤
      ∑ u ∈ Finset.univ.filter (fun u : Fin m → Bool =>
        (m : ℝ) / 2 + δ ≤ ∑ k, if u k then (1 : ℝ) else 0),
        ((uniformOfFintype (Fin m → Bool) u).toReal) := by
  simp_rw [sum_ite_bool_eq_boolWeight, uniform_bool_sum_filter]
  have hsymm : (Finset.univ.filter fun u : Fin m → Bool => (m : ℝ) / 2 ≤ (boolWeight u : ℝ)).card =
      (Finset.univ.filter fun u : Fin m → Bool => (boolWeight u : ℝ) ≤ (m : ℝ) / 2).card := by
    refine card_bool_symm (fun w => (m : ℝ) / 2 ≤ (w : ℝ)) (fun w => (w : ℝ) ≤ (m : ℝ) / 2) ?_
    intro w hw
    rw [Nat.cast_sub hw]
    constructor <;> intro h <;> linarith
  have hcover : (2 : ℕ) ^ m ≤
      (Finset.univ.filter fun u : Fin m → Bool => (m : ℝ) / 2 ≤ (boolWeight u : ℝ)).card +
      (Finset.univ.filter fun u : Fin m → Bool => (boolWeight u : ℝ) ≤ (m : ℝ) / 2).card := by
    have hunion : (Finset.univ.filter fun u : Fin m → Bool => (m : ℝ) / 2 ≤ (boolWeight u : ℝ)) ∪
        (Finset.univ.filter fun u : Fin m → Bool => (boolWeight u : ℝ) ≤ (m : ℝ) / 2) =
        Finset.univ := by
      ext u
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact le_total _ _
    have hle := Finset.card_union_le
      (Finset.univ.filter fun u : Fin m → Bool => (m : ℝ) / 2 ≤ (boolWeight u : ℝ))
      (Finset.univ.filter fun u : Fin m → Bool => (boolWeight u : ℝ) ≤ (m : ℝ) / 2)
    rw [hunion, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hle
    exact hle
  have hge_half : (1 / 2 : ℝ) ≤
      ((Finset.univ.filter fun u : Fin m → Bool =>
        (m : ℝ) / 2 ≤ (boolWeight u : ℝ)).card : ℝ) / (2 : ℝ) ^ m := by
    have hcard : (2 : ℝ) ^ m ≤ 2 *
        ((Finset.univ.filter fun u : Fin m → Bool =>
          (m : ℝ) / 2 ≤ (boolWeight u : ℝ)).card : ℝ) := by
      have hc : (2 : ℕ) ^ m ≤ 2 *
          (Finset.univ.filter fun u : Fin m → Bool => (m : ℝ) / 2 ≤ (boolWeight u : ℝ)).card := by
        linarith [hcover, hsymm]
      exact_mod_cast hc
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  let k₀ : ℕ := Nat.ceil ((m : ℝ) / 2)
  let mid : Finset (Fin m → Bool) := Finset.univ.filter fun u : Fin m → Bool =>
    (m : ℝ) / 2 ≤ (boolWeight u : ℝ) ∧ (boolWeight u : ℝ) < (m : ℝ) / 2 + δ
  have hpart : (Finset.univ.filter fun u : Fin m → Bool => (m : ℝ) / 2 ≤ (boolWeight u : ℝ)).card ≤
      (Finset.univ.filter fun u : Fin m → Bool =>
        (m : ℝ) / 2 + δ ≤ (boolWeight u : ℝ)).card + mid.card := by
    have hsub : (Finset.univ.filter fun u : Fin m → Bool => (m : ℝ) / 2 ≤ (boolWeight u : ℝ)) ⊆
        (Finset.univ.filter fun u : Fin m → Bool => (m : ℝ) / 2 + δ ≤ (boolWeight u : ℝ)) ∪
          mid := by
      intro u hu
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, mid] at hu ⊢
      rcases le_or_gt ((m : ℝ) / 2 + δ) (boolWeight u : ℝ) with h1 | h1
      · exact Or.inl h1
      · exact Or.inr ⟨hu, h1⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hmid_sub : mid ⊆ (Finset.Ico k₀ (k₀ + Nat.ceil δ)).biUnion
      (fun k => Finset.univ.filter fun u : Fin m → Bool => boolWeight u = k) := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mid] at hu
    simp only [Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨boolWeight u, ⟨Nat.ceil_le.mpr hu.1, ?_⟩, rfl⟩
    have hk0 : (m : ℝ) / 2 ≤ (k₀ : ℝ) := Nat.le_ceil _
    have hceil : δ ≤ (Nat.ceil δ : ℝ) := Nat.le_ceil δ
    have hltR : (boolWeight u : ℝ) < ((k₀ + Nat.ceil δ : ℕ) : ℝ) := by
      push_cast
      linarith [hu.2, hk0, hceil]
    exact_mod_cast hltR
  have hmid_bound : (mid.card : ℝ) / (2 : ℝ) ^ m ≤ (δ + 1) / Real.sqrt (m + 1) := by
    calc (mid.card : ℝ) / (2 : ℝ) ^ m
        ≤ (((Finset.Ico k₀ (k₀ + Nat.ceil δ)).biUnion
            (fun k => Finset.univ.filter fun u : Fin m → Bool => boolWeight u = k)).card : ℝ) /
            (2 : ℝ) ^ m := by
          gcongr
      _ ≤ (∑ k ∈ Finset.Ico k₀ (k₀ + Nat.ceil δ),
            ((Finset.univ.filter fun u : Fin m → Bool => boolWeight u = k).card : ℝ)) /
            (2 : ℝ) ^ m := by
          gcongr
          exact_mod_cast Finset.card_biUnion_le
      _ = ∑ k ∈ Finset.Ico k₀ (k₀ + Nat.ceil δ), (Nat.choose m k : ℝ) / (2 : ℝ) ^ m := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [card_filter_boolWeight_eq]
      _ ≤ ∑ _k ∈ Finset.Ico k₀ (k₀ + Nat.ceil δ), (1 / Real.sqrt (m + 1)) := by
          refine Finset.sum_le_sum fun k _ => choose_div_two_pow_le m k
      _ = ((Nat.ceil δ : ℕ) : ℝ) / Real.sqrt (m + 1) := by
          simp [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, div_eq_mul_inv]
      _ ≤ (δ + 1) / Real.sqrt (m + 1) := by
          gcongr
          exact (Nat.ceil_lt_add_one hδ).le
  have hpartR : ((Finset.univ.filter fun u : Fin m → Bool =>
        (m : ℝ) / 2 ≤ (boolWeight u : ℝ)).card : ℝ) / (2 : ℝ) ^ m ≤
      ((Finset.univ.filter fun u : Fin m → Bool =>
        (m : ℝ) / 2 + δ ≤ (boolWeight u : ℝ)).card : ℝ) / (2 : ℝ) ^ m +
      (mid.card : ℝ) / (2 : ℝ) ^ m := by
    have hc : ((Finset.univ.filter fun u : Fin m → Bool =>
          (m : ℝ) / 2 ≤ (boolWeight u : ℝ)).card : ℝ) ≤
        ((Finset.univ.filter fun u : Fin m → Bool =>
          (m : ℝ) / 2 + δ ≤ (boolWeight u : ℝ)).card : ℝ) + (mid.card : ℝ) := by
      exact_mod_cast hpart
    rw [← add_div]
    exact div_le_div_of_nonneg_right hc (by positivity)
  linarith

/-- Lower tail bound for uniform Boolean sums strictly below `m / 2`. -/
theorem uniform_sum_lt_half_lower (m : ℕ) :
    1 / 2 - 1 / (2 * Real.sqrt (m + 1)) ≤
      ∑ u ∈ Finset.univ.filter (fun u : Fin m → Bool =>
        (∑ k, if u k then (1 : ℝ) else 0) < (m : ℝ) / 2),
        ((uniformOfFintype (Fin m → Bool) u).toReal) := by
  simp_rw [sum_ite_bool_eq_boolWeight, uniform_bool_sum_filter]
  have hsymm : (Finset.univ.filter fun u : Fin m → Bool => (boolWeight u : ℝ) < (m : ℝ) / 2).card =
      (Finset.univ.filter fun u : Fin m → Bool => (m : ℝ) / 2 < (boolWeight u : ℝ)).card := by
    refine card_bool_symm (fun w => (w : ℝ) < (m : ℝ) / 2) (fun w => (m : ℝ) / 2 < (w : ℝ)) ?_
    intro w hw
    rw [Nat.cast_sub hw]
    constructor <;> intro h <;> linarith
  have hsplit : (Finset.univ.filter fun u : Fin m → Bool => (boolWeight u : ℝ) < (m : ℝ) / 2).card +
      (Finset.univ.filter fun u : Fin m → Bool => (boolWeight u : ℝ) = (m : ℝ) / 2).card +
      (Finset.univ.filter fun u : Fin m → Bool => (m : ℝ) / 2 < (boolWeight u : ℝ)).card =
      2 ^ m := by
    let A := Finset.univ.filter fun u : Fin m → Bool => (boolWeight u : ℝ) < (m : ℝ) / 2
    let B := Finset.univ.filter fun u : Fin m → Bool => (boolWeight u : ℝ) = (m : ℝ) / 2
    let C := Finset.univ.filter fun u : Fin m → Bool => (m : ℝ) / 2 < (boolWeight u : ℝ)
    have hAB : Disjoint A B := by
      rw [Finset.disjoint_filter]
      intro u _ h1 h2; linarith
    have hABC : Disjoint (A ∪ B) C := by
      rw [Finset.disjoint_left]
      intro u hu hC
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, A, B, C] at hu hC ⊢
      rcases hu with h1 | h2 <;> linarith
    have hunion : A ∪ B ∪ C = Finset.univ := by
      ext u
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, A, B, C]
      rcases lt_trichotomy (boolWeight u : ℝ) ((m : ℝ) / 2) with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    rw [← Finset.card_union_of_disjoint hAB, ← Finset.card_union_of_disjoint hABC, hunion,
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have heq_le : ((Finset.univ.filter fun u : Fin m → Bool =>
        (boolWeight u : ℝ) = (m : ℝ) / 2).card : ℝ) / (2 : ℝ) ^ m ≤ 1 / Real.sqrt (m + 1) := by
    have hsub : (Finset.univ.filter fun u : Fin m → Bool => (boolWeight u : ℝ) = (m : ℝ) / 2) ⊆
        Finset.univ.filter fun u : Fin m → Bool => boolWeight u = m / 2 := by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      have h2R : ((2 * boolWeight u : ℕ) : ℝ) = (m : ℝ) := by
        push_cast
        linarith
      have h2 : 2 * boolWeight u = m := by exact_mod_cast h2R
      omega
    calc ((Finset.univ.filter fun u : Fin m → Bool =>
            (boolWeight u : ℝ) = (m : ℝ) / 2).card : ℝ) / (2 : ℝ) ^ m
        ≤ ((Finset.univ.filter fun u : Fin m → Bool =>
            boolWeight u = m / 2).card : ℝ) / (2 : ℝ) ^ m := by
          gcongr
      _ = (Nat.choose m (m / 2) : ℝ) / (2 : ℝ) ^ m := by rw [card_filter_boolWeight_eq]
      _ ≤ 1 / Real.sqrt (m + 1) := choose_div_two_pow_le m (m / 2)
  have hsplitR : 2 * (((Finset.univ.filter fun u : Fin m → Bool =>
        (boolWeight u : ℝ) < (m : ℝ) / 2).card : ℝ) / (2 : ℝ) ^ m) +
      ((Finset.univ.filter fun u : Fin m → Bool =>
        (boolWeight u : ℝ) = (m : ℝ) / 2).card : ℝ) / (2 : ℝ) ^ m = 1 := by
    have hc : (2 * (Finset.univ.filter fun u : Fin m → Bool =>
          (boolWeight u : ℝ) < (m : ℝ) / 2).card +
        (Finset.univ.filter fun u : Fin m → Bool =>
          (boolWeight u : ℝ) = (m : ℝ) / 2).card : ℕ) = 2 ^ m := by
      omega
    have hcR : 2 * ((Finset.univ.filter fun u : Fin m → Bool =>
          (boolWeight u : ℝ) < (m : ℝ) / 2).card : ℝ) +
        ((Finset.univ.filter fun u : Fin m → Bool =>
          (boolWeight u : ℝ) = (m : ℝ) / 2).card : ℝ) = (2 : ℝ) ^ m := by
      exact_mod_cast hc
    rw [← mul_div_assoc, ← add_div, hcR, div_self (by positivity)]
  have hhalf_eq : 1 / (2 * Real.sqrt ((m : ℝ) + 1)) = (1 / Real.sqrt ((m : ℝ) + 1)) / 2 := by ring
  linarith

private theorem sum_sq_sub_half_eq (m : ℕ) :
    ∑ u : Fin m → Bool, ((∑ k, if u k then (1 : ℝ) else 0) - (m : ℝ) / 2) ^ 2 =
      (2 : ℝ) ^ m * ((m : ℝ) / 4) := by
  induction m with
  | zero => simp
  | succ m ih =>
    let e : (Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool) :=
      { toFun := fun u => (u 0, Fin.tail u)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun u => Fin.cons_self_tail u
        right_inv := fun p => by ext <;> simp }
    rw [← Equiv.sum_comp e.symm]
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    have hstep (b : Bool) (v : Fin m → Bool) :
        (∑ k : Fin (m + 1), if (Fin.cons (α := fun _ => Bool) b v k) then (1 : ℝ) else 0) =
          (if b then (1 : ℝ) else 0) + ∑ k : Fin m, if v k then (1 : ℝ) else 0 := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
    simp only [e, Equiv.coe_fn_symm_mk, hstep, ite_true, Bool.false_eq_true, ite_false]
    have hpair (v : Fin m → Bool) :
        ((1 + ∑ k : Fin m, if v k then (1 : ℝ) else 0) - ((m + 1 : ℕ) : ℝ) / 2) ^ 2 +
        ((0 + ∑ k : Fin m, if v k then (1 : ℝ) else 0) - ((m + 1 : ℕ) : ℝ) / 2) ^ 2 =
        2 * ((∑ k : Fin m, if v k then (1 : ℝ) else 0) - (m : ℝ) / 2) ^ 2 + 1 / 2 := by
      push_cast
      ring
    rw [← Finset.sum_add_distrib]
    simp_rw [hpair, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, ih]
    push_cast
    rw [pow_succ]
    ring

/-- Chebyshev upper tail bound for uniform Boolean sums above `m / 2 + t`. -/
theorem uniform_sum_chebyshev (m : ℕ) {t : ℝ} (ht : 0 < t) :
    ∑ u ∈ Finset.univ.filter (fun u : Fin m → Bool =>
      (m : ℝ) / 2 + t ≤ ∑ k, if u k then (1 : ℝ) else 0),
      ((uniformOfFintype (Fin m → Bool) u).toReal) ≤ (m : ℝ) / (4 * t ^ 2) := by
  let S : Finset (Fin m → Bool) := Finset.univ.filter fun u : Fin m → Bool =>
    (m : ℝ) / 2 + t ≤ ∑ k, if u k then (1 : ℝ) else 0
  have h1 : t ^ 2 * (S.card : ℝ) ≤
      ∑ u ∈ S, ((∑ k, if u k then (1 : ℝ) else 0) - (m : ℝ) / 2) ^ 2 := by
    calc t ^ 2 * (S.card : ℝ) = ∑ _u ∈ S, t ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ u ∈ S, ((∑ k, if u k then (1 : ℝ) else 0) - (m : ℝ) / 2) ^ 2 := by
          refine Finset.sum_le_sum fun u hu => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hu
          have hsub : t ≤ (∑ k, if u k then (1 : ℝ) else 0) - (m : ℝ) / 2 := by linarith
          exact sq_le_sq' (by linarith) hsub
  have h2 : ∑ u ∈ S, ((∑ k, if u k then (1 : ℝ) else 0) - (m : ℝ) / 2) ^ 2 ≤
      (2 : ℝ) ^ m * ((m : ℝ) / 4) := by
    calc ∑ u ∈ S, ((∑ k, if u k then (1 : ℝ) else 0) - (m : ℝ) / 2) ^ 2
        ≤ ∑ u : Fin m → Bool, ((∑ k, if u k then (1 : ℝ) else 0) - (m : ℝ) / 2) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ => sq_nonneg _
      _ = (2 : ℝ) ^ m * ((m : ℝ) / 4) := sum_sq_sub_half_eq m
  have hterm : ∀ u : Fin m → Bool,
      ((uniformOfFintype (Fin m → Bool) u).toReal) = ((2 : ℝ) ^ m)⁻¹ := by
    intro u
    rw [uniformOfFintype_apply]
    simp [Fintype.card_bool, Fintype.card_fin]
  simp_rw [hterm, Finset.sum_const, nsmul_eq_mul]
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-! ### 2. Entropy Subinterval Restriction and Pinsker Bridge -/

private theorem logb_two_card_fin_bool (k : ℕ) :
    Real.logb 2 (Fintype.card (Fin k → Bool) : ℝ) = (k : ℝ) := by
  simp [Fintype.card_bool, Real.logb_pow]

/-- Restricting a high-conditional-entropy block `(a₁..b₁ | < a₁)` to a subinterval
`(p+1..j | ≤ p)` preserves the entropy deficit `ε`. -/
theorem condEntropy_subinterval_of_block {m : ℕ} (a₁ p j b₁ : ℕ)
    (ha₁ : a₁ ≤ p) (hpj : p < j) (hjb₁ : j ≤ b₁) (hb₁ : b₁ < m)
    (X : PMF (Fin m → Bool)) {ε : ℝ}
    (hH : ((b₁ - a₁ + 1 : ℕ) : ℝ) - ε ≤
      conditionalEntropy (X.map fun x =>
        (fun k : Fin a₁ => x ⟨k.1, by omega⟩,
         fun k : Fin (b₁ - a₁ + 1) => x ⟨a₁ + k.1, by omega⟩))) :
    ((j - p : ℕ) : ℝ) - ε ≤
      conditionalEntropy (X.map fun x =>
        (fun k : Fin (p + 1) => x ⟨k.1, by omega⟩,
         fun k : Fin (j - p) => x ⟨p + 1 + k.1, by omega⟩)) := by
  let A (x : Fin m → Bool) : Fin a₁ → Bool := fun k => x ⟨k.1, by omega⟩
  let B (x : Fin m → Bool) : Fin (p + 1 - a₁) → Bool := fun k => x ⟨a₁ + k.1, by omega⟩
  let C (x : Fin m → Bool) : Fin (j - p) → Bool := fun k => x ⟨p + 1 + k.1, by omega⟩
  let D (x : Fin m → Bool) : Fin (b₁ - j) → Bool := fun k => x ⟨j + 1 + k.1, by omega⟩
  let AB (x : Fin m → Bool) : Fin (p + 1) → Bool := fun k => x ⟨k.1, by omega⟩
  let BCD (x : Fin m → Bool) : Fin (b₁ - a₁ + 1) → Bool := fun k => x ⟨a₁ + k.1, by omega⟩
  have heq1 : entropy (X.map fun x => (A x, BCD x)) =
      entropy (X.map fun x => ((A x, B x), (C x, D x))) := by
    let e : (Fin a₁ → Bool) × (Fin (b₁ - a₁ + 1) → Bool) ≃
        ((Fin a₁ → Bool) × (Fin (p + 1 - a₁) → Bool)) ×
          ((Fin (j - p) → Bool) × (Fin (b₁ - j) → Bool)) :=
      { toFun := fun pair =>
          ((pair.1, fun k => pair.2 ⟨k.1, by omega⟩),
           (fun k => pair.2 ⟨(p + 1 - a₁) + k.1, by omega⟩,
            fun k => pair.2 ⟨(j + 1 - a₁) + k.1, by omega⟩))
        invFun := fun quad =>
          (quad.1.1, fun k =>
            if h1 : k.1 < p + 1 - a₁ then quad.1.2 ⟨k.1, h1⟩
            else if h2 : k.1 < j + 1 - a₁ then quad.2.1 ⟨k.1 - (p + 1 - a₁), by omega⟩
            else quad.2.2 ⟨k.1 - (j + 1 - a₁), by omega⟩)
        left_inv := fun pair => by
          ext k
          · rfl
          · dsimp only
            split_ifs with h1 h2
            · rfl
            · exact congrArg pair.2 (Fin.ext (by dsimp; omega))
            · exact congrArg pair.2 (Fin.ext (by dsimp; omega))
        right_inv := fun quad => by
          ext k
          · rfl
          · dsimp only
            have hk1 : k.1 < p + 1 - a₁ := k.2
            simp only [hk1, ↓reduceDIte]
          · dsimp only
            have hn1 : ¬ (p + 1 - a₁ + k.1 < p + 1 - a₁) := by omega
            have hlt2 : p + 1 - a₁ + k.1 < j + 1 - a₁ := by omega
            simp only [hn1, hlt2, ↓reduceDIte]
            exact congrArg quad.2.1 (Fin.ext (by dsimp; omega))
          · dsimp only
            have hn1 : ¬ (j + 1 - a₁ + k.1 < p + 1 - a₁) := by omega
            have hn2 : ¬ (j + 1 - a₁ + k.1 < j + 1 - a₁) := by omega
            simp only [hn1, hn2, ↓reduceDIte]
            exact congrArg quad.2.2 (Fin.ext (by dsimp; omega)) }
    have hcomp : (X.map fun x => (A x, BCD x)).map e =
        X.map fun x => ((A x, B x), (C x, D x)) := by
      rw [PMF.map_comp]
      congr 1
      funext x
      ext k
      · rfl
      · rfl
      · exact congrArg x (Fin.ext (by dsimp; omega))
      · exact congrArg x (Fin.ext (by dsimp; omega))
    rw [← hcomp, entropy_map_of_injective _ e.injective]
  have heq2 : entropy (X.map fun x => (A x, B x)) = entropy (X.map AB) := by
    let e : (Fin a₁ → Bool) × (Fin (p + 1 - a₁) → Bool) ≃ (Fin (p + 1) → Bool) :=
      { toFun := fun pair k =>
          if hk : k.1 < a₁ then pair.1 ⟨k.1, hk⟩ else pair.2 ⟨k.1 - a₁, by omega⟩
        invFun := fun ab => (fun k => ab ⟨k.1, by omega⟩, fun k => ab ⟨a₁ + k.1, by omega⟩)
        left_inv := fun pair => by
          ext k
          · simp [k.2]
          · simp [show ¬ a₁ + k.1 < a₁ by omega]
        right_inv := fun ab => by
          funext k
          by_cases hk : k.1 < a₁
          · simp [hk]
          · simp [hk, show a₁ + (k.1 - a₁) = k.1 by omega] }
    have hcomp : (X.map fun x => (A x, B x)).map e = X.map AB := by
      rw [PMF.map_comp]
      congr 1
      funext x
      funext k
      by_cases hk : k.1 < a₁
      · simp [e, A, AB, hk]
      · simp only [Function.comp_apply, e, Equiv.coe_fn_mk, B, AB, hk, ↓reduceDIte]
        exact congrArg x (Fin.ext (by dsimp; omega))
    rw [← hcomp, entropy_map_of_injective _ e.injective]
  have heq3 : entropy (X.map fun x => ((A x, B x), C x)) =
      entropy (X.map fun x => (AB x, C x)) := by
    let e : ((Fin a₁ → Bool) × (Fin (p + 1 - a₁) → Bool)) × (Fin (j - p) → Bool) ≃
        (Fin (p + 1) → Bool) × (Fin (j - p) → Bool) :=
      { toFun := fun triple =>
          (fun k => if hk : k.1 < a₁ then triple.1.1 ⟨k.1, hk⟩
             else triple.1.2 ⟨k.1 - a₁, by omega⟩, triple.2)
        invFun := fun pair =>
          ((fun k => pair.1 ⟨k.1, by omega⟩, fun k => pair.1 ⟨a₁ + k.1, by omega⟩), pair.2)
        left_inv := fun triple => by
          ext k
          · simp [k.2]
          · simp [show ¬ a₁ + k.1 < a₁ by omega]
          · rfl
        right_inv := fun pair => by
          ext k
          · by_cases hk : k.1 < a₁
            · simp [hk]
            · simp [hk, show a₁ + (k.1 - a₁) = k.1 by omega]
          · rfl }
    have hcomp : (X.map fun x => ((A x, B x), C x)).map e = X.map fun x => (AB x, C x) := by
      rw [PMF.map_comp]
      congr 1
      funext x
      ext k
      · by_cases hk : k.1 < a₁
        · simp [e, A, AB, hk]
        · simp only [Function.comp_apply, e, Equiv.coe_fn_mk, B, AB, hk, ↓reduceDIte]
          exact congrArg x (Fin.ext (by dsimp; omega))
      · rfl
    rw [← hcomp, entropy_map_of_injective _ e.injective]
  have hB : conditionalEntropy (X.map fun x => (A x, B x)) ≤ ((p + 1 - a₁ : ℕ) : ℝ) := by
    have hle := conditionalEntropy_le_log_card (X.map fun x => (A x, B x))
    rwa [logb_two_card_fin_bool] at hle
  have hD : conditionalEntropy (X.map fun x => (((A x, B x), C x), D x)) ≤
      ((b₁ - j : ℕ) : ℝ) := by
    have hle := conditionalEntropy_le_log_card (X.map fun x => (((A x, B x), C x), D x))
    rwa [logb_two_card_fin_bool] at hle
  have hdecomp : conditionalEntropy (X.map fun x => (A x, BCD x)) =
      conditionalEntropy (X.map fun x => (A x, B x)) +
      conditionalEntropy (X.map fun x => (AB x, C x)) +
      conditionalEntropy (X.map fun x => (((A x, B x), C x), D x)) := by
    have h1 : entropy (X.map fun x => (((A x, B x), C x), D x)) =
        entropy (X.map fun x => ((A x, B x), (C x, D x))) := by
      let e : (((Fin a₁ → Bool) × (Fin (p + 1 - a₁) → Bool)) × (Fin (j - p) → Bool)) ×
          (Fin (b₁ - j) → Bool) ≃
          ((Fin a₁ → Bool) × (Fin (p + 1 - a₁) → Bool)) ×
            ((Fin (j - p) → Bool) × (Fin (b₁ - j) → Bool)) :=
        Equiv.prodAssoc _ _ _
      have hc : (X.map fun x => (((A x, B x), C x), D x)).map e =
          X.map fun x => ((A x, B x), (C x, D x)) := by
        rw [PMF.map_comp]; rfl
      rw [← hc, entropy_map_of_injective _ e.injective]
    simp only [conditionalEntropy, PMF.map_comp, Function.comp_def]
    rw [heq1, heq2, heq3, h1]
    ring
  have hlen : ((b₁ - a₁ + 1 : ℕ) : ℝ) =
      ((p + 1 - a₁ : ℕ) : ℝ) + ((j - p : ℕ) : ℝ) + ((b₁ - j : ℕ) : ℝ) := by
    exact_mod_cast (show b₁ - a₁ + 1 = (p + 1 - a₁) + (j - p) + (b₁ - j) by omega)
  change ((j - p : ℕ) : ℝ) - ε ≤ conditionalEntropy (X.map fun x => (AB x, C x))
  linarith

private theorem abs_sum_sub_sum_le_dist {α : Type*} [Fintype α]
    (p q : PMF α) (T : Finset α) :
    |(∑ x ∈ T, (p x).toReal) - (∑ x ∈ T, (q x).toReal)| ≤ dist p q := by
  classical
  have hzero : ∑ x : α, ((p x).toReal - (q x).toReal) = 0 := by
    rw [Finset.sum_sub_distrib, sum_toReal, sum_toReal, sub_self]
  have hsplit : ∑ x ∈ T, ((p x).toReal - (q x).toReal) +
      ∑ x ∈ Tᶜ, ((p x).toReal - (q x).toReal) = 0 := by
    rwa [Finset.sum_add_sum_compl]
  have hcomp : ∑ x ∈ T, ((p x).toReal - (q x).toReal) =
      - ∑ x ∈ Tᶜ, ((p x).toReal - (q x).toReal) := eq_neg_of_add_eq_zero_left hsplit
  have h2 : 2 * |(∑ x ∈ T, (p x).toReal) - (∑ x ∈ T, (q x).toReal)| =
      |∑ x ∈ T, ((p x).toReal - (q x).toReal)| +
        |∑ x ∈ Tᶜ, ((p x).toReal - (q x).toReal)| := by
    rw [← Finset.sum_sub_distrib, hcomp, abs_neg]
    ring
  have hle : |∑ x ∈ T, ((p x).toReal - (q x).toReal)| +
      |∑ x ∈ Tᶜ, ((p x).toReal - (q x).toReal)| ≤ 2 * dist p q := by
    calc |∑ x ∈ T, ((p x).toReal - (q x).toReal)| +
          |∑ x ∈ Tᶜ, ((p x).toReal - (q x).toReal)|
        ≤ ∑ x ∈ T, |(p x).toReal - (q x).toReal| +
          ∑ x ∈ Tᶜ, |(p x).toReal - (q x).toReal| :=
            add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
      _ = ∑ x : α, |(p x).toReal - (q x).toReal| := Finset.sum_add_sum_compl _ _
      _ = 2 * dist p q := by rw [dist_eq]; ring
  linarith

private theorem dist_uniform_le_sqrt_of_entropy {n : ℕ} (Y : PMF (Fin n → Bool)) :
    dist Y (uniformOfFintype (Fin n → Bool)) ≤
      Real.sqrt ((n : ℝ) - entropy Y) := by
  let : MeasurableSpace (Fin n → Bool) := ⊤
  have : MeasurableSingletonClass (Fin n → Bool) := ⟨fun _ => trivial⟩
  have hsupp : Y.support ⊆ (uniformOfFintype (Fin n → Bool)).support := fun a _ => by
    simp [PMF.mem_support_iff]
  have hp := dist_le_sqrt_toReal_klDiv_div_two hsupp
  have he := entropy_eq_logb_card_sub_klDiv Y
  rw [logb_two_card_fin_bool] at he
  have hkl : (InformationTheory.klDiv Y.toMeasure
      (uniformOfFintype (Fin n → Bool)).toMeasure).toReal =
      Real.log 2 * ((n : ℝ) - entropy Y) := by
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have hdiv : (InformationTheory.klDiv Y.toMeasure
        (uniformOfFintype (Fin n → Bool)).toMeasure).toReal / Real.log 2 =
        (n : ℝ) - entropy Y := by linarith
    calc (InformationTheory.klDiv Y.toMeasure
            (uniformOfFintype (Fin n → Bool)).toMeasure).toReal
        = Real.log 2 * ((InformationTheory.klDiv Y.toMeasure
            (uniformOfFintype (Fin n → Bool)).toMeasure).toReal / Real.log 2) := by
          field_simp [hlog2]
      _ = Real.log 2 * ((n : ℝ) - entropy Y) := by rw [hdiv]
  refine hp.trans (Real.sqrt_le_sqrt ?_)
  rw [hkl]
  have hlog2_le : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hdiff_nonneg : 0 ≤ (n : ℝ) - entropy Y := by
    have hle := entropy_le_log_card Y
    rw [logb_two_card_fin_bool] at hle
    linarith
  nlinarith

private theorem map_uniform_proj_eq {A B C : Type*} [Fintype A] [Fintype B] [Finite C]
    [Nonempty A] [Nonempty B] [Nonempty C] (f : A → B) (e : A ≃ B × C)
    (he : ∀ a, (e a).1 = f a) :
    (uniformOfFintype A).map f = uniformOfFintype B := by
  classical
  let := Fintype.ofFinite C
  ext b
  rw [PMF.map_apply, uniformOfFintype_apply]
  have hrewrite : (∑' a : A, if b = f a then uniformOfFintype A a else 0) =
      ∑ p : B × C, if b = p.1 then (Fintype.card A : ENNReal)⁻¹ else 0 := by
    rw [tsum_fintype, ← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hp : f (e.symm p) = p.1 := by
      rw [← he (e.symm p), e.apply_symm_apply]
    rw [hp, uniformOfFintype_apply]
  rw [hrewrite, Fintype.sum_prod_type]
  have hcard : Fintype.card A = Fintype.card B * Fintype.card C := by
    rw [← Fintype.card_prod]
    exact Fintype.card_congr e
  have hsum : ∀ x : B, (∑ _y : C, if b = x then (Fintype.card A : ENNReal)⁻¹ else 0) =
      if b = x then (Fintype.card C : ENNReal) * (Fintype.card A : ENNReal)⁻¹ else 0 := by
    intro x
    split_ifs <;> simp [Finset.sum_const, nsmul_eq_mul]
  simp_rw [hsum]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hcard, Nat.cast_mul]
  rw [ENNReal.mul_inv (Or.inl (by exact_mod_cast Fintype.card_ne_zero))
    (Or.inl (ENNReal.natCast_ne_top _))]
  rw [mul_comm (Fintype.card B : ENNReal)⁻¹, ← mul_assoc,
    ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _), one_mul]

private theorem sum_weighted_sqrt_le {α : Type*} [Fintype α]
    (w d : α → ℝ) (hw_nonneg : ∀ a, 0 ≤ w a) (hw_sum : ∑ a, w a = 1)
    (hd_nonneg : ∀ a, 0 ≤ d a) :
    ∑ a, w a * Real.sqrt (d a) ≤ Real.sqrt (∑ a, w a * d a) := by
  refine Real.le_sqrt_of_sq_le ?_
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun a => w a * Real.sqrt (d a))
    (f := w) (g := fun a => w a * d a)
    (fun a _ => hw_nonneg a)
    (fun a _ => mul_nonneg (hw_nonneg a) (hd_nonneg a))
    (fun a _ => le_of_eq <| by
      have hsq : Real.sqrt (d a) * Real.sqrt (d a) = d a := Real.mul_self_sqrt (hd_nonneg a)
      calc (w a * Real.sqrt (d a)) ^ 2
          = w a * (w a * (Real.sqrt (d a) * Real.sqrt (d a))) := by ring
        _ = w a * (w a * d a) := by rw [hsq])
  simpa only [hw_sum, one_mul] using h

private theorem sum_map_mul {α β : Type*} [Fintype α] [Fintype β]
    (P : PMF α) (f : α → β) (g : β → ℝ) :
    ∑ b, ((P.map f) b).toReal * g b = ∑ a, (P a).toReal * g (f a) := by
  classical
  have hterm : ∀ b : β, ((P.map f) b).toReal =
      ∑ a : α, if b = f a then (P a).toReal else 0 := by
    intro b
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun a _ => by
      split_ifs
      · exact P.apply_ne_top a
      · exact ENNReal.zero_ne_top)]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> simp
  simp_rw [hterm, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp

private theorem sum_filter_map_toReal {α β : Type*} [Fintype α] [Finite β] [DecidableEq β]
    (P : PMF α) (f : α → β) (T : Finset β) :
    ∑ a ∈ Finset.univ.filter (fun a => f a ∈ T), (P a).toReal =
      ∑ b ∈ T, ((P.map f) b).toReal := by
  let := Fintype.ofFinite β
  have h := sum_map_mul P f (fun b => if b ∈ T then (1 : ℝ) else 0)
  rw [Finset.sum_filter]
  simpa [Finset.sum_ite_mem] using h.symm

/-! ### 3. Lemma 23 -/

private theorem rankMap_eq_prefix_add {m : ℕ} (x : Fin m → Bool) (r : Fin m) :
    ((rankMap x r).1 : ℝ) = ∑ k : Fin (r.1 + 1), if x ⟨k.1, by omega⟩ then (1 : ℝ) else 0 := by
  let A := Finset.univ.filter fun j : Fin m => j ≤ r ∧ x j = true
  let B := Finset.univ.filter fun k : Fin (r.1 + 1) => x ⟨k.1, by omega⟩ = true
  have hval : (rankMap x r).1 = A.card := rfl
  have hcard : A.card = B.card := by
    refine Finset.card_bij (fun j hj => ⟨j.1, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, A] at hj
      exact Nat.lt_succ_of_le hj.1⟩) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, A, B] at hj ⊢
      exact hj.2
    · intro j₁ _ j₂ _ h
      exact Fin.ext (Fin.mk.inj h)
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, A, B] at hk ⊢
      refine ⟨⟨k.1, by omega⟩, ⟨Nat.lt_succ_iff.mp k.2, hk⟩, Fin.ext rfl⟩
  rw [hval, hcard]
  simp [B]

private theorem rankMap_split_add {m : ℕ} (x : Fin m → Bool) {a b : Fin m} (hab : a.1 ≤ b.1) :
    ((rankMap x b).1 : ℝ) = ((rankMap x a).1 : ℝ) +
      ∑ k : Fin (b.1 - a.1), if x ⟨a.1 + 1 + k.1, by omega⟩ then (1 : ℝ) else 0 := by
  rw [rankMap_eq_prefix_add x b, rankMap_eq_prefix_add x a]
  let f : ℕ → ℝ := fun k => if hk : k < m then (if x ⟨k, hk⟩ then (1 : ℝ) else 0) else 0
  have hsum_pre (r : Fin m) :
      (∑ k : Fin (r.1 + 1), if x ⟨k.1, by omega⟩ then (1 : ℝ) else 0) =
        ∑ k ∈ Finset.range (r.1 + 1), f k := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [f, show k.1 < m by omega]
  have hsum_seg :
      (∑ k : Fin (b.1 - a.1), if x ⟨a.1 + 1 + k.1, by omega⟩ then (1 : ℝ) else 0) =
        ∑ k ∈ Finset.Ico (a.1 + 1) (b.1 + 1), f k := by
    have hico : ∑ k ∈ Finset.Ico (a.1 + 1) (b.1 + 1), f k =
        ∑ k ∈ Finset.range (b.1 - a.1), f (a.1 + 1 + k) := by
      rw [show b.1 + 1 = (a.1 + 1) + (b.1 - a.1) by omega, Finset.sum_Ico_eq_sum_range,
        add_tsub_cancel_left]
    rw [hico, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [f, show a.1 + 1 + k.1 < m by omega]
  rw [hsum_pre b, hsum_pre a, hsum_seg]
  rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
  exact (Finset.sum_Ico_consecutive f (Nat.zero_le (a.1 + 1)) (by omega)).symm

private lemma lemma_23_median_t {α : Type*} [Fintype α] (P : PMF α) (w : α → ℕ) (M : ℕ)
    (hw : ∀ a, w a ≤ M) :
    ∃ t : ℕ, (1 / 2 : ℝ) ≤ ∑ a ∈ Finset.univ.filter (fun a => t ≤ w a), (P a).toReal ∧
      (1 / 2 : ℝ) ≤ ∑ a ∈ Finset.univ.filter (fun a => w a ≤ t), (P a).toReal := by
  classical
  have hM : (1 / 2 : ℝ) ≤ ∑ a ∈ Finset.univ.filter (fun a => w a ≤ M), (P a).toReal := by
    have huniv : Finset.univ.filter (fun a => w a ≤ M) = Finset.univ := by
      ext a; simp [hw a]
    rw [huniv, sum_toReal]
    norm_num
  have hex : ∃ m : ℕ,
      (1 / 2 : ℝ) ≤ ∑ a ∈ Finset.univ.filter (fun a => w a ≤ m), (P a).toReal := ⟨M, hM⟩
  let t : ℕ := Nat.find hex
  have ht_spec : (1 / 2 : ℝ) ≤ ∑ a ∈ Finset.univ.filter (fun a => w a ≤ t), (P a).toReal :=
    Nat.find_spec hex
  refine ⟨t, ?_, ht_spec⟩
  by_cases ht0 : t = 0
  · rw [ht0]
    have huniv : Finset.univ.filter (fun a => 0 ≤ w a) = Finset.univ := by
      ext a; simp
    rw [huniv, sum_toReal]
    norm_num
  · have hprev : ∑ a ∈ Finset.univ.filter (fun a => w a ≤ t - 1), (P a).toReal < 1 / 2 :=
      not_le.mp (Nat.find_min hex (by omega))
    have hcomp : (Finset.univ.filter fun a => t ≤ w a) =
        (Finset.univ.filter fun a => w a ≤ t - 1)ᶜ := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
      omega
    have hsum := Finset.sum_add_sum_compl (Finset.univ.filter fun a => w a ≤ t - 1)
      (fun a => (P a).toReal)
    rw [← hcomp, sum_toReal] at hsum
    linarith

/-- **Lemma 23** (Viola, CCC 2023): If `(p, i, j)` is a `c`-comet with `C₀ ≤ c` and the segment
`X_{p+1..j}` has conditional entropy at least `(j - p) - 1 / c` given `X_{≤ p}`, then there exists a
threshold `t : ℕ` separating `Rank(X)_i` from `Rank(X)_j` with margin
`(j - i) / 2 + c^(1/3) √(j - i)`.

Note: `Cslib.Probability.PMF.conditionalEntropy` computes `H(snd | fst)`, so the observation
`X_{≤ p}` is placed in `Prod.fst` and the target segment `X_{p+1..j}` is in `Prod.snd`. -/
theorem lemma_23 : ∃ C₀ : ℕ, 100 ≤ C₀ ∧
    ∀ {m c : ℕ} (p i j : Fin m) (X : PMF (Fin m → Bool)),
      C₀ ≤ c → IsComet c p.1 i.1 j.1 →
      ((j.1 - p.1 : ℕ) : ℝ) - 1 / (c : ℝ) ≤
        conditionalEntropy (X.map fun x =>
          (fun k : Fin (p.1 + 1) => x ⟨k.1, by omega⟩,
           fun k : Fin (j.1 - p.1) => x ⟨p.1 + 1 + k.1, by omega⟩)) →
      ∃ t : ℕ,
        (1 / 10 : ℝ) ≤ ∑ x ∈ Finset.univ.filter (fun x : Fin m → Bool =>
          (t : ℝ) + ((i.1 - p.1 : ℕ) : ℝ) / 2 + ((j.1 - i.1 : ℕ) : ℝ) / 2 +
            (c : ℝ) ^ (1 / 3 : ℝ) * Real.sqrt (j.1 - i.1 : ℕ) ≤ (rankMap x j).1), (X x).toReal ∧
        (1 / 10 : ℝ) ≤ ∑ x ∈ Finset.univ.filter (fun x : Fin m → Bool =>
          ((rankMap x i).1 : ℝ) < (t : ℝ) + ((i.1 - p.1 : ℕ) : ℝ) / 2), (X x).toReal ∧
        ∑ x ∈ Finset.univ.filter (fun x : Fin m → Bool =>
          (t : ℝ) + ((i.1 - p.1 : ℕ) : ℝ) / 2 + ((j.1 - i.1 : ℕ) : ℝ) / 2 +
            (c : ℝ) ^ (1 / 3 : ℝ) * Real.sqrt (j.1 - i.1 : ℕ) ≤ (rankMap x j).1 ∧
          ((rankMap x i).1 : ℝ) < (t : ℝ) + ((i.1 - p.1 : ℕ) : ℝ) / 2),
          (X x).toReal ≤ 1 / 1000 := by
  refine ⟨10 ^ 12, by norm_num, ?_⟩
  intro m c p i j X hc_lb hcomet hH
  rcases hcomet with ⟨hpi, hij, hcomet_ineq⟩
  let n₁ : ℕ := i.1 - p.1
  let n₂ : ℕ := j.1 - i.1
  let n : ℕ := j.1 - p.1
  have hn_eq : n = n₁ + n₂ := by omega
  have hn₂_pos : 0 < n₂ := by omega
  have hc_pos : (0 : ℝ) < c := by positivity
  have hn₁_ge_c : c ≤ n₁ := by
    have h1 : 1 ≤ n₂ := hn₂_pos
    calc c = c * 1 := (mul_one c).symm
      _ ≤ c * n₂ := Nat.mul_le_mul_left c h1
      _ ≤ n₁ := hcomet_ineq
  let pref : (Fin m → Bool) → (Fin (p.1 + 1) → Bool) := fun x k => x ⟨k.1, by omega⟩
  let seg : (Fin m → Bool) → (Fin n → Bool) := fun x k => x ⟨p.1 + 1 + k.1, by omega⟩
  let joint : PMF ((Fin (p.1 + 1) → Bool) × (Fin n → Bool)) := X.map fun x => (pref x, seg x)
  let P_pref := joint.map Prod.fst
  let K : (Fin (p.1 + 1) → Bool) → PMF (Fin n → Bool) := conditionalSnd joint
  let U_n := uniformOfFintype (Fin n → Bool)
  let δ : ℝ := (c : ℝ) ^ (1 / 3 : ℝ) * Real.sqrt n₂
  have hδ_nonneg : 0 ≤ δ := by positivity
  have hδ_pos : 0 < δ := mul_pos (Real.rpow_pos_of_pos hc_pos _) (Real.sqrt_pos.mpr (by positivity))
  -- Step 1: Bound the average statistical distance E_a[dist(K a, U_n)] ≤ 10^(-6)
  have hE_dist : ∑ a, (P_pref a).toReal * dist (K a) U_n ≤ (1 / 10 ^ 6 : ℝ) := by
    have hcond : conditionalEntropy joint = ∑ a, (P_pref a).toReal * entropy (K a) :=
      conditionalEntropy_eq_sum joint
    have hdiff_le : ∑ a, (P_pref a).toReal * ((n : ℝ) - entropy (K a)) ≤ 1 / (c : ℝ) := by
      have h1 : ∑ a, (P_pref a).toReal * ((n : ℝ) - entropy (K a)) =
          (n : ℝ) - conditionalEntropy joint := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_toReal, one_mul, hcond]
      rw [h1]
      linarith
    have hdiff_nonneg : ∀ a, 0 ≤ (n : ℝ) - entropy (K a) := fun a => by
      have hle := entropy_le_log_card (K a)
      rw [logb_two_card_fin_bool] at hle
      linarith
    have hsum_sqrt : ∑ a, (P_pref a).toReal * dist (K a) U_n ≤
        Real.sqrt (1 / (c : ℝ)) := by
      calc ∑ a, (P_pref a).toReal * dist (K a) U_n
          ≤ ∑ a, (P_pref a).toReal * Real.sqrt ((n : ℝ) - entropy (K a)) := by
            refine Finset.sum_le_sum fun a _ => ?_
            exact mul_le_mul_of_nonneg_left (dist_uniform_le_sqrt_of_entropy (K a))
              ENNReal.toReal_nonneg
        _ ≤ Real.sqrt (∑ a, (P_pref a).toReal * ((n : ℝ) - entropy (K a))) :=
            sum_weighted_sqrt_le (fun a => (P_pref a).toReal)
              (fun a => (n : ℝ) - entropy (K a))
              (fun _ => ENNReal.toReal_nonneg) (sum_toReal P_pref) hdiff_nonneg
        _ ≤ Real.sqrt (1 / (c : ℝ)) := Real.sqrt_le_sqrt hdiff_le
    refine hsum_sqrt.trans ?_
    have hcR : (10 ^ 12 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc_lb
    calc Real.sqrt (1 / (c : ℝ)) ≤ Real.sqrt (1 / (10 ^ 12 : ℝ)) := by
          apply Real.sqrt_le_sqrt
          exact one_div_le_one_div_of_le (by positivity) hcR
      _ = (1 / 10 ^ 6 : ℝ) := by
          rw [show (1 / (10 ^ 12 : ℝ)) = (1 / 10 ^ 6 : ℝ) ^ 2 by norm_num,
            Real.sqrt_sq (by positivity)]
  -- Step 2: Choose median t of wtPrefix(pref x) = (rankMap x p).1
  let wtPrefix : (Fin (p.1 + 1) → Bool) → ℕ :=
    fun a => (Finset.univ.filter fun k => a k = true).card
  have hwt_le : ∀ a, wtPrefix a ≤ p.1 + 1 := fun a => by
    simpa [wtPrefix, Fintype.card_fin] using
      Finset.card_filter_le (Finset.univ : Finset (Fin (p.1 + 1))) (fun k => a k = true)
  obtain ⟨t, ht_ge, ht_le⟩ := lemma_23_median_t P_pref wtPrefix (p.1 + 1) hwt_le
  -- Helper identity: relate event sums on X to sums over P_pref and K
  have hevent_eq : ∀ (Q : (Fin (p.1 + 1) → Bool) → (Fin n → Bool) → Prop)
      [∀ a, DecidablePred (Q a)],
      ∑ x ∈ Finset.univ.filter (fun x : Fin m → Bool => Q (pref x) (seg x)), (X x).toReal =
        ∑ a, (P_pref a).toReal *
          ∑ u ∈ Finset.univ.filter (Q a), (K a u).toReal := by
    intro Q _
    have hmap_sum : ∑ x ∈ Finset.univ.filter (fun x : Fin m → Bool => Q (pref x) (seg x)),
        (X x).toReal =
        ∑ pair ∈ Finset.univ.filter (fun pair : (Fin (p.1 + 1) → Bool) × (Fin n → Bool) =>
          Q pair.1 pair.2), (joint pair).toReal := by
      simpa [joint, Finset.mem_filter] using
        sum_filter_map_toReal X (fun x => (pref x, seg x))
          (Finset.univ.filter (fun pair => Q pair.1 pair.2))
    rw [hmap_sum, Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hjoint_eq : (joint (a, u)).toReal = (P_pref a).toReal * (K a u).toReal := by
      have h := marginal_mul_conditionalSnd joint a u
      have h' := congrArg ENNReal.toReal h
      simpa [P_pref, K, ENNReal.toReal_mul] using h'.symm
    split_ifs <;> simp [hjoint_eq]
  refine ⟨t, ?_, ?_, ?_⟩
  -- Step 3: Inequality 1 (upper tail on rankMap x j)
  · let A₁ : Finset (Fin n → Bool) := Finset.univ.filter fun u : Fin n → Bool =>
      (n : ℝ) / 2 + δ ≤ ∑ k, if u k then (1 : ℝ) else 0
    have hA₁_U : (48 / 100 : ℝ) ≤ ∑ u ∈ A₁, (U_n u).toReal := by
      have hlow := uniform_sum_ge_lower n hδ_nonneg
      have hcR : (10 ^ 12 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc_lb
      have hn_ge : (c : ℝ) * (n₂ : ℝ) ≤ (n : ℝ) + 1 := by
        have hnat : c * n₂ ≤ n + 1 := le_trans hcomet_ineq (by omega)
        exact_mod_cast hnat
      have hδ_div : δ / Real.sqrt (n + 1) ≤ (1 / 100 : ℝ) := by
        have hden : Real.sqrt ((c : ℝ) * (n₂ : ℝ)) ≤ Real.sqrt ((n : ℝ) + 1) :=
          Real.sqrt_le_sqrt hn_ge
        have hsqrt_prod : Real.sqrt ((c : ℝ) * (n₂ : ℝ)) = Real.sqrt c * Real.sqrt n₂ :=
          Real.sqrt_mul hc_pos.le n₂
        have hdiv1 : δ / Real.sqrt ((n : ℝ) + 1) ≤
            ((c : ℝ) ^ (1 / 3 : ℝ) * Real.sqrt n₂) / (Real.sqrt c * Real.sqrt n₂) := by
          rw [← hsqrt_prod]
          exact div_le_div_of_nonneg_left hδ_nonneg
            (Real.sqrt_pos.mpr (mul_pos hc_pos (by positivity))) hden
        have hsn₂ : Real.sqrt (n₂ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        have hdiv2 : ((c : ℝ) ^ (1 / 3 : ℝ) * Real.sqrt n₂) / (Real.sqrt c * Real.sqrt n₂) =
            (c : ℝ) ^ (1 / 3 : ℝ) / Real.sqrt c := by field_simp [hsn₂]
        rw [hdiv2] at hdiv1
        refine hdiv1.trans ?_
        have hrc : Real.sqrt (c : ℝ) = (c : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow c
        have hc_ge_sixth : (100 : ℝ) ≤ (c : ℝ) ^ (1 / 6 : ℝ) := by
          have h100 : (100 : ℝ) = (10 ^ 12 : ℝ) ^ (1 / 6 : ℝ) := by
            rw [show (10 ^ 12 : ℝ) = (100 : ℝ) ^ (6 : ℕ) by norm_num,
              ← Real.rpow_natCast (100 : ℝ) 6, ← Real.rpow_mul (by positivity)]
            norm_num
          rw [h100]
          exact Real.rpow_le_rpow (by positivity) hcR (by norm_num)
        have hratio : (c : ℝ) ^ (1 / 3 : ℝ) / Real.sqrt c = 1 / (c : ℝ) ^ (1 / 6 : ℝ) := by
          rw [hrc, ← Real.rpow_sub hc_pos, show (1 / 3 : ℝ) - 1 / 2 = -(1 / 6 : ℝ) by norm_num,
            Real.rpow_neg hc_pos.le, ← one_div]
        rw [hratio]
        exact one_div_le_one_div_of_le (by positivity) hc_ge_sixth
      have h1_div : 1 / Real.sqrt ((n : ℝ) + 1) ≤ (1 / 100 : ℝ) := by
        have hc_le_n1 : (10 ^ 12 : ℝ) ≤ (n : ℝ) + 1 := by
          have : 10 ^ 12 ≤ n + 1 := by omega
          exact_mod_cast this
        calc 1 / Real.sqrt ((n : ℝ) + 1) ≤ 1 / Real.sqrt (10 ^ 12 : ℝ) := by
              apply one_div_le_one_div_of_le (by positivity)
              exact Real.sqrt_le_sqrt hc_le_n1
          _ = (1 / 10 ^ 6 : ℝ) := by
              rw [show (10 ^ 12 : ℝ) = (10 ^ 6 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
          _ ≤ 1 / 100 := by norm_num
      have hsum_div : (δ + 1) / Real.sqrt ((n : ℝ) + 1) ≤ 2 / 100 := by
        rw [add_div]
        linarith
      dsimp only [A₁, U_n]
      linarith
    have hsub1 : (Finset.univ.filter fun x : Fin m → Bool =>
          t ≤ wtPrefix (pref x) ∧ seg x ∈ A₁) ⊆
        Finset.univ.filter (fun x : Fin m → Bool =>
          (t : ℝ) + (n₁ : ℝ) / 2 + (n₂ : ℝ) / 2 + δ ≤ (rankMap x j).1) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, A₁] at hx ⊢
      have hrp : ((rankMap x p).1 : ℝ) = (wtPrefix (pref x) : ℝ) := by
        rw [rankMap_eq_prefix_add x p]
        simp [wtPrefix, pref]
      have hrj := rankMap_split_add x (show p.1 ≤ j.1 by omega)
      have hseg : (∑ k : Fin n, if seg x k then (1 : ℝ) else 0) =
          ∑ k : Fin (j.1 - p.1), if x ⟨p.1 + 1 + k.1, by omega⟩ then (1 : ℝ) else 0 := rfl
      have hwtR : (t : ℝ) ≤ (wtPrefix (pref x) : ℝ) := by exact_mod_cast hx.1
      have hnR : (n : ℝ) = (n₁ : ℝ) + (n₂ : ℝ) := by exact_mod_cast hn_eq
      linarith [hx.2, hrp, hrj, hseg, hwtR, hnR]
    have hcalc1 : (1 / 10 : ℝ) ≤
        ∑ x ∈ Finset.univ.filter (fun x : Fin m → Bool =>
          t ≤ wtPrefix (pref x) ∧ seg x ∈ A₁), (X x).toReal := by
      rw [hevent_eq (fun a u => t ≤ wtPrefix a ∧ u ∈ A₁)]
      have hterm : ∀ a, (P_pref a).toReal *
          ∑ u ∈ Finset.univ.filter (fun u => t ≤ wtPrefix a ∧ u ∈ A₁), (K a u).toReal ≥
          (if t ≤ wtPrefix a then (P_pref a).toReal * (48 / 100 : ℝ) else 0) -
            (P_pref a).toReal * dist (K a) U_n := by
        intro a
        by_cases ha : t ≤ wtPrefix a
        · simp only [ha, true_and, ↓reduceIte, Finset.filter_mem_eq_inter, Finset.univ_inter]
          have hdist := abs_sum_sub_sum_le_dist (K a) U_n A₁
          have hKa : (48 / 100 : ℝ) - dist (K a) U_n ≤ ∑ u ∈ A₁, (K a u).toReal := by
            linarith [(abs_le.mp hdist).1, hA₁_U]
          calc (P_pref a).toReal * (48 / 100 : ℝ) - (P_pref a).toReal * dist (K a) U_n
              = (P_pref a).toReal * ((48 / 100 : ℝ) - dist (K a) U_n) := by ring
            _ ≤ (P_pref a).toReal * ∑ u ∈ A₁, (K a u).toReal :=
              mul_le_mul_of_nonneg_left hKa ENNReal.toReal_nonneg
        · simp only [ha, false_and, Finset.filter_false, Finset.sum_empty, mul_zero, ↓reduceIte,
            zero_sub, ge_iff_le]
          exact neg_nonpos.mpr (mul_nonneg ENNReal.toReal_nonneg dist_nonneg)
      calc (1 / 10 : ℝ) ≤ (1 / 2 : ℝ) * (48 / 100 : ℝ) - (1 / 10 ^ 6 : ℝ) := by norm_num
        _ ≤ (∑ a ∈ Finset.univ.filter (fun a => t ≤ wtPrefix a), (P_pref a).toReal) *
              (48 / 100 : ℝ) - ∑ a, (P_pref a).toReal * dist (K a) U_n := by
            gcongr
        _ = ∑ a, (if t ≤ wtPrefix a then (P_pref a).toReal * (48 / 100 : ℝ) else 0) -
              ∑ a, (P_pref a).toReal * dist (K a) U_n := by
            rw [Finset.sum_mul, Finset.sum_filter]
        _ = ∑ a, ((if t ≤ wtPrefix a then (P_pref a).toReal * (48 / 100 : ℝ) else 0) -
              (P_pref a).toReal * dist (K a) U_n) := (Finset.sum_sub_distrib _ _).symm
        _ ≤ ∑ a, (P_pref a).toReal *
              ∑ u ∈ Finset.univ.filter (fun u => t ≤ wtPrefix a ∧ u ∈ A₁), (K a u).toReal :=
            Finset.sum_le_sum fun a _ => hterm a
    exact hcalc1.trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun _ _ _ => ENNReal.toReal_nonneg)
  -- Step 4: Inequality 2 (lower tail on rankMap x i)
  · let proj₁ : (Fin n → Bool) → (Fin n₁ → Bool) := fun u k => u ⟨k.1, by omega⟩
    let U_n₁ := uniformOfFintype (Fin n₁ → Bool)
    have hproj₁_U : U_n.map proj₁ = U_n₁ := by
      let e₁ : (Fin n → Bool) ≃ (Fin n₁ → Bool) × (Fin n₂ → Bool) :=
        { toFun := fun u => (proj₁ u, fun k => u ⟨n₁ + k.1, by omega⟩)
          invFun := fun p k => if hk : k.1 < n₁ then p.1 ⟨k.1, hk⟩ else p.2 ⟨k.1 - n₁, by omega⟩
          left_inv := fun u => by
            funext k
            by_cases hk : k.1 < n₁
            · simp [proj₁, hk]
            · simp only [hk, ↓reduceDIte]
              exact congrArg u (Fin.ext (by dsimp; omega))
          right_inv := fun p => by
            ext k
            · simp [proj₁, k.2]
            · simp [show ¬ n₁ + k.1 < n₁ by omega] }
      exact map_uniform_proj_eq proj₁ e₁ (fun _ => rfl)
    let A₂ : Finset (Fin n₁ → Bool) := Finset.univ.filter fun v : Fin n₁ → Bool =>
      (∑ k, if v k then (1 : ℝ) else 0) < (n₁ : ℝ) / 2
    have hA₂_U : (49 / 100 : ℝ) ≤ ∑ v ∈ A₂, (U_n₁ v).toReal := by
      have hlow := uniform_sum_lt_half_lower n₁
      have h1_div : 1 / (2 * Real.sqrt ((n₁ : ℝ) + 1)) ≤ (1 / 100 : ℝ) := by
        have hle : (10 ^ 12 : ℝ) ≤ (n₁ : ℝ) + 1 := by
          have : 10 ^ 12 ≤ n₁ + 1 := by omega
          exact_mod_cast this
        calc 1 / (2 * Real.sqrt ((n₁ : ℝ) + 1)) ≤ 1 / (2 * Real.sqrt (10 ^ 12 : ℝ)) := by
              apply one_div_le_one_div_of_le (by positivity)
              gcongr
          _ = (1 / (2 * 10 ^ 6) : ℝ) := by
              rw [show (10 ^ 12 : ℝ) = (10 ^ 6 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
          _ ≤ 1 / 100 := by norm_num
      dsimp only [A₂, U_n₁]
      linarith
    have hsub2 : (Finset.univ.filter fun x : Fin m → Bool =>
          wtPrefix (pref x) ≤ t ∧ proj₁ (seg x) ∈ A₂) ⊆
        Finset.univ.filter (fun x : Fin m → Bool =>
          ((rankMap x i).1 : ℝ) < (t : ℝ) + (n₁ : ℝ) / 2) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, A₂] at hx ⊢
      have hrp : ((rankMap x p).1 : ℝ) = (wtPrefix (pref x) : ℝ) := by
        rw [rankMap_eq_prefix_add x p]
        simp [wtPrefix, pref]
      have hri := rankMap_split_add x hpi.le
      have hseg : (∑ k : Fin n₁, if proj₁ (seg x) k then (1 : ℝ) else 0) =
          ∑ k : Fin (i.1 - p.1), if x ⟨p.1 + 1 + k.1, by omega⟩ then (1 : ℝ) else 0 := rfl
      have hwtR : (wtPrefix (pref x) : ℝ) ≤ (t : ℝ) := by exact_mod_cast hx.1
      linarith [hx.2, hrp, hri, hseg, hwtR]
    have hcalc2 : (1 / 10 : ℝ) ≤
        ∑ x ∈ Finset.univ.filter (fun x : Fin m → Bool =>
          wtPrefix (pref x) ≤ t ∧ proj₁ (seg x) ∈ A₂), (X x).toReal := by
      rw [hevent_eq (fun a u => wtPrefix a ≤ t ∧ proj₁ u ∈ A₂)]
      have hterm : ∀ a, (P_pref a).toReal *
          ∑ u ∈ Finset.univ.filter (fun u => wtPrefix a ≤ t ∧ proj₁ u ∈ A₂), (K a u).toReal ≥
          (if wtPrefix a ≤ t then (P_pref a).toReal * (49 / 100 : ℝ) else 0) -
            (P_pref a).toReal * dist (K a) U_n := by
        intro a
        by_cases ha : wtPrefix a ≤ t
        · simp only [ha, true_and, ↓reduceIte]
          rw [sum_filter_map_toReal (K a) proj₁ A₂]
          have hdist := abs_sum_sub_sum_le_dist ((K a).map proj₁) U_n₁ A₂
          have hdist_le : dist ((K a).map proj₁) U_n₁ ≤ dist (K a) U_n := by
            rw [← hproj₁_U]
            exact dist_map_le (K a) U_n proj₁
          have hKa : (49 / 100 : ℝ) - dist (K a) U_n ≤ ∑ v ∈ A₂, (((K a).map proj₁) v).toReal := by
            linarith [(abs_le.mp hdist).1, hA₂_U, hdist_le]
          calc (P_pref a).toReal * (49 / 100 : ℝ) - (P_pref a).toReal * dist (K a) U_n
              = (P_pref a).toReal * ((49 / 100 : ℝ) - dist (K a) U_n) := by ring
            _ ≤ (P_pref a).toReal * ∑ v ∈ A₂, (((K a).map proj₁) v).toReal :=
              mul_le_mul_of_nonneg_left hKa ENNReal.toReal_nonneg
        · simp only [ha, false_and, Finset.filter_false, Finset.sum_empty, mul_zero, ↓reduceIte,
            zero_sub, ge_iff_le]
          exact neg_nonpos.mpr (mul_nonneg ENNReal.toReal_nonneg dist_nonneg)
      calc (1 / 10 : ℝ) ≤ (1 / 2 : ℝ) * (49 / 100 : ℝ) - (1 / 10 ^ 6 : ℝ) := by norm_num
        _ ≤ (∑ a ∈ Finset.univ.filter (fun a => wtPrefix a ≤ t), (P_pref a).toReal) *
              (49 / 100 : ℝ) - ∑ a, (P_pref a).toReal * dist (K a) U_n := by
            gcongr
        _ = ∑ a, (if wtPrefix a ≤ t then (P_pref a).toReal * (49 / 100 : ℝ) else 0) -
              ∑ a, (P_pref a).toReal * dist (K a) U_n := by
            rw [Finset.sum_mul, Finset.sum_filter]
        _ = ∑ a, ((if wtPrefix a ≤ t then (P_pref a).toReal * (49 / 100 : ℝ) else 0) -
              (P_pref a).toReal * dist (K a) U_n) := (Finset.sum_sub_distrib _ _).symm
        _ ≤ ∑ a, (P_pref a).toReal *
              ∑ u ∈ Finset.univ.filter (fun u => wtPrefix a ≤ t ∧ proj₁ u ∈ A₂), (K a u).toReal :=
            Finset.sum_le_sum fun a _ => hterm a
    exact hcalc2.trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun _ _ _ => ENNReal.toReal_nonneg)
  -- Step 5: Inequality 3 (joint rare event via Chebyshev on X_{i+1..j})
  · let proj₂ : (Fin n → Bool) → (Fin n₂ → Bool) := fun u k => u ⟨n₁ + k.1, by omega⟩
    let U_n₂ := uniformOfFintype (Fin n₂ → Bool)
    have hproj₂_U : U_n.map proj₂ = U_n₂ := by
      let e₂ : (Fin n → Bool) ≃ (Fin n₂ → Bool) × (Fin n₁ → Bool) :=
        { toFun := fun u => (proj₂ u, fun k => u ⟨k.1, by omega⟩)
          invFun := fun p k => if hk : k.1 < n₁ then p.2 ⟨k.1, hk⟩ else p.1 ⟨k.1 - n₁, by omega⟩
          left_inv := fun u => by
            funext k
            by_cases hk : k.1 < n₁
            · simp [hk]
            · simp only [proj₂, hk, ↓reduceDIte]
              exact congrArg u (Fin.ext (by dsimp; omega))
          right_inv := fun p => by
            ext k
            · simp [proj₂, show ¬ n₁ + k.1 < n₁ by omega]
            · simp [k.2] }
      exact map_uniform_proj_eq proj₂ e₂ (fun _ => rfl)
    let A₃ : Finset (Fin n₂ → Bool) := Finset.univ.filter fun w : Fin n₂ → Bool =>
      (n₂ : ℝ) / 2 + δ ≤ ∑ k, if w k then (1 : ℝ) else 0
    have hA₃_U : ∑ w ∈ A₃, (U_n₂ w).toReal ≤ (1 / 2000 : ℝ) := by
      have hcheb := uniform_sum_chebyshev n₂ hδ_pos
      refine hcheb.trans ?_
      have hδ_sq : δ ^ 2 = (c : ℝ) ^ (2 / 3 : ℝ) * (n₂ : ℝ) := by
        dsimp [δ]
        rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast ((c : ℝ) ^ (1 / 3 : ℝ)) 2,
          ← Real.rpow_mul hc_pos.le]
        norm_num
      have hratio : (n₂ : ℝ) / (4 * δ ^ 2) = 1 / (4 * (c : ℝ) ^ (2 / 3 : ℝ)) := by
        rw [hδ_sq]
        have hn₂R : (n₂ : ℝ) ≠ 0 := by positivity
        field_simp [hn₂R]
      rw [hratio]
      have hcR : (10 ^ 12 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc_lb
      have hc_two_thirds : (10 ^ 8 : ℝ) ≤ (c : ℝ) ^ (2 / 3 : ℝ) := by
        have h108 : (10 ^ 8 : ℝ) = (10 ^ 12 : ℝ) ^ (2 / 3 : ℝ) := by
          rw [show (10 ^ 12 : ℝ) = (10 ^ 4 : ℝ) ^ (3 : ℕ) by norm_num,
            ← Real.rpow_natCast (10 ^ 4 : ℝ) 3, ← Real.rpow_mul (by positivity)]
          norm_num
        rw [h108]
        exact Real.rpow_le_rpow (by positivity) hcR (by norm_num)
      calc 1 / (4 * (c : ℝ) ^ (2 / 3 : ℝ)) ≤ 1 / (4 * 10 ^ 8 : ℝ) := by
            apply one_div_le_one_div_of_le (by positivity)
            linarith
        _ ≤ 1 / 2000 := by norm_num
    have hsub3 : Finset.univ.filter (fun x : Fin m → Bool =>
          (t : ℝ) + (n₁ : ℝ) / 2 + (n₂ : ℝ) / 2 + δ ≤ (rankMap x j).1 ∧
          ((rankMap x i).1 : ℝ) < (t : ℝ) + (n₁ : ℝ) / 2) ⊆
        Finset.univ.filter (fun x : Fin m → Bool => proj₂ (seg x) ∈ A₃) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, A₃] at hx ⊢
      have hdiff := rankMap_split_add x hij.le
      have hseg₂ : (∑ k : Fin n₂, if proj₂ (seg x) k then (1 : ℝ) else 0) =
          ∑ k : Fin (j.1 - i.1), if x ⟨i.1 + 1 + k.1, by omega⟩ then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have hval : proj₂ (seg x) k = x ⟨i.1 + 1 + k.1, by omega⟩ :=
          congrArg x (Fin.ext (by dsimp [n₁]; omega))
        simp only [hval]
      linarith [hx.1, hx.2, hdiff, hseg₂]
    have hdist_snd : dist ((joint.map Prod.snd).map proj₂) U_n₂ ≤ (1 / 10 ^ 6 : ℝ) := by
      have hbind : joint.map Prod.snd = P_pref.bind K := by
        have h := congrArg (PMF.map Prod.snd) (bind_conditionalSnd joint)
        rw [PMF.map_bind] at h
        have h' : (fun a => ((K a).map (a, ·)).map Prod.snd) = K := by
          funext a
          exact (PMF.map_comp _ _ _).trans (PMF.map_id _)
        simpa [P_pref, K, h'] using h.symm
      calc dist ((joint.map Prod.snd).map proj₂) U_n₂
          = dist ((joint.map Prod.snd).map proj₂) (U_n.map proj₂) := by rw [hproj₂_U]
        _ ≤ dist (joint.map Prod.snd) U_n := dist_map_le _ _ proj₂
        _ = dist (P_pref.bind K) U_n := by rw [hbind]
        _ ≤ ∑ a, (P_pref a).toReal * dist (K a) U_n := dist_bind_left_le P_pref K U_n
        _ ≤ 1 / 10 ^ 6 := hE_dist
    have hmap_proj₂ : ∑ x ∈ Finset.univ.filter (fun x : Fin m → Bool => proj₂ (seg x) ∈ A₃),
        (X x).toReal = ∑ w ∈ A₃, (((joint.map Prod.snd).map proj₂) w).toReal := by
      have hcomp : (joint.map Prod.snd).map proj₂ = X.map (fun x => proj₂ (seg x)) := by
        simp only [joint, PMF.map_comp, Function.comp_def]
      rw [hcomp]
      exact sum_filter_map_toReal X (fun x => proj₂ (seg x)) A₃
    calc ∑ x ∈ Finset.univ.filter (fun x : Fin m → Bool =>
            (t : ℝ) + (n₁ : ℝ) / 2 + (n₂ : ℝ) / 2 + δ ≤ (rankMap x j).1 ∧
            ((rankMap x i).1 : ℝ) < (t : ℝ) + (n₁ : ℝ) / 2), (X x).toReal
        ≤ ∑ x ∈ Finset.univ.filter (fun x : Fin m → Bool => proj₂ (seg x) ∈ A₃), (X x).toReal :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub3 fun _ _ _ => ENNReal.toReal_nonneg
      _ = ∑ w ∈ A₃, (((joint.map Prod.snd).map proj₂) w).toReal := hmap_proj₂
      _ ≤ ∑ w ∈ A₃, (U_n₂ w).toReal + dist ((joint.map Prod.snd).map proj₂) U_n₂ := by
          have h := abs_sum_sub_sum_le_dist ((joint.map Prod.snd).map proj₂) U_n₂ A₃
          linarith [(abs_le.mp h).2]
      _ ≤ 1 / 2000 + 1 / 10 ^ 6 := add_le_add hA₃_U hdist_snd
      _ ≤ 1 / 1000 := by norm_num

/-- Non-degenerate witness inhabiting `lemma_23` on the uniform distribution over
`Fin (C₀ + 3) → Bool` with `p = 0`, `i = C₀ + 1`, `j = C₀ + 2`. -/
private theorem lemma_23_nonvacuous :
    ∃ C₀ : ℕ, 100 ≤ C₀ ∧
      ∃ (m c : ℕ) (p i j : Fin m) (X : PMF (Fin m → Bool)),
        2 ≤ m ∧ C₀ ≤ c ∧ IsComet c p.1 i.1 j.1 ∧
        ((j.1 - p.1 : ℕ) : ℝ) - 1 / (c : ℝ) ≤
          conditionalEntropy (X.map fun x =>
            (fun k : Fin (p.1 + 1) => x ⟨k.1, by omega⟩,
             fun k : Fin (j.1 - p.1) => x ⟨p.1 + 1 + k.1, by omega⟩)) ∧
        ∃ t : ℕ,
          (1 / 10 : ℝ) ≤ ∑ x ∈ Finset.univ.filter (fun x : Fin m → Bool =>
            (t : ℝ) + ((i.1 - p.1 : ℕ) : ℝ) / 2 + ((j.1 - i.1 : ℕ) : ℝ) / 2 +
              (c : ℝ) ^ (1 / 3 : ℝ) * Real.sqrt (j.1 - i.1 : ℕ) ≤ (rankMap x j).1),
            (X x).toReal ∧
          (1 / 10 : ℝ) ≤ ∑ x ∈ Finset.univ.filter (fun x : Fin m → Bool =>
            ((rankMap x i).1 : ℝ) < (t : ℝ) + ((i.1 - p.1 : ℕ) : ℝ) / 2), (X x).toReal ∧
          ∑ x ∈ Finset.univ.filter (fun x : Fin m → Bool =>
            (t : ℝ) + ((i.1 - p.1 : ℕ) : ℝ) / 2 + ((j.1 - i.1 : ℕ) : ℝ) / 2 +
              (c : ℝ) ^ (1 / 3 : ℝ) * Real.sqrt (j.1 - i.1 : ℕ) ≤ (rankMap x j).1 ∧
            ((rankMap x i).1 : ℝ) < (t : ℝ) + ((i.1 - p.1 : ℕ) : ℝ) / 2),
            (X x).toReal ≤ 1 / 1000 := by
  obtain ⟨C₀, hC₀, h23⟩ := lemma_23
  let m : ℕ := C₀ + 3
  let p : Fin m := ⟨0, by omega⟩
  let i : Fin m := ⟨C₀ + 1, by omega⟩
  let j : Fin m := ⟨C₀ + 2, by omega⟩
  let X : PMF (Fin m → Bool) := uniformOfFintype (Fin m → Bool)
  have hcomet : IsComet C₀ p.1 i.1 j.1 := by
    refine ⟨by dsimp [p, i]; omega, by dsimp [i, j]; omega, ?_⟩
    dsimp [p, i, j]
    rw [show C₀ + 2 - (C₀ + 1) = 1 by omega, mul_one]
    omega
  have hH : ((j.1 - p.1 : ℕ) : ℝ) - 1 / (C₀ : ℝ) ≤
      conditionalEntropy (X.map fun x =>
        (fun k : Fin (p.1 + 1) => x ⟨k.1, by omega⟩,
         fun k : Fin (j.1 - p.1) => x ⟨p.1 + 1 + k.1, by omega⟩)) := by
    have hsplit : (X.map fun x : Fin m → Bool =>
        (fun k : Fin (p.1 + 1) => x ⟨k.1, by omega⟩,
         fun k : Fin (j.1 - p.1) => x ⟨p.1 + 1 + k.1, by omega⟩)) =
        uniformOfFintype ((Fin (p.1 + 1) → Bool) × (Fin (j.1 - p.1) → Bool)) := by
      let e : (Fin m → Bool) ≃ (Fin (p.1 + 1) → Bool) × (Fin (j.1 - p.1) → Bool) :=
        { toFun := fun x =>
            (fun k => x ⟨k.1, by omega⟩, fun k => x ⟨p.1 + 1 + k.1, by omega⟩)
          invFun := fun q r =>
            if hr : r.1 < p.1 + 1 then q.1 ⟨r.1, hr⟩
            else q.2 ⟨r.1 - (p.1 + 1), by have := r.2; dsimp [m, p, j] at *; omega⟩
          left_inv := fun x => by
            funext r
            by_cases hr : r.1 < p.1 + 1
            · simp [hr]
            · simp only [hr, ↓reduceDIte]
              exact congrArg x (Fin.ext (by dsimp [p]; omega))
          right_inv := fun q => by
            ext r
            · have hr : r.1 < p.1 + 1 := r.2
              simp only [hr, ↓reduceDIte, Fin.eta]
            · have hnot : ¬ p.1 + 1 + r.1 < p.1 + 1 := by omega
              simp only [hnot, ↓reduceDIte]
              exact congrArg q.2 (Fin.ext (by dsimp [p]; omega)) }
      exact uniformOfFintype_map_equiv e
    rw [hsplit, ← uniformOfFintype_prod, conditionalEntropy_bind_pair,
      ← Finset.sum_mul, sum_toReal, one_mul, entropy_uniform, logb_two_card_fin_bool]
    have hC₀_pos : (0 : ℝ) < (C₀ : ℝ) := by exact_mod_cast (by omega : 0 < C₀)
    linarith [one_div_nonneg.mpr hC₀_pos.le]
  exact ⟨C₀, hC₀, m, C₀, p, i, j, X, by dsimp [m]; omega, le_rfl, hcomet, hH,
    h23 p i j X le_rfl hcomet hH⟩

end Papers.lipics_ccc_2023_26
