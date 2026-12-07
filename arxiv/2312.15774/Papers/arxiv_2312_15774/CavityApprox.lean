module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yueqi Sheng, Qiang Wu, "Central limit
   theorem of overlap for the mean field Ghatak–Sherrington model", arXiv:2312.15774 (v2),
   https://arxiv.org/abs/2312.15774, DOI: https://doi.org/10.1063/5.0213436. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15774.Concentration

import Mathlib.Tactic

/-!
# Multi-Factor Overlap Concentration and Cavity Approximation Propositions

This module proves the quantitative multi-factor `isOrderNO` concentration and first- and
second-order cavity approximation propositions of Section 3:
1. Arbitrary bounded products of $H$ centered (or truncated) overlaps satisfy
   $\nu(\prod_v |R_{a_v, b_v} - Q_{a_v, b_v}|) = O_N(H)$ and the uniform-in-$t \in [0, 1]$
   interpolation bound $\nu_t(|B \cdot \prod (R^- - Q) \cdot \prod (R - Q)|) \le K N^{-H/2}$.
2. First- and second-order cavity approximation (`prop_approx`, `\label{eq:1st approx}` and
   `\label{eq:2nd approx}`): for any product $f$ of $H$ centered (or truncated) overlaps
   (and bounded multipliers), $|\nu_0(f) - \nu(f)| = O_N(H + 1)$ and
   $|\nu_0(f) + \nu'_0(f) - \nu(f)| = O_N(H + 2)$.

## Main declarations

- **Multi-factor `isOrderNO` bounds**: `isOrderNO_nu_abs_prod_sub`, `isOrderNO_nuT_abs_prod_sub`,
  `isOrderNO_nu_abs_bdd_mul_prod_sub`, `isOrderNO_nuT_abs_bdd_mul_prod_sub`,
  `isOrderNO_nuT_abs_bdd_mul_prod_minus_sub`,
  `isOrderNO_nuT_abs_bdd_mul_prod_minus_and_prod_sub`.
- **Cavity approximations**: `prop_approx_first_mixed_bdd`, `prop_approx_second_mixed_bdd`,
  `prop_approx_first`, `prop_approx_second`, `prop_approx`, `prop_approx_first_minus`,
  `prop_approx_second_minus`.

## Source correspondence

- `main.tex` (`arXiv:2312.15774v2`):
  - Section 3 (`\label{prop: approx}`, `\label{eq:1st approx}`, `\label{eq:2nd approx}`, lines
    593–599).
-/

public section

open Finset Filter MeasureTheory
open scoped BigOperators

namespace Papers.arxiv_2312_15774

open ProbabilityTheory

/-! ### 1. Multi-Factor Generalized Hölder Bounds for Centered Overlaps -/

private lemma prod_abs_le_sum_pow_div {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hs : s.Nonempty) :
    (∏ i ∈ s, f i) ≤ (∑ i ∈ s, f i ^ s.card) / (s.card : ℝ) := by
  have hc_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hgm := Real.geom_mean_le_arith_mean_weighted s
    (fun _ ↦ 1 / (s.card : ℝ)) (fun i ↦ f i ^ s.card)
    (fun _ _ ↦ by positivity) (by simp [hc_pos.ne']) (fun i hi ↦ pow_nonneg (hf i hi) s.card)
  have hprod_eq : (∏ i ∈ s, (f i ^ s.card) ^ (1 / (s.card : ℝ))) = ∏ i ∈ s, f i := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [← Real.rpow_natCast (f i) s.card, ← Real.rpow_mul (hf i hi),
      mul_one_div_cancel hc_pos.ne', Real.rpow_one]
  have hsum_eq : (∑ i ∈ s, (1 / (s.card : ℝ)) * f i ^ s.card) =
      (∑ i ∈ s, f i ^ s.card) / (s.card : ℝ) := by
    rw [← Finset.mul_sum, one_div_mul_eq_div]
  rwa [hprod_eq, hsum_eq] at hgm

private lemma prod_abs_le_const_mul_sum_pow {α : Type*} (factors : List α) (g : α → ℝ) :
    (∏ v : Fin factors.length, |g (factors.get v)|) ≤
      if factors.length = 0 then 1
      else (∑ v : Fin factors.length, |g (factors.get v)| ^ factors.length) /
        (factors.length : ℝ) := by
  split_ifs with hlen
  · have : Fin factors.length → False := fun v ↦ by have := v.isLt; omega
    simp [Finset.univ_eq_empty_iff.mpr ⟨this⟩]
  · have hne : (Finset.univ : Finset (Fin factors.length)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hlen⟩, Finset.mem_univ _⟩
    simpa [Finset.card_univ, Fintype.card_fin] using
      prod_abs_le_sum_pow_div Finset.univ (f := fun v ↦ |g (factors.get v)|)
        (fun _ _ ↦ abs_nonneg _) hne

/-- Multi-factor `isOrderNO` moment bound for an arbitrary product of centered overlaps
$|R_{a_v, b_v} - Q_{a_v, b_v}|$: $\nu(\prod_{v} |R_{a_v, b_v} - Q_{a_v, b_v}|) = O_N(H)$. -/
theorem isOrderNO_nu_abs_prod_sub {S n : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) (pairs : List (Fin n × Fin n)) :
    isOrderNO (pairs.length : ℝ) (fun N ↦ nu (N := N) (S := S) β D h
      (fun σ : Fin n → Config N S ↦
        ∏ v : Fin pairs.length,
          |overlap (pairs.get v).1 (pairs.get v).2 σ -
            targetOverlap S β D h (pairs.get v).1 (pairs.get v).2|)) := by
  rcases eq_or_ne pairs.length 0 with h0 | hpos
  · rw [show (pairs.length : ℝ) = 0 by exact_mod_cast h0]
    refine (isOrderNO_congr fun N _ ↦ ?_).mpr (isOrderNO_const 1)
    have hempty : Fin pairs.length → False := fun v ↦ by have := v.isLt; omega
    simp [Finset.univ_eq_empty_iff.mpr ⟨hempty⟩]
  · refine isOrderNO_mono (le_rfl) ?_
    have hsum : isOrderNO (pairs.length : ℝ) (fun N ↦
        (∑ v : Fin pairs.length, nu (N := N) (S := S) β D h (fun σ : Fin n → Config N S ↦
          |overlap (pairs.get v).1 (pairs.get v).2 σ -
            targetOverlap S β D h (pairs.get v).1 (pairs.get v).2| ^ pairs.length)) /
          (pairs.length : ℝ)) := by
      refine (isOrderNO_congr fun N _ ↦ (one_div_mul_eq_div _ _).symm).mpr
        (isOrderNO_const_mul (1 / (pairs.length : ℝ)) (isOrderNO_sum Finset.univ fun v _ ↦ ?_))
      exact isOrderNO_nu_abs_overlap_sub_pow D h hβ0 hβ (pairs.get v).1 (pairs.get v).2
        pairs.length
    rcases hsum with ⟨K, hK, hbd⟩
    refine ⟨K, hK, fun N hN ↦ ?_⟩
    have hnn : 0 ≤ nu (N := N) (S := S) β D h (fun σ : Fin n → Config N S ↦
        ∏ v : Fin pairs.length,
          |overlap (pairs.get v).1 (pairs.get v).2 σ -
            targetOverlap S β D h (pairs.get v).1 (pairs.get v).2|) :=
      nu_nonneg β D h fun _ ↦ Finset.prod_nonneg fun _ _ ↦ abs_nonneg _
    rw [abs_of_nonneg hnn]
    have hpw : ∀ σ : Fin n → Config N S,
        (∏ v : Fin pairs.length,
          |overlap (pairs.get v).1 (pairs.get v).2 σ -
            targetOverlap S β D h (pairs.get v).1 (pairs.get v).2|) ≤
        (∑ v : Fin pairs.length,
          |overlap (pairs.get v).1 (pairs.get v).2 σ -
            targetOverlap S β D h (pairs.get v).1 (pairs.get v).2| ^ pairs.length) /
          (pairs.length : ℝ) := fun σ ↦ by
      have h1 := prod_abs_le_const_mul_sum_pow pairs (fun p ↦
        overlap p.1 p.2 σ - targetOverlap S β D h p.1 p.2)
      simpa [hpos] using h1
    have hmono := nu_mono β D h hpw
    rw [nu_div_const, nu_finset_sum] at hmono
    exact hmono.trans ((le_abs_self _).trans (hbd N hN))

/-- Multi-factor `isOrderNO` bound at interpolation time $t \in [0, 1]$ for an arbitrary product
of centered overlaps $\nu_t(\prod_{v} |R_{a_v, b_v} - Q_{a_v, b_v}|) = O_N(H)$ uniformly in
$t \in [0, 1]$. -/
theorem isOrderNO_nuT_abs_prod_sub {S n : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) (pairs : List (Fin n × Fin n)) :
    ∃ K ≥ 0, ∀ (N : ℕ) (hN : 1 ≤ N) (t : ℝ), 0 ≤ t → t ≤ 1 →
      nuT hN β D h (fixedPointP S β D h) (fixedPointQ S β D h) t
          (fun σ : Fin n → Config N S ↦
            ∏ v : Fin pairs.length,
              |overlap (pairs.get v).1 (pairs.get v).2 σ -
                targetOverlap S β D h (pairs.get v).1 (pairs.get v).2|) ≤
        K * (N : ℝ) ^ (-(pairs.length : ℝ) / 2) := by
  obtain ⟨K, hK, hbd⟩ := isOrderNO_nu_abs_prod_sub (S := S) (n := n) D h hβ0 hβ pairs
  let Cexp : ℝ := Real.exp (6 * (n : ℝ) ^ 2 * β ^ 2 * (S : ℝ) ^ 4)
  refine ⟨Cexp * K, mul_nonneg (Real.exp_pos _).le hK, fun N hN t ht0 ht1 ↦ ?_⟩
  have hexp := lem_exp_decay hN β D h t ht0 ht1
    (f := fun σ : Fin n → Config N S ↦
      ∏ v : Fin pairs.length,
        |overlap (pairs.get v).1 (pairs.get v).2 σ -
          targetOverlap S β D h (pairs.get v).1 (pairs.get v).2|)
    (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
  have hN_le := (le_abs_self _).trans (hbd N hN)
  exact hexp.trans ((mul_le_mul_of_nonneg_left hN_le (Real.exp_pos _).le).trans_eq (by ring))

/-- Multi-factor `isOrderNO` bound for a product containing an arbitrary bounded factor $B(\sigma)$
and $H$ centered overlaps: $\nu(|B \cdot \prod_v (R_{a_v, b_v} - Q_{a_v, b_v})|) = O_N(H)$. -/
theorem isOrderNO_nu_abs_bdd_mul_prod_sub {S n : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) (B : ∀ N : ℕ, (Fin n → Config N S) → ℝ)
    (C : ℝ) (hC : ∀ N : ℕ, 1 ≤ N → ∀ σ, |B N σ| ≤ C) (pairs : List (Fin n × Fin n)) :
    isOrderNO (pairs.length : ℝ) (fun N ↦ nu (N := N) (S := S) β D h
      (fun σ : Fin n → Config N S ↦
        B N σ * ∏ v : Fin pairs.length,
          (overlap (pairs.get v).1 (pairs.get v).2 σ -
            targetOverlap S β D h (pairs.get v).1 (pairs.get v).2))) := by
  obtain ⟨K, hK, hbd⟩ := isOrderNO_nu_abs_prod_sub (S := S) (n := n) D h hβ0 hβ pairs
  refine ⟨max C 0 * K, mul_nonneg (le_max_right _ _) hK, fun N hN ↦ ?_⟩
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  have hB : ∀ σ, |B N σ| ≤ max C 0 := fun σ ↦ (hC N hN σ).trans (le_max_left _ _)
  refine (abs_nu_le_nu_abs β D h _).trans ?_
  have hpw : ∀ σ : Fin n → Config N S,
      |B N σ * ∏ v : Fin pairs.length,
          (overlap (pairs.get v).1 (pairs.get v).2 σ -
            targetOverlap S β D h (pairs.get v).1 (pairs.get v).2)| ≤
        max C 0 * ∏ v : Fin pairs.length,
          |overlap (pairs.get v).1 (pairs.get v).2 σ -
            targetOverlap S β D h (pairs.get v).1 (pairs.get v).2| := fun σ ↦ by
    rw [abs_mul, Finset.abs_prod]
    exact mul_le_mul_of_nonneg_right (hB σ)
      (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
  have hmono := nu_mono β D h hpw
  rw [nu_const_mul] at hmono
  have hN_le := (le_abs_self _).trans (hbd N hN)
  exact hmono.trans ((mul_le_mul_of_nonneg_left hN_le hC0).trans_eq (by ring))

/-- Multi-factor `isOrderNO` bound at time $t \in [0, 1]$ for products including an arbitrary
bounded factor $B(\sigma)$: uniformly bounded by $K N^{-H/2}$. -/
theorem isOrderNO_nuT_abs_bdd_mul_prod_sub {S n : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) (B : ∀ N : ℕ, (Fin n → Config N S) → ℝ)
    (C : ℝ) (hC : ∀ N : ℕ, 1 ≤ N → ∀ σ, |B N σ| ≤ C) (pairs : List (Fin n × Fin n)) :
    ∃ K ≥ 0, ∀ (N : ℕ) (hN : 1 ≤ N) (t : ℝ), 0 ≤ t → t ≤ 1 →
      |nuT hN β D h (fixedPointP S β D h) (fixedPointQ S β D h) t
          (fun σ : Fin n → Config N S ↦
            B N σ * ∏ v : Fin pairs.length,
              (overlap (pairs.get v).1 (pairs.get v).2 σ -
                targetOverlap S β D h (pairs.get v).1 (pairs.get v).2))| ≤
        K * (N : ℝ) ^ (-(pairs.length : ℝ) / 2) := by
  obtain ⟨K, hK, hbd⟩ := isOrderNO_nuT_abs_prod_sub (S := S) (n := n) D h hβ0 hβ pairs
  refine ⟨max C 0 * K, mul_nonneg (le_max_right _ _) hK, fun N hN t ht0 ht1 ↦ ?_⟩
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  refine (abs_nuT_le_nuT_abs hN β D h _ _ t _).trans ?_
  have hpw : ∀ σ : Fin n → Config N S,
      |B N σ * ∏ v : Fin pairs.length,
          (overlap (pairs.get v).1 (pairs.get v).2 σ -
            targetOverlap S β D h (pairs.get v).1 (pairs.get v).2)| ≤
        max C 0 * ∏ v : Fin pairs.length,
          |overlap (pairs.get v).1 (pairs.get v).2 σ -
            targetOverlap S β D h (pairs.get v).1 (pairs.get v).2| := fun σ ↦ by
    rw [abs_mul, Finset.abs_prod]
    exact mul_le_mul_of_nonneg_right ((hC N hN σ).trans (le_max_left _ _))
      (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
  have hmono := nuT_mono hN β D h (fixedPointP S β D h) (fixedPointQ S β D h) t hpw
  rw [nuT_const_mul] at hmono
  exact hmono.trans ((mul_le_mul_of_nonneg_left (hbd N hN t ht0 ht1) hC0).trans_eq (by ring))

private lemma isOrderNO_nuT_abs_prod_minus_sub {S n : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) (pairs : List (Fin n × Fin n)) :
    ∃ K ≥ 0, ∀ (N : ℕ) (hN : 1 ≤ N) (t : ℝ), 0 ≤ t → t ≤ 1 →
      nuT hN β D h (fixedPointP S β D h) (fixedPointQ S β D h) t
          (fun σ : Fin n → Config N S ↦
            ∏ v : Fin pairs.length,
              |overlapMinus hN (pairs.get v).1 (pairs.get v).2 σ -
                targetOverlap S β D h (pairs.get v).1 (pairs.get v).2|) ≤
        K * (N : ℝ) ^ (-(pairs.length : ℝ) / 2) := by
  rcases eq_or_ne pairs.length 0 with h0 | hpos
  · refine ⟨1, zero_le_one, fun N hN t _ _ ↦ ?_⟩
    have hempty : Fin pairs.length → False := fun v ↦ by have := v.isLt; omega
    have hu : (Finset.univ : Finset (Fin pairs.length)) = ∅ :=
      Finset.univ_eq_empty_iff.mpr ⟨hempty⟩
    simp only [hu, Finset.prod_empty, nuT_const]
    simp [h0]
  · have hm : isOrderNO (pairs.length : ℝ) (fun N ↦
        (∑ v : Fin pairs.length, nu (N := N) (S := S) β D h (fun σ : Fin n → Config N S ↦
          |overlapMinusSeq (pairs.get v).1 (pairs.get v).2 σ -
            targetOverlap S β D h (pairs.get v).1 (pairs.get v).2| ^ pairs.length)) /
          (pairs.length : ℝ)) :=
      (isOrderNO_congr fun N _ ↦ (one_div_mul_eq_div _ _).symm).mpr
        (isOrderNO_const_mul (1 / (pairs.length : ℝ))
          (isOrderNO_sum Finset.univ fun v _ ↦
            isOrderNO_nu_abs_overlapMinusSeq_sub_pow D h hβ0 hβ (pairs.get v).1 (pairs.get v).2
              pairs.length))
    obtain ⟨K, hK, hbd⟩ := hm
    let Cexp : ℝ := Real.exp (6 * (n : ℝ) ^ 2 * β ^ 2 * (S : ℝ) ^ 4)
    refine ⟨Cexp * K, mul_nonneg (Real.exp_pos _).le hK, fun N hN t ht0 ht1 ↦ ?_⟩
    have hexp := lem_exp_decay hN β D h t ht0 ht1
      (f := fun σ : Fin n → Config N S ↦
        ∏ v : Fin pairs.length,
          |overlapMinus hN (pairs.get v).1 (pairs.get v).2 σ -
            targetOverlap S β D h (pairs.get v).1 (pairs.get v).2|)
      (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
    have hpw : ∀ σ : Fin n → Config N S,
        (∏ v : Fin pairs.length,
          |overlapMinus hN (pairs.get v).1 (pairs.get v).2 σ -
            targetOverlap S β D h (pairs.get v).1 (pairs.get v).2|) ≤
        (∑ v : Fin pairs.length,
          |overlapMinusSeq (pairs.get v).1 (pairs.get v).2 σ -
            targetOverlap S β D h (pairs.get v).1 (pairs.get v).2| ^ pairs.length) /
          (pairs.length : ℝ) := fun σ ↦ by
      have h1 := prod_abs_le_const_mul_sum_pow pairs (fun p ↦
        overlapMinus hN p.1 p.2 σ - targetOverlap S β D h p.1 p.2)
      simpa [hpos, overlapMinusSeq_of_one_le hN] using h1
    have hmono := nu_mono β D h hpw
    rw [nu_div_const, nu_finset_sum] at hmono
    have hN_le := hmono.trans ((le_abs_self _).trans (hbd N hN))
    exact hexp.trans ((mul_le_mul_of_nonneg_left hN_le (Real.exp_pos _).le).trans_eq (by ring))

/-- Multi-factor `isOrderNO` bound at time $t \in [0, 1]$ for products of a bounded factor and $H$
centered truncated overlaps $R^-_{a_v, b_v} - Q_{a_v, b_v}$. -/
theorem isOrderNO_nuT_abs_bdd_mul_prod_minus_sub {S n : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) (B : ∀ N : ℕ, (Fin n → Config N S) → ℝ)
    (C : ℝ) (hC : ∀ N : ℕ, 1 ≤ N → ∀ σ, |B N σ| ≤ C) (pairs : List (Fin n × Fin n)) :
    ∃ K ≥ 0, ∀ (N : ℕ) (hN : 1 ≤ N) (t : ℝ), 0 ≤ t → t ≤ 1 →
      |nuT hN β D h (fixedPointP S β D h) (fixedPointQ S β D h) t
          (fun σ : Fin n → Config N S ↦
            B N σ * ∏ v : Fin pairs.length,
              (overlapMinus hN (pairs.get v).1 (pairs.get v).2 σ -
                targetOverlap S β D h (pairs.get v).1 (pairs.get v).2))| ≤
        K * (N : ℝ) ^ (-(pairs.length : ℝ) / 2) := by
  obtain ⟨K, hK, hbd⟩ := isOrderNO_nuT_abs_prod_minus_sub (S := S) (n := n) D h hβ0 hβ pairs
  refine ⟨max C 0 * K, mul_nonneg (le_max_right _ _) hK, fun N hN t ht0 ht1 ↦ ?_⟩
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  refine (abs_nuT_le_nuT_abs hN β D h _ _ t _).trans ?_
  have hpw : ∀ σ : Fin n → Config N S,
      |B N σ * ∏ v : Fin pairs.length,
          (overlapMinus hN (pairs.get v).1 (pairs.get v).2 σ -
            targetOverlap S β D h (pairs.get v).1 (pairs.get v).2)| ≤
        max C 0 * ∏ v : Fin pairs.length,
          |overlapMinus hN (pairs.get v).1 (pairs.get v).2 σ -
            targetOverlap S β D h (pairs.get v).1 (pairs.get v).2| := fun σ ↦ by
    rw [abs_mul, Finset.abs_prod]
    exact mul_le_mul_of_nonneg_right ((hC N hN σ).trans (le_max_left _ _))
      (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
  have hmono := nuT_mono hN β D h (fixedPointP S β D h) (fixedPointQ S β D h) t hpw
  rw [nuT_const_mul] at hmono
  exact hmono.trans ((mul_le_mul_of_nonneg_left (hbd N hN t ht0 ht1) hC0).trans_eq (by ring))

private lemma prod_list_cons {α : Type*} (x : α) (xs : List α) (f : α → ℝ) :
    (∏ v : Fin (x :: xs).length, f ((x :: xs).get v)) =
      f x * ∏ v : Fin xs.length, f (xs.get v) := by
  simpa using Fin.prod_univ_succ (fun v : Fin (x :: xs).length ↦ f ((x :: xs).get v))

/-- Mixed multi-factor `isOrderNO` bound at time $t \in [0, 1]$ for products of a bounded factor
$B(\sigma)$, a list `minusPairs` of centered truncated overlaps $R^- - Q$, and a list `pairs` of
centered full overlaps $R - Q$. -/
theorem isOrderNO_nuT_abs_bdd_mul_prod_minus_and_prod_sub {S n : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S)
    (minusPairs : List (Fin n × Fin n)) (pairs : List (Fin n × Fin n))
    (B : ∀ N : ℕ, (Fin n → Config N S) → ℝ)
    (C : ℝ) (hC : ∀ N : ℕ, 1 ≤ N → ∀ σ, |B N σ| ≤ C) :
    ∃ K ≥ 0, ∀ (N : ℕ) (hN : 1 ≤ N) (t : ℝ), 0 ≤ t → t ≤ 1 →
      |nuT hN β D h (fixedPointP S β D h) (fixedPointQ S β D h) t
          (fun σ : Fin n → Config N S ↦
            B N σ *
              (∏ v : Fin minusPairs.length,
                (overlapMinus hN (minusPairs.get v).1 (minusPairs.get v).2 σ -
                  targetOverlap S β D h (minusPairs.get v).1 (minusPairs.get v).2)) *
              (∏ v : Fin pairs.length,
                (overlap (pairs.get v).1 (pairs.get v).2 σ -
                  targetOverlap S β D h (pairs.get v).1 (pairs.get v).2)))| ≤
        K * (N : ℝ) ^ (-((minusPairs.length + pairs.length : ℕ) : ℝ) / 2) := by
  induction minusPairs generalizing pairs B C with
  | nil =>
    obtain ⟨K, hK, hbd⟩ := isOrderNO_nuT_abs_bdd_mul_prod_sub (S := S) (n := n) D h hβ0 hβ
      B C hC pairs
    refine ⟨K, hK, fun N hN t ht0 ht1 ↦ ?_⟩
    have hempty : Fin ([] : List (Fin n × Fin n)).length → False := fun v ↦ by
      have := v.isLt; simp at this
    have hu : (Finset.univ : Finset (Fin ([] : List (Fin n × Fin n)).length)) = ∅ :=
      Finset.univ_eq_empty_iff.mpr ⟨hempty⟩
    simpa [hu, mul_one] using hbd N hN t ht0 ht1
  | cons p ps ih =>
    obtain ⟨K₁, hK₁, hbd₁⟩ := ih (p :: pairs) B C hC
    let B' : ∀ N : ℕ, (Fin n → Config N S) → ℝ := fun N σ ↦
      if hN : 1 ≤ N then B N σ * lastSpinProd hN p.1 p.2 σ else 0
    have hC' : ∀ N : ℕ, 1 ≤ N → ∀ σ, |B' N σ| ≤ max C 0 * (S : ℝ) ^ 2 := fun N hN σ ↦ by
      simp only [B', hN, ↓reduceDIte, abs_mul]
      exact mul_le_mul ((hC N hN σ).trans (le_max_left _ _))
        (abs_lastSpinProd_le hN p.1 p.2 σ) (abs_nonneg _) (le_max_right _ _)
    obtain ⟨K₂, hK₂, hbd₂⟩ := ih pairs B' (max C 0 * (S : ℝ) ^ 2) hC'
    refine ⟨K₁ + K₂, add_nonneg hK₁ hK₂, fun N hN t ht0 ht1 ↦ ?_⟩
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
    have hsplit : (fun σ : Fin n → Config N S ↦
        B N σ *
          (∏ v : Fin (p :: ps).length,
            (overlapMinus hN ((p :: ps).get v).1 ((p :: ps).get v).2 σ -
              targetOverlap S β D h ((p :: ps).get v).1 ((p :: ps).get v).2)) *
          (∏ v : Fin pairs.length,
            (overlap (pairs.get v).1 (pairs.get v).2 σ -
              targetOverlap S β D h (pairs.get v).1 (pairs.get v).2))) =
        fun σ ↦
          (B N σ *
            (∏ v : Fin ps.length,
              (overlapMinus hN (ps.get v).1 (ps.get v).2 σ -
                targetOverlap S β D h (ps.get v).1 (ps.get v).2)) *
            (∏ v : Fin (p :: pairs).length,
              (overlap ((p :: pairs).get v).1 ((p :: pairs).get v).2 σ -
                targetOverlap S β D h ((p :: pairs).get v).1 ((p :: pairs).get v).2))) -
          (1 / (N : ℝ)) * (B' N σ *
            (∏ v : Fin ps.length,
              (overlapMinus hN (ps.get v).1 (ps.get v).2 σ -
                targetOverlap S β D h (ps.get v).1 (ps.get v).2)) *
            (∏ v : Fin pairs.length,
              (overlap (pairs.get v).1 (pairs.get v).2 σ -
                targetOverlap S β D h (pairs.get v).1 (pairs.get v).2))) := by
      ext σ
      rw [prod_list_cons p ps (fun q ↦ overlapMinus hN q.1 q.2 σ - targetOverlap S β D h q.1 q.2),
        prod_list_cons p pairs (fun q ↦ overlap q.1 q.2 σ - targetOverlap S β D h q.1 q.2)]
      simp only [B', hN, ↓reduceDIte, overlapMinus_def]
      ring
    rw [hsplit, nuT_sub, nuT_const_mul]
    refine (abs_sub _ _).trans ?_
    have hterm1 := hbd₁ N hN t ht0 ht1
    rw [show ps.length + (p :: pairs).length = (p :: ps).length + pairs.length by simp; omega]
      at hterm1
    have hterm2 := hbd₂ N hN t ht0 ht1
    have hexp_le : (1 / (N : ℝ)) * (N : ℝ) ^ (-((ps.length + pairs.length : ℕ) : ℝ) / 2) ≤
        (N : ℝ) ^ (-(((p :: ps).length + pairs.length : ℕ) : ℝ) / 2) := by
      rw [one_div, ← Real.rpow_neg_one (N : ℝ), ← Real.rpow_add hN_pos]
      refine Real.rpow_le_rpow_of_exponent_le hN_ge1 ?_
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith
    have h2 : |(1 / (N : ℝ)) * nuT hN β D h (fixedPointP S β D h) (fixedPointQ S β D h) t
        (fun σ ↦ B' N σ *
          (∏ v : Fin ps.length,
            (overlapMinus hN (ps.get v).1 (ps.get v).2 σ -
              targetOverlap S β D h (ps.get v).1 (ps.get v).2)) *
          (∏ v : Fin pairs.length,
            (overlap (pairs.get v).1 (pairs.get v).2 σ -
              targetOverlap S β D h (pairs.get v).1 (pairs.get v).2)))| ≤
        K₂ * (N : ℝ) ^ (-(((p :: ps).length + pairs.length : ℕ) : ℝ) / 2) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc
        (1 / (N : ℝ)) * |nuT hN β D h (fixedPointP S β D h) (fixedPointQ S β D h) t _|
          ≤ (1 / (N : ℝ)) * (K₂ * (N : ℝ) ^ (-((ps.length + pairs.length : ℕ) : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left hterm2 (by positivity)
        _ = K₂ * ((1 / (N : ℝ)) * (N : ℝ) ^ (-((ps.length + pairs.length : ℕ) : ℝ) / 2)) := by
            ring
        _ ≤ K₂ * (N : ℝ) ^ (-(((p :: ps).length + pairs.length : ℕ) : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left hexp_le hK₂
    exact (add_le_add hterm1 h2).trans_eq (by ring)

/-! ### 2. Cavity Approximation Propositions (`prop_approx`) -/

private lemma nuTDerivGen_abs_le_uniform {S n : ℕ} {β : ℝ} (D h : ℝ)
    (f : ∀ N : ℕ, (Fin n → Config N S) → ℝ) (H : ℝ)
    (hprod : ∀ m : ℕ, ∀ (a b : Fin m) (e : Fin n ↪ Fin m),
      ∃ K ≥ 0, ∀ (N : ℕ) (hN : 1 ≤ N) (t : ℝ), 0 ≤ t → t ≤ 1 →
        |nuT hN β D h (fixedPointP S β D h) (fixedPointQ S β D h) t
            (fun σ : Fin m → Config N S ↦
              lastSpinProd hN a b σ *
                (overlapMinus hN a b σ - targetOverlap S β D h a b) * f N (σ ∘ e))| ≤
          K * (N : ℝ) ^ (-(H + 1) / 2)) :
    ∃ K ≥ 0, ∀ (N : ℕ) (hN : 1 ≤ N) (t : ℝ), 0 ≤ t → t ≤ 1 →
      |nuTDerivGen hN β D h (fixedPointP S β D h) (fixedPointQ S β D h) t (f N)| ≤
        K * (N : ℝ) ^ (-(H + 1) / 2) := by
  have hK1 : ∀ k l : Fin n, ∃ K ≥ 0, ∀ (N : ℕ) (hN : 1 ≤ N) (t : ℝ), 0 ≤ t → t ≤ 1 →
      |nuT hN β D h (fixedPointP S β D h) (fixedPointQ S β D h) t (fun σ : Fin n → Config N S ↦
        lastSpinProd hN k l σ * (overlapMinus hN k l σ - targetOverlap S β D h k l) * f N σ)| ≤
      K * (N : ℝ) ^ (-(H + 1) / 2) := fun k l ↦ by
    simpa [Function.comp_def] using hprod n k l (Function.Embedding.refl (Fin n))
  choose K1 hK1_nn hK1_bd using hK1
  have hK2 : ∀ k l : Fin n, ∃ K ≥ 0, ∀ (N : ℕ) (hN : 1 ≤ N) (t : ℝ), 0 ≤ t → t ≤ 1 →
      |nuT hN β D h (fixedPointP S β D h) (fixedPointQ S β D h) t
        (fun σ : Fin (n + n) → Config N S ↦
          lastSpinProd hN (Fin.castAdd n k) (Fin.natAdd n l) σ *
            (overlapMinus hN (Fin.castAdd n k) (Fin.natAdd n l) σ - fixedPointQ S β D h) *
            f N (σ ∘ Fin.castAdd n))| ≤
      K * (N : ℝ) ^ (-(H + 1) / 2) := fun k l ↦ by
    have hne : Fin.castAdd n k ≠ Fin.natAdd n l := fun heq ↦ by
      have := congrArg Fin.val heq; simp at this; omega
    obtain ⟨K, hK, hbd⟩ := hprod (n + n) (Fin.castAdd n k) (Fin.natAdd n l) (Fin.castAddEmb n)
    refine ⟨K, hK, fun N hN t ht0 ht1 ↦ ?_⟩
    have hb := hbd N hN t ht0 ht1
    rwa [targetOverlap_of_ne S β D h hne] at hb
  choose K2 hK2_nn hK2_bd using hK2
  obtain ⟨K3, hK3_nn, hK3_bd⟩ := hprod (n + 2) (Fin.natAdd n 0) (Fin.natAdd n 1) (Fin.castAddEmb 2)
  obtain ⟨K4, hK4_nn, hK4_bd⟩ := hprod (n + 2) (Fin.natAdd n 0) (Fin.natAdd n 0) (Fin.castAddEmb 2)
  let B : ℝ := (β ^ 2 / 2) * ∑ k : Fin n, ∑ l : Fin n, K1 k l +
    β ^ 2 * ∑ k : Fin n, ∑ l : Fin n, K2 k l +
    (β ^ 2 / 2) * (n : ℝ) * ((n : ℝ) + 1) * K3 +
    (β ^ 2 / 2) * (n : ℝ) * K4
  have hB0 : 0 ≤ B := by
    have hs1 : 0 ≤ ∑ k : Fin n, ∑ l : Fin n, K1 k l :=
      Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦ hK1_nn k l
    have hs2 : 0 ≤ ∑ k : Fin n, ∑ l : Fin n, K2 k l :=
      Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦ hK2_nn k l
    positivity
  refine ⟨B, hB0, fun N hN t ht0 ht1 ↦ ?_⟩
  have hne01 : Fin.natAdd n (0 : Fin 2) ≠ Fin.natAdd n 1 := fun heq ↦ by
    have := congrArg Fin.val heq; simp at this
  have htri : ∀ a b c d : ℝ, |a - b + c - d| ≤ |a| + |b| + |c| + |d| := fun a b c d ↦ by
    linarith [abs_sub (a - b + c) d, abs_add_le (a - b) c, abs_sub a b]
  rw [nuTDerivGen_def]
  refine (htri _ _ _ _).trans ?_
  have h1 : |(β ^ 2 / 2) * ∑ k : Fin n, ∑ l : Fin n,
        nuT hN β D h (fixedPointP S β D h) (fixedPointQ S β D h) t (fun σ ↦
          lastSpinProd hN k l σ *
            (overlapMinus hN k l σ -
              targetOverlapGen (fixedPointP S β D h) (fixedPointQ S β D h) k l) * f N σ)| ≤
      (β ^ 2 / 2) * (∑ k : Fin n, ∑ l : Fin n, K1 k l) * (N : ℝ) ^ (-(H + 1) / 2) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ β ^ 2 / 2)]
    calc
      (β ^ 2 / 2) * |∑ k : Fin n, ∑ l : Fin n, _|
        ≤ (β ^ 2 / 2) * ∑ k : Fin n, ∑ l : Fin n, K1 k l * (N : ℝ) ^ (-(H + 1) / 2) :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun k _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun l _ ↦ by
                simpa only [← targetOverlap_def] using hK1_bd k l N hN t ht0 ht1)))
            (by positivity)
      _ = (β ^ 2 / 2) * (∑ k : Fin n, ∑ l : Fin n, K1 k l) * (N : ℝ) ^ (-(H + 1) / 2) := by
          simp_rw [← Finset.sum_mul]; ring
  have h2 : |β ^ 2 * ∑ k : Fin n, ∑ l : Fin n,
        nuT hN β D h (fixedPointP S β D h) (fixedPointQ S β D h) t
          (fun σ : Fin (n + n) → Config N S ↦
            lastSpinProd hN (Fin.castAdd n k) (Fin.natAdd n l) σ *
              (overlapMinus hN (Fin.castAdd n k) (Fin.natAdd n l) σ - fixedPointQ S β D h) *
              f N (σ ∘ Fin.castAdd n))| ≤
      β ^ 2 * (∑ k : Fin n, ∑ l : Fin n, K2 k l) * (N : ℝ) ^ (-(H + 1) / 2) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg β)]
    calc
      β ^ 2 * |∑ k : Fin n, ∑ l : Fin n, _|
        ≤ β ^ 2 * ∑ k : Fin n, ∑ l : Fin n, K2 k l * (N : ℝ) ^ (-(H + 1) / 2) :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun k _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun l _ ↦ hK2_bd k l N hN t ht0 ht1))) (sq_nonneg β)
      _ = β ^ 2 * (∑ k : Fin n, ∑ l : Fin n, K2 k l) * (N : ℝ) ^ (-(H + 1) / 2) := by
          simp_rw [← Finset.sum_mul]; ring
  have h3 : |(β ^ 2 / 2) * (n : ℝ) * ((n : ℝ) + 1) *
        nuT hN β D h (fixedPointP S β D h) (fixedPointQ S β D h) t
          (fun σ : Fin (n + 2) → Config N S ↦
            lastSpinProd hN (Fin.natAdd n 0) (Fin.natAdd n 1) σ *
              (overlapMinus hN (Fin.natAdd n 0) (Fin.natAdd n 1) σ - fixedPointQ S β D h) *
              f N (σ ∘ Fin.castAdd 2))| ≤
      (β ^ 2 / 2) * (n : ℝ) * ((n : ℝ) + 1) * K3 * (N : ℝ) ^ (-(H + 1) / 2) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (β ^ 2 / 2) * (n : ℝ) * ((n : ℝ) + 1))]
    have hb := hK3_bd N hN t ht0 ht1
    rw [targetOverlap_of_ne S β D h hne01, Fin.coe_castAddEmb] at hb
    exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by ring)
  have h4 : |(β ^ 2 / 2) * (n : ℝ) *
        nuT hN β D h (fixedPointP S β D h) (fixedPointQ S β D h) t
          (fun σ : Fin (n + 2) → Config N S ↦
            lastSpinProd hN (Fin.natAdd n 0) (Fin.natAdd n 0) σ *
              (overlapMinus hN (Fin.natAdd n 0) (Fin.natAdd n 0) σ - fixedPointP S β D h) *
              f N (σ ∘ Fin.castAdd 2))| ≤
      (β ^ 2 / 2) * (n : ℝ) * K4 * (N : ℝ) ^ (-(H + 1) / 2) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (β ^ 2 / 2) * (n : ℝ))]
    have hb := hK4_bd N hN t ht0 ht1
    rw [targetOverlap_self, Fin.coe_castAddEmb] at hb
    exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by ring)
  calc
    _ ≤ (β ^ 2 / 2) * (∑ k : Fin n, ∑ l : Fin n, K1 k l) * (N : ℝ) ^ (-(H + 1) / 2) +
        β ^ 2 * (∑ k : Fin n, ∑ l : Fin n, K2 k l) * (N : ℝ) ^ (-(H + 1) / 2) +
        (β ^ 2 / 2) * (n : ℝ) * ((n : ℝ) + 1) * K3 * (N : ℝ) ^ (-(H + 1) / 2) +
        (β ^ 2 / 2) * (n : ℝ) * K4 * (N : ℝ) ^ (-(H + 1) / 2) := by linarith [h1, h2, h3, h4]
    _ = B * (N : ℝ) ^ (-(H + 1) / 2) := by dsimp [B]; ring

private lemma targetOverlap_comp_emb' {S n m : ℕ} (β D h : ℝ) (e : Fin n ↪ Fin m) (a b : Fin n) :
    targetOverlap S β D h (e a) (e b) = targetOverlap S β D h a b := by
  by_cases hab : a = b
  · subst hab; simp
  · rw [targetOverlap_of_ne S β D h (e.injective.ne hab), targetOverlap_of_ne S β D h hab]

private lemma nuTDeriv2Gen_abs_le_uniform {S n : ℕ} {β : ℝ} (D h : ℝ)
    (f : ∀ N : ℕ, (Fin n → Config N S) → ℝ) (H : ℝ)
    (hprod2 : ∀ (m : ℕ) (a₁ b₁ a₂ b₂ : Fin m) (e : Fin n ↪ Fin m),
      ∃ K ≥ 0, ∀ (N : ℕ) (hN : 1 ≤ N) (t : ℝ), 0 ≤ t → t ≤ 1 →
        |nuT hN β D h (fixedPointP S β D h) (fixedPointQ S β D h) t
            (fun σ : Fin m → Config N S ↦
              (lastSpinProd hN a₁ b₁ σ * lastSpinProd hN a₂ b₂ σ) *
                (overlapMinus hN a₁ b₁ σ - targetOverlap S β D h a₁ b₁) *
                (overlapMinus hN a₂ b₂ σ - targetOverlap S β D h a₂ b₂) *
                f N (σ ∘ e))| ≤
          K * (N : ℝ) ^ (-(H + 2) / 2)) :
    ∃ K ≥ 0, ∀ (N : ℕ) (hN : 1 ≤ N) (t : ℝ), 0 ≤ t → t ≤ 1 →
      |nuTDeriv2Gen hN β D h (fixedPointP S β D h) (fixedPointQ S β D h) t (f N)| ≤
        K * (N : ℝ) ^ (-(H + 2) / 2) := by
  have hsub : ∀ {m₀ : ℕ} (a₀ b₀ : Fin m₀) (e₀ : Fin n ↪ Fin m₀),
      ∃ K ≥ 0, ∀ (N : ℕ) (hN : 1 ≤ N) (t : ℝ), 0 ≤ t → t ≤ 1 →
        |nuTDerivGen hN β D h (fixedPointP S β D h) (fixedPointQ S β D h) t
            (fun σ : Fin m₀ → Config N S ↦
              lastSpinProd hN a₀ b₀ σ *
                (overlapMinus hN a₀ b₀ σ - targetOverlap S β D h a₀ b₀) * f N (σ ∘ e₀))| ≤
          K * (N : ℝ) ^ (-(H + 2) / 2) := fun {m₀} a₀ b₀ e₀ ↦ by
    have hstep := nuTDerivGen_abs_le_uniform (S := S) (n := m₀) D h
      (fun N σ ↦ if hN : 1 ≤ N then
        lastSpinProd hN a₀ b₀ σ *
          (overlapMinus hN a₀ b₀ σ - targetOverlap S β D h a₀ b₀) * f N (σ ∘ e₀)
      else 0) (H + 1) (fun m a b e ↦ by
      obtain ⟨K, hK, hbd⟩ := hprod2 m a b (e a₀) (e b₀) (e₀.trans e)
      refine ⟨K, hK, fun N hN t ht0 ht1 ↦ ?_⟩
      simp only [hN, ↓reduceDIte]
      have hfn : (fun σ : Fin m → Config N S ↦
          lastSpinProd hN a b σ * (overlapMinus hN a b σ - targetOverlap S β D h a b) *
            (lastSpinProd hN a₀ b₀ (σ ∘ e) *
              (overlapMinus hN a₀ b₀ (σ ∘ e) - targetOverlap S β D h a₀ b₀) *
              f N ((σ ∘ e) ∘ e₀))) =
          fun σ ↦
            (lastSpinProd hN a b σ * lastSpinProd hN (e a₀) (e b₀) σ) *
              (overlapMinus hN a b σ - targetOverlap S β D h a b) *
              (overlapMinus hN (e a₀) (e b₀) σ - targetOverlap S β D h (e a₀) (e b₀)) *
              f N (σ ∘ (e₀.trans e)) := by
        ext σ
        have he1 : lastSpinProd hN a₀ b₀ (σ ∘ e) = lastSpinProd hN (e a₀) (e b₀) σ := by
          simp only [lastSpinProd_def, lastSpin_def, Function.comp_apply]
        have he2 : overlapMinus hN a₀ b₀ (σ ∘ e) = overlapMinus hN (e a₀) (e b₀) σ := by
          simp only [overlapMinus_def, overlap_def, lastSpinProd_def, lastSpin_def,
            Function.comp_apply]
        rw [he1, he2, targetOverlap_comp_emb']
        dsimp [Function.comp_def]
        ring
      rw [hfn]
      simpa only [show H + 1 + 1 = H + 2 by ring] using hbd N hN t ht0 ht1)
    obtain ⟨K, hK, hbd⟩ := hstep
    refine ⟨K, hK, fun N hN t ht0 ht1 ↦ ?_⟩
    simpa only [hN, ↓reduceDIte, show H + 1 + 1 = H + 2 by ring] using hbd N hN t ht0 ht1
  have hK1 : ∀ k l : Fin n, ∃ K ≥ 0, ∀ (N : ℕ) (hN : 1 ≤ N) (t : ℝ), 0 ≤ t → t ≤ 1 →
      |nuTDerivGen hN β D h (fixedPointP S β D h) (fixedPointQ S β D h) t
        (fun σ : Fin n → Config N S ↦
          lastSpinProd hN k l σ *
            (overlapMinus hN k l σ -
              targetOverlapGen (fixedPointP S β D h) (fixedPointQ S β D h) k l) *
            f N σ)| ≤
        K * (N : ℝ) ^ (-(H + 2) / 2) := fun k l ↦ by
    simpa [Function.comp_def, targetOverlap_def] using
      hsub k l (Function.Embedding.refl (Fin n))
  choose K1 hK1_nn hK1_bd using hK1
  have hK2 : ∀ k l : Fin n, ∃ K ≥ 0, ∀ (N : ℕ) (hN : 1 ≤ N) (t : ℝ), 0 ≤ t → t ≤ 1 →
      |nuTDerivGen hN β D h (fixedPointP S β D h) (fixedPointQ S β D h) t
        (fun σ : Fin (n + n) → Config N S ↦
          lastSpinProd hN (Fin.castAdd n k) (Fin.natAdd n l) σ *
            (overlapMinus hN (Fin.castAdd n k) (Fin.natAdd n l) σ - fixedPointQ S β D h) *
            f N (σ ∘ Fin.castAdd n))| ≤
        K * (N : ℝ) ^ (-(H + 2) / 2) := fun k l ↦ by
    have hne : Fin.castAdd n k ≠ Fin.natAdd n l := fun heq ↦ by
      have := congrArg Fin.val heq; simp at this; omega
    obtain ⟨K, hK, hbd⟩ := hsub (Fin.castAdd n k) (Fin.natAdd n l) (Fin.castAddEmb n)
    refine ⟨K, hK, fun N hN t ht0 ht1 ↦ ?_⟩
    have hb := hbd N hN t ht0 ht1
    rwa [targetOverlap_of_ne S β D h hne, Fin.coe_castAddEmb] at hb
  choose K2 hK2_nn hK2_bd using hK2
  obtain ⟨K3, hK3_nn, hK3_bd⟩ := hsub (Fin.natAdd n 0) (Fin.natAdd n 1) (Fin.castAddEmb 2)
  obtain ⟨K4, hK4_nn, hK4_bd⟩ := hsub (Fin.natAdd n 0) (Fin.natAdd n 0) (Fin.castAddEmb 2)
  let B : ℝ := (β ^ 2 / 2) * ∑ k : Fin n, ∑ l : Fin n, K1 k l +
    β ^ 2 * ∑ k : Fin n, ∑ l : Fin n, K2 k l +
    (β ^ 2 / 2) * (n : ℝ) * ((n : ℝ) + 1) * K3 +
    (β ^ 2 / 2) * (n : ℝ) * K4
  have hB0 : 0 ≤ B := by
    have hs1 : 0 ≤ ∑ k : Fin n, ∑ l : Fin n, K1 k l :=
      Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦ hK1_nn k l
    have hs2 : 0 ≤ ∑ k : Fin n, ∑ l : Fin n, K2 k l :=
      Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦ hK2_nn k l
    positivity
  refine ⟨B, hB0, fun N hN t ht0 ht1 ↦ ?_⟩
  have hne01 : Fin.natAdd n (0 : Fin 2) ≠ Fin.natAdd n 1 := fun heq ↦ by
    have := congrArg Fin.val heq; simp at this
  have htri : ∀ a b c d : ℝ, |a - b + c - d| ≤ |a| + |b| + |c| + |d| := fun a b c d ↦ by
    linarith [abs_sub (a - b + c) d, abs_add_le (a - b) c, abs_sub a b]
  rw [nuTDeriv2Gen_def]
  refine (htri _ _ _ _).trans ?_
  have h1 : |(β ^ 2 / 2) * ∑ k : Fin n, ∑ l : Fin n,
        nuTDerivGen hN β D h (fixedPointP S β D h) (fixedPointQ S β D h) t (fun σ ↦
          lastSpinProd hN k l σ *
            (overlapMinus hN k l σ -
              targetOverlapGen (fixedPointP S β D h) (fixedPointQ S β D h) k l) *
            f N σ)| ≤
      (β ^ 2 / 2) * (∑ k : Fin n, ∑ l : Fin n, K1 k l) * (N : ℝ) ^ (-(H + 2) / 2) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ β ^ 2 / 2)]
    calc
      (β ^ 2 / 2) * |∑ k : Fin n, ∑ l : Fin n, _|
        ≤ (β ^ 2 / 2) * ∑ k : Fin n, ∑ l : Fin n, K1 k l * (N : ℝ) ^ (-(H + 2) / 2) :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun k _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun l _ ↦ hK1_bd k l N hN t ht0 ht1))) (by positivity)
      _ = (β ^ 2 / 2) * (∑ k : Fin n, ∑ l : Fin n, K1 k l) * (N : ℝ) ^ (-(H + 2) / 2) := by
          simp_rw [← Finset.sum_mul]; ring
  have h2 : |β ^ 2 * ∑ k : Fin n, ∑ l : Fin n,
        nuTDerivGen hN β D h (fixedPointP S β D h) (fixedPointQ S β D h) t
          (fun σ : Fin (n + n) → Config N S ↦
            lastSpinProd hN (Fin.castAdd n k) (Fin.natAdd n l) σ *
              (overlapMinus hN (Fin.castAdd n k) (Fin.natAdd n l) σ - fixedPointQ S β D h) *
              f N (σ ∘ Fin.castAdd n))| ≤
      β ^ 2 * (∑ k : Fin n, ∑ l : Fin n, K2 k l) * (N : ℝ) ^ (-(H + 2) / 2) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg β)]
    calc
      β ^ 2 * |∑ k : Fin n, ∑ l : Fin n, _|
        ≤ β ^ 2 * ∑ k : Fin n, ∑ l : Fin n, K2 k l * (N : ℝ) ^ (-(H + 2) / 2) :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun k _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun l _ ↦ hK2_bd k l N hN t ht0 ht1))) (sq_nonneg β)
      _ = β ^ 2 * (∑ k : Fin n, ∑ l : Fin n, K2 k l) * (N : ℝ) ^ (-(H + 2) / 2) := by
          simp_rw [← Finset.sum_mul]; ring
  have h3 : |(β ^ 2 / 2) * (n : ℝ) * ((n : ℝ) + 1) *
        nuTDerivGen hN β D h (fixedPointP S β D h) (fixedPointQ S β D h) t
          (fun σ : Fin (n + 2) → Config N S ↦
            lastSpinProd hN (Fin.natAdd n 0) (Fin.natAdd n 1) σ *
              (overlapMinus hN (Fin.natAdd n 0) (Fin.natAdd n 1) σ - fixedPointQ S β D h) *
              f N (σ ∘ Fin.castAdd 2))| ≤
      (β ^ 2 / 2) * (n : ℝ) * ((n : ℝ) + 1) * K3 * (N : ℝ) ^ (-(H + 2) / 2) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (β ^ 2 / 2) * (n : ℝ) * ((n : ℝ) + 1))]
    have hb := hK3_bd N hN t ht0 ht1
    rw [targetOverlap_of_ne S β D h hne01, Fin.coe_castAddEmb] at hb
    exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by ring)
  have h4 : |(β ^ 2 / 2) * (n : ℝ) *
        nuTDerivGen hN β D h (fixedPointP S β D h) (fixedPointQ S β D h) t
          (fun σ : Fin (n + 2) → Config N S ↦
            lastSpinProd hN (Fin.natAdd n 0) (Fin.natAdd n 0) σ *
              (overlapMinus hN (Fin.natAdd n 0) (Fin.natAdd n 0) σ - fixedPointP S β D h) *
              f N (σ ∘ Fin.castAdd 2))| ≤
      (β ^ 2 / 2) * (n : ℝ) * K4 * (N : ℝ) ^ (-(H + 2) / 2) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (β ^ 2 / 2) * (n : ℝ))]
    have hb := hK4_bd N hN t ht0 ht1
    rw [targetOverlap_self, Fin.coe_castAddEmb] at hb
    exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by ring)
  calc
    _ ≤ (β ^ 2 / 2) * (∑ k : Fin n, ∑ l : Fin n, K1 k l) * (N : ℝ) ^ (-(H + 2) / 2) +
        β ^ 2 * (∑ k : Fin n, ∑ l : Fin n, K2 k l) * (N : ℝ) ^ (-(H + 2) / 2) +
        (β ^ 2 / 2) * (n : ℝ) * ((n : ℝ) + 1) * K3 * (N : ℝ) ^ (-(H + 2) / 2) +
        (β ^ 2 / 2) * (n : ℝ) * K4 * (N : ℝ) ^ (-(H + 2) / 2) := by linarith [h1, h2, h3, h4]
    _ = B * (N : ℝ) ^ (-(H + 2) / 2) := by dsimp [B]; ring

/-- First-order cavity approximation (`\label{eq:1st approx}`) for a bounded factor $B(\sigma)$
times an arbitrary mix of centered truncated overlaps $R^- - Q$ and centered full overlaps $R - Q$.
-/
theorem prop_approx_first_mixed_bdd {S n : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S)
    (minusPairs : List (Fin n × Fin n)) (pairs : List (Fin n × Fin n))
    (B : ∀ N : ℕ, (Fin n → Config N S) → ℝ)
    (C : ℝ) (hC : ∀ N : ℕ, 1 ≤ N → ∀ σ, |B N σ| ≤ C) :
    isOrderNO ((minusPairs.length + pairs.length : ℕ) + 1 : ℝ) (fun N ↦
      if hN : 1 ≤ N then
        let f : (Fin n → Config N S) → ℝ := fun σ ↦ B N σ *
          (∏ v : Fin minusPairs.length,
            (overlapMinus hN (minusPairs.get v).1 (minusPairs.get v).2 σ -
              targetOverlap S β D h (minusPairs.get v).1 (minusPairs.get v).2)) *
          (∏ v : Fin pairs.length,
            (overlap (pairs.get v).1 (pairs.get v).2 σ -
              targetOverlap S β D h (pairs.get v).1 (pairs.get v).2))
        nu0 hN β D h f - nu β D h f
      else 0) := by
  let f : ∀ N : ℕ, (Fin n → Config N S) → ℝ := fun N σ ↦
    if hN : 1 ≤ N then B N σ *
      (∏ v : Fin minusPairs.length,
        (overlapMinus hN (minusPairs.get v).1 (minusPairs.get v).2 σ -
          targetOverlap S β D h (minusPairs.get v).1 (minusPairs.get v).2)) *
      (∏ v : Fin pairs.length,
        (overlap (pairs.get v).1 (pairs.get v).2 σ -
          targetOverlap S β D h (pairs.get v).1 (pairs.get v).2))
    else 0
  have hderiv := nuTDerivGen_abs_le_uniform (S := S) (n := n) D h f
    ((minusPairs.length + pairs.length : ℕ) : ℝ) fun m a b e ↦ by
      let B' : ∀ N : ℕ, (Fin m → Config N S) → ℝ := fun N σ ↦
        if hN : 1 ≤ N then lastSpinProd hN a b σ * B N (σ ∘ e) else 0
      have hC' : ∀ N : ℕ, 1 ≤ N → ∀ σ, |B' N σ| ≤ (S : ℝ) ^ 2 * max C 0 := fun N hN σ ↦ by
        simp only [B', hN, ↓reduceDIte, abs_mul]
        exact mul_le_mul (abs_lastSpinProd_le hN a b σ) ((hC N hN _).trans (le_max_left _ _))
          (abs_nonneg _) (sq_nonneg _)
      let mp' := (a, b) :: minusPairs.map fun q : Fin n × Fin n ↦ (e q.1, e q.2)
      let p' := pairs.map fun q : Fin n × Fin n ↦ (e q.1, e q.2)
      obtain ⟨K, hK, hbd⟩ := isOrderNO_nuT_abs_bdd_mul_prod_minus_and_prod_sub (S := S) (n := m)
        D h hβ0 hβ mp' p' B' ((S : ℝ) ^ 2 * max C 0) hC'
      refine ⟨K, hK, fun N hN t ht0 ht1 ↦ ?_⟩
      have heq : (fun σ : Fin m → Config N S ↦
          lastSpinProd hN a b σ * (overlapMinus hN a b σ - targetOverlap S β D h a b) *
            f N (σ ∘ e)) =
          fun σ ↦ B' N σ *
            (∏ v : Fin mp'.length,
              (overlapMinus hN (mp'.get v).1 (mp'.get v).2 σ -
                targetOverlap S β D h (mp'.get v).1 (mp'.get v).2)) *
            (∏ v : Fin p'.length,
              (overlap (p'.get v).1 (p'.get v).2 σ -
                targetOverlap S β D h (p'.get v).1 (p'.get v).2)) := by
        ext σ
        rw [prod_list_cons (a, b) (minusPairs.map fun q : Fin n × Fin n ↦ (e q.1, e q.2))
          (fun q ↦ overlapMinus hN q.1 q.2 σ - targetOverlap S β D h q.1 q.2)]
        have hp1 : (∏ v : Fin (minusPairs.map fun q : Fin n × Fin n ↦ (e q.1, e q.2)).length,
            (overlapMinus hN ((minusPairs.map fun q : Fin n × Fin n ↦ (e q.1, e q.2)).get v).1
                ((minusPairs.map fun q : Fin n × Fin n ↦ (e q.1, e q.2)).get v).2 σ -
              targetOverlap S β D h
                ((minusPairs.map fun q : Fin n × Fin n ↦ (e q.1, e q.2)).get v).1
                ((minusPairs.map fun q : Fin n × Fin n ↦ (e q.1, e q.2)).get v).2)) =
            ∏ v : Fin minusPairs.length,
              (overlapMinus hN (minusPairs.get v).1 (minusPairs.get v).2 (σ ∘ e) -
                targetOverlap S β D h (minusPairs.get v).1 (minusPairs.get v).2) := by
          refine Finset.prod_equiv
            (finCongr (List.length_map (fun q : Fin n × Fin n ↦ (e q.1, e q.2))))
            (fun _ ↦ by simp) (fun v _ ↦ ?_)
          simp only [finCongr_apply, Fin.val_cast, List.get_eq_getElem, List.getElem_map]
          rw [targetOverlap_comp_emb']
          simp only [overlapMinus_def, overlap_def, lastSpinProd_def, lastSpin_def,
            Function.comp_apply]
        have hp2 : (∏ v : Fin p'.length,
            (overlap (p'.get v).1 (p'.get v).2 σ -
              targetOverlap S β D h (p'.get v).1 (p'.get v).2)) =
            ∏ v : Fin pairs.length,
              (overlap (pairs.get v).1 (pairs.get v).2 (σ ∘ e) -
                targetOverlap S β D h (pairs.get v).1 (pairs.get v).2) := by
          refine Finset.prod_equiv
            (finCongr (List.length_map (fun q : Fin n × Fin n ↦ (e q.1, e q.2))))
            (fun _ ↦ by simp) (fun v _ ↦ ?_)
          simp only [p', finCongr_apply, Fin.val_cast, List.get_eq_getElem, List.getElem_map]
          rw [targetOverlap_comp_emb']
          simp only [overlap_def, Function.comp_apply]
        simp only [f, B', hN, ↓reduceDIte, hp1, hp2]
        ring
      rw [heq]
      refine (hbd N hN t ht0 ht1).trans_eq ?_
      congr 2; simp [mp', p']; ring
  obtain ⟨K, hK, hbd⟩ := hderiv
  refine ⟨K, hK, fun N hN ↦ ?_⟩
  simp only [hN, ↓reduceDIte]
  rw [nu0_def]
  exact abs_nuT_zero_sub_nu_le hN β D h (fixedPointP S β D h) (fixedPointQ S β D h)
    (fixedPointQ_nonneg S β D h) fun t ht ↦ by
      simpa only [f, hN, ↓reduceDIte] using hbd N hN t ht.1.le ht.2.le

/-- Second-order cavity approximation (`\label{eq:2nd approx}`) for a bounded factor $B(\sigma)$
times an arbitrary mix of centered truncated overlaps $R^- - Q$ and centered full overlaps $R - Q$.
-/
theorem prop_approx_second_mixed_bdd {S n : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S)
    (minusPairs : List (Fin n × Fin n)) (pairs : List (Fin n × Fin n))
    (B : ∀ N : ℕ, (Fin n → Config N S) → ℝ)
    (C : ℝ) (hC : ∀ N : ℕ, 1 ≤ N → ∀ σ, |B N σ| ≤ C) :
    isOrderNO ((minusPairs.length + pairs.length : ℕ) + 2 : ℝ) (fun N ↦
      if hN : 1 ≤ N then
        let f : (Fin n → Config N S) → ℝ := fun σ ↦ B N σ *
          (∏ v : Fin minusPairs.length,
            (overlapMinus hN (minusPairs.get v).1 (minusPairs.get v).2 σ -
              targetOverlap S β D h (minusPairs.get v).1 (minusPairs.get v).2)) *
          (∏ v : Fin pairs.length,
            (overlap (pairs.get v).1 (pairs.get v).2 σ -
              targetOverlap S β D h (pairs.get v).1 (pairs.get v).2))
        nu0 hN β D h f + nu0Deriv hN β D h f - nu β D h f
      else 0) := by
  let f : ∀ N : ℕ, (Fin n → Config N S) → ℝ := fun N σ ↦
    if hN : 1 ≤ N then B N σ *
      (∏ v : Fin minusPairs.length,
        (overlapMinus hN (minusPairs.get v).1 (minusPairs.get v).2 σ -
          targetOverlap S β D h (minusPairs.get v).1 (minusPairs.get v).2)) *
      (∏ v : Fin pairs.length,
        (overlap (pairs.get v).1 (pairs.get v).2 σ -
          targetOverlap S β D h (pairs.get v).1 (pairs.get v).2))
    else 0
  have hderiv2 := nuTDeriv2Gen_abs_le_uniform (S := S) (n := n) D h f
    ((minusPairs.length + pairs.length : ℕ) : ℝ) fun m a₁ b₁ a₂ b₂ e ↦ by
      let B' : ∀ N : ℕ, (Fin m → Config N S) → ℝ := fun N σ ↦
        if hN : 1 ≤ N then (lastSpinProd hN a₁ b₁ σ * lastSpinProd hN a₂ b₂ σ) * B N (σ ∘ e) else 0
      have hC' : ∀ N : ℕ, 1 ≤ N → ∀ σ, |B' N σ| ≤ (S : ℝ) ^ 4 * max C 0 := fun N hN σ ↦ by
        simp only [B', hN, ↓reduceDIte, abs_mul]
        have h12 : |lastSpinProd hN a₁ b₁ σ| * |lastSpinProd hN a₂ b₂ σ| ≤ (S : ℝ) ^ 4 :=
          (mul_le_mul (abs_lastSpinProd_le hN a₁ b₁ σ) (abs_lastSpinProd_le hN a₂ b₂ σ)
            (abs_nonneg _) (sq_nonneg _)).trans_eq (by ring)
        exact mul_le_mul h12 ((hC N hN _).trans (le_max_left _ _)) (abs_nonneg _) (by positivity)
      let mp' := (a₁, b₁) :: (a₂, b₂) :: minusPairs.map fun q : Fin n × Fin n ↦ (e q.1, e q.2)
      let p' := pairs.map fun q : Fin n × Fin n ↦ (e q.1, e q.2)
      obtain ⟨K, hK, hbd⟩ := isOrderNO_nuT_abs_bdd_mul_prod_minus_and_prod_sub (S := S) (n := m)
        D h hβ0 hβ mp' p' B' ((S : ℝ) ^ 4 * max C 0) hC'
      refine ⟨K, hK, fun N hN t ht0 ht1 ↦ ?_⟩
      have heq : (fun σ : Fin m → Config N S ↦
          (lastSpinProd hN a₁ b₁ σ * lastSpinProd hN a₂ b₂ σ) *
            (overlapMinus hN a₁ b₁ σ - targetOverlap S β D h a₁ b₁) *
            (overlapMinus hN a₂ b₂ σ - targetOverlap S β D h a₂ b₂) *
            f N (σ ∘ e)) =
          fun σ ↦ B' N σ *
            (∏ v : Fin mp'.length,
              (overlapMinus hN (mp'.get v).1 (mp'.get v).2 σ -
                targetOverlap S β D h (mp'.get v).1 (mp'.get v).2)) *
            (∏ v : Fin p'.length,
              (overlap (p'.get v).1 (p'.get v).2 σ -
                targetOverlap S β D h (p'.get v).1 (p'.get v).2)) := by
        ext σ
        rw [prod_list_cons (a₁, b₁)
            ((a₂, b₂) :: minusPairs.map fun q : Fin n × Fin n ↦ (e q.1, e q.2))
            (fun q ↦ overlapMinus hN q.1 q.2 σ - targetOverlap S β D h q.1 q.2),
          prod_list_cons (a₂, b₂) (minusPairs.map fun q : Fin n × Fin n ↦ (e q.1, e q.2))
            (fun q ↦ overlapMinus hN q.1 q.2 σ - targetOverlap S β D h q.1 q.2)]
        have hp1 : (∏ v : Fin (minusPairs.map fun q : Fin n × Fin n ↦ (e q.1, e q.2)).length,
            (overlapMinus hN ((minusPairs.map fun q : Fin n × Fin n ↦ (e q.1, e q.2)).get v).1
                ((minusPairs.map fun q : Fin n × Fin n ↦ (e q.1, e q.2)).get v).2 σ -
              targetOverlap S β D h
                ((minusPairs.map fun q : Fin n × Fin n ↦ (e q.1, e q.2)).get v).1
                ((minusPairs.map fun q : Fin n × Fin n ↦ (e q.1, e q.2)).get v).2)) =
            ∏ v : Fin minusPairs.length,
              (overlapMinus hN (minusPairs.get v).1 (minusPairs.get v).2 (σ ∘ e) -
                targetOverlap S β D h (minusPairs.get v).1 (minusPairs.get v).2) := by
          refine Finset.prod_equiv
            (finCongr (List.length_map (fun q : Fin n × Fin n ↦ (e q.1, e q.2))))
            (fun _ ↦ by simp) (fun v _ ↦ ?_)
          simp only [finCongr_apply, Fin.val_cast, List.get_eq_getElem, List.getElem_map]
          rw [targetOverlap_comp_emb']
          simp only [overlapMinus_def, overlap_def, lastSpinProd_def, lastSpin_def,
            Function.comp_apply]
        have hp2 : (∏ v : Fin p'.length,
            (overlap (p'.get v).1 (p'.get v).2 σ -
              targetOverlap S β D h (p'.get v).1 (p'.get v).2)) =
            ∏ v : Fin pairs.length,
              (overlap (pairs.get v).1 (pairs.get v).2 (σ ∘ e) -
                targetOverlap S β D h (pairs.get v).1 (pairs.get v).2) := by
          refine Finset.prod_equiv
            (finCongr (List.length_map (fun q : Fin n × Fin n ↦ (e q.1, e q.2))))
            (fun _ ↦ by simp) (fun v _ ↦ ?_)
          simp only [p', finCongr_apply, Fin.val_cast, List.get_eq_getElem, List.getElem_map]
          rw [targetOverlap_comp_emb']
          simp only [overlap_def, Function.comp_apply]
        simp only [f, B', hN, ↓reduceDIte, hp1, hp2]
        ring
      rw [heq]
      refine (hbd N hN t ht0 ht1).trans_eq ?_
      congr 2; simp [mp', p']; ring
  obtain ⟨K, hK, hbd⟩ := hderiv2
  refine ⟨K, hK, fun N hN ↦ ?_⟩
  simp only [hN, ↓reduceDIte]
  rw [nu0_def, nu0Deriv_def]
  exact abs_nuT_zero_add_deriv_sub_nu_le hN β D h (fixedPointP S β D h) (fixedPointQ S β D h)
    (fixedPointQ_nonneg S β D h) fun t ht ↦ by
      simpa only [f, hN, ↓reduceDIte] using hbd N hN t ht.1.le ht.2.le

/-- First-order cavity approximation (`\label{eq:1st approx}`):
$|\nu_0(f) - \nu(f)| = O_N(H + 1)$ for $f = \prod_{v} (R_{a_v, b_v} - Q_{a_v, b_v})$. -/
theorem prop_approx_first {S n : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) (pairs : List (Fin n × Fin n)) :
    isOrderNO ((pairs.length : ℝ) + 1) (fun N ↦
      let f : (Fin n → Config N S) → ℝ := fun σ ↦
        ∏ v : Fin pairs.length,
          (overlap (pairs.get v).1 (pairs.get v).2 σ -
            targetOverlap S β D h (pairs.get v).1 (pairs.get v).2)
      nu0Seq N β D h f - nu β D h f) := by
  have hm := prop_approx_first_mixed_bdd (S := S) (n := n) D h hβ0 hβ [] pairs
    (fun _ _ ↦ 1) 1 (fun _ _ _ ↦ by norm_num)
  simp only [List.length_nil, zero_add] at hm
  refine (isOrderNO_congr fun N hN ↦ ?_).mp hm
  simp only [hN, ↓reduceDIte, Fin.prod_univ_zero, one_mul, nu0Seq_of_one_le]

/-- Second-order cavity approximation (`\label{eq:2nd approx}`):
$|\nu_0(f) + \nu'_0(f) - \nu(f)| = O_N(H + 2)$ for $f = \prod_{v} (R_{a_v, b_v} - Q_{a_v, b_v})$. -/
theorem prop_approx_second {S n : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) (pairs : List (Fin n × Fin n)) :
    isOrderNO ((pairs.length : ℝ) + 2) (fun N ↦
      let f : (Fin n → Config N S) → ℝ := fun σ ↦
        ∏ v : Fin pairs.length,
          (overlap (pairs.get v).1 (pairs.get v).2 σ -
            targetOverlap S β D h (pairs.get v).1 (pairs.get v).2)
      nu0Seq N β D h f + nu0DerivSeq N β D h f - nu β D h f) := by
  have hm := prop_approx_second_mixed_bdd (S := S) (n := n) D h hβ0 hβ [] pairs
    (fun _ _ ↦ 1) 1 (fun _ _ _ ↦ by norm_num)
  simp only [List.length_nil, zero_add] at hm
  refine (isOrderNO_congr fun N hN ↦ ?_).mp hm
  simp only [hN, ↓reduceDIte, Fin.prod_univ_zero, one_mul, nu0Seq_of_one_le,
    nu0DerivSeq_of_one_le]

/-- First- and second-order cavity approximation proposition (`\label{prop: approx}`,
`\label{eq:1st approx}`, `\label{eq:2nd approx}`). -/
theorem prop_approx {S n : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) (pairs : List (Fin n × Fin n)) :
    isOrderNO ((pairs.length : ℝ) + 1) (fun N ↦
      let f : (Fin n → Config N S) → ℝ := fun σ ↦
        ∏ v : Fin pairs.length,
          (overlap (pairs.get v).1 (pairs.get v).2 σ -
            targetOverlap S β D h (pairs.get v).1 (pairs.get v).2)
      nu0Seq N β D h f - nu β D h f) ∧
    isOrderNO ((pairs.length : ℝ) + 2) (fun N ↦
      let f : (Fin n → Config N S) → ℝ := fun σ ↦
        ∏ v : Fin pairs.length,
          (overlap (pairs.get v).1 (pairs.get v).2 σ -
            targetOverlap S β D h (pairs.get v).1 (pairs.get v).2)
      nu0Seq N β D h f + nu0DerivSeq N β D h f - nu β D h f) :=
  ⟨prop_approx_first D h hβ0 hβ pairs, prop_approx_second D h hβ0 hβ pairs⟩

/-- First-order cavity approximation for products of centered truncated overlaps $R^- - Q$. -/
theorem prop_approx_first_minus {S n : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) (pairs : List (Fin n × Fin n)) :
    isOrderNO ((pairs.length : ℝ) + 1) (fun N ↦
      let f : (Fin n → Config N S) → ℝ := fun σ ↦
        ∏ v : Fin pairs.length,
          (overlapMinusSeq (pairs.get v).1 (pairs.get v).2 σ -
            targetOverlap S β D h (pairs.get v).1 (pairs.get v).2)
      nu0Seq N β D h f - nu β D h f) := by
  have hm := prop_approx_first_mixed_bdd (S := S) (n := n) D h hβ0 hβ pairs []
    (fun _ _ ↦ 1) 1 (fun _ _ _ ↦ by norm_num)
  simp only [List.length_nil, add_zero] at hm
  refine (isOrderNO_congr fun N hN ↦ ?_).mp hm
  simp only [hN, ↓reduceDIte, Fin.prod_univ_zero, one_mul, mul_one, nu0Seq_of_one_le,
    overlapMinusSeq_of_one_le]

/-- Second-order cavity approximation for products of centered truncated overlaps $R^- - Q$. -/
theorem prop_approx_second_minus {S n : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) (pairs : List (Fin n × Fin n)) :
    isOrderNO ((pairs.length : ℝ) + 2) (fun N ↦
      let f : (Fin n → Config N S) → ℝ := fun σ ↦
        ∏ v : Fin pairs.length,
          (overlapMinusSeq (pairs.get v).1 (pairs.get v).2 σ -
            targetOverlap S β D h (pairs.get v).1 (pairs.get v).2)
      nu0Seq N β D h f + nu0DerivSeq N β D h f - nu β D h f) := by
  have hm := prop_approx_second_mixed_bdd (S := S) (n := n) D h hβ0 hβ pairs []
    (fun _ _ ↦ 1) 1 (fun _ _ _ ↦ by norm_num)
  simp only [List.length_nil, add_zero] at hm
  refine (isOrderNO_congr fun N hN ↦ ?_).mp hm
  simp only [hN, ↓reduceDIte, Fin.prod_univ_zero, one_mul, mul_one, nu0Seq_of_one_le,
    nu0DerivSeq_of_one_le, overlapMinusSeq_of_one_le]

end Papers.arxiv_2312_15774
