/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Johnston, Michael Tait, "Extremal
   values for the spectral radius of the normalized distance Laplacian", arXiv:2302.11459v1,
   https://arxiv.org/abs/2302.11459v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_11459.Optimization

/-!
# Section 4.1 Optimization Comparison Hierarchy (`\ref{optimization order lemma}`)

This module formalizes the pointwise and global optimization comparison hierarchy
(`z_1 ≤ z_0`, `z_2 ≤ z_0`, `z_3^guarded ≤ z_2`, and `z_3 ≤ z_2` when `|P'| ≠ 1` and `|N'| ≠ 1`)
from Section 4.1 (`ll. 259–294`, `\ref{optimization order lemma}`) of
`paper.tex`, proving all results under standard Lean axioms.

## Main declarations

- **Pointwise objective inequalities**: `Connected.obj1_le_obj0`, `obj2_le_obj0`,
  `Connected.obj3Guarded_le_obj2`, and `Connected.obj3_le_obj2`.
- **Global optimal-value comparisons**: `Connected.optVal1_le_optVal0`,
  `optVal2_le_optVal0_of_minimizer`, `optVal2_le_optVal0_signSets`,
  `Connected.optVal3Guarded_le_optVal2`, `Connected.optVal3Guarded_le_optVal0_of_minimizer`,
  `Connected.optVal3_le_optVal2`, and `Connected.optVal3_le_optVal0_of_minimizer`.
- **`IsLeast` formulations & combined spectral order**: `Connected.le_of_isLeast_obj0_obj1`,
  `le_of_isLeast_obj0_obj2`, `Connected.le_of_isLeast_obj2_obj3Guarded`,
  `Connected.le_of_isLeast_obj2_obj3`, `Connected.le_of_isLeast_obj0_obj3`, and
  `Connected.exists_geodesicSignPartition_spectral_order`.

## Source correspondence

Formalizes `\ref{optimization order lemma}` (`ll. 259–294`) of
`paper.tex`:
- `z_1 ≤ z_0`: `Connected.obj1_le_obj0`, `Connected.optVal1_le_optVal0`,
  `Connected.le_of_isLeast_obj0_obj1`.
- `z_2 ≤ z_0`: `obj2_le_obj0`, `optVal2_le_optVal0_of_minimizer`, `optVal2_le_optVal0_signSets`,
  `le_of_isLeast_obj0_obj2`.
- `z_3 ≤ z_2`: `Connected.obj3Guarded_le_obj2`, `Connected.obj3_le_obj2`,
  `Connected.optVal3Guarded_le_optVal2`, `Connected.optVal3_le_optVal2`,
  `Connected.le_of_isLeast_obj2_obj3Guarded`, `Connected.le_of_isLeast_obj2_obj3`,
  `Connected.le_of_isLeast_obj0_obj3`, and `Connected.exists_geodesicSignPartition_spectral_order`.
-/

public section

namespace Papers.arxiv_2302_11459

open SimpleGraph

/-! ### 1. Pointwise and Global Comparison Helpers -/

section ComparisonHelpers

private lemma sum_same_sign_dist_ge {V : Type*} {G : SimpleGraph V} {S : Finset V} {y : V → ℝ}
    (hsign : (∀ u ∈ S, 0 ≤ y u) ∨ (∀ u ∈ S, y u ≤ 0)) :
    2 * ∑ u ∈ S, (∑ v ∈ S, (G.dist u v : ℝ)) * y u ^ 2 ≤
      ∑ u ∈ S, ∑ v ∈ S, (G.dist u v : ℝ) * (y u + y v) ^ 2 := by
  have hterm : ∀ u ∈ S, ∀ v ∈ S,
      (G.dist u v : ℝ) * (y u ^ 2 + y v ^ 2) ≤ (G.dist u v : ℝ) * (y u + y v) ^ 2 := by
    intro u hu v hv
    have hmul_nn : 0 ≤ y u * y v := by
      rcases hsign with hpos | hneg
      · exact mul_nonneg (hpos u hu) (hpos v hv)
      · exact mul_nonneg_of_nonpos_of_nonpos (hneg u hu) (hneg v hv)
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    linarith [show (y u + y v) ^ 2 = y u ^ 2 + y v ^ 2 + 2 * (y u * y v) by ring]
  have h1 : ∑ u ∈ S, ∑ v ∈ S, (G.dist u v : ℝ) * y v ^ 2 =
      ∑ u ∈ S, ∑ v ∈ S, (G.dist u v : ℝ) * y u ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ by rw [G.dist_comm]
  have h2 : ∑ u ∈ S, (∑ v ∈ S, (G.dist u v : ℝ)) * y u ^ 2 =
      ∑ u ∈ S, ∑ v ∈ S, (G.dist u v : ℝ) * y u ^ 2 :=
    Finset.sum_congr rfl fun u _ ↦ by rw [Finset.sum_mul]
  calc 2 * ∑ u ∈ S, (∑ v ∈ S, (G.dist u v : ℝ)) * y u ^ 2
      = ∑ u ∈ S, ∑ v ∈ S, (G.dist u v : ℝ) * y u ^ 2 +
          ∑ u ∈ S, ∑ v ∈ S, (G.dist u v : ℝ) * y v ^ 2 := by rw [h1, h2, two_mul]
    _ = ∑ u ∈ S, ∑ v ∈ S, (G.dist u v : ℝ) * (y u ^ 2 + y v ^ 2) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun v _ ↦ by ring
    _ ≤ ∑ u ∈ S, ∑ v ∈ S, (G.dist u v : ℝ) * (y u + y v) ^ 2 :=
          Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun v hv ↦ hterm u hu v hv

private lemma sum_geodesic_bound_mul_sq {V : Type*} {G : SimpleGraph V} {S S' : Finset V}
    (hsub : S' ⊆ S) {a : ℝ} (ha : ∀ u ∈ S, a ≤ ∑ x ∈ S', (G.dist u x : ℝ)) (y : V → ℝ) :
    ∑ u ∈ S, a * y u ^ 2 ≤ ∑ u ∈ S, (∑ v ∈ S, (G.dist u v : ℝ)) * y u ^ 2 := by
  refine Finset.sum_le_sum fun u hu ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have h1 : ∑ x ∈ S', (G.dist u x : ℝ) ≤ ∑ v ∈ S, (G.dist u v : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg _
  exact (ha u hu).trans h1

private lemma optVal_le_of_pointwise {V : Type*} {S₀ S₁ : Set (V → ℝ)} {f₀ f₁ : (V → ℝ) → ℝ}
    (hne : S₀.Nonempty) (hsub : S₀ ⊆ S₁) (hle : ∀ y ∈ S₀, f₁ y ≤ f₀ y)
    (hnn : ∀ y ∈ S₁, 0 ≤ f₁ y) :
    sInf {r : ℝ | ∃ y ∈ S₁, f₁ y = r} ≤ sInf {r : ℝ | ∃ y ∈ S₀, f₀ y = r} := by
  obtain ⟨yw, hyw⟩ := hne
  have hbdd : BddBelow {r : ℝ | ∃ y ∈ S₁, f₁ y = r} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact hnn w hw
  refine le_csInf ⟨f₀ yw, yw, hyw, rfl⟩ ?_
  rintro _ ⟨y, hy, rfl⟩
  exact (csInf_le hbdd ⟨y, hsub hy, rfl⟩).trans (hle y hy)

private lemma Connected.sum_sq_mul_transmission_pos {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) {y : V → ℝ} (hy : y ≠ 0) :
    0 < ∑ v : V, y v ^ 2 * (G.transmission v : ℝ) := by
  obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hy
  exact Finset.sum_pos' (fun _ _ ↦ by positivity) ⟨v₀, Finset.mem_univ v₀,
    mul_pos (sq_pos_iff.mpr hv₀) (Nat.cast_pos.mpr (hG.transmission_pos v₀))⟩

end ComparisonHelpers

/-! ### 2. Optimization Comparison Hierarchy (`\ref{optimization order lemma}`) -/

section Comparison

variable {V : Type*} [Fintype V]

/-- Pointwise comparison `obj1 G y ≤ obj0 G y` for every connected graph and every vector `y`. -/
theorem Connected.obj1_le_obj0 {G : SimpleGraph V} (hG : G.Connected) (y : V → ℝ) :
    obj1 G y ≤ obj0 G y := by
  classical
  rcases subsingleton_or_nontrivial V with hsub | _
  · have hdiam : G.diam = 0 := le_antisymm (hG.diam_le_card_sub_one.trans (by
      have := Fintype.card_le_one_iff_subsingleton.mpr hsub; omega)) (Nat.zero_le _)
    have htr : ∀ v : V, G.transmission v = 0 := fun v ↦ G.transmission_eq_zero_of_subsingleton v
    rw [obj1_def, obj0_eq, hdiam]
    simp [htr]
  · rcases eq_or_ne y 0 with rfl | hy
    · simp [obj1_def, obj0_eq]
    · rw [obj1_def, obj0_eq]
      have hnum : 2⁻¹ * ∑ u : V, ∑ v : V, (if u = v then (0 : ℝ) else (y u + y v) ^ 2) ≤
          2⁻¹ * ∑ u : V, ∑ v : V, (G.dist u v : ℝ) * (y u + y v) ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ ↦
          Finset.sum_le_sum fun v _ ↦ ?_) (by norm_num)
        by_cases huv : u = v
        · subst huv; simp
        · have hd1 : (1 : ℝ) ≤ G.dist u v := Nat.one_le_cast.mpr (hG.pos_dist_of_ne huv)
          simpa only [huv, ↓reduceIte, one_mul] using mul_le_mul_of_nonneg_right hd1 (sq_nonneg _)
      have hden_le : ∑ v : V, y v ^ 2 * (G.transmission v : ℝ) ≤
          (Fintype.card V : ℝ) * (G.diam : ℝ) * ∑ v : V, y v ^ 2 := by
        calc ∑ v : V, y v ^ 2 * (G.transmission v : ℝ)
            ≤ ∑ v : V, y v ^ 2 * ((Fintype.card V : ℝ) * (G.diam : ℝ)) := by
              refine Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
              exact_mod_cast hG.transmission_le_card_mul_diam v
          _ = (Fintype.card V : ℝ) * (G.diam : ℝ) * ∑ v : V, y v ^ 2 := by
              rw [← Finset.sum_mul, mul_comm]
      have hden0_pos : 0 < ∑ v : V, y v ^ 2 * (G.transmission v : ℝ) :=
        Connected.sum_sq_mul_transmission_pos hG hy
      exact div_le_div₀ (by positivity) hnum hden0_pos hden_le

/-- Pointwise comparison `obj2 G P N y ≤ obj0 G y` for every sign partition `(P, N)`. -/
theorem obj2_le_obj0 (G : SimpleGraph V) {P N : Finset V} (hPN : IsSignPartition P N)
    (y : V → ℝ) :
    obj2 G P N y ≤ obj0 G y := by
  rw [obj2_def, obj0_eq]
  let f : V → V → ℝ := fun u v ↦ (G.dist u v : ℝ) * (y u + y v) ^ 2
  have hf_nn : ∀ u v : V, 0 ≤ f u v := fun u v ↦ by positivity
  have hsum : ∑ u ∈ P, ∑ v ∈ P, f u v + ∑ u ∈ N, ∑ v ∈ N, f u v ≤
      ∑ u : V, ∑ v : V, f u v := by
    have hsub : ∀ S : Finset V, ∑ u ∈ S, ∑ v ∈ S, f u v ≤ ∑ u ∈ S, ∑ v : V, f u v := fun S ↦
      Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun v _ _ ↦ hf_nn u v
    calc ∑ u ∈ P, ∑ v ∈ P, f u v + ∑ u ∈ N, ∑ v ∈ N, f u v
        ≤ ∑ u ∈ P, ∑ v : V, f u v + ∑ u ∈ N, ∑ v : V, f u v := add_le_add (hsub P) (hsub N)
      _ = ∑ u : V, ∑ v : V, f u v := hPN.sum_add_sum fun u ↦ ∑ v : V, f u v
  have hnum : 2⁻¹ * (∑ u ∈ P, ∑ v ∈ P, f u v + ∑ u ∈ N, ∑ v ∈ N, f u v) ≤
      2⁻¹ * ∑ u : V, ∑ v : V, f u v := mul_le_mul_of_nonneg_left hsum (by norm_num)
  exact div_le_div_of_nonneg_right hnum (Finset.sum_nonneg fun _ _ ↦ by positivity)

/-- Unconditional pointwise comparison `obj3Guarded ≤ obj2` for any geodesic sign partition and
sign-feasible vector `y` (even when `P'` or `N'` has size `1`). -/
theorem Connected.obj3Guarded_le_obj2 {G : SimpleGraph V} (hG : G.Connected)
    {P N P' N' : Finset V} (hgeom : IsGeodesicSignPartition G P N P' N') {y : V → ℝ}
    (hy : IsSignFeasible P N y) :
    obj3Guarded G P N P' N' y ≤ obj2 G P N y := by
  rcases hgeom with ⟨_, hP', hN', u₀, v₀, p, hp, _, hsupp⟩
  have hsuppP : ∀ x ∈ P', x ∈ p.support := fun x hx ↦ (hsupp x).mp (Or.inl hx)
  have hsuppN : ∀ x ∈ N', x ∈ p.support := fun x hx ↦ (hsupp x).mp (Or.inr hx)
  have hP_ge : ∑ u ∈ P, (if P'.card = 1 then (0 : ℝ) else (P'.card : ℝ) ^ 2 / 8) * y u ^ 2 ≤
      ∑ u ∈ P, (∑ v ∈ P, (G.dist u v : ℝ)) * y u ^ 2 :=
    sum_geodesic_bound_mul_sq hP'
      (fun u _ ↦ hG.sum_dist_ge_ite_sq_div_eight_of_subset_geodesic_support hp hsuppP u) y
  have hN_ge : ∑ u ∈ N, (if N'.card = 1 then (0 : ℝ) else (N'.card : ℝ) ^ 2 / 8) * y u ^ 2 ≤
      ∑ u ∈ N, (∑ v ∈ N, (G.dist u v : ℝ)) * y u ^ 2 :=
    sum_geodesic_bound_mul_sq hN'
      (fun u _ ↦ hG.sum_dist_ge_ite_sq_div_eight_of_subset_geodesic_support hp hsuppN u) y
  have hquadP := sum_same_sign_dist_ge (G := G) (Or.inl hy.2.1)
  have hquadN := sum_same_sign_dist_ge (G := G) (Or.inr hy.2.2)
  have hnum :
      ∑ u ∈ P, (if P'.card = 1 then (0 : ℝ) else (P'.card : ℝ) ^ 2 / 8) * y u ^ 2 +
          ∑ u ∈ N, (if N'.card = 1 then (0 : ℝ) else (N'.card : ℝ) ^ 2 / 8) * y u ^ 2 ≤
        2⁻¹ * (∑ u ∈ P, ∑ v ∈ P, (G.dist u v : ℝ) * (y u + y v) ^ 2 +
          ∑ u ∈ N, ∑ v ∈ N, (G.dist u v : ℝ) * (y u + y v) ^ 2) := by
    linarith
  rw [obj3Guarded_def, obj2_def]
  exact div_le_div_of_nonneg_right hnum (Finset.sum_nonneg fun _ _ ↦ by positivity)

/-- Pointwise comparison `obj3 ≤ obj2` for any geodesic sign partition with `P'.card ≠ 1` and
`N'.card ≠ 1`. -/
theorem Connected.obj3_le_obj2 {G : SimpleGraph V} (hG : G.Connected)
    {P N P' N' : Finset V} (hgeom : IsGeodesicSignPartition G P N P' N')
    (hP'_ne : P'.card ≠ 1) (hN'_ne : N'.card ≠ 1) {y : V → ℝ} (hy : IsSignFeasible P N y) :
    obj3 G P N P' N' y ≤ obj2 G P N y := by
  rw [← obj3Guarded_eq_obj3 hP'_ne hN'_ne]
  exact Connected.obj3Guarded_le_obj2 hG hgeom hy

/-- Optimization-order comparison `z_1 ≤ z_0`: `optVal1 G ≤ optVal0 G`
for every connected finite simple graph. -/
theorem Connected.optVal1_le_optVal0 {G : SimpleGraph V} (hG : G.Connected) :
    optVal1 G ≤ optVal0 G := by
  have : Nonempty V := hG.nonempty
  exact optVal_le_of_pointwise (S₀ := {y : V → ℝ | y ≠ 0}) (S₁ := {y : V → ℝ | y ≠ 0})
    ⟨fun _ ↦ 1, fun h0 ↦ by have h := congrFun h0 hG.nonempty.some; norm_num at h⟩
    Set.Subset.rfl (fun y _ ↦ Connected.obj1_le_obj0 hG y) fun y _ ↦ obj1_nonneg G y

/-- Optimization-order comparison `z_2 ≤ z_0`: when `(P, N)` is sign-compatible with an
`obj0`-minimizer `y₀`, `optVal2 G P N ≤ optVal0 G`. -/
theorem optVal2_le_optVal0_of_minimizer (G : SimpleGraph V) {P N : Finset V}
    (hPN : IsSignPartition P N) {y₀ : V → ℝ} (hfeas : IsSignFeasible P N y₀)
    (hy₀ : obj0 G y₀ = optVal0 G) :
    optVal2 G P N ≤ optVal0 G := by
  rw [optVal2_def, ← hy₀]
  have hbdd : BddBelow {r : ℝ | ∃ y : V → ℝ, IsSignFeasible P N y ∧ obj2 G P N y = r} :=
    ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ obj2_nonneg G P N _⟩
  exact (csInf_le hbdd ⟨y₀, hfeas, rfl⟩).trans (obj2_le_obj0 G hPN y₀)

/-- Sign-partition specialization of `optVal2_le_optVal0_of_minimizer` for the canonical sign
sets `(posSignSet y₀, negSignSet y₀)` of an `obj0`-minimizer `y₀`. -/
theorem optVal2_le_optVal0_signSets (G : SimpleGraph V) {y₀ : V → ℝ} (hy₀_ne : y₀ ≠ 0)
    (hy₀ : obj0 G y₀ = optVal0 G) :
    optVal2 G (posSignSet y₀) (negSignSet y₀) ≤ optVal0 G :=
  optVal2_le_optVal0_of_minimizer G (isSignPartition_posSignSet_negSignSet y₀)
    (isSignFeasible_posSignSet_negSignSet hy₀_ne) hy₀

/-- Unconditional optimization-order comparison `z_3^guarded ≤ z_2`. -/
theorem Connected.optVal3Guarded_le_optVal2 {G : SimpleGraph V} (hG : G.Connected)
    {P N P' N' : Finset V} (hgeom : IsGeodesicSignPartition G P N P' N') :
    optVal3Guarded G P N P' N' ≤ optVal2 G P N := by
  have : Nonempty V := hG.nonempty
  obtain ⟨yw, hyw⟩ := hgeom.1.exists_isSignFeasible
  exact optVal_le_of_pointwise (S₀ := {y : V → ℝ | IsSignFeasible P N y})
    (S₁ := {y : V → ℝ | IsSignFeasible P N y})
    ⟨yw, hyw⟩ Set.Subset.rfl (fun y hy ↦ Connected.obj3Guarded_le_obj2 hG hgeom hy)
    fun y _ ↦ obj3Guarded_nonneg G P N P' N' y

/-- Unconditional optimization-order comparison `z_3^guarded ≤ z_0` when `(P, N)` is
sign-compatible with an `obj0`-minimizer `y₀`. -/
theorem Connected.optVal3Guarded_le_optVal0_of_minimizer {G : SimpleGraph V} (hG : G.Connected)
    {P N P' N' : Finset V} (hgeom : IsGeodesicSignPartition G P N P' N') {y₀ : V → ℝ}
    (hfeas : IsSignFeasible P N y₀) (hy₀ : obj0 G y₀ = optVal0 G) :
    optVal3Guarded G P N P' N' ≤ optVal0 G :=
  (Connected.optVal3Guarded_le_optVal2 hG hgeom).trans
    (optVal2_le_optVal0_of_minimizer G hgeom.1 hfeas hy₀)

/-- Repaired optimization-order comparison `z_3 ≤ z_2` assuming `P'.card ≠ 1` and
`N'.card ≠ 1`. -/
theorem Connected.optVal3_le_optVal2 {G : SimpleGraph V} (hG : G.Connected)
    {P N P' N' : Finset V} (hgeom : IsGeodesicSignPartition G P N P' N')
    (hP'_ne : P'.card ≠ 1) (hN'_ne : N'.card ≠ 1) :
    optVal3 G P N P' N' ≤ optVal2 G P N := by
  rw [← optVal3Guarded_eq_optVal3 hP'_ne hN'_ne]
  exact Connected.optVal3Guarded_le_optVal2 hG hgeom

/-- Repaired optimization-order comparison `z_3 ≤ z_0` assuming `P'.card ≠ 1`,
`N'.card ≠ 1`, and compatibility with an `obj0`-minimizer `y₀`. -/
theorem Connected.optVal3_le_optVal0_of_minimizer {G : SimpleGraph V} (hG : G.Connected)
    {P N P' N' : Finset V} (hgeom : IsGeodesicSignPartition G P N P' N')
    (hP'_ne : P'.card ≠ 1) (hN'_ne : N'.card ≠ 1) {y₀ : V → ℝ}
    (hfeas : IsSignFeasible P N y₀) (hy₀ : obj0 G y₀ = optVal0 G) :
    optVal3 G P N P' N' ≤ optVal0 G := by
  rw [← optVal3Guarded_eq_optVal3 hP'_ne hN'_ne]
  exact Connected.optVal3Guarded_le_optVal0_of_minimizer hG hgeom hfeas hy₀

/-- `IsLeast` formulation of the optimization-order comparison `z_1 ≤ z_0`. -/
theorem Connected.le_of_isLeast_obj0_obj1 {G : SimpleGraph V} (hG : G.Connected) {z₀ z₁ : ℝ}
    (hz₀ : IsLeast {r : ℝ | ∃ y : V → ℝ, y ≠ 0 ∧ obj0 G y = r} z₀)
    (hz₁ : IsLeast {r : ℝ | ∃ y : V → ℝ, y ≠ 0 ∧ obj1 G y = r} z₁) :
    z₁ ≤ z₀ := by
  obtain ⟨y₀, hy₀, rfl⟩ := hz₀.1
  exact (hz₁.2 ⟨y₀, hy₀, rfl⟩).trans (Connected.obj1_le_obj0 hG y₀)

/-- `IsLeast` formulation of `z_2 ≤ z_0` when `z₀` is achieved by a sign-feasible vector `y₀`. -/
theorem le_of_isLeast_obj0_obj2 (G : SimpleGraph V) {P N : Finset V} (hPN : IsSignPartition P N)
    {z₀ z₂ : ℝ} {y₀ : V → ℝ} (hfeas : IsSignFeasible P N y₀) (hy₀ : obj0 G y₀ = z₀)
    (hz₂ : IsLeast {r : ℝ | ∃ y : V → ℝ, IsSignFeasible P N y ∧ obj2 G P N y = r} z₂) :
    z₂ ≤ z₀ := by
  rw [← hy₀]
  exact (hz₂.2 ⟨y₀, hfeas, rfl⟩).trans (obj2_le_obj0 G hPN y₀)

/-- `IsLeast` formulation of `z_3^guarded ≤ z_2`. -/
theorem Connected.le_of_isLeast_obj2_obj3Guarded {G : SimpleGraph V} (hG : G.Connected)
    {P N P' N' : Finset V} (hgeom : IsGeodesicSignPartition G P N P' N') {z₂ z₃ : ℝ}
    (hz₂ : IsLeast {r : ℝ | ∃ y : V → ℝ, IsSignFeasible P N y ∧ obj2 G P N y = r} z₂)
    (hz₃ : IsLeast {r : ℝ | ∃ y : V → ℝ, IsSignFeasible P N y ∧ obj3Guarded G P N P' N' y = r}
      z₃) :
    z₃ ≤ z₂ := by
  obtain ⟨y₂, hy₂, rfl⟩ := hz₂.1
  exact (hz₃.2 ⟨y₂, hy₂, rfl⟩).trans (Connected.obj3Guarded_le_obj2 hG hgeom hy₂)

/-- `IsLeast` formulation of repaired `z_3 ≤ z_2` (`P'.card ≠ 1`, `N'.card ≠ 1`). -/
theorem Connected.le_of_isLeast_obj2_obj3 {G : SimpleGraph V} (hG : G.Connected)
    {P N P' N' : Finset V} (hgeom : IsGeodesicSignPartition G P N P' N')
    (hP'_ne : P'.card ≠ 1) (hN'_ne : N'.card ≠ 1) {z₂ z₃ : ℝ}
    (hz₂ : IsLeast {r : ℝ | ∃ y : V → ℝ, IsSignFeasible P N y ∧ obj2 G P N y = r} z₂)
    (hz₃ : IsLeast {r : ℝ | ∃ y : V → ℝ, IsSignFeasible P N y ∧ obj3 G P N P' N' y = r} z₃) :
    z₃ ≤ z₂ := by
  obtain ⟨y₂, hy₂, rfl⟩ := hz₂.1
  exact (hz₃.2 ⟨y₂, hy₂, rfl⟩).trans (Connected.obj3_le_obj2 hG hgeom hP'_ne hN'_ne hy₂)

/-- `IsLeast` formulation of repaired `z_3 ≤ z_0` (`P'.card ≠ 1`, `N'.card ≠ 1`). -/
theorem Connected.le_of_isLeast_obj0_obj3 [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    {P N P' N' : Finset V} (hgeom : IsGeodesicSignPartition G P N P' N')
    (hP'_ne : P'.card ≠ 1) (hN'_ne : N'.card ≠ 1) {z₀ z₃ : ℝ} {y₀ : V → ℝ}
    (hfeas : IsSignFeasible P N y₀) (hy₀ : obj0 G y₀ = z₀)
    (hz₃ : IsLeast {r : ℝ | ∃ y : V → ℝ, IsSignFeasible P N y ∧ obj3 G P N P' N' y = r} z₃) :
    z₃ ≤ z₀ := by
  obtain ⟨y₂, _, _, hz₂⟩ := Connected.exists_isLeast_obj2 hG hgeom.1
  exact (Connected.le_of_isLeast_obj2_obj3 hG hgeom hP'_ne hN'_ne hz₂ hz₃).trans
    (le_of_isLeast_obj0_obj2 G hgeom.1 hfeas hy₀ hz₂)

/-- Every nontrivial connected graph admits a harmonic eigenvector `y₀` for `∂_n^L(G)` together
with its canonical geodesic sign partition `(P, N, P', N')` satisfying the entire spectral
optimization hierarchy. -/
theorem Connected.exists_geodesicSignPartition_spectral_order [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) :
    ∃ y₀ : V → ℝ, ∃ P N P' N' : Finset V,
      y₀ ≠ 0 ∧ G.normDistLapRayleigh y₀ = G.normDistLapSpectralRadius ∧
      obj0 G y₀ = 2 - G.normDistLapSpectralRadius ∧
      IsGeodesicSignPartition G P N P' N' ∧ IsSignFeasible P N y₀ ∧
      optVal1 G ≤ optVal0 G ∧ optVal2 G P N ≤ optVal0 G ∧
      optVal3Guarded G P N P' N' ≤ optVal2 G P N := by
  classical
  obtain ⟨y₀, hy₀, _, hray, _⟩ := hG.exists_harmonicEigenvector_normDistLapSpectralRadius
  have hden : 0 < ∑ v : V, y₀ v ^ 2 * (G.transmission v : ℝ) :=
    Connected.sum_sq_mul_transmission_pos hG hy₀
  have h0_eq : obj0 G y₀ = 2 - G.normDistLapSpectralRadius := by
    rw [obj0_def]
    linarith [G.normDistLapRayleigh_add_normDistLapDualRayleigh_eq_two hden]
  have hopt_eq : obj0 G y₀ = optVal0 G :=
    h0_eq.trans (Connected.two_sub_spectralRadius_eq_optVal0 hG)
  obtain ⟨P', N', hgeom⟩ :=
    Connected.exists_geodesicSignPartition hG (isSignPartition_posSignSet_negSignSet y₀)
  refine ⟨y₀, posSignSet y₀, negSignSet y₀, P', N', hy₀, hray, h0_eq, hgeom,
    isSignFeasible_posSignSet_negSignSet hy₀, Connected.optVal1_le_optVal0 hG,
    optVal2_le_optVal0_signSets G hy₀ hopt_eq, Connected.optVal3Guarded_le_optVal2 hG hgeom⟩

end Comparison

end Papers.arxiv_2302_11459
