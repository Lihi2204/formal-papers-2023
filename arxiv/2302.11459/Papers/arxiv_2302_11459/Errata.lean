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

public import Papers.arxiv_2302_11459.Witnesses

/-!
# Source Counterexamples and Disproofs of Unrepaired Claims

This module formalizes compiling Lean counterexamples for the formalization notes in
`Papers/arxiv_2302_11459/README.md` (`paper.tex`), demonstrating
that each repair hypothesis or factor normalization added in `Preliminaries.lean`,
`Optimization.lean`, `ExtremalBounds.lean`, and `NaturalConditions.lean` is mathematically sharp.

## Main declarations

- **Boundary check (Reinhart lower bound connectivity)**:
  `erratum_reinhart_spectralRadius_ge_bot_fin_two`.
- **Note 1 (Ordered-pair normalization without `1 / 2`)**:
  `erratum_ordered_sum_squares_top_fin_two`,
  `erratum_ordered_min_problem_pathGraph_three`.
- **Note 2 (Optimization hierarchy edge cases)**:
  `erratum_optVal3_gt_optVal2_singleton`,
  `erratum_optVal3_gt_optVal0_singleton`,
  `erratum_optVal3_gt_optVal2_pathGraph_three`,
  `erratum_optVal2_gt_optVal0_of_arbitrary_signPartition`.
- **Boundary check (Quadratic pair lower bound and diameter upper bound at `n = 2`)**:
  `erratum_minUnitOrderedPairAddSq_two`,
  `erratum_upper_bound_using_diameter_fin_two`.
- **Boundary check (Order upper bound without connectivity or `n ≥ 3`)**:
  `erratum_spectralRadius_le_two_sub_div_card_disconnected`,
  `erratum_spectralRadius_le_two_sub_div_card_top_fin_two`.
- **Note 3 & `n = 2` boundary (Natural conditions line-414 factor-of-2 slip & `n = 2`)**:
  `erratum_natural_conditions_fin_two`,
  `erratum_cond2_line414_factor_two_slip`.

## Source correspondence

Formalizes the formalization-note counterexamples and boundary sharpness witnesses for
`paper.tex`:
- `\ref{Reinhart bounds theorem}` (`ll. 92–97`): connectivity boundary (`G ≠ ⊥`).
- `\label{sum of squares}`, `ll. 121–137, 151, 236, 242, 247, 273–274`:
  Note 1.
- `\label{optimization order lemma}` (`ll. 269, 285–288`): Note 2.
- `\label{vector lower bound}` & `\label{upper bound using diameter}` (`ll. 321–364`): `n = 2`
  boundary.
- Section 4.2 Corollary (`ll. 375–377`): connectivity and `3 ≤ n` boundary.
- `\label{natural conditions}` (`ll. 395–428`): Note 3 and `3 ≤ n` boundary.

## Formalization notes

See `Papers/arxiv_2302_11459/README.md` (`## Formalization Notes`) for full cross-references.
-/

@[expose] public section

namespace Papers.arxiv_2302_11459

open SimpleGraph
open scoped Matrix

section Helpers

private lemma top_fin_two_dist (u v : Fin 2) :
    (⊤ : SimpleGraph (Fin 2)).dist u v = if u = v then 0 else 1 := by
  by_cases huv : u = v
  · subst huv; simp
  · simp only [huv, ↓reduceIte]
    exact dist_eq_one_iff_adj.mpr huv

private lemma top_fin_two_transmission (u : Fin 2) :
    (⊤ : SimpleGraph (Fin 2)).transmission u = 1 := by
  rw [transmission_def, Fin.sum_univ_two]
  fin_cases u <;> simp [top_fin_two_dist]

private lemma top_fin_two_diam : (⊤ : SimpleGraph (Fin 2)).diam = 1 := by
  have hconn : (⊤ : SimpleGraph (Fin 2)).Connected := connected_top
  have hpos : 1 ≤ (⊤ : SimpleGraph (Fin 2)).diam := hconn.diam_pos
  have hle : (⊤ : SimpleGraph (Fin 2)).diam ≤ 1 := by
    have := hconn.diam_le_card_sub_one
    simpa only [Fintype.card_fin] using this
  omega

private lemma isExtremalNormDistLap_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).IsExtremalNormDistLap := by
  rw [isExtremalNormDistLap_iff]
  exact ⟨connected_top, by
    rw [normDistLapSpectralRadius_top_fin_two, Fintype.card_fin, maxNormDistLapSpectralRadius_two]⟩

end Helpers

/-! ### Note #1: Reinhart Spectral Lower Bound Requires Connectivity -/

/-- Counterexample showing that `|V| / (|V| - 1) ≤ ρ(G)` fails without connectivity or
`G ≠ ⊥`: the edgeless graph `⊥ : SimpleGraph (Fin 2)` has `2 ≤ |V|` yet `ρ(⊥) = 0 < 2`. -/
theorem erratum_reinhart_spectralRadius_ge_bot_fin_two :
    2 ≤ Fintype.card (Fin 2) ∧
      (⊥ : SimpleGraph (Fin 2)).normDistLapSpectralRadius <
        (Fintype.card (Fin 2) : ℝ) / ((Fintype.card (Fin 2) : ℝ) - 1) := by
  rw [Fintype.card_fin, normDistLapSpectralRadius_bot]
  refine ⟨le_rfl, by norm_num⟩

/-! ### Note #2: Ordered-Pair Normalization Without `1 / 2` -/

/-- Disproof on `K_2` of the literal ordered-pair sum-of-squares formula without factor `1 / 2`:
for `x = ![1, -1]` and `y = harmonicVector x`, the Rayleigh quotient equals `2` whereas the
unscaled ordered-pair quotient equals `4`. -/
theorem erratum_ordered_sum_squares_top_fin_two :
    let G : SimpleGraph (Fin 2) := ⊤
    let x : Fin 2 → ℝ := ![1, -1]
    let y : Fin 2 → ℝ := harmonicVector G x
    dotProduct x (G.normDistLapMatrix *ᵥ x) / dotProduct x x = 2 ∧
      (∑ u : Fin 2, ∑ v : Fin 2,
          if u = v then (0 : ℝ) else (G.dist u v : ℝ) * (y u - y v) ^ 2) /
        ∑ v : Fin 2, y v ^ 2 * (G.transmission v : ℝ) = 4 ∧
      dotProduct x (G.normDistLapMatrix *ᵥ x) / dotProduct x x ≠
        (∑ u : Fin 2, ∑ v : Fin 2,
            if u = v then (0 : ℝ) else (G.dist u v : ℝ) * (y u - y v) ^ 2) /
          ∑ v : Fin 2, y v ^ 2 * (G.transmission v : ℝ) := by
  intro G x y
  have hy0 : y 0 = 1 := by
    dsimp only [y]
    rw [harmonicVector_apply, top_fin_two_transmission]
    norm_num [x]
  have hy1 : y 1 = -1 := by
    dsimp only [y]
    rw [harmonicVector_apply, top_fin_two_transmission]
    norm_num [x]
  have hden : ∑ v : Fin 2, y v ^ 2 * (G.transmission v : ℝ) = 2 := by
    rw [Fin.sum_univ_two, top_fin_two_transmission 0, top_fin_two_transmission 1, hy0, hy1]
    norm_num
  have hord : ∑ u : Fin 2, ∑ v : Fin 2,
      (if u = v then (0 : ℝ) else (G.dist u v : ℝ) * (y u - y v) ^ 2) = 8 := by
    simp only [Fin.sum_univ_two, G, top_fin_two_dist, hy0, hy1]
    norm_num
  have hunord : ∑ u : Fin 2, ∑ v : Fin 2, (G.dist u v : ℝ) * (y u - y v) ^ 2 = 8 := by
    simp only [Fin.sum_univ_two, G, top_fin_two_dist, hy0, hy1]
    norm_num
  have hray : G.normDistLapRayleigh y = 2 := by
    rw [normDistLapRayleigh_def, hunord, hden]
    norm_num
  have hlhs : dotProduct x (G.normDistLapMatrix *ᵥ x) / dotProduct x x = 2 := by
    rw [rayleighQuotient_eq_normDistLapRayleigh (connected_top (V := Fin 2)) x]
    exact hray
  have hrhs : (∑ u : Fin 2, ∑ v : Fin 2,
        if u = v then (0 : ℝ) else (G.dist u v : ℝ) * (y u - y v) ^ 2) /
      ∑ v : Fin 2, y v ^ 2 * (G.transmission v : ℝ) = 4 := by
    rw [hord, hden]
    norm_num
  exact ⟨hlhs, hrhs, by linarith⟩

/-- Disproof on `pathGraph 3` of the literal ordered-pair dual Rayleigh formula without `1 / 2`:
for the maximizing harmonic eigenvector `y = ![1, 0, -1]`, `ρ(P_3) = 5 / 3 ≠ 4 / 3`. -/
theorem erratum_ordered_min_problem_pathGraph_three :
    let G : SimpleGraph (Fin 3) := pathGraph 3
    let y : Fin 3 → ℝ := ![1, 0, -1]
    y ≠ 0 ∧
      G.normDistLapMatrix *ᵥ (G.sqrtTransmissionMatrix *ᵥ y) =
        G.normDistLapSpectralRadius • (G.sqrtTransmissionMatrix *ᵥ y) ∧
      G.normDistLapSpectralRadius = 5 / 3 ∧
      2 - (∑ u : Fin 3, ∑ v : Fin 3,
            if u = v then (0 : ℝ) else (G.dist u v : ℝ) * (y u + y v) ^ 2) /
          ∑ v : Fin 3, y v ^ 2 * (G.transmission v : ℝ) = 4 / 3 ∧
      G.normDistLapSpectralRadius ≠
        2 - (∑ u : Fin 3, ∑ v : Fin 3,
              if u = v then (0 : ℝ) else (G.dist u v : ℝ) * (y u + y v) ^ 2) /
            ∑ v : Fin 3, y v ^ 2 * (G.transmission v : ℝ) := by
  intro G y
  obtain ⟨hy_ne, _, heig⟩ := normDistLapRayleigh_pathGraph_three_witness
  have heig' : G.normDistLapMatrix *ᵥ (G.sqrtTransmissionMatrix *ᵥ y) =
      G.normDistLapSpectralRadius • (G.sqrtTransmissionMatrix *ᵥ y) := by
    simpa only [G, normDistLapSpectralRadius_pathGraph_three] using heig
  have hdual : G.normDistLapDualRayleigh y = 1 / 3 := by
    have h :=
      spectralRadius_eq_two_sub_dualRayleigh_of_harmonicEigenvector
        (connected_pathGraph_add_one 2) hy_ne heig'
    rw [normDistLapSpectralRadius_pathGraph_three] at h
    linarith
  have hord_eq : (∑ u : Fin 3, ∑ v : Fin 3,
        if u = v then (0 : ℝ) else (G.dist u v : ℝ) * (y u + y v) ^ 2) /
      ∑ v : Fin 3, y v ^ 2 * (G.transmission v : ℝ) = 2 * G.normDistLapDualRayleigh y := by
    have hsum_eq : ∑ u : Fin 3, ∑ v : Fin 3,
          (if u = v then (0 : ℝ) else (G.dist u v : ℝ) * (y u + y v) ^ 2) =
        ∑ u : Fin 3, ∑ v : Fin 3, (G.dist u v : ℝ) * (y u + y v) ^ 2 := by
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases huv : u = v
      · subst huv; simp
      · simp [huv]
    rw [hsum_eq, normDistLapDualRayleigh_def]
    ring
  have hval : 2 - (∑ u : Fin 3, ∑ v : Fin 3,
        if u = v then (0 : ℝ) else (G.dist u v : ℝ) * (y u + y v) ^ 2) /
      ∑ v : Fin 3, y v ^ 2 * (G.transmission v : ℝ) = 4 / 3 := by
    rw [hord_eq, hdual]
    norm_num
  have hneq : G.normDistLapSpectralRadius ≠
      2 - (∑ u : Fin 3, ∑ v : Fin 3,
            if u = v then (0 : ℝ) else (G.dist u v : ℝ) * (y u + y v) ^ 2) /
          ∑ v : Fin 3, y v ^ 2 * (G.transmission v : ℝ) := by
    rw [normDistLapSpectralRadius_pathGraph_three, hval]
    norm_num
  exact ⟨hy_ne, heig', normDistLapSpectralRadius_pathGraph_three, hval, hneq⟩

/-! ### Note #3: Optimization Comparison Edge Cases (`|P'| = 1` and Arbitrary Sign Partitions) -/

section OptimizationErrata

private lemma top_fin_two_singleton_isGeodesicSignPartition :
    IsGeodesicSignPartition (⊤ : SimpleGraph (Fin 2)) ({0} : Finset (Fin 2)) {1} {0} {1} := by
  rw [isGeodesicSignPartition_iff]
  let p : (⊤ : SimpleGraph (Fin 2)).Walk 0 1 := Walk.cons (by decide) Walk.nil
  refine ⟨⟨by decide, fun v ↦ by fin_cases v <;> simp⟩, Finset.Subset.rfl, Finset.Subset.rfl,
    0, 1, p, ?_, ?_, fun x ↦ ?_⟩
  · simp [p, top_fin_two_dist]
  · simp [p]
  · fin_cases x <;> simp [p]

private lemma top_fin_two_singleton_obj3_eq {y : Fin 2 → ℝ}
    (hy : IsSignFeasible ({0} : Finset (Fin 2)) {1} y) :
    obj3 (⊤ : SimpleGraph (Fin 2)) {0} {1} {0} {1} y = 1 / 8 := by
  have hy_ne : y ≠ 0 := hy.1
  have hsq_pos : 0 < y 0 ^ 2 + y 1 ^ 2 := by
    by_contra hle
    have h01 : y 0 ^ 2 + y 1 ^ 2 ≤ 0 := not_lt.mp hle
    have h0 : y 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (y 1)])
    have h1 : y 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (y 0)])
    exact hy_ne (funext fun v ↦ by fin_cases v <;> assumption)
  rw [obj3_def, Fin.sum_univ_two, top_fin_two_transmission 0, top_fin_two_transmission 1]
  simp only [Finset.sum_singleton, Finset.card_singleton]
  have hnum : ((((1 : ℕ) : ℝ) ^ 2 / 8) * y 0 ^ 2 + (((1 : ℕ) : ℝ) ^ 2 / 8) * y 1 ^ 2) =
      (1 / 8 : ℝ) * (y 0 ^ 2 + y 1 ^ 2) := by norm_num; ring
  have hden : y 0 ^ 2 * ((1 : ℕ) : ℝ) + y 1 ^ 2 * ((1 : ℕ) : ℝ) = y 0 ^ 2 + y 1 ^ 2 := by
    norm_num
  rw [hnum, hden, mul_div_cancel_right₀ _ hsq_pos.ne']

private lemma top_fin_two_singleton_optVal2 :
    optVal2 (⊤ : SimpleGraph (Fin 2)) {0} {1} = 0 := by
  let y₀ : Fin 2 → ℝ := ![1, -1]
  have hy₀_feas : IsSignFeasible ({0} : Finset (Fin 2)) {1} y₀ := by
    rw [isSignFeasible_iff]
    refine ⟨fun h ↦ by have h0 := congrFun h 0; norm_num [y₀] at h0,
      fun v hv ↦ ?_, fun v hv ↦ ?_⟩
    · fin_cases v <;> simp [y₀] at hv ⊢
    · fin_cases v <;> simp [y₀] at hv ⊢
  have hy₀_val : obj2 (⊤ : SimpleGraph (Fin 2)) {0} {1} y₀ = 0 := by
    rw [obj2_def]
    simp only [Finset.sum_singleton, dist_self, Nat.cast_zero, zero_mul, add_zero, mul_zero,
      zero_div]
  rw [optVal2_def]
  exact IsLeast.csInf_eq ⟨⟨y₀, hy₀_feas, hy₀_val⟩, fun _ ⟨y, _, hr⟩ ↦
    hr ▸ obj2_nonneg (⊤ : SimpleGraph (Fin 2)) {0} {1} y⟩

private lemma top_fin_two_singleton_optVal3 :
    optVal3 (⊤ : SimpleGraph (Fin 2)) {0} {1} {0} {1} = 1 / 8 := by
  let y₀ : Fin 2 → ℝ := ![1, -1]
  have hy₀_feas : IsSignFeasible ({0} : Finset (Fin 2)) {1} y₀ := by
    rw [isSignFeasible_iff]
    refine ⟨fun h ↦ by have h0 := congrFun h 0; norm_num [y₀] at h0,
      fun v hv ↦ ?_, fun v hv ↦ ?_⟩
    · fin_cases v <;> simp [y₀] at hv ⊢
    · fin_cases v <;> simp [y₀] at hv ⊢
  rw [optVal3_def]
  exact IsLeast.csInf_eq
    ⟨⟨y₀, hy₀_feas, top_fin_two_singleton_obj3_eq hy₀_feas⟩,
      fun _ ⟨y, hy, hr⟩ ↦ hr ▸ (top_fin_two_singleton_obj3_eq hy).ge⟩

private lemma top_fin_two_optVal0 : optVal0 (⊤ : SimpleGraph (Fin 2)) = 0 := by
  rw [← Connected.two_sub_spectralRadius_eq_optVal0 (connected_top (V := Fin 2)),
    normDistLapSpectralRadius_top_fin_two]
  norm_num

/-- Counterexample showing `z_3 ≤ z_2` fails without the `P'.card ≠ 1, N'.card ≠ 1` guard:
on `K_2` with `P = P' = {0}` and `N = N' = {1}`, `IsGeodesicSignPartition` holds, yet
`optVal2 = 0 < 1 / 8 = optVal3`. -/
theorem erratum_optVal3_gt_optVal2_singleton :
    IsGeodesicSignPartition (⊤ : SimpleGraph (Fin 2)) ({0} : Finset (Fin 2)) {1} {0} {1} ∧
      optVal2 (⊤ : SimpleGraph (Fin 2)) {0} {1} <
        optVal3 (⊤ : SimpleGraph (Fin 2)) {0} {1} {0} {1} := by
  refine ⟨top_fin_two_singleton_isGeodesicSignPartition, ?_⟩
  rw [top_fin_two_singleton_optVal2, top_fin_two_singleton_optVal3]
  norm_num

/-- Counterexample showing `z_3 ≤ z_0` fails without the `P'.card ≠ 1, N'.card ≠ 1` guard:
on `K_2` with `P = P' = {0}` and `N = N' = {1}`, `optVal0 = 0 < 1 / 8 = optVal3`. -/
theorem erratum_optVal3_gt_optVal0_singleton :
    IsGeodesicSignPartition (⊤ : SimpleGraph (Fin 2)) ({0} : Finset (Fin 2)) {1} {0} {1} ∧
      optVal0 (⊤ : SimpleGraph (Fin 2)) <
        optVal3 (⊤ : SimpleGraph (Fin 2)) {0} {1} {0} {1} := by
  refine ⟨top_fin_two_singleton_isGeodesicSignPartition, ?_⟩
  rw [top_fin_two_optVal0, top_fin_two_singleton_optVal3]
  norm_num

/-- Even on the genuine `3`-vertex extremal graph `pathGraph 3` with canonical partition
`P = P' = {0, 1}` and `N = N' = {2}` (`N'.card = 1`), `optVal2 = 0 < optVal3`. -/
theorem erratum_optVal3_gt_optVal2_pathGraph_three :
    let P : Finset (Fin 3) := {0, 1}
    let N : Finset (Fin 3) := {2}
    IsGeodesicSignPartition (pathGraph 3) P N P N ∧
      optVal2 (pathGraph 3) P N < optVal3 (pathGraph 3) P N P N := by
  intro P N
  let p : (pathGraph 3).Walk 0 2 :=
    Walk.cons (by simp [pathGraph_adj] : (pathGraph 3).Adj 0 1)
      (Walk.cons (by simp [pathGraph_adj] : (pathGraph 3).Adj 1 2) Walk.nil)
  have hdist02 : (pathGraph 3).dist 0 2 = 2 := by rw [pathGraph_dist_eq]; decide
  have hdiam3 : (pathGraph 3).diam = 2 := pathGraph_diam (by omega)
  have hgeom : IsGeodesicSignPartition (pathGraph 3) P N P N := by
    rw [isGeodesicSignPartition_iff]
    refine ⟨⟨by decide, fun v ↦ by fin_cases v <;> simp [P, N]⟩, Finset.Subset.rfl,
      Finset.Subset.rfl, 0, 2, p, by simp [p, hdist02], by simp [p, hdiam3],
      fun v ↦ by fin_cases v <;> simp [p, P, N]⟩
  let yw : Fin 3 → ℝ := ![0, 0, -1]
  have hyw_feas : IsSignFeasible P N yw := by
    rw [isSignFeasible_iff]
    refine ⟨fun h ↦ by have h2 := congrFun h 2; norm_num [yw] at h2,
      fun v hv ↦ ?_, fun v hv ↦ ?_⟩
    · fin_cases v <;> simp [P, yw] at hv ⊢
    · fin_cases v <;> simp [N, yw] at hv ⊢
  have hopt2 : optVal2 (pathGraph 3) P N = 0 := by
    have hyw_obj2 : obj2 (pathGraph 3) P N yw = 0 := by
      rw [obj2_def]
      simp only [P, N, yw, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), Finset.sum_singleton,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    rw [optVal2_def]
    exact IsLeast.csInf_eq ⟨⟨yw, hyw_feas, hyw_obj2⟩, fun _ ⟨z, _, hr⟩ ↦
      hr ▸ obj2_nonneg (pathGraph 3) P N z⟩
  have hopt3_ge : (1 / 24 : ℝ) ≤ optVal3 (pathGraph 3) P N P N := by
    obtain ⟨y₃, hy₃_feas, hy₃_eq, _⟩ :=
      Connected.exists_isLeast_obj3 (connected_pathGraph_add_one 2) hgeom.1 P N
    rw [← hy₃_eq, obj3_def]
    have hy₃_ne : y₃ ≠ 0 := hy₃_feas.1
    have htr : ∀ v : Fin 3, (pathGraph 3).transmission v ≤ 3 := fun v ↦ by
      fin_cases v <;>
        · rw [transmission_def, Fin.sum_univ_three]
          simp only [pathGraph_dist_eq]
          decide
    have hden_pos : 0 < ∑ v : Fin 3, y₃ v ^ 2 * ((pathGraph 3).transmission v : ℝ) := by
      obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hy₃_ne
      exact lt_of_lt_of_le (mul_pos (sq_pos_iff.mpr hv₀)
          (Nat.cast_pos.mpr ((connected_pathGraph_add_one 2).transmission_pos v₀))) <|
        Finset.single_le_sum (f := fun v ↦ y₃ v ^ 2 * ((pathGraph 3).transmission v : ℝ))
          (fun _ _ ↦ by positivity) (Finset.mem_univ v₀)
    have hden_le : ∑ v : Fin 3, y₃ v ^ 2 * ((pathGraph 3).transmission v : ℝ) ≤
        3 * ∑ v : Fin 3, y₃ v ^ 2 := by
      calc ∑ v : Fin 3, y₃ v ^ 2 * ((pathGraph 3).transmission v : ℝ)
          ≤ ∑ v : Fin 3, y₃ v ^ 2 * 3 :=
            Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left
              (by exact_mod_cast htr v) (sq_nonneg _)
        _ = 3 * ∑ v : Fin 3, y₃ v ^ 2 := by rw [← Finset.sum_mul, mul_comm]
    have hnum_ge : (1 / 8 : ℝ) * ∑ v : Fin 3, y₃ v ^ 2 ≤
        ∑ u ∈ P, ((P.card : ℝ) ^ 2 / 8) * y₃ u ^ 2 +
          ∑ u ∈ N, ((N.card : ℝ) ^ 2 / 8) * y₃ u ^ 2 := by
      have hcardP : P.card = 2 := Finset.card_pair (by decide)
      have hcardN : N.card = 1 := Finset.card_singleton 2
      have htot := hgeom.1.sum_add_sum (fun v ↦ y₃ v ^ 2)
      have hP_nn : 0 ≤ ∑ u ∈ P, y₃ u ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      rw [hcardP, hcardN, ← Finset.mul_sum, ← Finset.mul_sum]
      norm_num
      linarith
    rw [le_div_iff₀ hden_pos]
    linarith
  exact ⟨hgeom, by rw [hopt2]; linarith⟩

/-- Counterexample showing `z_2 ≤ z_0` fails for an arbitrary sign partition not arising from an
`obj0`-minimizer: on `K_2` with `P = Finset.univ` and `N = ∅`, `optVal0 = 0 < 1 = optVal2`. -/
theorem erratum_optVal2_gt_optVal0_of_arbitrary_signPartition :
    IsSignPartition (Finset.univ : Finset (Fin 2)) ∅ ∧
      optVal0 (⊤ : SimpleGraph (Fin 2)) <
        optVal2 (⊤ : SimpleGraph (Fin 2)) Finset.univ ∅ := by
  have hPN : IsSignPartition (Finset.univ : Finset (Fin 2)) ∅ :=
    ⟨Finset.disjoint_empty_right _, fun v ↦ Or.inl (Finset.mem_univ v)⟩
  have hopt2_ge : ∀ y : Fin 2 → ℝ, IsSignFeasible Finset.univ ∅ y →
      1 ≤ obj2 (⊤ : SimpleGraph (Fin 2)) Finset.univ ∅ y := by
    intro y hy
    have hy0 : 0 ≤ y 0 := hy.2.1 0 (Finset.mem_univ 0)
    have hy1 : 0 ≤ y 1 := hy.2.1 1 (Finset.mem_univ 1)
    have hden_pos : 0 < ∑ v : Fin 2, y v ^ 2 * ((⊤ : SimpleGraph (Fin 2)).transmission v : ℝ) := by
      obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hy.1
      exact lt_of_lt_of_le (mul_pos (sq_pos_iff.mpr hv₀)
          (Nat.cast_pos.mpr ((connected_top (V := Fin 2)).transmission_pos v₀))) <|
        Finset.single_le_sum
          (f := fun v ↦ y v ^ 2 * ((⊤ : SimpleGraph (Fin 2)).transmission v : ℝ))
          (fun _ _ ↦ by positivity) (Finset.mem_univ v₀)
    have hden_eq : ∑ v : Fin 2, y v ^ 2 * ((⊤ : SimpleGraph (Fin 2)).transmission v : ℝ) =
        y 0 ^ 2 + y 1 ^ 2 := by
      rw [Fin.sum_univ_two, top_fin_two_transmission 0, top_fin_two_transmission 1]
      norm_num
    have hnum_eq : 2⁻¹ * (∑ u ∈ Finset.univ, ∑ v ∈ Finset.univ,
          ((⊤ : SimpleGraph (Fin 2)).dist u v : ℝ) * (y u + y v) ^ 2 +
        ∑ u ∈ (∅ : Finset (Fin 2)), ∑ v ∈ ∅,
          ((⊤ : SimpleGraph (Fin 2)).dist u v : ℝ) * (y u + y v) ^ 2) =
        (y 0 + y 1) ^ 2 := by
      simp only [Finset.sum_empty, add_zero, Fin.sum_univ_two, top_fin_two_dist]
      norm_num
      ring
    rw [obj2_def, hnum_eq, le_div_iff₀ hden_pos, hden_eq, one_mul]
    nlinarith [mul_nonneg hy0 hy1]
  have hy_wit : IsSignFeasible (Finset.univ : Finset (Fin 2)) ∅ ![1, 0] := by
    rw [isSignFeasible_iff]
    refine ⟨fun h ↦ by have h0 := congrFun h 0; norm_num at h0,
      fun v _ ↦ by fin_cases v <;> norm_num, fun v hv ↦ by simp at hv⟩
  have hopt2 : 1 ≤ optVal2 (⊤ : SimpleGraph (Fin 2)) Finset.univ ∅ := by
    rw [optVal2_def]
    refine le_csInf ⟨_, ![1, 0], hy_wit, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hopt2_ge y hy
  rw [top_fin_two_optVal0]
  exact ⟨hPN, by linarith⟩

end OptimizationErrata

/-! ### Note #4: Quadratic Pair Bound and Diameter Upper Bound Fail at `n = 2` -/

/-- Exact sharpness of the quadratic pair lower bound at `n = 2`: `minUnitOrderedPairAddSq 2 = 0`
(attained at `z = ![1 / √2, -1 / √2]`). -/
theorem erratum_minUnitOrderedPairAddSq_two : minUnitOrderedPairAddSq 2 = 0 := by
  rw [minUnitOrderedPairAddSq_eq (by decide)]
  norm_num

/-- Counterexample showing `ρ(G) ≤ 2 - c / diam(G)` fails at `n = 2`: `K_2` is extremal with
`diam(K_2) = 1`, yet `ρ(K_2) = 2`. -/
theorem erratum_upper_bound_using_diameter_fin_two :
    (⊤ : SimpleGraph (Fin 2)).IsExtremalNormDistLap ∧
      (⊤ : SimpleGraph (Fin 2)).diam = 1 ∧
      ∀ c : ℝ, 0 < c →
        ¬ ((⊤ : SimpleGraph (Fin 2)).normDistLapSpectralRadius ≤
          2 - c / ((⊤ : SimpleGraph (Fin 2)).diam : ℝ)) := by
  refine ⟨isExtremalNormDistLap_top_fin_two, top_fin_two_diam, fun c hc hle ↦ ?_⟩
  rw [normDistLapSpectralRadius_top_fin_two, top_fin_two_diam] at hle
  norm_num at hle
  linarith

/-! ### Note #5: Order Upper Bound `ρ(G) ≤ 2 - c / n` Requires Connectivity and `n ≥ 3` -/

/-- Disconnected counterexample on `3` vertices falsifying `ρ(G) ≤ 2 - c / n` for all `c > 0`:
the graph on `Fin 3` with a single edge `0 ~ 1` has `¬ G.Connected` and `ρ(G) = 2`. -/
theorem erratum_spectralRadius_le_two_sub_div_card_disconnected :
    ∃ G : SimpleGraph (Fin 3), ¬ G.Connected ∧ G.normDistLapSpectralRadius = 2 ∧
      ∀ c : ℝ, 0 < c → ¬ (G.normDistLapSpectralRadius ≤ 2 - c / (Fintype.card (Fin 3) : ℝ)) := by
  let G : SimpleGraph (Fin 3) :=
    { Adj := fun a b ↦ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)
      symm := ⟨fun _ _ h ↦ by tauto⟩
      loopless := ⟨fun a h ↦ by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> cases h⟩ }
  have hwalk_end : ∀ {a b : Fin 3}, G.Walk a b → (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) := by
    intro a b q
    induction q with
    | nil => exact id
    | cons hab _ ih =>
      intro _
      rcases hab with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact ih (by simp)
  have hnc : ¬ G.Connected := fun hc ↦ by
    obtain ⟨p⟩ := hc 0 2
    rcases hwalk_end p (Or.inl rfl) with h | h <;> cases h
  have hd01 : G.dist 0 1 = 1 := dist_eq_one_iff_adj.mpr (Or.inl ⟨rfl, rfl⟩)
  have hd10 : G.dist 1 0 = 1 := by rw [G.dist_comm, hd01]
  have hd02 : G.dist 0 2 = 0 :=
    G.dist_eq_zero_iff_eq_or_not_reachable.mpr (Or.inr fun ⟨p⟩ ↦ by
      rcases hwalk_end p (Or.inl rfl) with h | h <;> cases h)
  have hd12 : G.dist 1 2 = 0 :=
    G.dist_eq_zero_iff_eq_or_not_reachable.mpr (Or.inr fun ⟨p⟩ ↦ by
      rcases hwalk_end p (Or.inr rfl) with h | h <;> cases h)
  have hd20 : G.dist 2 0 = 0 := by rw [G.dist_comm, hd02]
  have hd21 : G.dist 2 1 = 0 := by rw [G.dist_comm, hd12]
  have htr0 : G.transmission 0 = 1 := by
    rw [transmission_def, Fin.sum_univ_three, dist_self, hd01, hd02]
  have htr1 : G.transmission 1 = 1 := by
    rw [transmission_def, Fin.sum_univ_three, hd10, dist_self, hd12]
  have htr2 : G.transmission 2 = 0 := by
    rw [transmission_def, Fin.sum_univ_three, hd20, hd21, dist_self]
  let y : Fin 3 → ℝ := ![1, -1, 0]
  have hray : G.normDistLapRayleigh y = 2 := by
    rw [normDistLapRayleigh_def]
    simp only [Fin.sum_univ_three, dist_self, hd01, hd02, hd10, hd12, hd20, hd21, htr0, htr1, htr2,
      y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hrad : G.normDistLapSpectralRadius = 2 :=
    le_antisymm G.normDistLapSpectralRadius_le_two
      (hray ▸ G.normDistLapRayleigh_le_normDistLapSpectralRadius y)
  refine ⟨G, hnc, hrad, fun c hc hle ↦ ?_⟩
  rw [hrad, Fintype.card_fin] at hle
  linarith

/-- Connected `n = 2` counterexample falsifying `ρ(G) ≤ 2 - c / n`: `(⊤ : SimpleGraph (Fin 2))`
is connected yet `ρ(K_2) = 2`. -/
theorem erratum_spectralRadius_le_two_sub_div_card_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).Connected ∧
      ∀ c : ℝ, 0 < c →
        ¬ ((⊤ : SimpleGraph (Fin 2)).normDistLapSpectralRadius ≤
          2 - c / (Fintype.card (Fin 2) : ℝ)) := by
  refine ⟨connected_top, fun c hc hle ↦ ?_⟩
  rw [normDistLapSpectralRadius_top_fin_two, Fintype.card_fin] at hle
  linarith

/-! ### Note #6: Natural Conditions at `n = 2` and the Line-414 Factor-of-2 Slip -/

/-- Counterexample showing that under Conditions 1 and 2 (`ε > 0`) without `3 ≤ |V|`, the
bound `ρ(G) ≤ 2 - c' / √|V|` fails at `K_2`: `P = P' = {0}`, `N = N' = {1}`, and `y = ![1, -1]`
satisfy extremality, geodesic sign feasibility, the eigenvector equation, Condition 1 (`ε = 1 / 2`),
and Condition 2 (`ε = 1`), yet `ρ(K_2) = 2`. -/
theorem erratum_natural_conditions_fin_two :
    ∃ (P N P' N' : Finset (Fin 2)) (y : Fin 2 → ℝ),
      (⊤ : SimpleGraph (Fin 2)).IsExtremalNormDistLap ∧
      IsGeodesicSignPartition (⊤ : SimpleGraph (Fin 2)) P N P' N' ∧ IsSignFeasible P N y ∧
      (⊤ : SimpleGraph (Fin 2)).normDistLapMatrix *ᵥ
          ((⊤ : SimpleGraph (Fin 2)).sqrtTransmissionMatrix *ᵥ y) =
        (⊤ : SimpleGraph (Fin 2)).normDistLapSpectralRadius •
          ((⊤ : SimpleGraph (Fin 2)).sqrtTransmissionMatrix *ᵥ y) ∧
      ((1 / 2 : ℝ) * ∑ v : Fin 2, y v ^ 2 ≤ ∑ v ∈ P, y v ^ 2 ∧
        (1 / 2 : ℝ) * ∑ v : Fin 2, y v ^ 2 ≤ ∑ v ∈ N, y v ^ 2) ∧
      ((1 : ℝ) * ((⊤ : SimpleGraph (Fin 2)).diam : ℝ) ≤ P'.card ∧
        (1 : ℝ) * ((⊤ : SimpleGraph (Fin 2)).diam : ℝ) ≤ N'.card) ∧
      ∀ c' : ℝ, 0 < c' →
        ¬ ((⊤ : SimpleGraph (Fin 2)).normDistLapSpectralRadius ≤
          2 - c' / Real.sqrt (Fintype.card (Fin 2))) := by
  let P : Finset (Fin 2) := {0}
  let N : Finset (Fin 2) := {1}
  let y : Fin 2 → ℝ := ![1, -1]
  have hy_ne : y ≠ 0 := fun h ↦ by have h0 := congrFun h 0; norm_num [y] at h0
  have hy_feas : IsSignFeasible P N y := by
    rw [isSignFeasible_iff]
    refine ⟨hy_ne, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
    · fin_cases v <;> simp [P, y] at hv ⊢
    · fin_cases v <;> simp [N, y] at hv ⊢
  have hden : ∑ v : Fin 2, y v ^ 2 * ((⊤ : SimpleGraph (Fin 2)).transmission v : ℝ) = 2 := by
    rw [Fin.sum_univ_two, top_fin_two_transmission 0, top_fin_two_transmission 1]
    norm_num [y]
  have hnum : ∑ u : Fin 2, ∑ v : Fin 2,
      ((⊤ : SimpleGraph (Fin 2)).dist u v : ℝ) * (y u - y v) ^ 2 = 8 := by
    simp only [Fin.sum_univ_two, top_fin_two_dist]
    norm_num [y]
  have hray : (⊤ : SimpleGraph (Fin 2)).normDistLapRayleigh y =
      (⊤ : SimpleGraph (Fin 2)).normDistLapSpectralRadius := by
    rw [normDistLapRayleigh_def, hnum, hden, normDistLapSpectralRadius_top_fin_two]
    norm_num
  have heig :=
    normDistLapMatrix_mulVec_eq_smul_of_normDistLapRayleigh_eq
      (connected_top (V := Fin 2)) hy_ne hray
  have hc1 : (1 / 2 : ℝ) * ∑ v : Fin 2, y v ^ 2 ≤ ∑ v ∈ P, y v ^ 2 ∧
      (1 / 2 : ℝ) * ∑ v : Fin 2, y v ^ 2 ≤ ∑ v ∈ N, y v ^ 2 := by
    rw [Fin.sum_univ_two]
    simp only [P, N, y, Finset.sum_singleton, Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor <;> norm_num
  have hc2 : (1 : ℝ) * ((⊤ : SimpleGraph (Fin 2)).diam : ℝ) ≤ P.card ∧
      (1 : ℝ) * ((⊤ : SimpleGraph (Fin 2)).diam : ℝ) ≤ N.card := by
    rw [top_fin_two_diam]
    simp [P, N]
  refine ⟨P, N, P, N, y, isExtremalNormDistLap_top_fin_two,
    top_fin_two_singleton_isGeodesicSignPartition, hy_feas, heig, hc1, hc2, fun c' hc' hle ↦ ?_⟩
  have hsq_pos : 0 < Real.sqrt (Fintype.card (Fin 2)) :=
    Real.sqrt_pos.mpr (by rw [Fintype.card_fin]; norm_num)
  rw [normDistLapSpectralRadius_top_fin_two] at hle
  have : c' / Real.sqrt (Fintype.card (Fin 2)) ≤ 0 := by linarith
  exact not_lt_of_ge this (div_pos hc' hsq_pos)

/-- Disproof on the genuine `4`-vertex extremal graph `pathGraph 4` of the factor-of-2
arithmetic slip in the Condition 2 lower-bound step: with `P = P' = {0, 1}`, `N = N' = {2, 3}`,
`y = ![1, (√33 - 3) / 4, -(√33 - 3) / 4, -1]`, and `ε = 2 / 3`, both cardinality bounds
`ε diam ≤ |P'|, |N'|` hold, yet
`(|P'|^2 / 8) ∑_{v ∈ P} y_v^2 + (|N'|^2 / 8) ∑_{v ∈ N} y_v^2 <
  (2 * ε^2 * diam^2 / 8) ∑_v y_v^2`. -/
theorem erratum_cond2_line414_factor_two_slip :
    let P : Finset (Fin 4) := {0, 1}
    let N : Finset (Fin 4) := {2, 3}
    let α : ℝ := (Real.sqrt 33 - 3) / 4
    let y : Fin 4 → ℝ := ![1, α, -α, -1]
    (2 / 3 : ℝ) * ((pathGraph 4).diam : ℝ) ≤ P.card ∧
      (2 / 3 : ℝ) * ((pathGraph 4).diam : ℝ) ≤ N.card ∧
      ((P.card : ℝ) ^ 2 / 8) * ∑ v ∈ P, y v ^ 2 + ((N.card : ℝ) ^ 2 / 8) * ∑ v ∈ N, y v ^ 2 <
        (2 * (2 / 3 : ℝ) ^ 2 * ((pathGraph 4).diam : ℝ) ^ 2 / 8) * ∑ v : Fin 4, y v ^ 2 := by
  intro P N α y
  have hdiam4 : (pathGraph 4).diam = 3 := pathGraph_diam (by omega)
  have hcardP : P.card = 2 := Finset.card_pair (by decide)
  have hcardN : N.card = 2 := Finset.card_pair (by decide)
  have hysq_pos : 0 < ∑ v : Fin 4, y v ^ 2 := by
    rw [Fin.sum_univ_four]
    simp only [y, Matrix.cons_val_zero]
    positivity
  have hsum : ∑ v ∈ P, y v ^ 2 + ∑ v ∈ N, y v ^ 2 = ∑ v : Fin 4, y v ^ 2 := by
    have hPN : IsSignPartition P N := ⟨by decide, fun v ↦ by fin_cases v <;> simp [P, N]⟩
    exact hPN.sum_add_sum (fun v ↦ y v ^ 2)
  rw [hdiam4, hcardP, hcardN]
  norm_num
  nlinarith

end Papers.arxiv_2302_11459
