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

public import Papers.arxiv_2302_11459.OptimizationHierarchy
public import Papers.arxiv_2302_11459.ExtremalBounds

/-!
# Harmonic Transmission Balance and Unconditional `Θ(√n)` Extremal Closure

This module formalizes the `T`-weighted harmonic transmission balance and the unconditional
`Θ(√n)` extremal diameter and spectral-gap closure from Section 4 (`ll. 228–232`) and Section 4.2
(`ll. 296–391`) of `paper.tex`:
- **Harmonic transmission balance**: for a harmonic eigenvector `y` of `∂_n^L(G)` and a
  sign-compatible partition `(P, N)`, `(∂_n^L(G) - 1) ∑_{u ∈ P} y_u^2 Tr_G(u) ≤
  2⁻¹ ∑_{v ∈ V} y_v^2 Tr_G(v)`, so whenever `7 / 4 ≤ ∂_n^L(G)` both `P` and `N` carry at least
  one third of the total `T`-weighted mass.
- **Unconditional diameter upper bound**: every extremal graph `G` on `|V| ≥ 2` vertices satisfies
  `diam(G) ≤ 1536 √|V|`.
- **Unconditional extremal spectral-gap & diameter asymptotics**: every extremal graph on
  `|V| ≥ 3` vertices satisfies `∂_n^L(G) ≤ 2 - 1 / (4608 √|V|)`, yielding
  `2 - maxNormDistLapSpectralRadius n = Θ(1 / √n)` and `diam(G n) = Θ(√n)` for every eventually
  extremal family.

## Main declarations

- **Transmission-weighted helpers**: `Connected.sum_sq_mul_transmission_pos`,
  `Connected.sum_sq_mul_transmission_le_card_mul_diam`, `Connected.obj0_eq_two_sub_spectralRadius`.
- **Harmonic transmission balance**: `spectralRadius_sub_one_mul_sum_sq_mul_transmission_le`,
  `sum_sq_mul_transmission_ge_third_of_spectralRadius_ge`.
- **Unconditional `Θ(√n)` closure**: `IsExtremalNormDistLap.diam_le_sqrt_card`,
  `IsExtremalNormDistLap.normDistLapSpectralRadius_le_two_sub_div_sqrt_card`,
  `two_sub_maxNormDistLapSpectralRadius_isTheta`,
  `isTheta_sqrt_diam_of_isExtremalNormDistLap`.
-/

public section

namespace Papers.arxiv_2302_11459

open Filter SimpleGraph

open scoped Matrix InnerProductSpace Topology

/-! ### Harmonic Transmission Balance and Unconditional `Θ(√n)` Extremal Closure -/

section SpectralBalance

variable {V : Type*} [Fintype V]

/-- For a connected graph on a nontrivial vertex set and any nonzero vector `y`, the
`T`-weighted quadratic form `∑ v, y_v^2 Tr_G(v)` is strictly positive. -/
theorem Connected.sum_sq_mul_transmission_pos [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {y : V → ℝ} (hy : y ≠ 0) :
    0 < ∑ v : V, y v ^ 2 * (G.transmission v : ℝ) := by
  obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hy
  exact lt_of_lt_of_le (mul_pos (sq_pos_iff.mpr hv₀)
      (Nat.cast_pos.mpr (hG.transmission_pos v₀))) <|
    Finset.single_le_sum (f := fun v ↦ y v ^ 2 * (G.transmission v : ℝ))
      (fun _ _ ↦ by positivity) (Finset.mem_univ v₀)

/-- Subset `T`-weighted quadratic upper bound
`∑_{u ∈ S} y_u^2 Tr_G(u) ≤ |V| diam(G) ∑_{u ∈ S} y_u^2` for every connected graph `G`. -/
theorem Connected.sum_sq_mul_transmission_le_card_mul_diam {G : SimpleGraph V}
    (hG : G.Connected) (S : Finset V) (y : V → ℝ) :
    ∑ u ∈ S, y u ^ 2 * (G.transmission u : ℝ) ≤
      (Fintype.card V : ℝ) * (G.diam : ℝ) * ∑ u ∈ S, y u ^ 2 := by
  calc ∑ u ∈ S, y u ^ 2 * (G.transmission u : ℝ)
      ≤ ∑ u ∈ S, y u ^ 2 * ((Fintype.card V : ℝ) * (G.diam : ℝ)) :=
        Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left
          (by exact_mod_cast hG.transmission_le_card_mul_diam u) (sq_nonneg _)
    _ = (Fintype.card V : ℝ) * (G.diam : ℝ) * ∑ u ∈ S, y u ^ 2 := by
        rw [← Finset.sum_mul, mul_comm]

/-- For a harmonic eigenvector `y ≠ 0` of `∂_n^L(G)`, `obj0 G y = 2 - ∂_n^L(G)`. -/
theorem Connected.obj0_eq_two_sub_spectralRadius [Nontrivial V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {y : V → ℝ} (hy : y ≠ 0)
    (heig : G.normDistLapMatrix *ᵥ (G.sqrtTransmissionMatrix *ᵥ y) =
      G.normDistLapSpectralRadius • (G.sqrtTransmissionMatrix *ᵥ y)) :
    obj0 G y = 2 - G.normDistLapSpectralRadius := by
  rw [obj0_def]
  exact (spectralRadius_eq_two_sub_dualRayleigh_of_harmonicEigenvector hG hy heig) ▸ by ring

/-- Eigenvalue equation `(T - D) y = ∂_n^L(G) T y` implies the row-weighted quadratic bound
`(∂_n^L(G) - 1) ∑_{u ∈ P} y_u^2 Tr_G(u) ≤ 2⁻¹ ∑_{v ∈ V} y_v^2 Tr_G(v)` whenever `(P, N)` is a sign
partition compatible with `y`. -/
theorem spectralRadius_sub_one_mul_sum_sq_mul_transmission_le [DecidableEq V] (G : SimpleGraph V)
    {P N : Finset V} (hPN : IsSignPartition P N) {y : V → ℝ} (hfeas : IsSignFeasible P N y)
    (heig : G.normDistLapMatrix *ᵥ (G.sqrtTransmissionMatrix *ᵥ y) =
      G.normDistLapSpectralRadius • (G.sqrtTransmissionMatrix *ᵥ y)) :
    (G.normDistLapSpectralRadius - 1) * ∑ u ∈ P, y u ^ 2 * (G.transmission u : ℝ) ≤
      2⁻¹ * ∑ v : V, y v ^ 2 * (G.transmission v : ℝ) := by
  have hT_eq : G.distLapMatrix ℝ *ᵥ y =
      G.normDistLapSpectralRadius • (G.transmissionMatrix ℝ *ᵥ y) := by
    have hfac := G.sqrtTransmission_mul_normDistLap_mul_sqrtTransmission_eq_distLap
    have hsq : G.sqrtTransmissionMatrix * G.sqrtTransmissionMatrix =
        G.transmissionMatrix ℝ := by
      rw [sqrtTransmissionMatrix_def, transmissionMatrix_def, Matrix.diagonal_mul_diagonal]
      congr 1; funext v; exact Real.mul_self_sqrt (Nat.cast_nonneg _)
    calc G.distLapMatrix ℝ *ᵥ y
        = (G.sqrtTransmissionMatrix * G.normDistLapMatrix * G.sqrtTransmissionMatrix) *ᵥ y := by
          rw [hfac]
      _ = G.sqrtTransmissionMatrix *ᵥ
            (G.normDistLapMatrix *ᵥ (G.sqrtTransmissionMatrix *ᵥ y)) := by
          simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = G.normDistLapSpectralRadius •
            ((G.sqrtTransmissionMatrix * G.sqrtTransmissionMatrix) *ᵥ y) := by
          rw [heig, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
      _ = G.normDistLapSpectralRadius • (G.transmissionMatrix ℝ *ᵥ y) := by
          rw [hsq]
  have hrow : ∀ u : V,
      ∑ v : V, (G.dist u v : ℝ) * y v =
        (1 - G.normDistLapSpectralRadius) * (G.transmission u : ℝ) * y u := by
    intro u
    have hcoord := congrFun hT_eq u
    have hlhs : (G.distLapMatrix ℝ *ᵥ y) u =
        (G.transmission u : ℝ) * y u - ∑ v : V, (G.dist u v : ℝ) * y v := by
      rw [Matrix.mulVec, dotProduct]
      calc ∑ v : V, G.distLapMatrix ℝ u v * y v
          = ∑ v : V, ((if u = v then (G.transmission u : ℝ) else 0) - (G.dist u v : ℝ)) * y v := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            by_cases huv : u = v
            · subst huv; simp [distLapMatrix_apply_self]
            · simp [huv, distLapMatrix_apply_of_ne]
        _ = (∑ v : V, (if u = v then (G.transmission u : ℝ) * y v else 0)) -
              ∑ v : V, (G.dist u v : ℝ) * y v := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> ring
        _ = (G.transmission u : ℝ) * y u - ∑ v : V, (G.dist u v : ℝ) * y v := by
            simp [Finset.sum_ite_eq, Finset.mem_univ]
    have hrhs : (G.normDistLapSpectralRadius • (G.transmissionMatrix ℝ *ᵥ y)) u =
        G.normDistLapSpectralRadius * ((G.transmission u : ℝ) * y u) := by
      rw [Pi.smul_apply, smul_eq_mul, transmissionMatrix_def, Matrix.mulVec_diagonal]
    rw [hlhs, hrhs] at hcoord
    linarith
  have hident :
      (G.normDistLapSpectralRadius - 1) * ∑ u ∈ P, y u ^ 2 * (G.transmission u : ℝ) =
        ∑ u ∈ P, ∑ v ∈ N, (G.dist u v : ℝ) * (y u * (-y v)) -
          ∑ u ∈ P, ∑ v ∈ P, (G.dist u v : ℝ) * (y u * y v) := by
    have h1 : (G.normDistLapSpectralRadius - 1) * ∑ u ∈ P, y u ^ 2 * (G.transmission u : ℝ) =
        - ∑ u ∈ P, y u * ((1 - G.normDistLapSpectralRadius) * (G.transmission u : ℝ) * y u) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ by ring
    rw [h1]
    simp_rw [← hrow, Finset.mul_sum]
    have hsplit : ∑ u ∈ P, ∑ v : V, y u * ((G.dist u v : ℝ) * y v) =
        ∑ u ∈ P, ∑ v ∈ P, (G.dist u v : ℝ) * (y u * y v) +
          ∑ u ∈ P, ∑ v ∈ N, (G.dist u v : ℝ) * (y u * y v) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← hPN.sum_add_sum (fun v ↦ y u * ((G.dist u v : ℝ) * y v))]
      refine congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun v _ ↦ by ring) (Finset.sum_congr rfl fun v _ ↦ by ring)
    rw [hsplit]
    have hneg : -∑ u ∈ P, ∑ v ∈ N, (G.dist u v : ℝ) * (y u * y v) =
        ∑ u ∈ P, ∑ v ∈ N, (G.dist u v : ℝ) * (y u * (-y v)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun v _ ↦ by ring
    linarith
  have hPP_nonneg : 0 ≤ ∑ u ∈ P, ∑ v ∈ P, (G.dist u v : ℝ) * (y u * y v) :=
    Finset.sum_nonneg fun u hu ↦ Finset.sum_nonneg fun v hv ↦
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hfeas.2.1 u hu) (hfeas.2.1 v hv))
  have hPN_le : ∑ u ∈ P, ∑ v ∈ N, (G.dist u v : ℝ) * (y u * (-y v)) ≤
      2⁻¹ * ∑ v : V, y v ^ 2 * (G.transmission v : ℝ) := by
    have hterm : ∀ u ∈ P, ∀ v ∈ N,
        (G.dist u v : ℝ) * (y u * (-y v)) ≤
          2⁻¹ * ((G.dist u v : ℝ) * y u ^ 2 + (G.dist u v : ℝ) * y v ^ 2) := fun u _ v _ ↦ by
      have hd : (0 : ℝ) ≤ G.dist u v := Nat.cast_nonneg _
      nlinarith [sq_nonneg (y u + y v)]
    have hbound : ∑ u ∈ P, ∑ v ∈ N, (G.dist u v : ℝ) * (y u * (-y v)) ≤
        2⁻¹ * (∑ u ∈ P, ∑ v ∈ N, (G.dist u v : ℝ) * y u ^ 2 +
          ∑ u ∈ P, ∑ v ∈ N, (G.dist u v : ℝ) * y v ^ 2) := by
      calc ∑ u ∈ P, ∑ v ∈ N, (G.dist u v : ℝ) * (y u * (-y v))
          ≤ ∑ u ∈ P, ∑ v ∈ N,
              2⁻¹ * ((G.dist u v : ℝ) * y u ^ 2 + (G.dist u v : ℝ) * y v ^ 2) :=
            Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun v hv ↦ hterm u hu v hv
        _ = 2⁻¹ * (∑ u ∈ P, ∑ v ∈ N, (G.dist u v : ℝ) * y u ^ 2 +
              ∑ u ∈ P, ∑ v ∈ N, (G.dist u v : ℝ) * y v ^ 2) := by
            simp only [← Finset.mul_sum, Finset.sum_add_distrib]
    have hP_part : ∑ u ∈ P, ∑ v ∈ N, (G.dist u v : ℝ) * y u ^ 2 ≤
        ∑ u ∈ P, y u ^ 2 * (G.transmission u : ℝ) := by
      refine Finset.sum_le_sum fun u _ ↦ ?_
      rw [← Finset.sum_mul, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      rw [G.transmission_def, Nat.cast_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ N)
        fun _ _ _ ↦ Nat.cast_nonneg _
    have hN_part : ∑ u ∈ P, ∑ v ∈ N, (G.dist u v : ℝ) * y v ^ 2 ≤
        ∑ v ∈ N, y v ^ 2 * (G.transmission v : ℝ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun v _ ↦ ?_
      rw [← Finset.sum_mul, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      rw [G.transmission_def, Nat.cast_sum]
      calc ∑ u ∈ P, (G.dist u v : ℝ) = ∑ u ∈ P, (G.dist v u : ℝ) :=
            Finset.sum_congr rfl fun u _ ↦ by rw [G.dist_comm]
        _ ≤ ∑ u : V, (G.dist v u : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ P)
              fun _ _ _ ↦ Nat.cast_nonneg _
    have htot := hPN.sum_add_sum (fun v ↦ y v ^ 2 * (G.transmission v : ℝ))
    linarith
  linarith

/-- Whenever `7 / 4 ≤ ∂_n^L(G)`, every sign-compatible harmonic eigenvector `y` has balanced
`T`-weighted mass: `3⁻¹ * ∑ v, y_v^2 Tr_G(v) ≤ ∑_{u ∈ P} y_u^2 Tr_G(u)` and similarly on `N`. -/
theorem sum_sq_mul_transmission_ge_third_of_spectralRadius_ge [DecidableEq V] (G : SimpleGraph V)
    {P N : Finset V} (hPN : IsSignPartition P N) {y : V → ℝ} (hfeas : IsSignFeasible P N y)
    (heig : G.normDistLapMatrix *ᵥ (G.sqrtTransmissionMatrix *ᵥ y) =
      G.normDistLapSpectralRadius • (G.sqrtTransmissionMatrix *ᵥ y))
    (hrho : 7 / 4 ≤ G.normDistLapSpectralRadius) :
    3⁻¹ * ∑ v : V, y v ^ 2 * (G.transmission v : ℝ) ≤ ∑ u ∈ P, y u ^ 2 * (G.transmission u : ℝ) ∧
      3⁻¹ * ∑ v : V, y v ^ 2 * (G.transmission v : ℝ) ≤
        ∑ u ∈ N, y u ^ 2 * (G.transmission u : ℝ) := by
  let A : ℝ := ∑ u ∈ P, y u ^ 2 * (G.transmission u : ℝ)
  let B : ℝ := ∑ u ∈ N, y u ^ 2 * (G.transmission u : ℝ)
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hAB : A + B = ∑ v : V, y v ^ 2 * (G.transmission v : ℝ) :=
    hPN.sum_add_sum fun v ↦ y v ^ 2 * (G.transmission v : ℝ)
  have hle_P := spectralRadius_sub_one_mul_sum_sq_mul_transmission_le G hPN hfeas heig
  have heig_neg : G.normDistLapMatrix *ᵥ (G.sqrtTransmissionMatrix *ᵥ (-y)) =
      G.normDistLapSpectralRadius • (G.sqrtTransmissionMatrix *ᵥ (-y)) := by
    rw [Matrix.mulVec_neg, Matrix.mulVec_neg, smul_neg, heig]
  have hle_N := spectralRadius_sub_one_mul_sum_sq_mul_transmission_le G hPN.symm hfeas.neg_swap
    heig_neg
  have hB_eq : ∑ u ∈ N, (-y) u ^ 2 * (G.transmission u : ℝ) = B :=
    Finset.sum_congr rfl fun u _ ↦ by simp
  have htot_eq : ∑ v : V, (-y) v ^ 2 * (G.transmission v : ℝ) = A + B := by
    calc ∑ v : V, (-y) v ^ 2 * (G.transmission v : ℝ)
        = ∑ v : V, y v ^ 2 * (G.transmission v : ℝ) := Finset.sum_congr rfl fun v _ ↦ by simp
      _ = A + B := hAB.symm
  rw [hB_eq, htot_eq] at hle_N
  have h34A : 3 / 4 * A ≤ 2⁻¹ * (A + B) := by
    have hmul : (3 / 4 : ℝ) * A ≤ (G.normDistLapSpectralRadius - 1) * A :=
      mul_le_mul_of_nonneg_right (by linarith) hA_nn
    linarith
  have h34B : 3 / 4 * B ≤ 2⁻¹ * (A + B) := by
    have hmul : (3 / 4 : ℝ) * B ≤ (G.normDistLapSpectralRadius - 1) * B :=
      mul_le_mul_of_nonneg_right (by linarith) hB_nn
    linarith
  refine ⟨?_, ?_⟩ <;> linarith

private lemma diam_gap_branch [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    {S S' : Finset V} {y₀ : V → ℝ}
    (hden_pos : 0 < ∑ v : V, y₀ v ^ 2 * (G.transmission v : ℝ))
    (hS'_ge2 : 2 ≤ S'.card) (hS'_half : G.diam ≤ 2 * S'.card)
    (hS_ge : 3⁻¹ * ∑ v : V, y₀ v ^ 2 * (G.transmission v : ℝ) ≤
      ∑ u ∈ S, y₀ u ^ 2 * (G.transmission u : ℝ))
    (hobj_num : (if S'.card = 1 then (0 : ℝ) else (S'.card : ℝ) ^ 2 / 8) *
        (∑ u ∈ S, y₀ u ^ 2) / ∑ v : V, y₀ v ^ 2 * (G.transmission v : ℝ) ≤
      2 - G.normDistLapSpectralRadius) :
    (G.diam : ℝ) / (96 * (Fintype.card V : ℝ)) ≤ 2 - G.normDistLapSpectralRadius := by
  have hS'_ne : S'.card ≠ 1 := by omega
  have hS'_r : (G.diam : ℝ) / 2 ≤ S'.card := by
    have hcast : (G.diam : ℝ) ≤ 2 * (S'.card : ℝ) := by exact_mod_cast hS'_half
    linarith
  have htr_S := Connected.sum_sq_mul_transmission_le_card_mul_diam hG S y₀
  have hquot : (G.diam : ℝ) ^ 2 / 32 * ∑ u ∈ S, y₀ u ^ 2 ≤
      (S'.card : ℝ) ^ 2 / 8 * ∑ u ∈ S, y₀ u ^ 2 := by
    have hsq : (G.diam : ℝ) ^ 2 / 4 ≤ (S'.card : ℝ) ^ 2 := by nlinarith
    have hys : 0 ≤ ∑ u ∈ S, y₀ u ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    nlinarith
  have hstep : (G.diam : ℝ) / (96 * (Fintype.card V : ℝ)) ≤
      ((S'.card : ℝ) ^ 2 / 8 * ∑ u ∈ S, y₀ u ^ 2) /
        ∑ v : V, y₀ v ^ 2 * (G.transmission v : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hden_pos]
    nlinarith
  simp only [hS'_ne, ↓reduceIte] at hobj_num
  exact hstep.trans hobj_num

/-- Unconditional diameter upper bound for all extremal graphs on `|V| ≥ 2` vertices:
`diam(G) ≤ 1536 √|V|`. -/
theorem IsExtremalNormDistLap.diam_le_sqrt_card {G : SimpleGraph V}
    (hG : G.IsExtremalNormDistLap) (hcard : 2 ≤ Fintype.card V) :
    (G.diam : ℝ) ≤ 1536 * Real.sqrt (Fintype.card V) := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hcard
  have hsq_pos : 0 < Real.sqrt (Fintype.card V) :=
    Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < Fintype.card V))
  rcases le_or_gt (Fintype.card V) 4096 with hsmall | hlarge
  · have hn_le : (Fintype.card V : ℝ) ≤ 64 * Real.sqrt (Fintype.card V) := by
      have hsq : Real.sqrt (Fintype.card V) ≤ 64 :=
        Real.sqrt_le_iff.mpr ⟨by norm_num, by exact_mod_cast hsmall⟩
      nlinarith [Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ Fintype.card V)]
    have hdiam_le : (G.diam : ℝ) ≤ Fintype.card V :=
      by exact_mod_cast hG.1.diam_le_card_sub_one.trans (Nat.sub_le _ _)
    linarith
  · have hsqrt_gt : 64 < Real.sqrt (Fintype.card V) := by
      rw [Real.lt_sqrt (by norm_num)]; exact_mod_cast hlarge
    have hlo : 2 - 16 / Real.sqrt (Fintype.card V) ≤ G.normDistLapSpectralRadius := by
      rw [hG.2]; exact two_sub_maxNormDistLapSpectralRadius_le hcard
    have hrho_ge : 7 / 4 ≤ G.normDistLapSpectralRadius := by
      have h16 : 16 / Real.sqrt (Fintype.card V) < 1 / 4 := by
        rw [div_lt_div_iff₀ hsq_pos (by norm_num)]; linarith
      linarith
    rcases lt_or_ge G.diam 3 with hdiam_lt | hdiam_ge
    · have hdiam_le2 : (G.diam : ℝ) ≤ 2 := by exact_mod_cast (by omega : G.diam ≤ 2)
      linarith
    · obtain ⟨y₀, hy₀_ne, heig, _, _⟩ :=
        Connected.exists_harmonicEigenvector_normDistLapSpectralRadius hG.1
      obtain ⟨P', N', hgeom⟩ :=
        Connected.exists_geodesicSignPartition hG.1 (isSignPartition_posSignSet_negSignSet y₀)
      let P := posSignSet y₀
      let N := negSignSet y₀
      have hfeas : IsSignFeasible P N y₀ := isSignFeasible_posSignSet_negSignSet hy₀_ne
      obtain ⟨hA_ge, hB_ge⟩ :=
        sum_sq_mul_transmission_ge_third_of_spectralRadius_ge G hgeom.1 hfeas heig hrho_ge
      have hobj0_eq := Connected.obj0_eq_two_sub_spectralRadius hG.1 hy₀_ne heig
      have hobj3_le : obj3Guarded G P N P' N' y₀ ≤ 2 - G.normDistLapSpectralRadius :=
        (Connected.obj3Guarded_le_obj2 hG.1 hgeom hfeas).trans
          ((obj2_le_obj0 G hgeom.1 y₀).trans_eq hobj0_eq)
      have hsum_card : P'.card + N'.card = G.diam + 1 := hgeom.card_add_card
      have hden_pos := Connected.sum_sq_mul_transmission_pos hG.1 hy₀_ne
      have hdiam_gap : (G.diam : ℝ) / (96 * (Fintype.card V : ℝ)) ≤
          2 - G.normDistLapSpectralRadius := by
        rcases le_or_gt N'.card P'.card with hNP | hPN_lt
        · have hP'_ge2 : 2 ≤ P'.card := by omega
          have hP'_half : G.diam ≤ 2 * P'.card := by omega
          refine diam_gap_branch hG.1 hden_pos hP'_ge2 hP'_half hA_ge ?_
          rw [obj3Guarded_def] at hobj3_le
          have hN_nn : 0 ≤ ∑ u ∈ N,
              (if N'.card = 1 then (0 : ℝ) else (N'.card : ℝ) ^ 2 / 8) * y₀ u ^ 2 :=
            Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
          have hP_eq : ∑ u ∈ P,
              (if P'.card = 1 then (0 : ℝ) else (P'.card : ℝ) ^ 2 / 8) * y₀ u ^ 2 =
              (if P'.card = 1 then (0 : ℝ) else (P'.card : ℝ) ^ 2 / 8) * ∑ u ∈ P, y₀ u ^ 2 := by
            rw [← Finset.mul_sum]
          refine (div_le_div_of_nonneg_right ?_ hden_pos.le).trans hobj3_le
          linarith
        · have hN'_ge2 : 2 ≤ N'.card := by omega
          have hN'_half : G.diam ≤ 2 * N'.card := by omega
          refine diam_gap_branch hG.1 hden_pos hN'_ge2 hN'_half hB_ge ?_
          rw [obj3Guarded_def] at hobj3_le
          have hP_nn : 0 ≤ ∑ u ∈ P,
              (if P'.card = 1 then (0 : ℝ) else (P'.card : ℝ) ^ 2 / 8) * y₀ u ^ 2 :=
            Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
          have hN_eq : ∑ u ∈ N,
              (if N'.card = 1 then (0 : ℝ) else (N'.card : ℝ) ^ 2 / 8) * y₀ u ^ 2 =
              (if N'.card = 1 then (0 : ℝ) else (N'.card : ℝ) ^ 2 / 8) * ∑ u ∈ N, y₀ u ^ 2 := by
            rw [← Finset.mul_sum]
          refine (div_le_div_of_nonneg_right ?_ hden_pos.le).trans hobj3_le
          linarith
      have hcomb : (G.diam : ℝ) / (96 * (Fintype.card V : ℝ)) ≤
          16 / Real.sqrt (Fintype.card V) := by linarith
      rw [div_le_div_iff₀ (by positivity) hsq_pos] at hcomb
      have hsq_sq : Real.sqrt (Fintype.card V) * Real.sqrt (Fintype.card V) = Fintype.card V :=
        Real.mul_self_sqrt (by positivity)
      nlinarith

/-- Unconditional spectral upper bound for all extremal graphs on `|V| ≥ 3` vertices:
`∂_n^L(G) ≤ 2 - 1 / (4608 √|V|)`. -/
theorem IsExtremalNormDistLap.normDistLapSpectralRadius_le_two_sub_div_sqrt_card
    {G : SimpleGraph V} (hG : G.IsExtremalNormDistLap) (hcard : 3 ≤ Fintype.card V) :
    G.normDistLapSpectralRadius ≤ 2 - 1 / (4608 * Real.sqrt (Fintype.card V)) := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hdiam_pos : (0 : ℝ) < G.diam := Nat.cast_pos.mpr hG.1.diam_pos
  have hdiam_le := IsExtremalNormDistLap.diam_le_sqrt_card hG (by omega)
  have hinv : 1 / (4608 * Real.sqrt (Fintype.card V)) ≤ 1 / (3 * (G.diam : ℝ)) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  linarith [IsExtremalNormDistLap.normDistLapSpectralRadius_le_two_sub_div_diam hG hcard]

/-- Unconditional two-sided asymptotic order for the extremal spectral gap:
`2 - maxNormDistLapSpectralRadius n = Θ(1 / √n)`. -/
theorem two_sub_maxNormDistLapSpectralRadius_isTheta :
    (fun n : ℕ ↦ 2 - maxNormDistLapSpectralRadius n) =Θ[atTop]
      (fun n : ℕ ↦ (1 : ℝ) / Real.sqrt n) := by
  refine ⟨two_sub_maxNormDistLapSpectralRadius_isBigO, ?_⟩
  change (fun n : ℕ ↦ 2 - maxNormDistLapSpectralRadius n) =Ω[atTop]
    (fun n : ℕ ↦ (1 : ℝ) / Real.sqrt n)
  rw [isBigOmega_iff_pos]
  refine ⟨1 / 4608, by norm_num, (eventually_ge_atTop 3).mono fun n hn ↦ ?_⟩
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  obtain ⟨G, hG⟩ := exists_isExtremalNormDistLap (Fin n)
  have hup := IsExtremalNormDistLap.normDistLapSpectralRadius_le_two_sub_div_sqrt_card hG
    (by simpa using hn)
  rw [hG.2, Fintype.card_fin] at hup
  have h1 : 0 ≤ 2 - maxNormDistLapSpectralRadius n :=
    sub_nonneg.mpr (maxNormDistLapSpectralRadius_le_two n)
  have h2 : (0 : ℝ) ≤ 1 / Real.sqrt n := by positivity
  rw [Real.norm_of_nonneg h1, Real.norm_of_nonneg h2]
  linarith [show (1 / 4608 : ℝ) * (1 / Real.sqrt n) = 1 / (4608 * Real.sqrt n) by ring]

/-- Unconditional two-sided diameter asymptotics: any eventually extremal family satisfies
`diam(G n) = Θ(√n)`. -/
theorem isTheta_sqrt_diam_of_isExtremalNormDistLap (G : ∀ n : ℕ, SimpleGraph (Fin n))
    (hG : ∀ᶠ n in atTop, (G n).IsExtremalNormDistLap) :
    (fun n : ℕ ↦ ((G n).diam : ℝ)) =Θ[atTop] (fun n : ℕ ↦ Real.sqrt n) := by
  refine ⟨Asymptotics.IsBigO.of_bound 1536
      ((hG.and (eventually_ge_atTop 2)).mono fun n ⟨hGn, hn⟩ ↦ ?_),
    isBigOmega_sqrt_diam_of_isExtremalNormDistLap G hG⟩
  have hle := IsExtremalNormDistLap.diam_le_sqrt_card hGn (by simp [hn])
  simp only [Fintype.card_fin] at hle
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact hle

end SpectralBalance

end Papers.arxiv_2302_11459
