/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
Title: Interlacing Properties of Eigenvalues of Laplacian and Net-Laplacian Matrix of Signed
Graphs
Authors: Satyam Guragain, Ravi Srivastava
Source: arXiv:2310.11907 (2023-10-18), https://arxiv.org/abs/2310.11907
Copyright: Copyright (c) 2023 Satyam Guragain, Ravi Srivastava
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2310_11907.Basic

/-!
# Normalized Net-Laplacian Spectrum and Edge-Deletion Interlacing of Signed Graphs

This module formalizes Section 4 (`\label{sec4}`, lines 405–465) of Guragain and Srivastava
(`arXiv:2310.11907`, `main.tex`), covering the normalized
net-Laplacian quadratic form, the `[-2, 2]` spectral enclosure and equality characterization, and
edge-deletion interlacing (with counterexamples to the unshifted lower bounds in Theorems 4.1 and
sharp Cauchy-interlacing repair). Vertex-contraction interlacing (Subsection 4.1, Theorem 4.3) is
formalized in `Papers.arxiv_2310_11907.NormalizedNetLaplacianContraction`.

## Main declarations

- **Quadratic form and `[-2, 2]` enclosure (`Papers.arxiv_2310_11907.SignedSimpleGraph`)**:
  `SignedSimpleGraph.dotProduct_sqrtDegMatrix_mulVec`,
  `SignedSimpleGraph.dotProduct_normNetLapMatrix_mulVec_sqrtDeg_eq_sum`,
  `SignedSimpleGraph.dotProduct_normNetLapMatrix_mulVec_bounds`,
  `SignedSimpleGraph.normNetLaplacian_eigenvaluesInc_bounds`,
  `SignedSimpleGraph.normNetLaplacian_eigenvaluesInc_last_eq_two`,
  `SignedSimpleGraph.normNetLaplacian_eigenvaluesInc_zero_eq_neg_two`,
  `SignedSimpleGraph.exists_normNetLaplacian_eigenvalue_two`,
  `SignedSimpleGraph.exists_normNetLaplacian_eigenvalue_neg_two`.
- **Edge-deletion interlacing, counterexamples, and sharp repair**:
  `SignedSimpleGraph.normNetLaplacian_interlacing_deleteEdge`,
  `SignedSimpleGraph.normNetLaplacian_interlacing_deleteEdge_neg_upper`,
  `SignedSimpleGraph.exists_normNetLaplacian_deleteEdge_neg_left_counterexample`,
  `SignedSimpleGraph.exists_normNetLaplacian_deleteEdge_pos_left_counterexample`.

## Source correspondence

Corresponds to Section 4 (`\label{sec4}`, lines 405–465) of `arXiv:2310.11907`
(`main.tex`):
- Quadratic form and `[-2, 2]` spectral enclosure with sharpness (lines 407–441):
  `dotProduct_sqrtDegMatrix_mulVec`, `dotProduct_normNetLapMatrix_mulVec_sqrtDeg_eq_sum`,
  `dotProduct_normNetLapMatrix_mulVec_bounds`, `normNetLaplacian_eigenvaluesInc_bounds`,
  `normNetLaplacian_eigenvaluesInc_last_eq_two`,
  `normNetLaplacian_eigenvaluesInc_zero_eq_neg_two`,
  `exists_normNetLaplacian_eigenvalue_two`, `exists_normNetLaplacian_eigenvalue_neg_two`.
- Theorem 4.1 (lines 442–453): `normNetLaplacian_interlacing_deleteEdge_neg_upper`,
  `exists_normNetLaplacian_deleteEdge_neg_left_counterexample`, and
  `normNetLaplacian_interlacing_deleteEdge`.
- Theorem 4.2 (lines 454–465): `exists_normNetLaplacian_deleteEdge_pos_left_counterexample` and
  `normNetLaplacian_interlacing_deleteEdge`.

## Formalization Notes

In `main.tex` (`arXiv:2310.11907`):
1. Theorem 4.1 (lines 442–445) claims `α_p ≤ β_p ≤ α_{p+2}` when deleting a negative edge `e = uv`
   from a signed graph without isolated vertices. The lower bound `α_p ≤ β_p` fails on `K₃⁻`
   (`exists_normNetLaplacian_deleteEdge_neg_left_counterexample`, where
   `α_0 = -3/2 > -2 = β_0`); the sharp two-sided bound is `α_{p-2} ≤ β_p ≤ α_{p+2}`
   (`normNetLaplacian_interlacing_deleteEdge`).
2. Theorem 4.2 (lines 454–457) claims `α_{p-1} ≤ β_p ≤ α_{p+1}` when deleting a positive edge
   `e = uv` from a signed graph without isolated vertices. The lower bound `α_{p-1} ≤ β_p` fails on
   a `5`-vertex signed graph without isolated vertices
   (`exists_normNetLaplacian_deleteEdge_pos_left_counterexample`, where
   `α_2 ≥ -1/2 > -3/5 ≥ β_3`); the sharp two-sided bound is `α_{p-2} ≤ β_p ≤ α_{p+2}`
   (`normNetLaplacian_interlacing_deleteEdge`).
-/

@[expose] public section

namespace Papers.arxiv_2310_11907

open Finset Matrix SimpleGraph

namespace SignedSimpleGraph

private lemma dotProduct_self_pos {n : Type*} [Fintype n] {x : n → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have hnonneg : ∀ j ∈ (Finset.univ : Finset n), 0 ≤ x j * x j := fun j _ ↦ mul_self_nonneg (x j)
  exact Finset.sum_pos' hnonneg ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

/-! ### 1. Normalized Net-Laplacian Quadratic Form and `[-2, 2]` Spectral Enclosure -/

section QuadraticFormAndBounds

variable {V : Type*} [Fintype V] [DecidableEq V] (Γ : SignedSimpleGraph V)
  [DecidableRel Γ.graph.Adj]

/-- Euclidean norm-squared under degree square-root scaling:
`(D^{1/2} x) ⬝ᵥ (D^{1/2} x) = ∑ u, d_u x_u^2`. -/
theorem dotProduct_sqrtDegMatrix_mulVec (x : V → ℝ) :
    (Γ.graph.sqrtDegMatrix *ᵥ x) ⬝ᵥ (Γ.graph.sqrtDegMatrix *ᵥ x) =
      ∑ u : V, (Γ.graph.degree u : ℝ) * x u ^ 2 := by
  simp only [dotProduct, sqrtDegMatrix_def, mulVec_diagonal]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hsq : Real.sqrt (Γ.graph.degree u : ℝ) * Real.sqrt (Γ.graph.degree u : ℝ) =
      (Γ.graph.degree u : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
  calc (Real.sqrt (Γ.graph.degree u : ℝ) * x u) * (Real.sqrt (Γ.graph.degree u : ℝ) * x u)
      = (Real.sqrt (Γ.graph.degree u : ℝ) * Real.sqrt (Γ.graph.degree u : ℝ)) * x u ^ 2 := by ring
    _ = (Γ.graph.degree u : ℝ) * x u ^ 2 := by rw [hsq]

/-- Explicit sum expansion of the normalized net-Laplacian quadratic form under `y = D^{1/2} x`:
`(D^{1/2} x) ⬝ᵥ N̄(Γ) *ᵥ (D^{1/2} x) = (1/2) ∑_{u ~ v} (x_u - σ(uv) x_v)^2 - 2 ∑_u d_u^- x_u^2`. -/
theorem dotProduct_normNetLapMatrix_mulVec_sqrtDeg_eq_sum (x : V → ℝ) :
    (Γ.graph.sqrtDegMatrix *ᵥ x) ⬝ᵥ Γ.normNetLapMatrix *ᵥ (Γ.graph.sqrtDegMatrix *ᵥ x) =
      2⁻¹ * ∑ u : V, ∑ v : V,
        (if Γ.graph.Adj u v then (x u - Sign.toReal (Γ.sign s(u, v)) * x v) ^ 2 else 0) -
        2 * ∑ u : V, (Γ.negDegree u : ℝ) * x u ^ 2 := by
  rw [Γ.dotProduct_normNetLapMatrix_mulVec_sqrtDeg x,
    Γ.dotProduct_netLapMatrix_mulVec_eq_lap_sub x,
    Γ.dotProduct_lapMatrix_mulVec_eq_half_sum x]

private lemma degree_mul_invSqrtDeg_sq_le (u : V) (y : V → ℝ) :
    (Γ.graph.degree u : ℝ) * ((Γ.graph.invSqrtDegMatrix *ᵥ y) u) ^ 2 ≤ y u ^ 2 := by
  rw [invSqrtDegMatrix_def, mulVec_diagonal]
  by_cases hdeg : Γ.graph.degree u = 0
  · simp [hdeg, sq_nonneg]
  · have hpos : (0 : ℝ) < Γ.graph.degree u := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hdeg)
    have hsq : Real.sqrt (Γ.graph.degree u : ℝ) * Real.sqrt (Γ.graph.degree u : ℝ) =
        (Γ.graph.degree u : ℝ) := Real.mul_self_sqrt hpos.le
    have hne : Real.sqrt (Γ.graph.degree u : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have heq : (Γ.graph.degree u : ℝ) * ((Real.sqrt (Γ.graph.degree u : ℝ))⁻¹ * y u) ^ 2 =
        y u ^ 2 := by
      calc (Γ.graph.degree u : ℝ) * ((Real.sqrt (Γ.graph.degree u : ℝ))⁻¹ * y u) ^ 2
          = ((Real.sqrt (Γ.graph.degree u : ℝ) * Real.sqrt (Γ.graph.degree u : ℝ)) *
              ((Real.sqrt (Γ.graph.degree u : ℝ))⁻¹ * (Real.sqrt (Γ.graph.degree u : ℝ))⁻¹)) *
              y u ^ 2 := by rw [hsq]; ring
        _ = y u ^ 2 := by field_simp [hne]
    exact heq.le

omit [DecidableEq V] in
private lemma sum_adj_sq_add_sq_eq (x : V → ℝ) :
    ∑ u : V, ∑ v : V, (if Γ.graph.Adj u v then (x u ^ 2 + x v ^ 2) else 0) =
      2 * ∑ u : V, (Γ.graph.degree u : ℝ) * x u ^ 2 := by
  have h1 : ∀ u : V,
      ∑ v : V, (if Γ.graph.Adj u v then x u ^ 2 else 0) =
        (Γ.graph.degree u : ℝ) * x u ^ 2 := fun u ↦ by
    rw [Γ.graph.degree_eq_sum_if_adj (R := ℝ), Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs <;> ring
  have h2 :
      ∑ u : V, ∑ v : V, (if Γ.graph.Adj u v then x v ^ 2 else 0) =
        ∑ v : V, (Γ.graph.degree v : ℝ) * x v ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Γ.graph.degree_eq_sum_if_adj (R := ℝ), Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [if_congr (Γ.graph.adj_comm u v) rfl rfl]
    split_ifs <;> ring
  have hsplit :
      ∑ u : V, ∑ v : V, (if Γ.graph.Adj u v then (x u ^ 2 + x v ^ 2) else 0) =
        (∑ u : V, ∑ v : V, (if Γ.graph.Adj u v then x u ^ 2 else 0)) +
          (∑ u : V, ∑ v : V, (if Γ.graph.Adj u v then x v ^ 2 else 0)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs <;> ring
  rw [hsplit, h2]
  simp_rw [h1]
  ring

/-- Universal normalized net-Laplacian quadratic-form enclosure:
`-2 (y ⬝ᵥ y) ≤ y ⬝ᵥ N̄(Γ) *ᵥ y ≤ 2 (y ⬝ᵥ y)` for every finite signed simple graph `Γ`, even in
the presence of isolated vertices. -/
theorem dotProduct_normNetLapMatrix_mulVec_bounds (y : V → ℝ) :
    -2 * (y ⬝ᵥ y) ≤ y ⬝ᵥ Γ.normNetLapMatrix *ᵥ y ∧
      y ⬝ᵥ Γ.normNetLapMatrix *ᵥ y ≤ 2 * (y ⬝ᵥ y) := by
  let x : V → ℝ := Γ.graph.invSqrtDegMatrix *ᵥ y
  have hquad : y ⬝ᵥ Γ.normNetLapMatrix *ᵥ y =
      2⁻¹ * ∑ u : V, ∑ v : V,
        (if Γ.graph.Adj u v then (x u - Sign.toReal (Γ.sign s(u, v)) * x v) ^ 2 else 0) -
        2 * ∑ u : V, (Γ.negDegree u : ℝ) * x u ^ 2 := by
    rw [Γ.dotProduct_normNetLapMatrix_mulVec y,
      Γ.dotProduct_netLapMatrix_mulVec_eq_lap_sub x,
      Γ.dotProduct_lapMatrix_mulVec_eq_half_sum x]
  have hdeg_le : ∑ u : V, (Γ.graph.degree u : ℝ) * x u ^ 2 ≤ y ⬝ᵥ y := by
    rw [dotProduct]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    simpa only [sq] using Γ.degree_mul_invSqrtDeg_sq_le u y
  have hneg_le : ∑ u : V, (Γ.negDegree u : ℝ) * x u ^ 2 ≤ y ⬝ᵥ y := by
    refine le_trans (Finset.sum_le_sum fun u _ ↦ ?_) hdeg_le
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact_mod_cast (by linarith [Γ.posDegree_add_negDegree_eq_degree u] :
      Γ.negDegree u ≤ Γ.graph.degree u)
  have hneg_nonneg : 0 ≤ ∑ u : V, (Γ.negDegree u : ℝ) * x u ^ 2 :=
    Finset.sum_nonneg fun u _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hlap_nonneg :
      0 ≤ ∑ u : V, ∑ v : V,
        (if Γ.graph.Adj u v then (x u - Sign.toReal (Γ.sign s(u, v)) * x v) ^ 2 else 0) :=
    Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ by split_ifs <;> positivity
  have hlap_le :
      ∑ u : V, ∑ v : V,
        (if Γ.graph.Adj u v then (x u - Sign.toReal (Γ.sign s(u, v)) * x v) ^ 2 else 0) ≤
      4 * (y ⬝ᵥ y) := by
    calc ∑ u : V, ∑ v : V,
          (if Γ.graph.Adj u v then (x u - Sign.toReal (Γ.sign s(u, v)) * x v) ^ 2 else 0)
        ≤ ∑ u : V, ∑ v : V, (if Γ.graph.Adj u v then 2 * (x u ^ 2 + x v ^ 2) else 0) := by
          refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
          split_ifs
          · have hpos2 : 0 ≤ (x u + Sign.toReal (Γ.sign s(u, v)) * x v) ^ 2 := sq_nonneg _
            have hs : Sign.toReal (Γ.sign s(u, v)) ^ 2 = 1 := Sign.toReal_sq _
            nlinarith
          · exact le_rfl
      _ = 2 * ∑ u : V, ∑ v : V, (if Γ.graph.Adj u v then (x u ^ 2 + x v ^ 2) else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          split_ifs <;> ring
      _ = 4 * ∑ u : V, (Γ.graph.degree u : ℝ) * x u ^ 2 := by
          rw [Γ.sum_adj_sq_add_sq_eq x]; ring
      _ ≤ 4 * (y ⬝ᵥ y) := by linarith
  rw [hquad]
  exact ⟨by linarith, by linarith⟩

/-- Global spectral enclosure for the normalized net-Laplacian: every ascending eigenvalue of
`N̄(Γ)` lies in `[-2, 2]`. -/
theorem normNetLaplacian_eigenvaluesInc_bounds (p : Fin (Fintype.card V)) :
    -2 ≤ Γ.isHermitian_normNetLapMatrix.eigenvaluesInc p ∧
      Γ.isHermitian_normNetLapMatrix.eigenvaluesInc p ≤ 2 :=
  eigenvaluesInc_bounds Γ.isHermitian_normNetLapMatrix
    (fun y ↦ (Γ.dotProduct_normNetLapMatrix_mulVec_bounds y).1)
    (fun y ↦ (Γ.dotProduct_normNetLapMatrix_mulVec_bounds y).2) p

/-- Attainment of the upper spectral bound `2`: if `Γ` has no negative edges (`d_u^- = 0`) and
admits a vector `x` with `D^{1/2} x ≠ 0` satisfying `x_u = -σ(uv) x_v` along every edge `u ~ v`,
then the largest eigenvalue of `N̄(Γ)` equals `2`. -/
theorem normNetLaplacian_eigenvaluesInc_last_eq_two
    (hneg0 : ∀ u : V, Γ.negDegree u = 0) {x : V → ℝ}
    (hanti : ∀ u v : V, Γ.graph.Adj u v → x u = -Sign.toReal (Γ.sign s(u, v)) * x v)
    (hy0 : Γ.graph.sqrtDegMatrix *ᵥ x ≠ 0) :
    have _hne : Nonempty V := (Function.ne_iff.mp hy0).elim fun u _ ↦ ⟨u⟩
    Γ.isHermitian_normNetLapMatrix.eigenvaluesInc
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = 2 := by
  have _hne : Nonempty V := (Function.ne_iff.mp hy0).elim fun u _ ↦ ⟨u⟩
  let last : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hup := (Γ.normNetLaplacian_eigenvaluesInc_bounds last).2
  let y : V → ℝ := Γ.graph.sqrtDegMatrix *ᵥ x
  have hray := Γ.isHermitian_normNetLapMatrix.rayleighQuotient_le_eigenvaluesInc_last (x := y) hy0
  have hquad : y ⬝ᵥ Γ.normNetLapMatrix *ᵥ y = 2 * (y ⬝ᵥ y) := by
    rw [Γ.dotProduct_normNetLapMatrix_mulVec_sqrtDeg_eq_sum x, Γ.dotProduct_sqrtDegMatrix_mulVec x]
    have hneg_sum : ∑ u : V, (Γ.negDegree u : ℝ) * x u ^ 2 = 0 :=
      Finset.sum_eq_zero fun u _ ↦ by simp [hneg0 u]
    have hlap :
        ∑ u : V, ∑ v : V,
          (if Γ.graph.Adj u v then (x u - Sign.toReal (Γ.sign s(u, v)) * x v) ^ 2 else 0) =
        2 * ∑ u : V, ∑ v : V, (if Γ.graph.Adj u v then (x u ^ 2 + x v ^ 2) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      split_ifs with hadj
      · have h1 := hanti u v hadj
        have hs : Sign.toReal (Γ.sign s(u, v)) ^ 2 = 1 := Sign.toReal_sq _
        nlinarith
      · ring
    rw [hneg_sum, hlap, Γ.sum_adj_sq_add_sq_eq x]
    ring
  rw [Matrix.rayleighQuotient_def, hquad,
    mul_div_cancel_right₀ _ (dotProduct_self_pos hy0).ne'] at hray
  exact le_antisymm hup hray

/-- Attainment of the lower spectral bound `-2`: if `Γ` has no positive edges (`d_u^+ = 0`) and
admits a vector `x` with `D^{1/2} x ≠ 0` satisfying `x_u = σ(uv) x_v` along every edge `u ~ v`,
then the smallest eigenvalue of `N̄(Γ)` equals `-2`. -/
theorem normNetLaplacian_eigenvaluesInc_zero_eq_neg_two
    (hpos0 : ∀ u : V, Γ.posDegree u = 0) {x : V → ℝ}
    (hsym : ∀ u v : V, Γ.graph.Adj u v → x u = Sign.toReal (Γ.sign s(u, v)) * x v)
    (hy0 : Γ.graph.sqrtDegMatrix *ᵥ x ≠ 0) :
    have _hne : Nonempty V := (Function.ne_iff.mp hy0).elim fun u _ ↦ ⟨u⟩
    Γ.isHermitian_normNetLapMatrix.eigenvaluesInc ⟨0, Fintype.card_pos⟩ = -2 := by
  have _hne : Nonempty V := (Function.ne_iff.mp hy0).elim fun u _ ↦ ⟨u⟩
  let zeroIdx : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  have hlow := (Γ.normNetLaplacian_eigenvaluesInc_bounds zeroIdx).1
  let y : V → ℝ := Γ.graph.sqrtDegMatrix *ᵥ x
  have hray := Γ.isHermitian_normNetLapMatrix.eigenvaluesInc_zero_le_rayleighQuotient (x := y) hy0
  have hquad : y ⬝ᵥ Γ.normNetLapMatrix *ᵥ y = -2 * (y ⬝ᵥ y) := by
    rw [Γ.dotProduct_normNetLapMatrix_mulVec_sqrtDeg_eq_sum x, Γ.dotProduct_sqrtDegMatrix_mulVec x]
    have hlap0 :
        ∑ u : V, ∑ v : V,
          (if Γ.graph.Adj u v then (x u - Sign.toReal (Γ.sign s(u, v)) * x v) ^ 2 else 0) = 0 :=
      Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ by
        split_ifs with hadj
        · rw [hsym u v hadj, sub_self, zero_pow two_ne_zero]
        · rfl
    have hneg_eq : ∀ u : V, (Γ.negDegree u : ℝ) = (Γ.graph.degree u : ℝ) := fun u ↦ by
      have hsum := Γ.posDegree_add_negDegree_eq_degree u
      rw [hpos0 u, zero_add] at hsum
      exact_mod_cast hsum
    rw [hlap0]
    simp_rw [hneg_eq]
    ring
  rw [Matrix.rayleighQuotient_def, hquad,
    mul_div_cancel_right₀ _ (dotProduct_self_pos hy0).ne'] at hray
  exact le_antisymm hray hlow

end QuadraticFormAndBounds

section SharpnessWitnesses

/-- Sharpness witness for the upper bound `2`: on the positive edge `K₂⁺`, the largest normalized
net-Laplacian eigenvalue equals `2`. -/
theorem exists_normNetLaplacian_eigenvalue_two :
    ∃ (Γ : SignedSimpleGraph (Fin 2)) (_ : DecidableRel Γ.graph.Adj)
      (p : Fin (Fintype.card (Fin 2))),
      Γ.isHermitian_normNetLapMatrix.eigenvaluesInc p = 2 := by
  let Γ : SignedSimpleGraph (Fin 2) := ⟨⊤, fun _ ↦ .pos⟩
  have hneg0 : ∀ u : Fin 2, Γ.negDegree u = 0 := fun u ↦ by
    rw [negDegree_def, ← card_neighborFinset_eq_degree, Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem]
    intro w hw
    have hw' := (Γ.negGraph.mem_neighborFinset u w).mp hw
    simp [negGraph_adj, Γ] at hw'
  let x : Fin 2 → ℝ := ![1, -1]
  have hy0 : Γ.graph.sqrtDegMatrix *ᵥ x ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    have hdeg0 : Γ.graph.degree (0 : Fin 2) = 1 := by
      rw [← card_neighborFinset_eq_degree]
      decide
    simp [sqrtDegMatrix_def, mulVec_diagonal, hdeg0, x] at h0
  refine ⟨Γ, inferInstance, ⟨1, by decide⟩,
    Γ.normNetLaplacian_eigenvaluesInc_last_eq_two hneg0 (fun u v hadj ↦ ?_) hy0⟩
  fin_cases u <;> fin_cases v <;> simp [Γ, x] at hadj ⊢

/-- Sharpness witness for the lower bound `-2`: on the negative edge `K₂⁻`, the smallest normalized
net-Laplacian eigenvalue equals `-2`. -/
theorem exists_normNetLaplacian_eigenvalue_neg_two :
    ∃ (Γ : SignedSimpleGraph (Fin 2)) (_ : DecidableRel Γ.graph.Adj)
      (p : Fin (Fintype.card (Fin 2))),
      Γ.isHermitian_normNetLapMatrix.eigenvaluesInc p = -2 := by
  let Γ : SignedSimpleGraph (Fin 2) := ⟨⊤, fun _ ↦ .neg⟩
  have hpos0 : ∀ u : Fin 2, Γ.posDegree u = 0 := fun u ↦ by
    rw [posDegree_def, ← card_neighborFinset_eq_degree, Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem]
    intro w hw
    have hw' := (Γ.posGraph.mem_neighborFinset u w).mp hw
    simp [posGraph_adj, Γ] at hw'
  let x : Fin 2 → ℝ := ![1, -1]
  have hy0 : Γ.graph.sqrtDegMatrix *ᵥ x ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    have hdeg0 : Γ.graph.degree (0 : Fin 2) = 1 := by
      rw [← card_neighborFinset_eq_degree]
      decide
    simp [sqrtDegMatrix_def, mulVec_diagonal, hdeg0, x] at h0
  refine ⟨Γ, inferInstance, ⟨0, by decide⟩,
    Γ.normNetLaplacian_eigenvaluesInc_zero_eq_neg_two hpos0 (fun u v hadj ↦ ?_) hy0⟩
  fin_cases u <;> fin_cases v <;> simp [Γ, x] at hadj ⊢

end SharpnessWitnesses

/-! ### 2. Edge-Deletion Interlacing, Counterexamples, and Sharp Repair -/

section EdgeDeletion

private lemma card_subtype_ne_and_ne_add_two {V : Type*} [Fintype V] [DecidableEq V]
    {u v : V} (hne : u ≠ v) :
    Fintype.card {w : V // w ≠ u ∧ w ≠ v} + 2 = Fintype.card V := by
  let e : Option (Option {w : V // w ≠ u ∧ w ≠ v}) ≃ V :=
    { toFun := fun o ↦ match o with
        | none => u
        | some none => v
        | some (some w) => w.1
      invFun := fun x ↦
        if hu : x = u then none
        else if hv : x = v then some none
        else some (some ⟨x, ⟨hu, hv⟩⟩)
      left_inv := fun o ↦ by
        rcases o with _ | _ | w
        · simp
        · simp [hne.symm]
        · simp [w.2.1, w.2.2]
      right_inv := fun x ↦ by
        dsimp only
        split_ifs with hu hv
        · simp [hu]
        · simp [hv]
        · rfl }
  have hcard := Fintype.card_congr e
  simp only [Fintype.card_option] at hcard
  omega

private lemma deleteEdge_degree_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SignedSimpleGraph V) [DecidableRel Γ.graph.Adj] {u v w : V}
    (hwu : w ≠ u) (hwv : w ≠ v) :
    (Γ.deleteEdge u v).graph.degree w = Γ.graph.degree w := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  congr 1
  ext x
  simp only [mem_neighborFinset, deleteEdge_adj, and_iff_left_iff_imp]
  intro _ hs
  rcases Sym2.eq_iff.mp hs with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact hwu rfl
  · exact hwv rfl

private lemma deleteEdge_signedDegree_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SignedSimpleGraph V) [DecidableRel Γ.graph.Adj] {u v w : V}
    (hwu : w ≠ u) (hwv : w ≠ v) :
    (Γ.deleteEdge u v).signedDegree w = Γ.signedDegree w := by
  have hpos : (Γ.deleteEdge u v).posDegree w = Γ.posDegree w := by
    rw [posDegree_def, ← card_neighborFinset_eq_degree, posDegree_def,
      ← card_neighborFinset_eq_degree]
    congr 1
    ext x
    simp only [mem_neighborFinset, posGraph_adj, deleteEdge_adj, deleteEdge_sign]
    refine ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, fun hs ↦ ?_⟩, h2⟩⟩
    rcases Sym2.eq_iff.mp hs with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hwu rfl
    · exact hwv rfl
  have hneg : (Γ.deleteEdge u v).negDegree w = Γ.negDegree w := by
    rw [negDegree_def, ← card_neighborFinset_eq_degree, negDegree_def,
      ← card_neighborFinset_eq_degree]
    congr 1
    ext x
    simp only [mem_neighborFinset, negGraph_adj, deleteEdge_adj, deleteEdge_sign]
    refine ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, fun hs ↦ ?_⟩, h2⟩⟩
    rcases Sym2.eq_iff.mp hs with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hwu rfl
    · exact hwv rfl
  simp only [signedDegree_def, hpos, hneg]

private lemma normNetLapMatrix_deleteEdge_submatrix_eq {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SignedSimpleGraph V) [DecidableRel Γ.graph.Adj] (u v : V) :
    (Γ.deleteEdge u v).normNetLapMatrix.submatrix
        (Subtype.val : {w : V // w ≠ u ∧ w ≠ v} → V)
        (Subtype.val : {w : V // w ≠ u ∧ w ≠ v} → V) =
      Γ.normNetLapMatrix.submatrix
        (Subtype.val : {w : V // w ≠ u ∧ w ≠ v} → V)
        (Subtype.val : {w : V // w ≠ u ∧ w ≠ v} → V) := by
  ext a b
  simp only [Matrix.submatrix_apply]
  by_cases hab : a = b
  · subst hab
    rw [(Γ.deleteEdge u v).normNetLapMatrix_apply_self a.1,
      Γ.normNetLapMatrix_apply_self a.1,
      Γ.deleteEdge_degree_of_ne a.2.1 a.2.2,
      Γ.deleteEdge_signedDegree_of_ne a.2.1 a.2.2]
  · have hab' : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
    have hadj_iff : (Γ.deleteEdge u v).graph.Adj a.1 b.1 ↔ Γ.graph.Adj a.1 b.1 := by
      simp only [deleteEdge_adj, and_iff_left_iff_imp]
      intro _ hs
      rcases Sym2.eq_iff.mp hs with ⟨hau, _⟩ | ⟨hav, _⟩
      · exact a.2.1 hau
      · exact a.2.2 hav
    by_cases hadj : Γ.graph.Adj a.1 b.1
    · have hadj' : (Γ.deleteEdge u v).graph.Adj a.1 b.1 := hadj_iff.mpr hadj
      rw [(Γ.deleteEdge u v).normNetLapMatrix_apply_of_adj hadj',
        Γ.normNetLapMatrix_apply_of_adj hadj, deleteEdge_sign,
        Γ.deleteEdge_degree_of_ne a.2.1 a.2.2, Γ.deleteEdge_degree_of_ne b.2.1 b.2.2]
    · have hadj' : ¬(Γ.deleteEdge u v).graph.Adj a.1 b.1 := fun h ↦ hadj (hadj_iff.mp h)
      rw [(Γ.deleteEdge u v).normNetLapMatrix_apply_of_ne_not_adj hab' hadj',
        Γ.normNetLapMatrix_apply_of_ne_not_adj hab' hadj]

/-- Sharp two-sided normalized net-Laplacian interlacing under deleting any edge `u ~ v` (of
either sign, and even in the presence of isolated vertices):
`α_{p-2} ≤ β_p ≤ α_{p+2}` with boundary conventions `α_{-2} = α_{-1} = -2` and
`α_{|V|} = α_{|V|+1} = 2`. -/
theorem normNetLaplacian_interlacing_deleteEdge {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SignedSimpleGraph V) [DecidableRel Γ.graph.Adj] {u v : V} (hne : u ≠ v)
    (p : Fin (Fintype.card V)) :
    (if h : 2 ≤ p.1 then
        Γ.isHermitian_normNetLapMatrix.eigenvaluesInc
          ⟨p.1 - 2, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le Nat.two_pos h) Nat.two_pos)
            p.2.le⟩
      else -2) ≤
        (Γ.deleteEdge u v).isHermitian_normNetLapMatrix.eigenvaluesInc p ∧
      (Γ.deleteEdge u v).isHermitian_normNetLapMatrix.eigenvaluesInc p ≤
        (if h : p.1 + 2 < Fintype.card V then
          Γ.isHermitian_normNetLapMatrix.eigenvaluesInc ⟨p.1 + 2, h⟩
        else 2) := by
  let f : {w : V // w ≠ u ∧ w ≠ v} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hcardW : Fintype.card {w : V // w ≠ u ∧ w ≠ v} + 2 = Fintype.card V :=
    card_subtype_ne_and_ne_add_two hne
  have hinterA := Matrix.Interlaces.submatrix Γ.isHermitian_normNetLapMatrix f
  have hinterB := Matrix.Interlaces.submatrix (Γ.deleteEdge u v).isHermitian_normNetLapMatrix f
  have hcongr := Matrix.IsHermitian.eigenvaluesInc_congr
    (Γ.normNetLapMatrix_deleteEdge_submatrix_eq u v)
    ((Γ.deleteEdge u v).isHermitian_normNetLapMatrix.submatrix f)
    (Γ.isHermitian_normNetLapMatrix.submatrix f)
  refine ⟨?_, ?_⟩
  · split_ifs with hp
    · let q : Fin (Fintype.card {w : V // w ≠ u ∧ w ≠ v}) := ⟨p.1 - 2, by omega⟩
      have h1 := hinterA.le_eigenvaluesInc q
      have h2 := hinterB.eigenvaluesInc_le q
      rw [hcongr] at h2
      have hidxA : Fin.castLE hinterA.card_le q =
          ⟨p.1 - 2, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le Nat.two_pos hp) Nat.two_pos)
            p.2.le⟩ := by
        ext; rfl
      have hidxB :
          (⟨q.1 + (Fintype.card V - Fintype.card {w : V // w ≠ u ∧ w ≠ v}), by
            have := q.2; omega⟩ : Fin (Fintype.card V)) = p := by
        ext; simp only [q]; omega
      rw [hidxA] at h1
      rw [hidxB] at h2
      exact h1.trans h2
    · exact ((Γ.deleteEdge u v).normNetLaplacian_eigenvaluesInc_bounds p).1
  · split_ifs with hp
    · let q : Fin (Fintype.card {w : V // w ≠ u ∧ w ≠ v}) := ⟨p.1, by omega⟩
      have h1 := hinterB.le_eigenvaluesInc q
      have h2 := hinterA.eigenvaluesInc_le q
      rw [hcongr] at h1
      have hidxB : Fin.castLE hinterB.card_le q = p := by ext; rfl
      have hidxA :
          (⟨q.1 + (Fintype.card V - Fintype.card {w : V // w ≠ u ∧ w ≠ v}), by
            have := q.2; omega⟩ : Fin (Fintype.card V)) = ⟨p.1 + 2, hp⟩ := by
        ext; simp only [q]; omega
      rw [hidxB] at h1
      rw [hidxA] at h2
      exact h1.trans h2
    · exact ((Γ.deleteEdge u v).normNetLaplacian_eigenvaluesInc_bounds p).2

/-- Valid upper bound of Theorem 4.1: deleting a negative edge `u ~ v` satisfies
`β_p ≤ α_{p+2}` (with `α_{|V|} = α_{|V|+1} = 2`). -/
theorem normNetLaplacian_interlacing_deleteEdge_neg_upper {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SignedSimpleGraph V) [DecidableRel Γ.graph.Adj] {u v : V}
    (huv : Γ.graph.Adj u v) (_hneg : Γ.sign s(u, v) = .neg) (p : Fin (Fintype.card V)) :
    (Γ.deleteEdge u v).isHermitian_normNetLapMatrix.eigenvaluesInc p ≤
      (if h : p.1 + 2 < Fintype.card V then
        Γ.isHermitian_normNetLapMatrix.eigenvaluesInc ⟨p.1 + 2, h⟩
      else 2) :=
  (Γ.normNetLaplacian_interlacing_deleteEdge huv.ne p).2

/-- Counterexample refuting the lower bound `α_p ≤ β_p` of Theorem 4.1 on `K₃⁻`: `K₃⁻` has no
isolated vertices, `0 ~ 1` is negative, and deleting `0 ~ 1` yields `α_0 ≥ -3/2 > -2 ≥ β_0`. -/
theorem exists_normNetLaplacian_deleteEdge_neg_left_counterexample :
    ∃ (Γ : SignedSimpleGraph (Fin 3)) (_ : DecidableRel Γ.graph.Adj)
      (u v : Fin 3) (p : Fin (Fintype.card (Fin 3))),
      (∀ w : Fin 3, 0 < Γ.graph.degree w) ∧ Γ.graph.Adj u v ∧ Γ.sign s(u, v) = .neg ∧
        ¬ (Γ.isHermitian_normNetLapMatrix.eigenvaluesInc p ≤
          (Γ.deleteEdge u v).isHermitian_normNetLapMatrix.eigenvaluesInc p) := by
  let Γ : SignedSimpleGraph (Fin 3) := ⟨⊤, fun _ ↦ .neg⟩
  have hnoiso : ∀ w : Fin 3, 0 < Γ.graph.degree w := fun w ↦ by
    have hdeg : Γ.graph.degree w = 2 :=
      ((⊤ : SimpleGraph (Fin 3)).degree_eq_card_sub_one w).mpr fun _ h ↦ (top_adj w _).mpr h
    omega
  have hadj01 : Γ.graph.Adj 0 1 := by decide
  have hneg01 : Γ.sign s(0, 1) = .neg := rfl
  refine ⟨Γ, inferInstance, 0, 1, ⟨0, by decide⟩, hnoiso, hadj01, hneg01, ?_⟩
  intro hle
  have hdegΓ : ∀ w : Fin 3, Γ.graph.degree w = 2 := fun w ↦
    ((⊤ : SimpleGraph (Fin 3)).degree_eq_card_sub_one w).mpr fun _ h ↦ (top_adj w _).mpr h
  have hsdegΓ : ∀ w : Fin 3, Γ.signedDegree w = -2 := fun w ↦ by
    have hp : Γ.posDegree w = 0 := by
      rw [posDegree_def, ← card_neighborFinset_eq_degree, Finset.card_eq_zero,
        Finset.eq_empty_iff_forall_notMem]
      intro z hz
      have hz' := (Γ.posGraph.mem_neighborFinset w z).mp hz
      simp [posGraph_adj, Γ] at hz'
    have hn : Γ.negDegree w = 2 := by
      have hsum := Γ.posDegree_add_negDegree_eq_degree w
      rw [hp, zero_add, hdegΓ w] at hsum
      exact hsum
    rw [signedDegree_def, hp, hn]
    norm_num
  have hα0 : -(3 / 2 : ℝ) ≤ Γ.isHermitian_normNetLapMatrix.eigenvaluesInc ⟨0, by decide⟩ := by
    have hdim : Module.finrank ℝ (⊤ : Submodule ℝ (Fin 3 → ℝ)) = Fintype.card (Fin 3) := by
      rw [finrank_top, Module.finrank_pi]
    have hlow := le_eigenvaluesInc_of_subspace_rayleigh_ge Γ.isHermitian_normNetLapMatrix
      (⊤ : Submodule ℝ (Fin 3 → ℝ)) (by decide) hdim (c := -(3 / 2 : ℝ)) (fun y _ hy0 ↦ by
        rw [Matrix.le_rayleighQuotient_iff hy0]
        have hq : y ⬝ᵥ Γ.normNetLapMatrix *ᵥ y + (3 / 2 : ℝ) * (y ⬝ᵥ y) =
            (1 / 2 : ℝ) * (y 0 + y 1 + y 2) ^ 2 := by
          have h00 : Γ.normNetLapMatrix 0 0 = -1 := by
            rw [Γ.normNetLapMatrix_apply_self 0]; simp [hdegΓ, hsdegΓ]
          have h11 : Γ.normNetLapMatrix 1 1 = -1 := by
            rw [Γ.normNetLapMatrix_apply_self 1]; simp [hdegΓ, hsdegΓ]
          have h22 : Γ.normNetLapMatrix 2 2 = -1 := by
            rw [Γ.normNetLapMatrix_apply_self 2]; simp [hdegΓ, hsdegΓ]
          have h01 : Γ.normNetLapMatrix 0 1 = 1 / 2 := by
            rw [Γ.normNetLapMatrix_apply_of_adj (by decide : Γ.graph.Adj 0 1)]
            simp [Γ, hdegΓ]
          have h02 : Γ.normNetLapMatrix 0 2 = 1 / 2 := by
            rw [Γ.normNetLapMatrix_apply_of_adj (by decide : Γ.graph.Adj 0 2)]
            simp [Γ, hdegΓ]
          have h12 : Γ.normNetLapMatrix 1 2 = 1 / 2 := by
            rw [Γ.normNetLapMatrix_apply_of_adj (by decide : Γ.graph.Adj 1 2)]
            simp [Γ, hdegΓ]
          have h10 : Γ.normNetLapMatrix 1 0 = 1 / 2 :=
            (Γ.isSymm_normNetLapMatrix.apply 1 0).symm.trans h01
          have h20 : Γ.normNetLapMatrix 2 0 = 1 / 2 :=
            (Γ.isSymm_normNetLapMatrix.apply 2 0).symm.trans h02
          have h21 : Γ.normNetLapMatrix 2 1 = 1 / 2 :=
            (Γ.isSymm_normNetLapMatrix.apply 2 1).symm.trans h12
          simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
          rw [h00, h01, h02, h10, h11, h12, h20, h21, h22]
          ring
        nlinarith [sq_nonneg (y 0 + y 1 + y 2)])
    simpa only [Nat.sub_self] using hlow
  let Γ' := Γ.deleteEdge 0 1
  have hβ0 : Γ'.isHermitian_normNetLapMatrix.eigenvaluesInc ⟨0, by decide⟩ ≤ -2 := by
    let y : Fin 3 → ℝ := ![1, 1, -Real.sqrt 2]
    have hy0 : y ≠ 0 := fun h ↦ by
      have h0 := congrFun h 0
      simp [y] at h0
    have hray := Γ'.isHermitian_normNetLapMatrix.eigenvaluesInc_zero_le_rayleighQuotient hy0
    have hdeg0 : Γ'.graph.degree 0 = 1 := by
      rw [← card_neighborFinset_eq_degree]; decide
    have hdeg1 : Γ'.graph.degree 1 = 1 := by
      rw [← card_neighborFinset_eq_degree]; decide
    have hdeg2 : Γ'.graph.degree 2 = 2 := by
      rw [← card_neighborFinset_eq_degree]; decide
    have hsdeg0 : Γ'.signedDegree 0 = -1 := by
      have hp : Γ'.posDegree 0 = 0 := by
        rw [posDegree_def, ← card_neighborFinset_eq_degree, Finset.card_eq_zero,
          Finset.eq_empty_iff_forall_notMem]
        intro z hz; have hz' := (Γ'.posGraph.mem_neighborFinset 0 z).mp hz
        simp [posGraph_adj, Γ', Γ] at hz'
      have hn : Γ'.negDegree 0 = 1 := by
        have hsum := Γ'.posDegree_add_negDegree_eq_degree 0; omega
      rw [signedDegree_def, hp, hn]; norm_num
    have hsdeg1 : Γ'.signedDegree 1 = -1 := by
      have hp : Γ'.posDegree 1 = 0 := by
        rw [posDegree_def, ← card_neighborFinset_eq_degree, Finset.card_eq_zero,
          Finset.eq_empty_iff_forall_notMem]
        intro z hz; have hz' := (Γ'.posGraph.mem_neighborFinset 1 z).mp hz
        simp [posGraph_adj, Γ', Γ] at hz'
      have hn : Γ'.negDegree 1 = 1 := by
        have hsum := Γ'.posDegree_add_negDegree_eq_degree 1; omega
      rw [signedDegree_def, hp, hn]; norm_num
    have hsdeg2 : Γ'.signedDegree 2 = -2 := by
      have hp : Γ'.posDegree 2 = 0 := by
        rw [posDegree_def, ← card_neighborFinset_eq_degree, Finset.card_eq_zero,
          Finset.eq_empty_iff_forall_notMem]
        intro z hz; have hz' := (Γ'.posGraph.mem_neighborFinset 2 z).mp hz
        simp [posGraph_adj, Γ', Γ] at hz'
      have hn : Γ'.negDegree 2 = 2 := by
        have hsum := Γ'.posDegree_add_negDegree_eq_degree 2; omega
      rw [signedDegree_def, hp, hn]; norm_num
    have h00 : Γ'.normNetLapMatrix 0 0 = -1 := by
      rw [Γ'.normNetLapMatrix_apply_self 0]; simp [hdeg0, hsdeg0]
    have h11 : Γ'.normNetLapMatrix 1 1 = -1 := by
      rw [Γ'.normNetLapMatrix_apply_self 1]; simp [hdeg1, hsdeg1]
    have h22 : Γ'.normNetLapMatrix 2 2 = -1 := by
      rw [Γ'.normNetLapMatrix_apply_self 2]; simp [hdeg2, hsdeg2]
    have h01 : Γ'.normNetLapMatrix 0 1 = 0 :=
      Γ'.normNetLapMatrix_apply_of_ne_not_adj (by decide) (by decide)
    have h10 : Γ'.normNetLapMatrix 1 0 = 0 :=
      Γ'.normNetLapMatrix_apply_of_ne_not_adj (by decide) (by decide)
    have h02 : Γ'.normNetLapMatrix 0 2 = 1 / Real.sqrt 2 := by
      rw [Γ'.normNetLapMatrix_apply_of_adj (by decide : Γ'.graph.Adj 0 2)]
      simp [Γ', Γ, hdeg0, hdeg2]
    have h12 : Γ'.normNetLapMatrix 1 2 = 1 / Real.sqrt 2 := by
      rw [Γ'.normNetLapMatrix_apply_of_adj (by decide : Γ'.graph.Adj 1 2)]
      simp [Γ', Γ, hdeg1, hdeg2]
    have h20 : Γ'.normNetLapMatrix 2 0 = 1 / Real.sqrt 2 :=
      (Γ'.isSymm_normNetLapMatrix.apply 2 0).symm.trans h02
    have h21 : Γ'.normNetLapMatrix 2 1 = 1 / Real.sqrt 2 :=
      (Γ'.isSymm_normNetLapMatrix.apply 2 1).symm.trans h12
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hne2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hy0v : y 0 = 1 := rfl
    have hy1v : y 1 = 1 := rfl
    have hy2v : y 2 = -Real.sqrt 2 := rfl
    have hyy : y ⬝ᵥ y = 4 := by
      simp only [dotProduct, Fin.sum_univ_three, hy0v, hy1v, hy2v]
      linarith
    have hyNy : y ⬝ᵥ Γ'.normNetLapMatrix *ᵥ y = -8 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
      rw [h00, h01, h02, h10, h11, h12, h20, h21, h22, hy0v, hy1v, hy2v]
      field_simp [hne2]
      linarith
    rw [Matrix.rayleighQuotient_def, hyy, hyNy] at hray
    linarith
  linarith

private def butterflyPosAdj (a b : Fin 5) : Bool :=
  (a == 0 && b == 1) || (a == 1 && b == 0) ||
  (a == 0 && b == 2) || (a == 2 && b == 0) ||
  (a == 1 && b == 2) || (a == 2 && b == 1) ||
  (a == 2 && b == 3) || (a == 3 && b == 2) ||
  (a == 2 && b == 4) || (a == 4 && b == 2) ||
  (a == 3 && b == 4) || (a == 4 && b == 3)

private def butterflyPosGraph : SimpleGraph (Fin 5) where
  Adj a b := butterflyPosAdj a b = true
  symm := ⟨by intro a b; fin_cases a <;> fin_cases b <;> decide⟩
  loopless := ⟨by intro a; fin_cases a <;> decide⟩

private def butterflyPosSign (e : Sym2 (Fin 5)) : Sign :=
  if e = s(0, 1) then .pos else .neg

@[instance_reducible]
private def instDecidableRelButterflyPosGraphAdj : DecidableRel butterflyPosGraph.Adj :=
  fun a b ↦ inferInstanceAs (Decidable (butterflyPosAdj a b = true))

private lemma butterfly_quad_nonpos (u v p q : ℝ) :
    -(4 / 5 : ℝ) * u ^ 2 - (9 / 5 : ℝ) * v ^ 2 -
      (3 + Real.sqrt 2) * p ^ 2 - (4 - Real.sqrt 2) * p * q - (3 / 5 : ℝ) * q ^ 2 ≤ 0 := by
  have hsqrt2_lo : (7 / 5 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hsqrt2_hi : Real.sqrt 2 < (3 / 2 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hpq : -(4 - Real.sqrt 2) * p * q ≤ (13 / 5 : ℝ) * |p| * |q| := by
    have habs : -((4 - Real.sqrt 2) * p * q) ≤ |(4 - Real.sqrt 2) * p * q| :=
      neg_le_abs _
    have hfac : |(4 - Real.sqrt 2) * p * q| = (4 - Real.sqrt 2) * (|p| * |q|) := by
      rw [abs_mul, abs_mul, abs_of_pos (by linarith), mul_assoc]
    have hmul : (4 - Real.sqrt 2) * (|p| * |q|) ≤ (13 / 5 : ℝ) * (|p| * |q|) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (abs_nonneg p) (abs_nonneg q))
    linarith
  have hp2 : |p| ^ 2 = p ^ 2 := sq_abs p
  have hq2 : |q| ^ 2 = q ^ 2 := sq_abs q
  nlinarith [sq_nonneg u, sq_nonneg v, sq_nonneg |q|,
    sq_nonneg (|p| - (13 / 44 : ℝ) * |q|), sq_nonneg p]

private lemma exists_normNetLaplacian_deleteEdge_pos_left_counterexample_aux
    (Γ : SignedSimpleGraph (Fin 5)) [DecidableRel Γ.graph.Adj]
    (hΓ : Γ = ⟨butterflyPosGraph, butterflyPosSign⟩) :
    ∃ (u v : Fin 5) (p : Fin (Fintype.card (Fin 5))) (hp : 0 < p.1),
      (∀ w : Fin 5, 0 < Γ.graph.degree w) ∧ Γ.graph.Adj u v ∧ Γ.sign s(u, v) = .pos ∧
        ¬ (Γ.isHermitian_normNetLapMatrix.eigenvaluesInc
            ⟨p.1 - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hp Nat.one_pos) p.2.le⟩ ≤
          (Γ.deleteEdge u v).isHermitian_normNetLapMatrix.eigenvaluesInc p) := by
  have hadj_iff : ∀ a b : Fin 5, Γ.graph.Adj a b ↔ butterflyPosAdj a b = true := by
    intro a b; rw [hΓ]; exact Iff.rfl
  have hsign_eq : ∀ e : Sym2 (Fin 5), Γ.sign e = butterflyPosSign e := by
    intro e; rw [hΓ]
  have hdeg_eq : ∀ w : Fin 5,
      Γ.graph.degree w = (Finset.univ.filter fun x ↦ butterflyPosAdj w x = true).card := by
    intro w
    rw [← card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun x _ ↦ x) ?_ (fun _ _ _ _ h ↦ h) ?_
    · intro x hx
      simp only [mem_neighborFinset, hadj_iff, Finset.mem_filter, Finset.mem_univ,
        true_and] at hx ⊢
      exact hx
    · intro x hx
      refine ⟨x, ?_, rfl⟩
      simp only [mem_neighborFinset, hadj_iff, Finset.mem_filter, Finset.mem_univ,
        true_and] at hx ⊢
      exact hx
  have hsdeg_eq : ∀ w : Fin 5,
      Γ.signedDegree w =
        ((Finset.univ.filter fun x ↦
          butterflyPosAdj w x = true ∧ butterflyPosSign s(w, x) = .pos).card : ℤ) -
        ((Finset.univ.filter fun x ↦
          butterflyPosAdj w x = true ∧ butterflyPosSign s(w, x) = .neg).card : ℤ) := by
    intro w
    rw [signedDegree_def, posDegree_def, negDegree_def,
      ← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    congr 1
    · congr 1
      refine Finset.card_bij (fun x _ ↦ x) ?_ (fun _ _ _ _ h ↦ h) ?_
      · intro x hx
        simp only [mem_neighborFinset, posGraph_adj, hadj_iff, hsign_eq, Finset.mem_filter,
          Finset.mem_univ, true_and] at hx ⊢
        exact hx
      · intro x hx
        refine ⟨x, ?_, rfl⟩
        simp only [mem_neighborFinset, posGraph_adj, hadj_iff, hsign_eq, Finset.mem_filter,
          Finset.mem_univ, true_and] at hx ⊢
        exact hx
    · congr 1
      refine Finset.card_bij (fun x _ ↦ x) ?_ (fun _ _ _ _ h ↦ h) ?_
      · intro x hx
        simp only [mem_neighborFinset, negGraph_adj, hadj_iff, hsign_eq, Finset.mem_filter,
          Finset.mem_univ, true_and] at hx ⊢
        exact hx
      · intro x hx
        refine ⟨x, ?_, rfl⟩
        simp only [mem_neighborFinset, negGraph_adj, hadj_iff, hsign_eq, Finset.mem_filter,
          Finset.mem_univ, true_and] at hx ⊢
        exact hx
  have hd_eq : ∀ w : Fin 5,
      (Γ.deleteEdge 0 1).graph.degree w =
        (Finset.univ.filter fun x ↦ butterflyPosAdj w x = true ∧ ¬ s(w, x) = s(0, 1)).card := by
    intro w
    rw [← card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun x _ ↦ x) ?_ (fun _ _ _ _ h ↦ h) ?_
    · intro x hx
      simp only [mem_neighborFinset, deleteEdge_adj, hadj_iff, Finset.mem_filter, Finset.mem_univ,
        true_and] at hx ⊢
      exact hx
    · intro x hx
      refine ⟨x, ?_, rfl⟩
      simp only [mem_neighborFinset, deleteEdge_adj, hadj_iff, Finset.mem_filter, Finset.mem_univ,
        true_and] at hx ⊢
      exact hx
  have hsd_eq : ∀ w : Fin 5,
      (Γ.deleteEdge 0 1).signedDegree w =
        ((Finset.univ.filter fun x ↦
          (butterflyPosAdj w x = true ∧ ¬ s(w, x) = s(0, 1)) ∧
            butterflyPosSign s(w, x) = .pos).card : ℤ) -
        ((Finset.univ.filter fun x ↦
          (butterflyPosAdj w x = true ∧ ¬ s(w, x) = s(0, 1)) ∧
            butterflyPosSign s(w, x) = .neg).card : ℤ) := by
    intro w
    rw [signedDegree_def, posDegree_def, negDegree_def,
      ← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    congr 1
    · congr 1
      refine Finset.card_bij (fun x _ ↦ x) ?_ (fun _ _ _ _ h ↦ h) ?_
      · intro x hx
        simp only [mem_neighborFinset, posGraph_adj, deleteEdge_adj, deleteEdge_sign, hadj_iff,
          hsign_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact hx
      · intro x hx
        refine ⟨x, ?_, rfl⟩
        simp only [mem_neighborFinset, posGraph_adj, deleteEdge_adj, deleteEdge_sign, hadj_iff,
          hsign_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact hx
    · congr 1
      refine Finset.card_bij (fun x _ ↦ x) ?_ (fun _ _ _ _ h ↦ h) ?_
      · intro x hx
        simp only [mem_neighborFinset, negGraph_adj, deleteEdge_adj, deleteEdge_sign, hadj_iff,
          hsign_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact hx
      · intro x hx
        refine ⟨x, ?_, rfl⟩
        simp only [mem_neighborFinset, negGraph_adj, deleteEdge_adj, deleteEdge_sign, hadj_iff,
          hsign_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact hx
  have hnoiso : ∀ w : Fin 5, 0 < Γ.graph.degree w := by
    intro w; rw [hdeg_eq]; fin_cases w <;> decide
  have hadj01 : Γ.graph.Adj 0 1 := (hadj_iff 0 1).mpr (by decide)
  have hpos01 : Γ.sign s(0, 1) = .pos := by rw [hsign_eq]; decide
  refine ⟨0, 1, ⟨3, by decide⟩, by decide, hnoiso, hadj01, hpos01, ?_⟩
  intro hle
  have hdeg0 : Γ.graph.degree 0 = 2 := by rw [hdeg_eq]; decide
  have hdeg1 : Γ.graph.degree 1 = 2 := by rw [hdeg_eq]; decide
  have hdeg2 : Γ.graph.degree 2 = 4 := by rw [hdeg_eq]; decide
  have hdeg3 : Γ.graph.degree 3 = 2 := by rw [hdeg_eq]; decide
  have hdeg4 : Γ.graph.degree 4 = 2 := by rw [hdeg_eq]; decide
  have hsdeg0 : Γ.signedDegree 0 = 0 := by rw [hsdeg_eq]; decide
  have hsdeg1 : Γ.signedDegree 1 = 0 := by rw [hsdeg_eq]; decide
  have hsdeg2 : Γ.signedDegree 2 = -4 := by rw [hsdeg_eq]; decide
  have hsdeg3 : Γ.signedDegree 3 = -2 := by rw [hsdeg_eq]; decide
  have hsdeg4 : Γ.signedDegree 4 = -2 := by rw [hsdeg_eq]; decide
  have hadj34 : Γ.graph.Adj 3 4 := (hadj_iff 3 4).mpr (by decide)
  have hadj02 : Γ.graph.Adj 0 2 := (hadj_iff 0 2).mpr (by decide)
  have hadj12 : Γ.graph.Adj 1 2 := (hadj_iff 1 2).mpr (by decide)
  have hadj23 : Γ.graph.Adj 2 3 := (hadj_iff 2 3).mpr (by decide)
  have hadj24 : Γ.graph.Adj 2 4 := (hadj_iff 2 4).mpr (by decide)
  have hnad03 : ¬ Γ.graph.Adj 0 3 := by rw [hadj_iff]; decide
  have hnad04 : ¬ Γ.graph.Adj 0 4 := by rw [hadj_iff]; decide
  have hnad13 : ¬ Γ.graph.Adj 1 3 := by rw [hadj_iff]; decide
  have hnad14 : ¬ Γ.graph.Adj 1 4 := by rw [hadj_iff]; decide
  have hs01 : Γ.sign s(0, 1) = .pos := by rw [hsign_eq]; decide
  have hs34 : Γ.sign s(3, 4) = .neg := by rw [hsign_eq]; decide
  have hs02 : Γ.sign s(0, 2) = .neg := by rw [hsign_eq]; decide
  have hs12 : Γ.sign s(1, 2) = .neg := by rw [hsign_eq]; decide
  have hs23 : Γ.sign s(2, 3) = .neg := by rw [hsign_eq]; decide
  have hs24 : Γ.sign s(2, 4) = .neg := by rw [hsign_eq]; decide
  have hd0 : (Γ.deleteEdge 0 1).graph.degree 0 = 1 := by rw [hd_eq]; decide
  have hd1 : (Γ.deleteEdge 0 1).graph.degree 1 = 1 := by rw [hd_eq]; decide
  have hd2 : (Γ.deleteEdge 0 1).graph.degree 2 = 4 := by rw [hd_eq]; decide
  have hd3 : (Γ.deleteEdge 0 1).graph.degree 3 = 2 := by rw [hd_eq]; decide
  have hd4 : (Γ.deleteEdge 0 1).graph.degree 4 = 2 := by rw [hd_eq]; decide
  have hsd0 : (Γ.deleteEdge 0 1).signedDegree 0 = -1 := by rw [hsd_eq]; decide
  have hsd1 : (Γ.deleteEdge 0 1).signedDegree 1 = -1 := by rw [hsd_eq]; decide
  have hsd2 : (Γ.deleteEdge 0 1).signedDegree 2 = -4 := by rw [hsd_eq]; decide
  have hsd3 : (Γ.deleteEdge 0 1).signedDegree 3 = -2 := by rw [hsd_eq]; decide
  have hsd4 : (Γ.deleteEdge 0 1).signedDegree 4 = -2 := by rw [hsd_eq]; decide
  have hdad34 : (Γ.deleteEdge 0 1).graph.Adj 3 4 := by
    rw [deleteEdge_adj]; exact ⟨hadj34, by decide⟩
  have hdad02 : (Γ.deleteEdge 0 1).graph.Adj 0 2 := by
    rw [deleteEdge_adj]; exact ⟨hadj02, by decide⟩
  have hdad12 : (Γ.deleteEdge 0 1).graph.Adj 1 2 := by
    rw [deleteEdge_adj]; exact ⟨hadj12, by decide⟩
  have hdad23 : (Γ.deleteEdge 0 1).graph.Adj 2 3 := by
    rw [deleteEdge_adj]; exact ⟨hadj23, by decide⟩
  have hdad24 : (Γ.deleteEdge 0 1).graph.Adj 2 4 := by
    rw [deleteEdge_adj]; exact ⟨hadj24, by decide⟩
  have hdnad01 : ¬ (Γ.deleteEdge 0 1).graph.Adj 0 1 := by
    rw [deleteEdge_adj]; exact fun h ↦ h.2 rfl
  have hdnad10 : ¬ (Γ.deleteEdge 0 1).graph.Adj 1 0 := by
    rw [deleteEdge_adj]; exact fun h ↦ h.2 (Sym2.eq_swap)
  have hdnad03 : ¬ (Γ.deleteEdge 0 1).graph.Adj 0 3 := fun h ↦ hnad03 h.1
  have hdnad04 : ¬ (Γ.deleteEdge 0 1).graph.Adj 0 4 := fun h ↦ hnad04 h.1
  have hdnad13 : ¬ (Γ.deleteEdge 0 1).graph.Adj 1 3 := fun h ↦ hnad13 h.1
  have hdnad14 : ¬ (Γ.deleteEdge 0 1).graph.Adj 1 4 := fun h ↦ hnad14 h.1
  have hsqrt24 : (Real.sqrt 2)⁻¹ * (Real.sqrt 4)⁻¹ = (Real.sqrt 8)⁻¹ := by
    rw [← mul_inv, ← Real.sqrt_mul (by norm_num)]
    norm_num
  have hsqrt42 : (Real.sqrt 4)⁻¹ * (Real.sqrt 2)⁻¹ = (Real.sqrt 8)⁻¹ := by
    rw [mul_comm, hsqrt24]
  have hα2 :
      -(1 / 2 : ℝ) ≤ Γ.isHermitian_normNetLapMatrix.eigenvaluesInc ⟨2, by decide⟩ := by
    let w₁ : Fin 5 → ℝ := ![1, -1, 0, 0, 0]
    let w₂ : Fin 5 → ℝ := ![1, 1, 0, -1, -1]
    let w₃ : Fin 5 → ℝ := ![3, 3, 2, 3, 3]
    let H := Submodule.span ℝ (Set.range ![w₁, w₂, w₃])
    have hli : LinearIndependent ℝ ![w₁, w₂, w₃] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have h0 := congrFun hg 0
      have h1 := congrFun hg 1
      have h2 := congrFun hg 2
      norm_num [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        w₁, w₂, w₃] at h0 h1 h2
      intro i
      fin_cases i <;> dsimp <;> linarith
    have hHdim : Module.finrank ℝ H = 3 := by
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    have hlow := le_eigenvaluesInc_of_subspace_rayleigh_ge
      Γ.isHermitian_normNetLapMatrix H (by decide) hHdim (c := -(1 / 2 : ℝ)) (fun y hyH hy0 ↦ by
        rw [Matrix.le_rayleighQuotient_iff hy0]
        rw [Submodule.mem_span_range_iff_exists_fun] at hyH
        obtain ⟨c, rfl⟩ := hyH
        set a : ℝ := c 0
        set b : ℝ := c 1
        set d : ℝ := c 2
        have hN00 : Γ.normNetLapMatrix 0 0 = 0 := by
          rw [Γ.normNetLapMatrix_apply_self 0]; simp [hdeg0, hsdeg0]
        have hN11 : Γ.normNetLapMatrix 1 1 = 0 := by
          rw [Γ.normNetLapMatrix_apply_self 1]; simp [hdeg1, hsdeg1]
        have hN22 : Γ.normNetLapMatrix 2 2 = -1 := by
          rw [Γ.normNetLapMatrix_apply_self 2]; simp [hdeg2, hsdeg2]
        have hN33 : Γ.normNetLapMatrix 3 3 = -1 := by
          rw [Γ.normNetLapMatrix_apply_self 3]; simp [hdeg3, hsdeg3]
        have hN44 : Γ.normNetLapMatrix 4 4 = -1 := by
          rw [Γ.normNetLapMatrix_apply_self 4]; simp [hdeg4, hsdeg4]
        have hN01 : Γ.normNetLapMatrix 0 1 = -1 / 2 := by
          rw [Γ.normNetLapMatrix_apply_of_adj hadj01, hdeg0, hdeg1, hs01]; simp
        have hN34 : Γ.normNetLapMatrix 3 4 = 1 / 2 := by
          rw [Γ.normNetLapMatrix_apply_of_adj hadj34, hdeg3, hdeg4, hs34]; simp
        have hN02 : Γ.normNetLapMatrix 0 2 = 1 / Real.sqrt 8 := by
          rw [Γ.normNetLapMatrix_apply_of_adj hadj02, hdeg0, hdeg2, hs02]; simp [hsqrt42]
        have hN12 : Γ.normNetLapMatrix 1 2 = 1 / Real.sqrt 8 := by
          rw [Γ.normNetLapMatrix_apply_of_adj hadj12, hdeg1, hdeg2, hs12]; simp [hsqrt42]
        have hN23 : Γ.normNetLapMatrix 2 3 = 1 / Real.sqrt 8 := by
          rw [Γ.normNetLapMatrix_apply_of_adj hadj23, hdeg2, hdeg3, hs23]; simp [hsqrt24]
        have hN24 : Γ.normNetLapMatrix 2 4 = 1 / Real.sqrt 8 := by
          rw [Γ.normNetLapMatrix_apply_of_adj hadj24, hdeg2, hdeg4, hs24]; simp [hsqrt24]
        have hN03 : Γ.normNetLapMatrix 0 3 = 0 :=
          Γ.normNetLapMatrix_apply_of_ne_not_adj (by decide) hnad03
        have hN04 : Γ.normNetLapMatrix 0 4 = 0 :=
          Γ.normNetLapMatrix_apply_of_ne_not_adj (by decide) hnad04
        have hN13 : Γ.normNetLapMatrix 1 3 = 0 :=
          Γ.normNetLapMatrix_apply_of_ne_not_adj (by decide) hnad13
        have hN14 : Γ.normNetLapMatrix 1 4 = 0 :=
          Γ.normNetLapMatrix_apply_of_ne_not_adj (by decide) hnad14
        have hN10 : Γ.normNetLapMatrix 1 0 = -1 / 2 :=
          (Γ.isSymm_normNetLapMatrix.apply 1 0).symm.trans hN01
        have hN43 : Γ.normNetLapMatrix 4 3 = 1 / 2 :=
          (Γ.isSymm_normNetLapMatrix.apply 4 3).symm.trans hN34
        have hN20 : Γ.normNetLapMatrix 2 0 = 1 / Real.sqrt 8 :=
          (Γ.isSymm_normNetLapMatrix.apply 2 0).symm.trans hN02
        have hN21 : Γ.normNetLapMatrix 2 1 = 1 / Real.sqrt 8 :=
          (Γ.isSymm_normNetLapMatrix.apply 2 1).symm.trans hN12
        have hN32 : Γ.normNetLapMatrix 3 2 = 1 / Real.sqrt 8 :=
          (Γ.isSymm_normNetLapMatrix.apply 3 2).symm.trans hN23
        have hN42 : Γ.normNetLapMatrix 4 2 = 1 / Real.sqrt 8 :=
          (Γ.isSymm_normNetLapMatrix.apply 4 2).symm.trans hN24
        have hN30 : Γ.normNetLapMatrix 3 0 = 0 :=
          (Γ.isSymm_normNetLapMatrix.apply 3 0).symm.trans hN03
        have hN40 : Γ.normNetLapMatrix 4 0 = 0 :=
          (Γ.isSymm_normNetLapMatrix.apply 4 0).symm.trans hN04
        have hN31 : Γ.normNetLapMatrix 3 1 = 0 :=
          (Γ.isSymm_normNetLapMatrix.apply 3 1).symm.trans hN13
        have hN41 : Γ.normNetLapMatrix 4 1 = 0 :=
          (Γ.isSymm_normNetLapMatrix.apply 4 1).symm.trans hN14
        have hy0v : (∑ i : Fin 3, c i • ![w₁, w₂, w₃] i) 0 = a + b + 3 * d := by
          simp only [Finset.sum_apply, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
            w₁, w₂, w₃, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
          change c 0 * 1 + c 1 * 1 + c 2 * 3 = a + b + 3 * d; ring
        have hy1v : (∑ i : Fin 3, c i • ![w₁, w₂, w₃] i) 1 = -a + b + 3 * d := by
          simp only [Finset.sum_apply, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
            w₁, w₂, w₃, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
          change c 0 * -1 + c 1 * 1 + c 2 * 3 = -a + b + 3 * d; ring
        have hy2v : (∑ i : Fin 3, c i • ![w₁, w₂, w₃] i) 2 = 2 * d := by
          simp only [Finset.sum_apply, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
            w₁, w₂, w₃, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
          change c 0 * 0 + c 1 * 0 + c 2 * 2 = 2 * d; ring
        have hy3v : (∑ i : Fin 3, c i • ![w₁, w₂, w₃] i) 3 = -b + 3 * d := by
          simp only [Finset.sum_apply, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
            w₁, w₂, w₃, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_three]
          change c 0 * 0 + c 1 * -1 + c 2 * 3 = -b + 3 * d; ring
        have hy4v : (∑ i : Fin 3, c i • ![w₁, w₂, w₃] i) 4 = -b + 3 * d := by
          simp only [Finset.sum_apply, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
            w₁, w₂, w₃, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_four]
          change c 0 * 0 + c 1 * -1 + c 2 * 3 = -b + 3 * d; ring
        have hsum :
            (∑ i : Fin 3, c i • ![w₁, w₂, w₃] i) ⬝ᵥ
                Γ.normNetLapMatrix *ᵥ (∑ i : Fin 3, c i • ![w₁, w₂, w₃] i) +
              (1 / 2 : ℝ) * ((∑ i : Fin 3, c i • ![w₁, w₂, w₃] i) ⬝ᵥ
                (∑ i : Fin 3, c i • ![w₁, w₂, w₃] i)) =
            2 * a ^ 2 + (48 / Real.sqrt 8 - 2) * d ^ 2 := by
          simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_five]
          rw [hN00, hN01, hN02, hN03, hN04, hN10, hN11, hN12, hN13, hN14,
            hN20, hN21, hN22, hN23, hN24, hN30, hN31, hN32, hN33, hN34,
            hN40, hN41, hN42, hN43, hN44, hy0v, hy1v, hy2v, hy3v, hy4v]
          ring
        have hsqrt8 : Real.sqrt 8 < 6 := by
          rw [Real.sqrt_lt' (by norm_num)]
          norm_num
        have hpos_coeff : 0 ≤ 48 / Real.sqrt 8 - 2 := by
          have hspos : 0 < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
          rw [sub_nonneg, le_div_iff₀ hspos]
          linarith
        have h1 : 0 ≤ 2 * a ^ 2 + (48 / Real.sqrt 8 - 2) * d ^ 2 := by
          nlinarith [sq_nonneg a, sq_nonneg d]
        linarith)
    simpa using hlow
  have hβ3 :
      (Γ.deleteEdge 0 1).isHermitian_normNetLapMatrix.eigenvaluesInc ⟨3, by decide⟩ ≤
        -(3 / 5 : ℝ) := by
    let u₁ : Fin 5 → ℝ := ![1, -1, 0, 0, 0]
    let u₂ : Fin 5 → ℝ := ![0, 0, 0, 1, -1]
    let u₃ : Fin 5 → ℝ := ![1, 1, -1, 1, 1]
    let u₄ : Fin 5 → ℝ := ![1, 1, 0, -1, -1]
    let H := Submodule.span ℝ (Set.range ![u₁, u₂, u₃, u₄])
    have hli : LinearIndependent ℝ ![u₁, u₂, u₃, u₄] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have h0 := congrFun hg 0
      have h1 := congrFun hg 1
      have h2 := congrFun hg 2
      have h3 := congrFun hg 3
      have h4 := congrFun hg 4
      norm_num [Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        u₁, u₂, u₃, u₄] at h0 h1 h2 h3 h4
      intro i
      fin_cases i <;> dsimp <;> linarith
    have hHdim : Module.finrank ℝ H = 4 := by
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    have hhigh := eigenvaluesInc_le_of_subspace_rayleigh_le
      (Γ.deleteEdge 0 1).isHermitian_normNetLapMatrix H (by decide) hHdim (c := -(3 / 5 : ℝ))
      (fun y hyH hy0 ↦ by
        rw [Matrix.rayleighQuotient_le_iff hy0]
        rw [Submodule.mem_span_range_iff_exists_fun] at hyH
        obtain ⟨c, rfl⟩ := hyH
        set u : ℝ := c 0
        set v : ℝ := c 1
        set p : ℝ := c 2
        set q : ℝ := c 3
        have hN00 : (Γ.deleteEdge 0 1).normNetLapMatrix 0 0 = -1 := by
          rw [(Γ.deleteEdge 0 1).normNetLapMatrix_apply_self 0]; simp [hd0, hsd0]
        have hN11 : (Γ.deleteEdge 0 1).normNetLapMatrix 1 1 = -1 := by
          rw [(Γ.deleteEdge 0 1).normNetLapMatrix_apply_self 1]; simp [hd1, hsd1]
        have hN22 : (Γ.deleteEdge 0 1).normNetLapMatrix 2 2 = -1 := by
          rw [(Γ.deleteEdge 0 1).normNetLapMatrix_apply_self 2]; simp [hd2, hsd2]
        have hN33 : (Γ.deleteEdge 0 1).normNetLapMatrix 3 3 = -1 := by
          rw [(Γ.deleteEdge 0 1).normNetLapMatrix_apply_self 3]; simp [hd3, hsd3]
        have hN44 : (Γ.deleteEdge 0 1).normNetLapMatrix 4 4 = -1 := by
          rw [(Γ.deleteEdge 0 1).normNetLapMatrix_apply_self 4]; simp [hd4, hsd4]
        have hN01 : (Γ.deleteEdge 0 1).normNetLapMatrix 0 1 = 0 :=
          (Γ.deleteEdge 0 1).normNetLapMatrix_apply_of_ne_not_adj (by decide) hdnad01
        have hN10 : (Γ.deleteEdge 0 1).normNetLapMatrix 1 0 = 0 :=
          (Γ.deleteEdge 0 1).normNetLapMatrix_apply_of_ne_not_adj (by decide) hdnad10
        have hN34 : (Γ.deleteEdge 0 1).normNetLapMatrix 3 4 = 1 / 2 := by
          rw [(Γ.deleteEdge 0 1).normNetLapMatrix_apply_of_adj hdad34, hd3, hd4]; simp [hs34]
        have h4 : Real.sqrt (4 : ℝ) = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        have hN02 : (Γ.deleteEdge 0 1).normNetLapMatrix 0 2 = 1 / 2 := by
          rw [(Γ.deleteEdge 0 1).normNetLapMatrix_apply_of_adj hdad02, hd0, hd2]; simp [hs02, h4]
        have hN12 : (Γ.deleteEdge 0 1).normNetLapMatrix 1 2 = 1 / 2 := by
          rw [(Γ.deleteEdge 0 1).normNetLapMatrix_apply_of_adj hdad12, hd1, hd2]; simp [hs12, h4]
        have hN23 : (Γ.deleteEdge 0 1).normNetLapMatrix 2 3 = 1 / Real.sqrt 8 := by
          rw [(Γ.deleteEdge 0 1).normNetLapMatrix_apply_of_adj hdad23, hd2, hd3]
          simp [hs23, hsqrt24]
        have hN24 : (Γ.deleteEdge 0 1).normNetLapMatrix 2 4 = 1 / Real.sqrt 8 := by
          rw [(Γ.deleteEdge 0 1).normNetLapMatrix_apply_of_adj hdad24, hd2, hd4]
          simp [hs24, hsqrt24]
        have hN03 : (Γ.deleteEdge 0 1).normNetLapMatrix 0 3 = 0 :=
          (Γ.deleteEdge 0 1).normNetLapMatrix_apply_of_ne_not_adj (by decide) hdnad03
        have hN04 : (Γ.deleteEdge 0 1).normNetLapMatrix 0 4 = 0 :=
          (Γ.deleteEdge 0 1).normNetLapMatrix_apply_of_ne_not_adj (by decide) hdnad04
        have hN13 : (Γ.deleteEdge 0 1).normNetLapMatrix 1 3 = 0 :=
          (Γ.deleteEdge 0 1).normNetLapMatrix_apply_of_ne_not_adj (by decide) hdnad13
        have hN14 : (Γ.deleteEdge 0 1).normNetLapMatrix 1 4 = 0 :=
          (Γ.deleteEdge 0 1).normNetLapMatrix_apply_of_ne_not_adj (by decide) hdnad14
        have hN43 : (Γ.deleteEdge 0 1).normNetLapMatrix 4 3 = 1 / 2 :=
          ((Γ.deleteEdge 0 1).isSymm_normNetLapMatrix.apply 4 3).symm.trans hN34
        have hN20 : (Γ.deleteEdge 0 1).normNetLapMatrix 2 0 = 1 / 2 :=
          ((Γ.deleteEdge 0 1).isSymm_normNetLapMatrix.apply 2 0).symm.trans hN02
        have hN21 : (Γ.deleteEdge 0 1).normNetLapMatrix 2 1 = 1 / 2 :=
          ((Γ.deleteEdge 0 1).isSymm_normNetLapMatrix.apply 2 1).symm.trans hN12
        have hN32 : (Γ.deleteEdge 0 1).normNetLapMatrix 3 2 = 1 / Real.sqrt 8 :=
          ((Γ.deleteEdge 0 1).isSymm_normNetLapMatrix.apply 3 2).symm.trans hN23
        have hN42 : (Γ.deleteEdge 0 1).normNetLapMatrix 4 2 = 1 / Real.sqrt 8 :=
          ((Γ.deleteEdge 0 1).isSymm_normNetLapMatrix.apply 4 2).symm.trans hN24
        have hN30 : (Γ.deleteEdge 0 1).normNetLapMatrix 3 0 = 0 :=
          ((Γ.deleteEdge 0 1).isSymm_normNetLapMatrix.apply 3 0).symm.trans hN03
        have hN40 : (Γ.deleteEdge 0 1).normNetLapMatrix 4 0 = 0 :=
          ((Γ.deleteEdge 0 1).isSymm_normNetLapMatrix.apply 4 0).symm.trans hN04
        have hN31 : (Γ.deleteEdge 0 1).normNetLapMatrix 3 1 = 0 :=
          ((Γ.deleteEdge 0 1).isSymm_normNetLapMatrix.apply 3 1).symm.trans hN13
        have hN41 : (Γ.deleteEdge 0 1).normNetLapMatrix 4 1 = 0 :=
          ((Γ.deleteEdge 0 1).isSymm_normNetLapMatrix.apply 4 1).symm.trans hN14
        have hy0v : (∑ i : Fin 4, c i • ![u₁, u₂, u₃, u₄] i) 0 = u + p + q := by
          simp only [Finset.sum_apply, Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul,
            u₁, u₂, u₃, u₄, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_three]
          change c 0 * 1 + c 1 * 0 + c 2 * 1 + c 3 * 1 = u + p + q; ring
        have hy1v : (∑ i : Fin 4, c i • ![u₁, u₂, u₃, u₄] i) 1 = -u + p + q := by
          simp only [Finset.sum_apply, Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul,
            u₁, u₂, u₃, u₄, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_three]
          change c 0 * -1 + c 1 * 0 + c 2 * 1 + c 3 * 1 = -u + p + q; ring
        have hy2v : (∑ i : Fin 4, c i • ![u₁, u₂, u₃, u₄] i) 2 = -p := by
          simp only [Finset.sum_apply, Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul,
            u₁, u₂, u₃, u₄, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_three]
          change c 0 * 0 + c 1 * 0 + c 2 * -1 + c 3 * 0 = -p; ring
        have hy3v : (∑ i : Fin 4, c i • ![u₁, u₂, u₃, u₄] i) 3 = v + p - q := by
          simp only [Finset.sum_apply, Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul,
            u₁, u₂, u₃, u₄, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_three]
          change c 0 * 0 + c 1 * 1 + c 2 * 1 + c 3 * -1 = v + p - q; ring
        have hy4v : (∑ i : Fin 4, c i • ![u₁, u₂, u₃, u₄] i) 4 = -v + p - q := by
          simp only [Finset.sum_apply, Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul,
            u₁, u₂, u₃, u₄, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_three, Matrix.cons_val_four]
          change c 0 * 0 + c 1 * -1 + c 2 * 1 + c 3 * -1 = -v + p - q; ring
        have h8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
          rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
            Real.sqrt_sq (by norm_num)]
        have hne2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hsum :
            (∑ i : Fin 4, c i • ![u₁, u₂, u₃, u₄] i) ⬝ᵥ
                (Γ.deleteEdge 0 1).normNetLapMatrix *ᵥ (∑ i : Fin 4, c i • ![u₁, u₂, u₃, u₄] i) +
              (3 / 5 : ℝ) * ((∑ i : Fin 4, c i • ![u₁, u₂, u₃, u₄] i) ⬝ᵥ
                (∑ i : Fin 4, c i • ![u₁, u₂, u₃, u₄] i)) =
            -(4 / 5 : ℝ) * u ^ 2 - (9 / 5 : ℝ) * v ^ 2 -
              (3 + Real.sqrt 2) * p ^ 2 - (4 - Real.sqrt 2) * p * q - (3 / 5 : ℝ) * q ^ 2 := by
          simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_five]
          rw [hN00, hN01, hN02, hN03, hN04, hN10, hN11, hN12, hN13, hN14,
            hN20, hN21, hN22, hN23, hN24, hN30, hN31, hN32, hN33, hN34,
            hN40, hN41, hN42, hN43, hN44, hy0v, hy1v, hy2v, hy3v, hy4v, h8]
          field_simp [hne2]
          ring_nf
          rw [hsq2]
          ring
        have hquad_nonpos := butterfly_quad_nonpos u v p q
        linarith)
    simpa using hhigh
  have hidx2 :
      (⟨(⟨3, by decide⟩ : Fin (Fintype.card (Fin 5))).1 - 1,
          Nat.lt_of_lt_of_le (Nat.sub_lt (by decide) Nat.one_pos)
            (⟨3, by decide⟩ : Fin (Fintype.card (Fin 5))).2.le⟩ :
        Fin (Fintype.card (Fin 5))) = ⟨2, by decide⟩ := rfl
  rw [hidx2] at hle
  linarith

/-- Counterexample refuting the lower bound `α_{p-1} ≤ β_p` of Theorem 4.2: on the `5`-vertex
signed graph `⟨butterflyPosGraph, butterflyPosSign⟩` (which has no isolated vertices and positive
edge `0 ~ 1`), deleting `0 ~ 1` yields `α_2 ≥ -1/2 > -3/5 ≥ β_3`. -/
theorem exists_normNetLaplacian_deleteEdge_pos_left_counterexample :
    ∃ (Γ : SignedSimpleGraph (Fin 5)) (_ : DecidableRel Γ.graph.Adj)
      (u v : Fin 5) (p : Fin (Fintype.card (Fin 5))) (hp : 0 < p.1),
      (∀ w : Fin 5, 0 < Γ.graph.degree w) ∧ Γ.graph.Adj u v ∧ Γ.sign s(u, v) = .pos ∧
        ¬ (Γ.isHermitian_normNetLapMatrix.eigenvaluesInc
            ⟨p.1 - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hp Nat.one_pos) p.2.le⟩ ≤
          (Γ.deleteEdge u v).isHermitian_normNetLapMatrix.eigenvaluesInc p) :=
  ⟨⟨butterflyPosGraph, butterflyPosSign⟩, instDecidableRelButterflyPosGraphAdj,
    @exists_normNetLaplacian_deleteEdge_pos_left_counterexample_aux
      ⟨butterflyPosGraph, butterflyPosSign⟩ instDecidableRelButterflyPosGraphAdj rfl⟩

end EdgeDeletion

end SignedSimpleGraph

end Papers.arxiv_2310_11907
