/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leyou Xu, Bo Zhou, "Normalized Laplacian
   eigenvalues of hypergraphs", arXiv:2303.13145, https://arxiv.org/abs/2303.13145. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13145.Basic

import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Spectral Characterization of the Normalized Laplacian of Hypergraphs

Basic spectral theory, zero-eigenvalue multiplicity, trace bounds, and Courant–Fischer variational
characterizations for the normalized Laplacian `ℒ(H)` of finite hypergraphs (`arXiv:2303.13145v3`,
Section 2).

## Main declarations

- **Eigenvalue indexing**:
  `Papers.arxiv_2303_13145.Hypergraph.normLapEig₁_eq_eigenvaluesInc`,
  `Papers.arxiv_2303_13145.Hypergraph.normLapEig₁_one_eq_eigenvalues₀_zero`,
  `Papers.arxiv_2303_13145.Hypergraph.normLapEig₁_last_eq_eigenvaluesInc_zero`,
  `Papers.arxiv_2303_13145.Hypergraph.normLapEig₁_sub_one_eq_eigenvaluesInc_one`.
- **Kernel & multiplicity**:
  `Papers.arxiv_2303_13145.Hypergraph.normLapMatrix_row_eq_zero_of_degree_zero`,
  `Papers.arxiv_2303_13145.Hypergraph.normLapMatrix_col_eq_zero_of_degree_zero`,
  `Papers.arxiv_2303_13145.Hypergraph.HasCardGeTwoEdges.posSemidef_normLapMatrix`,
  `Papers.arxiv_2303_13145.Hypergraph.HasCardGeTwoEdges.normLapEig₀_nonneg`,
  `Papers.arxiv_2303_13145.Hypergraph.HasCardGeTwoEdges.normLapEig₁_nonneg`,
  `Papers.arxiv_2303_13145.Hypergraph.HasCardGeTwoEdges.normLapMatrix_mulVec_sqrtDegVec`,
  `Papers.arxiv_2303_13145.Hypergraph.NoIsolated.sqrtDegVec_ne_zero`,
  `Papers.arxiv_2303_13145.Hypergraph.HasCardGeTwoEdges.normLapEig₁_last_eq_zero`,
  `Papers.arxiv_2303_13145.Hypergraph.compZeroVec`,
  `Hypergraph.HasCardGeTwoEdges.finrank_ker_normLapMatrix_eq_componentCount`,
  `Papers.arxiv_2303_13145.Hypergraph.HasCardGeTwoEdges.card_normLapEig₀_eq_zero_eq_componentCount`,
  and the isolated-vertex zero-multiplicity split
  `HasCardGeTwoEdges.card_normLapEig₀_eq_zero_eq_isolated_add_nonIsolated_components`,
  `Papers.arxiv_2303_13145.Hypergraph.HasCardGeTwoEdges.normLapEig₁_sub_one_pos_iff_isConnected`,
  `Papers.arxiv_2303_13145.Hypergraph.IsConnected.normLapEig₁_sub_one_pos`.
- **Trace & `n / (n - 1)` bounds**:
  `Papers.arxiv_2303_13145.Hypergraph.NoIsolated.sum_normLapEig₁_eq_card`,
  `Papers.arxiv_2303_13145.Hypergraph.NoIsolated.normLapEig₁_sub_one_le_card_div`,
  `Papers.arxiv_2303_13145.Hypergraph.NoIsolated.card_div_le_normLapEig₁_one`.
- **Courant–Fischer & co-degree form**:
  `Hypergraph.HasCardGeTwoEdges.normLapEig₁_eq_maxMinFunctional_modRayleighH`,
  `Hypergraph.HasCardGeTwoEdges.normLapEig₁_eq_minMaxFunctional_modRayleighH`,
  `Papers.arxiv_2303_13145.Hypergraph.NoIsolated.isGreatest_rayleighH_normLapEig₁_one`,
  `Papers.arxiv_2303_13145.Hypergraph.NoIsolated.normLapEig₁_one_eq_sSup_rayleighH`,
  `Papers.arxiv_2303_13145.Hypergraph.NoIsolated.rayleighH_le_normLapEig₁_one`,
  `Papers.arxiv_2303_13145.Hypergraph.NoIsolated.isLeast_rayleighH_normLapEig₁_sub_one`,
  `Papers.arxiv_2303_13145.Hypergraph.NoIsolated.normLapEig₁_sub_one_eq_sInf_rayleighH`,
  `Papers.arxiv_2303_13145.Hypergraph.NoIsolated.normLapEig₁_sub_one_le_rayleighH_of_orth`,
  `Papers.arxiv_2303_13145.Hypergraph.NoIsolated.exists_eigenvector_normLapEig₁_sub_one`,
  `Papers.arxiv_2303_13145.Hypergraph.IsUniform.normLapEig₁_one_eq_sSup_coDegree`,
  `Papers.arxiv_2303_13145.Hypergraph.IsUniform.isGreatest_coDegree_normLapEig₁_one`,
  `Papers.arxiv_2303_13145.Hypergraph.IsUniform.normLapEig₁_sub_one_eq_sInf_coDegree`,
  `Papers.arxiv_2303_13145.Hypergraph.IsUniform.isLeast_coDegree_normLapEig₁_sub_one`,
  `Papers.arxiv_2303_13145.Hypergraph.IsUniform.coDegree_rayleigh_le_normLapEig₁_one`,
  `Papers.arxiv_2303_13145.Hypergraph.IsUniform.normLapEig₁_sub_one_le_coDegree_rayleigh_of_orth`.

## Source correspondence

`main.tex` (`arXiv:2303.13145v3`), Section 2:
- Isolated-vertex zero rows/columns & multiplicity split:
  `normLapMatrix_row_eq_zero_of_degree_zero`, `normLapMatrix_col_eq_zero_of_degree_zero`,
  `HasCardGeTwoEdges.card_normLapEig₀_eq_zero_eq_isolated_add_nonIsolated_components`.
- Theorem 2.1: `HasCardGeTwoEdges.posSemidef_normLapMatrix`,
  `HasCardGeTwoEdges.normLapMatrix_mulVec_sqrtDegVec`, `NoIsolated.sqrtDegVec_ne_zero`,
  `HasCardGeTwoEdges.normLapEig₁_last_eq_zero`,
  `HasCardGeTwoEdges.finrank_ker_normLapMatrix_eq_componentCount`,
  `HasCardGeTwoEdges.card_normLapEig₀_eq_zero_eq_componentCount`,
  `HasCardGeTwoEdges.normLapEig₁_sub_one_pos_iff_isConnected`.
- Trace & `n / (n - 1)` bounds: `NoIsolated.sum_normLapEig₁_eq_card`,
  `NoIsolated.normLapEig₁_sub_one_le_card_div`, `NoIsolated.card_div_le_normLapEig₁_one`.
- Rayleigh–Ritz & Lemma 2.1: `NoIsolated.isGreatest_rayleighH_normLapEig₁_one`,
  `NoIsolated.isLeast_rayleighH_normLapEig₁_sub_one`, `IsUniform.normLapEig₁_one_eq_sSup_coDegree`,
  `IsUniform.normLapEig₁_sub_one_eq_sInf_coDegree`, and inequality/extremum corollaries.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_13145

open scoped InnerProductSpace Matrix
open Finset _root_.Hypergraph

namespace Hypergraph

/-! ### 1. Eigenvalue Indexing and Spectral Bridges -/

section EigenvalueIndexing

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For `1 ≤ i ≤ Fintype.card V`, the `1`-based decreasing normalized Laplacian eigenvalue
`normLapEig₁ H i` equals the ascending eigenvalue of `normLapMatrix H` at index
`Fintype.card V - i`. -/
theorem normLapEig₁_eq_eigenvaluesInc (H : Hypergraph V) {i : ℕ} (hi1 : 1 ≤ i)
    (hin : i ≤ Fintype.card V) :
    normLapEig₁ H i =
      (isHermitian_normLapMatrix H).eigenvaluesInc ⟨Fintype.card V - i, by omega⟩ := by
  rw [normLapEig₁_eq H hi1 hin, normLapEig₀_eq_eigenvaluesInc_rev H]
  congr 1
  ext
  simp only [Fin.val_rev]
  omega

/-- On a nonempty finite vertex type, `normLapEig₁ H 1` equals the largest eigenvalue
`(isHermitian_normLapMatrix H).eigenvalues₀ 0`. -/
theorem normLapEig₁_one_eq_eigenvalues₀_zero [Nonempty V] (H : Hypergraph V) :
    normLapEig₁ H 1 = (isHermitian_normLapMatrix H).eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  rw [normLapEig₁_eq H le_rfl Fintype.card_pos, normLapEig₀_def]

/-- On a nonempty finite vertex type, `normLapEig₁ H (Fintype.card V)` equals the smallest
eigenvalue `(isHermitian_normLapMatrix H).eigenvaluesInc 0`. -/
theorem normLapEig₁_last_eq_eigenvaluesInc_zero [Nonempty V] (H : Hypergraph V) :
    normLapEig₁ H (Fintype.card V) =
      (isHermitian_normLapMatrix H).eigenvaluesInc ⟨0, Fintype.card_pos⟩ := by
  simpa only [Nat.sub_self] using
    normLapEig₁_eq_eigenvaluesInc H Fintype.card_pos le_rfl

/-- When `2 ≤ Fintype.card V`, `normLapEig₁ H (Fintype.card V - 1)` equals the second smallest
eigenvalue `(isHermitian_normLapMatrix H).eigenvaluesInc 1`. -/
theorem normLapEig₁_sub_one_eq_eigenvaluesInc_one (H : Hypergraph V)
    (hcard : 2 ≤ Fintype.card V) :
    normLapEig₁ H (Fintype.card V - 1) =
      (isHermitian_normLapMatrix H).eigenvaluesInc ⟨1, by omega⟩ := by
  have h := normLapEig₁_eq_eigenvaluesInc H (i := Fintype.card V - 1) (by omega) (by omega)
  convert h using 2
  ext
  simp only
  omega

end EigenvalueIndexing

/-! ### 2. Positive Semidefiniteness, Kernel Basis, and Zero-Eigenvalue Multiplicity -/

section KernelDefs

variable {V : Type*}

/-- On a finite nonempty vertex type with `V(H) = Set.univ` and no isolated vertices, the
square-root degree vector `sqrtDegVec H` is nonzero. -/
theorem NoIsolated.sqrtDegVec_ne_zero [Finite V] [Nonempty V] {H : Hypergraph V}
    (hno : NoIsolated H) (hV : V(H) = Set.univ) : sqrtDegVec H ≠ 0 := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  intro h0
  have hv := congrFun h0 v₀
  rw [sqrtDegVec_def, Pi.zero_apply, Real.sqrt_eq_zero (Nat.cast_nonneg _), Nat.cast_eq_zero] at hv
  exact (NoIsolated.degree_pos hno hV v₀).ne' hv

/-- Component kernel vector `u ↦ if u ∈ C then √(modWeight H u) else 0` supported on `C`. -/
noncomputable def compZeroVec (H : Hypergraph V) (C : Set V) : V → ℝ :=
  by classical exact fun u ↦ if u ∈ C then Real.sqrt (modWeight H u) else 0

/-- Definitional unfolding of `Hypergraph.compZeroVec`. -/
lemma compZeroVec_def (H : Hypergraph V) (C : Set V) :
    compZeroVec H C =
      by classical exact fun u ↦ if u ∈ C then Real.sqrt (modWeight H u) else 0 := rfl

@[simp, grind =]
theorem compZeroVec_apply_of_mem (H : Hypergraph V) {C : Set V} {u : V} (hu : u ∈ C) :
    compZeroVec H C u = Real.sqrt (modWeight H u) := by
  classical
  rw [compZeroVec_def]
  exact ite_eq_left hu

@[simp, grind =]
theorem compZeroVec_apply_of_notMem (H : Hypergraph V) {C : Set V} {u : V} (hu : u ∉ C) :
    compZeroVec H C u = 0 := by
  classical
  rw [compZeroVec_def]
  exact ite_eq_right hu

end KernelDefs

section KernelAndZeroMultiplicity

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- If `u` has degree `0` in `H`, then the `u`-th row of `normLapMatrix H` is identically zero. -/
theorem normLapMatrix_row_eq_zero_of_degree_zero (H : Hypergraph V) {u : V}
    (hu : H.degree u = 0) (v : V) : normLapMatrix H u v = 0 := by
  by_cases huv : u = v
  · subst huv; simp [hu]
  · rw [normLapMatrix_apply_of_ne H huv, hu]; simp

/-- If `v` has degree `0` in `H`, then the `v`-th column of `normLapMatrix H` is identically
zero. -/
theorem normLapMatrix_col_eq_zero_of_degree_zero (H : Hypergraph V) {v : V}
    (hv : H.degree v = 0) (u : V) : normLapMatrix H u v = 0 := by
  rw [← (isSymm_normLapMatrix H).apply u v]
  exact normLapMatrix_row_eq_zero_of_degree_zero H hv u

private lemma normLapEig₁_one_eq_eigenvaluesInc_last [Nonempty V] (H : Hypergraph V) :
    normLapEig₁ H 1 =
      (isHermitian_normLapMatrix H).eigenvaluesInc
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
  normLapEig₁_eq_eigenvaluesInc H le_rfl Fintype.card_pos

/-- When every hyperedge has cardinality at least `2`, the normalized Laplacian matrix
`normLapMatrix H` is positive semidefinite. -/
theorem HasCardGeTwoEdges.posSemidef_normLapMatrix {H : Hypergraph V}
    (hge : HasCardGeTwoEdges H) : (normLapMatrix H).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_normLapMatrix H) fun x ↦ ?_
  simpa only [star_trivial, HasCardGeTwoEdges.dotProduct_normLapMatrix_mulVec hge] using
    HasCardGeTwoEdges.rayleighNum_nonneg hge _

/-- Every `0`-based normalized Laplacian eigenvalue of a hypergraph with `HasCardGeTwoEdges` is
nonnegative. -/
theorem HasCardGeTwoEdges.normLapEig₀_nonneg {H : Hypergraph V} (hge : HasCardGeTwoEdges H)
    (i : Fin (Fintype.card V)) : 0 ≤ normLapEig₀ H i := by
  rw [normLapEig₀_def]
  exact (HasCardGeTwoEdges.posSemidef_normLapMatrix hge).eigenvalues₀_nonneg i

/-- Every `1`-based normalized Laplacian eigenvalue `normLapEig₁ H i` (`i : ℕ`) of a hypergraph
with `HasCardGeTwoEdges` is nonnegative. -/
theorem HasCardGeTwoEdges.normLapEig₁_nonneg {H : Hypergraph V} (hge : HasCardGeTwoEdges H)
    (i : ℕ) : 0 ≤ normLapEig₁ H i := by
  rw [normLapEig₁_def]
  split_ifs
  · exact HasCardGeTwoEdges.normLapEig₀_nonneg hge _
  · exact le_rfl

private lemma mulVec_normLapMatrix_eq_zero_of_const_on_edges {H : Hypergraph V}
    (hge : HasCardGeTwoEdges H) {x : V → ℝ}
    (hconst : ∀ e ∈ H.edgeFinset, ∀ u ∈ e, ∀ v ∈ e,
      (invSqrtDegMatrix H *ᵥ x) u = (invSqrtDegMatrix H *ᵥ x) v) :
    normLapMatrix H *ᵥ x = 0 := by
  have hx := (HasCardGeTwoEdges.posSemidef_normLapMatrix hge).dotProduct_mulVec_zero_iff (x := x)
  simp only [star_trivial] at hx
  rw [← hx, HasCardGeTwoEdges.dotProduct_normLapMatrix_mulVec hge, rayleighNum_def]
  refine Finset.sum_eq_zero fun e he ↦ ?_
  have hinner : ∑ u ∈ e, ∑ v ∈ e,
      ((invSqrtDegMatrix H *ᵥ x) u - (invSqrtDegMatrix H *ᵥ x) v) ^ 2 = 0 :=
    Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun v hv ↦ by
      rw [hconst e he u hu v hv, sub_self, sq, mul_zero]
  rw [hinner, mul_zero, mul_zero]

private lemma invSqrtDeg_mulVec_sqrtDegVec_of_degree_ne_zero (H : Hypergraph V) {u : V}
    (hu : H.degree u ≠ 0) : (invSqrtDegMatrix H *ᵥ sqrtDegVec H) u = 1 := by
  rw [invSqrtDegMatrix_def, Matrix.mulVec_diagonal, sqrtDegVec_def]
  have hsq : Real.sqrt (H.degree u) ≠ 0 :=
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hu))).ne'
  exact inv_mul_cancel₀ hsq

/-- Under `HasCardGeTwoEdges`, `sqrtDegVec H` lies in the kernel of `normLapMatrix H`. -/
theorem HasCardGeTwoEdges.normLapMatrix_mulVec_sqrtDegVec {H : Hypergraph V}
    (hge : HasCardGeTwoEdges H) : normLapMatrix H *ᵥ sqrtDegVec H = 0 := by
  refine mulVec_normLapMatrix_eq_zero_of_const_on_edges hge fun e he u hu v hv ↦ ?_
  have heE : (e : Set V) ∈ E(H) := mem_edgeFinset.mp he
  have hdu : H.degree u ≠ 0 := (H.degree_pos_of_mem_edge (Set.toFinite V(H)) heE hu).ne'
  have hdv : H.degree v ≠ 0 := (H.degree_pos_of_mem_edge (Set.toFinite V(H)) heE hv).ne'
  rw [invSqrtDeg_mulVec_sqrtDegVec_of_degree_ne_zero H hdu,
    invSqrtDeg_mulVec_sqrtDegVec_of_degree_ne_zero H hdv]

/-- On any nonempty finite vertex type, the smallest normalized Laplacian eigenvalue
`normLapEig₁ H (Fintype.card V)` equals `0` under `HasCardGeTwoEdges`. -/
theorem HasCardGeTwoEdges.normLapEig₁_last_eq_zero [Nonempty V] {H : Hypergraph V}
    (hge : HasCardGeTwoEdges H) : normLapEig₁ H (Fintype.card V) = 0 := by
  have hex : ∃ z : V → ℝ, z ≠ 0 ∧ normLapMatrix H *ᵥ z = 0 := by
    by_cases hdeg : ∃ v : V, H.degree v = 0
    · obtain ⟨v, hv⟩ := hdeg
      refine ⟨Pi.single v 1, ?_, ?_⟩
      · intro h0
        simpa using congrFun h0 v
      · ext u
        simp only [Matrix.mulVec_single_one, Matrix.col_apply, Pi.zero_apply]
        exact normLapMatrix_col_eq_zero_of_degree_zero H hv u
    · push Not at hdeg
      obtain ⟨v₀⟩ := ‹Nonempty V›
      refine ⟨sqrtDegVec H, fun h0 ↦ ?_, HasCardGeTwoEdges.normLapMatrix_mulVec_sqrtDegVec hge⟩
      have hv := congrFun h0 v₀
      rw [sqrtDegVec_def, Pi.zero_apply, Real.sqrt_eq_zero (Nat.cast_nonneg _),
        Nat.cast_eq_zero] at hv
      exact hdeg v₀ hv
  obtain ⟨z, hz0, hmul⟩ := hex
  have hray : Matrix.rayleighQuotient (normLapMatrix H) z = 0 := by
    rw [Matrix.rayleighQuotient_def, hmul, dotProduct_zero, zero_div]
  have hle := (isHermitian_normLapMatrix H).eigenvaluesInc_zero_le_rayleighQuotient hz0
  rw [hray, ← normLapEig₁_last_eq_eigenvaluesInc_zero H] at hle
  exact le_antisymm hle (HasCardGeTwoEdges.normLapEig₁_nonneg hge (Fintype.card V))

/-- Every connected component `C ∈ H.components` gives a kernel vector `compZeroVec H C` of
`normLapMatrix H`. -/
theorem HasCardGeTwoEdges.compZeroVec_mem_ker {H : Hypergraph V} (hge : HasCardGeTwoEdges H)
    {C : Set V} (hC : C ∈ H.components) :
    compZeroVec H C ∈ LinearMap.ker (normLapMatrix H).mulVecLin := by
  classical
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  refine mulVec_normLapMatrix_eq_zero_of_const_on_edges hge fun e he u hu v hv ↦ ?_
  have heE : (e : Set V) ∈ E(H) := mem_edgeFinset.mp he
  have hdu : H.degree u ≠ 0 := (H.degree_pos_of_mem_edge (Set.toFinite V(H)) heE hu).ne'
  have hdv : H.degree v ≠ 0 := (H.degree_pos_of_mem_edge (Set.toFinite V(H)) heE hv).ne'
  have hinv : ∀ w : V, H.degree w ≠ 0 →
      (invSqrtDegMatrix H *ᵥ compZeroVec H C) w = if w ∈ C then 1 else 0 := fun w hw ↦ by
    rw [invSqrtDegMatrix_def, Matrix.mulVec_diagonal]
    have hm : modWeight H w = H.degree w := by rw [modWeight_def, ite_eq_right hw]
    have hsq : Real.sqrt (H.degree w) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hw))).ne'
    by_cases hwC : w ∈ C
    · rw [compZeroVec_apply_of_mem H hwC, ite_eq_left hwC, hm, inv_mul_cancel₀ hsq]
    · rw [compZeroVec_apply_of_notMem H hwC, ite_eq_right hwC, mul_zero]
  rw [hinv u hdu, hinv v hdv]
  obtain ⟨w, -, rfl⟩ := mem_components_iff.mp hC
  have huv : H.VertReachable u v := VertReachable.of_mem_edgeSet heE hu hv
  have hiff : u ∈ H.componentOf w ↔ v ∈ H.componentOf w := by
    simp only [mem_componentOf_iff]
    exact ⟨fun h ↦ h.trans huv, fun h ↦ h.trans huv.symm⟩
  simp only [hiff]

private lemma invSqrtDeg_eq_of_vertReachable_of_ker {H : Hypergraph V}
    (hge : HasCardGeTwoEdges H) {x : V → ℝ} (hx : normLapMatrix H *ᵥ x = 0)
    {u v : V} (huv : H.VertReachable u v) :
    (invSqrtDegMatrix H *ᵥ x) u = (invSqrtDegMatrix H *ᵥ x) v := by
  let y : V → ℝ := invSqrtDegMatrix H *ᵥ x
  have hray : rayleighNum H y = 0 := by
    rw [← HasCardGeTwoEdges.dotProduct_normLapMatrix_mulVec hge x, hx, dotProduct_zero]
  have hedge : ∀ e ∈ H.edgeFinset, ∀ a ∈ e, ∀ b ∈ e, y a = y b := by
    rw [rayleighNum_def] at hray
    have hnn : ∀ e ∈ H.edgeFinset,
        0 ≤ ((#e : ℝ) - 1)⁻¹ * (2⁻¹ * ∑ a ∈ e, ∑ b ∈ e, (y a - y b) ^ 2) := fun e he ↦ by
      have hc : (2 : ℝ) ≤ (#e : ℝ) := by
        exact_mod_cast HasCardGeTwoEdges.card_ge_two_of_mem_edgeFinset hge he
      exact mul_nonneg (inv_nonneg.mpr (by linarith))
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          sq_nonneg _))
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hray
    intro e he a ha b hb
    have he0 := hall e he
    have hc : (2 : ℝ) ≤ (#e : ℝ) := by
      exact_mod_cast HasCardGeTwoEdges.card_ge_two_of_mem_edgeFinset hge he
    have hpos1 : ((#e : ℝ) - 1)⁻¹ ≠ 0 := inv_ne_zero (by linarith)
    have hsum0 : ∑ u' ∈ e, ∑ v' ∈ e, (y u' - y v') ^ 2 = 0 :=
      mul_left_cancel₀ (by positivity : (2 : ℝ)⁻¹ ≠ 0) (mul_left_cancel₀ hpos1 (by simpa using he0))
    have ha0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 a ha
    have hab0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp ha0 b hb
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hab0)
  have hrel : Relation.ReflTransGen H.Adj u v := ((vertReachable_def _ _ _).mp huv).2.2
  clear huv
  induction hrel with
  | refl => rfl
  | @tail a b _ hadj ih =>
    obtain ⟨e, he, hae, hbe⟩ := hadj
    let ef : Finset V := (Set.toFinite e).toFinset
    have hef : ef ∈ H.edgeFinset := mem_edgeFinset.mpr (by simpa [ef] using he)
    exact ih.trans (hedge ef hef a (by simpa [ef] using hae) b (by simpa [ef] using hbe))

private lemma div_sqrt_modWeight_eq_on_component {H : Hypergraph V}
    (hge : HasCardGeTwoEdges H) {x : V → ℝ} (hx : normLapMatrix H *ᵥ x = 0)
    {C : Set V} (hC : C ∈ H.components) {u v : V} (hu : u ∈ C) (hv : v ∈ C) :
    x u / Real.sqrt (modWeight H u) = x v / Real.sqrt (modWeight H v) := by
  by_cases huv : u = v
  · subst huv; rfl
  · obtain ⟨w, -, rfl⟩ := mem_components_iff.mp hC
    have hru : H.VertReachable w u := mem_componentOf_iff.mp hu
    have hrv : H.VertReachable w v := mem_componentOf_iff.mp hv
    have hr : H.VertReachable u v := hru.symm.trans hrv
    have hdeg_pos : ∀ {a b : V}, a ≠ b → H.VertReachable a b → 0 < H.degree a := by
      intro a b hab hrel
      rcases (vertReachable_def _ _ _).mp hrel with ⟨_, _, hrt⟩
      rcases Relation.ReflTransGen.cases_head hrt with rfl | ⟨c, hadj, -⟩
      · exact (hab rfl).elim
      · obtain ⟨e, he, hae, -⟩ := hadj
        exact H.degree_pos_of_mem_edge (Set.toFinite V(H)) he hae
    have hdu : 0 < H.degree u := hdeg_pos huv hr
    have hdv : 0 < H.degree v := hdeg_pos (Ne.symm huv) hr.symm
    have hinv_eq : ∀ z : V, 0 < H.degree z →
        x z / Real.sqrt (modWeight H z) = (invSqrtDegMatrix H *ᵥ x) z := fun z hz ↦ by
      rw [invSqrtDegMatrix_def, Matrix.mulVec_diagonal, modWeight_def, ite_eq_right hz.ne',
        div_eq_inv_mul]
    rw [hinv_eq u hdu, hinv_eq v hdv]
    exact invSqrtDeg_eq_of_vertReachable_of_ker hge hx hr

/-- Under `HasCardGeTwoEdges` and `V(H) = Set.univ`, the kernel dimension of `normLapMatrix H`
equals `H.componentCount`. -/
theorem HasCardGeTwoEdges.finrank_ker_normLapMatrix_eq_componentCount {H : Hypergraph V}
    (hge : HasCardGeTwoEdges H) (hV : V(H) = Set.univ) :
    Module.finrank ℝ (LinearMap.ker (normLapMatrix H).mulVecLin) = H.componentCount := by
  classical
  let K := LinearMap.ker (normLapMatrix H).mulVecLin
  let F : Finset (Set V) := (H.finite_components (Set.toFinite V(H))).toFinset
  have hF_mem : ∀ C : Set V, C ∈ F ↔ C ∈ H.components := fun C ↦
    Set.Finite.mem_toFinset _
  let v : F → K := fun C ↦
    ⟨compZeroVec H C.1, HasCardGeTwoEdges.compZeroVec_mem_ker hge ((hF_mem C.1).mp C.2)⟩
  let rep : F → V := fun C ↦ (H.nonempty_of_mem_components ((hF_mem C.1).mp C.2)).some
  have hrep_mem : ∀ C : F, rep C ∈ C.1 := fun C ↦
    (H.nonempty_of_mem_components ((hF_mem C.1).mp C.2)).some_mem
  have hv_li : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc C₀
    have hval : (∑ C : F, c C • compZeroVec H C.1) = 0 := by
      have h0 := congrArg Subtype.val hc
      simpa only [Submodule.coe_sum, Submodule.coe_smul, ZeroMemClass.coe_zero, v] using h0
    have hcoord := congrFun hval (rep C₀)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcoord
    rw [Finset.sum_eq_single C₀] at hcoord
    · rw [compZeroVec_apply_of_mem H (hrep_mem C₀)] at hcoord
      have hsq : Real.sqrt (modWeight H (rep C₀)) ≠ 0 :=
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (one_le_modWeight H (rep C₀)))).ne'
      exact (mul_eq_zero.mp hcoord).resolve_right hsq
    · intro C _ hne
      have hdisj : Disjoint C.1 C₀.1 :=
        H.pairwiseDisjoint_components ((hF_mem C.1).mp C.2) ((hF_mem C₀.1).mp C₀.2)
          (Subtype.coe_ne_coe.mpr hne)
      have hnot : rep C₀ ∉ C.1 := fun hmem ↦
        Set.disjoint_left.mp hdisj hmem (hrep_mem C₀)
      rw [compZeroVec_apply_of_notMem H hnot, mul_zero]
    · intro hnot
      exact (hnot (Finset.mem_univ C₀)).elim
  have hv_sp : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    rintro ⟨x, hx⟩ _
    have hmul : normLapMatrix H *ᵥ x = 0 := by
      simpa only [Matrix.mulVecLin_apply] using LinearMap.mem_ker.mp hx
    let c : F → ℝ := fun C ↦ x (rep C) / Real.sqrt (modWeight H (rep C))
    have hsum : (⟨x, hx⟩ : K) = ∑ C : F, c C • v C := by
      ext u
      have hcoe : ((∑ C : F, c C • v C : K) : V → ℝ) u =
          ∑ C : F, c C * compZeroVec H C.1 u := by
        simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, v]
      rw [hcoe]
      let C₀ : F := ⟨H.componentOf u,
        (hF_mem _).mpr (H.componentOf_mem_components (hV ▸ Set.mem_univ u))⟩
      have huC₀ : u ∈ C₀.1 := H.mem_componentOf_self (hV ▸ Set.mem_univ u)
      symm
      rw [Finset.sum_eq_single C₀]
      · rw [compZeroVec_apply_of_mem H huC₀]
        have heq := div_sqrt_modWeight_eq_on_component hge hmul ((hF_mem C₀.1).mp C₀.2)
          (hrep_mem C₀) huC₀
        have hsq : Real.sqrt (modWeight H u) ≠ 0 :=
          (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (one_le_modWeight H u))).ne'
        rw [show c C₀ = x (rep C₀) / Real.sqrt (modWeight H (rep C₀)) from rfl, heq,
          div_mul_cancel₀ _ hsq]
      · intro C _ hne
        have hnot : u ∉ C.1 := fun huC ↦
          hne (Subtype.ext (H.componentOf_eq_of_mem_components ((hF_mem C.1).mp C.2) huC).symm)
        rw [compZeroVec_apply_of_notMem H hnot, mul_zero]
      · intro hnot
        exact (hnot (Finset.mem_univ C₀)).elim
    rw [hsum]
    exact Submodule.sum_mem _ fun C _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨C, rfl⟩)
  let b := Module.Basis.mk hv_li hv_sp
  rw [Module.finrank_eq_card_basis b, Fintype.card_coe, componentCount_def,
    Set.ncard_eq_toFinset_card H.components (H.finite_components (Set.toFinite V(H)))]

/-- Under `HasCardGeTwoEdges` and `V(H) = Set.univ`, the multiplicity of `0` among the normalized
Laplacian eigenvalues equals `H.componentCount`. -/
theorem HasCardGeTwoEdges.card_normLapEig₀_eq_zero_eq_componentCount {H : Hypergraph V}
    (hge : HasCardGeTwoEdges H) (hV : V(H) = Set.univ) :
    #{i : Fin (Fintype.card V) | normLapEig₀ H i = 0} = H.componentCount := by
  have hrk := (isHermitian_normLapMatrix H).rank_eq_card_non_zero_eigenvalues₀
  have hrn := LinearMap.finrank_range_add_finrank_ker (normLapMatrix H).mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, Matrix.range_mulVecLin,
    ← (normLapMatrix H).rank_eq_finrank_span_cols, hrk,
    HasCardGeTwoEdges.finrank_ker_normLapMatrix_eq_componentCount hge hV] at hrn
  have hpart : Fintype.card {i : Fin (Fintype.card V) //
      (isHermitian_normLapMatrix H).eigenvalues₀ i ≠ 0} +
      #{i : Fin (Fintype.card V) | normLapEig₀ H i = 0} = Fintype.card V := by
    rw [Fintype.card_subtype]
    have hcard_eq :
        #{i : Fin (Fintype.card V) | ¬ (isHermitian_normLapMatrix H).eigenvalues₀ i ≠ 0} =
        #{i : Fin (Fintype.card V) | normLapEig₀ H i = 0} :=
      congrArg Finset.card (Finset.filter_congr fun i _ ↦ by rw [not_not, normLapEig₀_def])
    rw [← hcard_eq]
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (Fintype.card V))))
        (p := fun i ↦ (isHermitian_normLapMatrix H).eigenvalues₀ i ≠ 0)
  omega

omit [Fintype V] [DecidableEq V] in
private lemma componentOf_eq_singleton_of_isIsolated {H : Hypergraph V} {v : V} (hv : v ∈ V(H))
    (hiso : H.IsIsolated v) : H.componentOf v = {v} := by
  ext w
  rw [mem_componentOf_iff, vertReachable_def, Set.mem_singleton_iff]
  refine ⟨?_, by rintro rfl; exact ⟨hv, hv, .refl⟩⟩
  rintro ⟨-, -, hrel⟩
  induction hrel with
  | refl => rfl
  | tail _ hadj ih =>
    obtain rfl := ih
    obtain ⟨e, he, hve, -⟩ := hadj
    exact (hiso e he hve).elim

omit [Fintype V] [DecidableEq V] in
private lemma components_not_exists_edge_eq_image_isIsolated {H : Hypergraph V}
    (hge : HasCardGeTwoEdges H) (hV : V(H) = Set.univ) :
    {C ∈ H.components | ¬ ∃ e ∈ E(H), e ⊆ C} =
      (fun v : V ↦ ({v} : Set V)) '' {v : V | H.IsIsolated v} := by
  ext C
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hC, hno_e⟩
    obtain ⟨u, hu⟩ := H.nonempty_of_mem_components hC
    have huV : u ∈ V(H) := hV ▸ Set.mem_univ u
    have hCu : H.componentOf u = C := H.componentOf_eq_of_mem_components hC hu
    have hiso : H.IsIsolated u := fun e he hue ↦
      hno_e ⟨e, he, hCu ▸ H.subset_componentOf_of_mem_edgeSet he hue⟩
    exact ⟨u, hiso, (componentOf_eq_singleton_of_isIsolated huV hiso).symm.trans hCu⟩
  · rintro ⟨v, hiso, rfl⟩
    have hvV : v ∈ V(H) := hV ▸ Set.mem_univ v
    refine ⟨componentOf_eq_singleton_of_isIsolated hvV hiso ▸ H.componentOf_mem_components hvV, ?_⟩
    rintro ⟨e, he, he_sub⟩
    have hle : e.ncard ≤ ({v} : Set V).ncard :=
      Set.ncard_le_ncard he_sub (Set.finite_singleton v)
    rw [Set.ncard_singleton] at hle
    have := (hge e he).2
    omega

/-- Under `HasCardGeTwoEdges` and `V(H) = Set.univ`, the multiplicity of `0` among the normalized
Laplacian eigenvalues equals the number of isolated vertices of `H` plus the number of connected
components of `H` containing at least one hyperedge. -/
theorem HasCardGeTwoEdges.card_normLapEig₀_eq_zero_eq_isolated_add_nonIsolated_components
    {H : Hypergraph V} (hge : HasCardGeTwoEdges H) (hV : V(H) = Set.univ) :
    #{i : Fin (Fintype.card V) | normLapEig₀ H i = 0} =
      {v : V | H.IsIsolated v}.ncard + {C ∈ H.components | ∃ e ∈ E(H), e ⊆ C}.ncard := by
  let S₁ : Set (Set V) := {C ∈ H.components | ¬ ∃ e ∈ E(H), e ⊆ C}
  let S₂ : Set (Set V) := {C ∈ H.components | ∃ e ∈ E(H), e ⊆ C}
  have hunion : S₁ ∪ S₂ = H.components := by
    ext C
    simp only [S₁, S₂, Set.mem_union, Set.mem_sep_iff]
    tauto
  have hdisj : Disjoint S₁ S₂ :=
    Set.disjoint_left.mpr fun _ hC₁ hC₂ ↦ hC₁.2 hC₂.2
  have hfin : H.components.Finite := H.finite_components (Set.toFinite V(H))
  calc #{i : Fin (Fintype.card V) | normLapEig₀ H i = 0}
      = H.components.ncard :=
          HasCardGeTwoEdges.card_normLapEig₀_eq_zero_eq_componentCount hge hV
    _ = (S₁ ∪ S₂).ncard := by rw [hunion]
    _ = S₁.ncard + S₂.ncard :=
          Set.ncard_union_eq hdisj (hfin.subset fun _ h ↦ h.1) (hfin.subset fun _ h ↦ h.1)
    _ = {v : V | H.IsIsolated v}.ncard + {C ∈ H.components | ∃ e ∈ E(H), e ⊆ C}.ncard := by
          congr 1
          rw [show S₁ = {C ∈ H.components | ¬ ∃ e ∈ E(H), e ⊆ C} from rfl,
            components_not_exists_edge_eq_image_isIsolated hge hV,
            Set.ncard_image_of_injective _ Set.singleton_injective]

/-- Under `HasCardGeTwoEdges` and `V(H) = Set.univ`, the multiplicity of `0` among the normalized
Laplacian eigenvalues equals `#{v : V | H.degree v = 0}` plus the number of connected components
of `H` containing at least one hyperedge. -/
theorem HasCardGeTwoEdges.card_normLapEig₀_eq_zero_eq_card_degree_zero_add_nonIsolated_components
    {H : Hypergraph V} (hge : HasCardGeTwoEdges H) (hV : V(H) = Set.univ) :
    #{i : Fin (Fintype.card V) | normLapEig₀ H i = 0} =
      #{v : V | H.degree v = 0} + {C ∈ H.components | ∃ e ∈ E(H), e ⊆ C}.ncard := by
  rw [HasCardGeTwoEdges.card_normLapEig₀_eq_zero_eq_isolated_add_nonIsolated_components hge hV]
  congr 1
  rw [← Set.ncard_coe_finset]
  congr 1
  ext v
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  exact (H.degree_eq_zero_iff_isIsolated (H.finite_incEdges (Set.toFinite V(H)) v)).symm

/-- Under `HasCardGeTwoEdges`, `V(H) = Set.univ`, and `2 ≤ Fintype.card V`, the second smallest
normalized Laplacian eigenvalue `normLapEig₁ H (Fintype.card V - 1)` is positive if and only if
`H` is connected. -/
theorem HasCardGeTwoEdges.normLapEig₁_sub_one_pos_iff_isConnected {H : Hypergraph V}
    (hge : HasCardGeTwoEdges H) (hV : V(H) = Set.univ) (hcard : 2 ≤ Fintype.card V) :
    0 < normLapEig₁ H (Fintype.card V - 1) ↔ H.IsConnected := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hlast : normLapEig₀ H ⟨Fintype.card V - 1, by omega⟩ = 0 := by
    rw [← normLapEig₁_eq H (by omega) le_rfl]
    exact HasCardGeTwoEdges.normLapEig₁_last_eq_zero hge
  have hsub : normLapEig₁ H (Fintype.card V - 1) =
      normLapEig₀ H ⟨Fintype.card V - 2, by omega⟩ :=
    normLapEig₁_eq H (by omega) (by omega)
  rw [H.isConnected_iff_componentCount_eq_one,
    ← HasCardGeTwoEdges.card_normLapEig₀_eq_zero_eq_componentCount hge hV, hsub]
  constructor
  · intro hpos
    have hfilt : (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ normLapEig₀ H i = 0) =
        {⟨Fintype.card V - 1, by omega⟩} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun hi0 ↦ Fin.ext ?_, fun hi ↦ hi ▸ hlast⟩
      by_contra hne_i
      dsimp only at hne_i
      have hle : i ≤ ⟨Fintype.card V - 2, by omega⟩ := by
        rw [Fin.le_def]
        change i.1 ≤ Fintype.card V - 2
        have := i.2
        omega
      have hge0 : 0 < normLapEig₀ H i :=
        lt_of_lt_of_le hpos (normLapEig₀_antitone H hle)
      exact hge0.ne' hi0
    rw [hfilt, Finset.card_singleton]
  · intro hcard1
    refine lt_of_le_of_ne (HasCardGeTwoEdges.normLapEig₀_nonneg hge _) (Ne.symm fun hzero ↦ ?_)
    have hne12 : (⟨Fintype.card V - 2, by omega⟩ : Fin (Fintype.card V)) ≠
        ⟨Fintype.card V - 1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp only at this; omega
    have h2le : 2 ≤ #{i : Fin (Fintype.card V) | normLapEig₀ H i = 0} := by
      refine (Finset.card_pair hne12).symm.trans_le (Finset.card_le_card ?_)
      simp [Finset.insert_subset_iff, hzero, hlast]
    omega

/-- In a connected finite hypergraph with `HasCardGeTwoEdges`, `V(H) = Set.univ`, and
`2 ≤ Fintype.card V`, the second smallest normalized Laplacian eigenvalue is strictly positive. -/
theorem IsConnected.normLapEig₁_sub_one_pos {H : Hypergraph V} (hc : H.IsConnected)
    (hge : HasCardGeTwoEdges H) (hV : V(H) = Set.univ) (hcard : 2 ≤ Fintype.card V) :
    0 < normLapEig₁ H (Fintype.card V - 1) :=
  (HasCardGeTwoEdges.normLapEig₁_sub_one_pos_iff_isConnected hge hV hcard).mpr hc

end KernelAndZeroMultiplicity

/-! ### 3. Trace Identity and `n / (n - 1)` Spectral Bounds -/

section TraceBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Under `NoIsolated H` and `V(H) = Set.univ`, the sum of all `1`-based normalized Laplacian
eigenvalues equals `Fintype.card V`. -/
theorem NoIsolated.sum_normLapEig₁_eq_card {H : Hypergraph V} (hno : NoIsolated H)
    (hV : V(H) = Set.univ) :
    ∑ i ∈ Finset.Icc 1 (Fintype.card V), normLapEig₁ H i = (Fintype.card V : ℝ) := by
  rw [sum_normLapEig₁_eq_trace H, NoIsolated.trace_normLapMatrix hno hV]

private lemma sum_Icc_sub_one_normLapEig₁ [Nonempty V] {H : Hypergraph V}
    (hno : NoIsolated H) (hge : HasCardGeTwoEdges H) (hV : V(H) = Set.univ) :
    ∑ i ∈ Finset.Icc 1 (Fintype.card V - 1), normLapEig₁ H i = (Fintype.card V : ℝ) := by
  have hcard : 2 ≤ Fintype.card V := NoIsolated.two_le_card hno hge hV
  have hsplit : Finset.Icc 1 (Fintype.card V) =
      insert (Fintype.card V) (Finset.Icc 1 (Fintype.card V - 1)) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hsum := NoIsolated.sum_normLapEig₁_eq_card hno hV
  rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
    HasCardGeTwoEdges.normLapEig₁_last_eq_zero hge, zero_add] at hsum
  exact hsum

omit [DecidableEq V] in
private lemma card_Icc_sub_one_cast (hcard : 2 ≤ Fintype.card V) :
    (0 : ℝ) < (Fintype.card V : ℝ) - 1 ∧
      ((#(Finset.Icc 1 (Fintype.card V - 1)) : ℕ) : ℝ) = (Fintype.card V : ℝ) - 1 := by
  refine ⟨sub_pos.mpr (by exact_mod_cast hcard : (1 : ℝ) < Fintype.card V), ?_⟩
  rw [Nat.card_Icc]
  have hsub : Fintype.card V - 1 + 1 - 1 = Fintype.card V - 1 := by omega
  rw [hsub, Nat.cast_sub (by omega), Nat.cast_one]

/-- Under `[Nonempty V]`, `NoIsolated H`, `HasCardGeTwoEdges H`, and `V(H) = Set.univ`,
`normLapEig₁ H (Fintype.card V - 1) ≤ Fintype.card V / (Fintype.card V - 1)`. -/
theorem NoIsolated.normLapEig₁_sub_one_le_card_div [Nonempty V] {H : Hypergraph V}
    (hno : NoIsolated H) (hge : HasCardGeTwoEdges H) (hV : V(H) = Set.univ) :
    normLapEig₁ H (Fintype.card V - 1) ≤ (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) := by
  obtain ⟨hden_pos, hnat⟩ := card_Icc_sub_one_cast (NoIsolated.two_le_card hno hge hV)
  rw [le_div_iff₀ hden_pos]
  have hle : ∑ _i ∈ Finset.Icc 1 (Fintype.card V - 1), normLapEig₁ H (Fintype.card V - 1) ≤
      ∑ i ∈ Finset.Icc 1 (Fintype.card V - 1), normLapEig₁ H i :=
    Finset.sum_le_sum fun i hi ↦ have hi' := Finset.mem_Icc.mp hi
      normLapEig₁_antitone_on H hi'.1 hi'.2 (Nat.sub_le _ _)
  rw [Finset.sum_const, nsmul_eq_mul, sum_Icc_sub_one_normLapEig₁ hno hge hV, hnat, mul_comm]
    at hle
  exact hle

/-- Under `[Nonempty V]`, `NoIsolated H`, `HasCardGeTwoEdges H`, and `V(H) = Set.univ`,
`Fintype.card V / (Fintype.card V - 1) ≤ normLapEig₁ H 1`. -/
theorem NoIsolated.card_div_le_normLapEig₁_one [Nonempty V] {H : Hypergraph V}
    (hno : NoIsolated H) (hge : HasCardGeTwoEdges H) (hV : V(H) = Set.univ) :
    (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) ≤ normLapEig₁ H 1 := by
  obtain ⟨hden_pos, hnat⟩ := card_Icc_sub_one_cast (NoIsolated.two_le_card hno hge hV)
  rw [div_le_iff₀ hden_pos]
  have hle : ∑ i ∈ Finset.Icc 1 (Fintype.card V - 1), normLapEig₁ H i ≤
      ∑ _i ∈ Finset.Icc 1 (Fintype.card V - 1), normLapEig₁ H 1 :=
    Finset.sum_le_sum fun i hi ↦ have hi' := Finset.mem_Icc.mp hi
      normLapEig₁_antitone_on H le_rfl hi'.1 (hi'.2.trans (Nat.sub_le _ _))
  rw [Finset.sum_const, nsmul_eq_mul, sum_Icc_sub_one_normLapEig₁ hno hge hV, hnat, mul_comm]
    at hle
  exact hle

end TraceBounds

/-! ### 4. Courant–Fischer Bridges and Uniform Co-Degree Characterization -/

section CourantFischerBridges

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma map_top_modSqrtLinearEquiv (H : Hypergraph V) :
    (⊤ : Submodule ℝ (V → ℝ)).map (modSqrtLinearEquiv H).toLinearMap = ⊤ := by
  rw [← LinearMap.range_eq_map, LinearEquiv.range]

/-- Under `HasCardGeTwoEdges`, for `1 ≤ i ≤ Fintype.card V`, the `1`-based normalized Laplacian
eigenvalue `normLapEig₁ H i` equals `Matrix.maxMinFunctional (modRayleighH H) i`. -/
theorem HasCardGeTwoEdges.normLapEig₁_eq_maxMinFunctional_modRayleighH {H : Hypergraph V}
    (hge : HasCardGeTwoEdges H) {i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ Fintype.card V) :
    normLapEig₁ H i = Matrix.maxMinFunctional (modRayleighH H) i := by
  rw [normLapEig₁_eq_eigenvaluesInc H hi1 hin,
    (isHermitian_normLapMatrix H).eigenvaluesInc_eq_maxMinFunctional]
  have hdim : Fintype.card V - (Fintype.card V - i) = i := by omega
  rw [hdim, ← Matrix.maxMinSubspaceFunctional_top, ← map_top_modSqrtLinearEquiv H,
    Matrix.maxMinSubspaceFunctional_map_linearEquiv, Matrix.maxMinSubspaceFunctional_top]
  congr 1
  funext y
  exact HasCardGeTwoEdges.rayleighQuotient_normLapMatrix_modSqrt hge y

/-- Under `HasCardGeTwoEdges`, for `1 ≤ i ≤ Fintype.card V`, the `1`-based normalized Laplacian
eigenvalue `normLapEig₁ H i` equals
`Matrix.minMaxFunctional (modRayleighH H) (Fintype.card V - i + 1)`. -/
theorem HasCardGeTwoEdges.normLapEig₁_eq_minMaxFunctional_modRayleighH {H : Hypergraph V}
    (hge : HasCardGeTwoEdges H) {i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ Fintype.card V) :
    normLapEig₁ H i = Matrix.minMaxFunctional (modRayleighH H) (Fintype.card V - i + 1) := by
  rw [normLapEig₁_eq_eigenvaluesInc H hi1 hin,
    (isHermitian_normLapMatrix H).eigenvaluesInc_eq_minMaxFunctional]
  rw [← Matrix.minMaxSubspaceFunctional_top, ← map_top_modSqrtLinearEquiv H,
    Matrix.minMaxSubspaceFunctional_map_linearEquiv, Matrix.minMaxSubspaceFunctional_top]
  congr 1
  funext y
  exact HasCardGeTwoEdges.rayleighQuotient_normLapMatrix_modSqrt hge y

omit [Fintype V] in
private lemma sqrtDegMatrix_eq_modSqrtMatrix [Finite V] {H : Hypergraph V} (hno : NoIsolated H)
    (hV : V(H) = Set.univ) : sqrtDegMatrix H = modSqrtMatrix H := by
  rw [sqrtDegMatrix_def, modSqrtMatrix_def]
  congr 1
  funext u
  rw [NoIsolated.modWeight_eq_degree hno hV u]

private lemma sqrtDegMatrix_mulVec_dotProduct_sqrtDegVec (H : Hypergraph V) (y : V → ℝ) :
    (sqrtDegMatrix H *ᵥ y) ⬝ᵥ sqrtDegVec H = ∑ u : V, (H.degree u : ℝ) * y u := by
  rw [dotProduct]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [sqrtDegMatrix_def, Matrix.mulVec_diagonal, sqrtDegVec_def]
  calc Real.sqrt (H.degree u) * y u * Real.sqrt (H.degree u)
      = (Real.sqrt (H.degree u) * Real.sqrt (H.degree u)) * y u := by ring
    _ = (H.degree u : ℝ) * y u := by rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]

private lemma sqrtDegMatrix_mulVec_ne_zero {H : Hypergraph V} (hno : NoIsolated H)
    (hV : V(H) = Set.univ) {y : V → ℝ} (hy : y ≠ 0) : sqrtDegMatrix H *ᵥ y ≠ 0 := by
  rw [sqrtDegMatrix_eq_modSqrtMatrix hno hV, ← modSqrtLinearEquiv_apply H]
  exact fun h ↦ hy ((modSqrtLinearEquiv H).injective (h.trans (map_zero _).symm))

/-- Under `[Nonempty V]`, `NoIsolated H`, `HasCardGeTwoEdges H`, and `V(H) = Set.univ`, the
Rayleigh quotient `rayleighH H y` at any nonzero vector `y` is at most `normLapEig₁ H 1`. -/
theorem NoIsolated.rayleighH_le_normLapEig₁_one [Nonempty V] {H : Hypergraph V}
    (hno : NoIsolated H) (hge : HasCardGeTwoEdges H) (hV : V(H) = Set.univ)
    {y : V → ℝ} (hy : y ≠ 0) : rayleighH H y ≤ normLapEig₁ H 1 := by
  rw [← NoIsolated.rayleighQuotient_normLapMatrix_sqrtDeg hge hno hV y,
    normLapEig₁_one_eq_eigenvaluesInc_last H]
  exact (isHermitian_normLapMatrix H).rayleighQuotient_le_eigenvaluesInc_last
    (sqrtDegMatrix_mulVec_ne_zero hno hV hy)

omit [DecidableEq V] in
private lemma ofLp_ne_zero_of_norm_eq_one {u : EuclideanSpace ℝ V} (hu : ‖u‖ = 1) :
    u.ofLp ≠ 0 := fun h0 ↦ by
  have : u = 0 := WithLp.ofLp_injective 2 (by simpa only [WithLp.ofLp_zero] using h0)
  rw [this, norm_zero] at hu; norm_num at hu

private lemma toEuclideanLin_sqrtDegVec_eq_zero {H : Hypergraph V} (hge : HasCardGeTwoEdges H) :
    (normLapMatrix H).toEuclideanLin (WithLp.toLp 2 (sqrtDegVec H)) = 0 := by
  ext u; exact congrFun (HasCardGeTwoEdges.normLapMatrix_mulVec_sqrtDegVec hge) u

private lemma val_le_sub_two_of_ne_last {n : ℕ} (hn : 2 ≤ n) {k : Fin n}
    (hk : k ≠ ⟨n - 1, by omega⟩) : k.1 ≤ n - 2 := by
  have hklt := k.2; have hval : k.1 ≠ n - 1 := fun heq ↦ hk (Fin.ext heq); omega

/-- Under `[Nonempty V]`, `NoIsolated H`, `HasCardGeTwoEdges H`, and `V(H) = Set.univ`,
`normLapEig₁ H 1` is the greatest value of `rayleighH H y` over nonzero vectors `y : V → ℝ`. -/
theorem NoIsolated.isGreatest_rayleighH_normLapEig₁_one [Nonempty V] {H : Hypergraph V}
    (hno : NoIsolated H) (hge : HasCardGeTwoEdges H) (hV : V(H) = Set.univ) :
    IsGreatest {r : ℝ | ∃ y : V → ℝ, y ≠ 0 ∧ rayleighH H y = r} (normLapEig₁ H 1) := by
  refine ⟨?_, fun _ ⟨y, hy, hr⟩ ↦ hr ▸ NoIsolated.rayleighH_le_normLapEig₁_one hno hge hV hy⟩
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_normLapMatrix H)
  set b := hT.eigenvectorBasis finrank_euclideanSpace
  set u := b ⟨0, Fintype.card_pos⟩
  have hu_norm : ‖u‖ = 1 := b.orthonormal.1 ⟨0, Fintype.card_pos⟩
  have hu_ne : u.ofLp ≠ 0 := ofLp_ne_zero_of_norm_eq_one hu_norm
  let y : V → ℝ := (modSqrtLinearEquiv H).symm u.ofLp
  have hy_ne : y ≠ 0 := fun h0 ↦
    hu_ne (((modSqrtLinearEquiv H).symm_apply_eq.mp h0).trans (map_zero _))
  refine ⟨y, hy_ne, ?_⟩
  have hsqrt_y : sqrtDegMatrix H *ᵥ y = u.ofLp := by
    rw [sqrtDegMatrix_eq_modSqrtMatrix hno hV, ← modSqrtLinearEquiv_apply H]
    exact (modSqrtLinearEquiv H).apply_symm_apply u.ofLp
  rw [← NoIsolated.rayleighQuotient_normLapMatrix_sqrtDeg hge hno hV y, hsqrt_y,
    Matrix.rayleighQuotient_eq_inner_of_norm_eq_one (normLapMatrix H) hu_norm]
  have heig : (normLapMatrix H).toEuclideanLin u =
      (isHermitian_normLapMatrix H).eigenvalues₀ ⟨0, Fintype.card_pos⟩ • u :=
    hT.apply_eigenvectorBasis finrank_euclideanSpace ⟨0, Fintype.card_pos⟩
  rw [heig, real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one,
    ← normLapEig₁_one_eq_eigenvalues₀_zero H]

/-- Under `[Nonempty V]`, `NoIsolated H`, `HasCardGeTwoEdges H`, and `V(H) = Set.univ`,
`normLapEig₁ H 1` equals the supremum of `rayleighH H y` over nonzero vectors `y : V → ℝ`. -/
theorem NoIsolated.normLapEig₁_one_eq_sSup_rayleighH [Nonempty V] {H : Hypergraph V}
    (hno : NoIsolated H) (hge : HasCardGeTwoEdges H) (hV : V(H) = Set.univ) :
    normLapEig₁ H 1 = sSup {r : ℝ | ∃ y : V → ℝ, y ≠ 0 ∧ rayleighH H y = r} :=
  (NoIsolated.isGreatest_rayleighH_normLapEig₁_one hno hge hV).csSup_eq.symm

/-- Under `[Nonempty V]`, `NoIsolated H`, `HasCardGeTwoEdges H`, and `V(H) = Set.univ`, there
exists a nonzero eigenvector `z` of `normLapMatrix H` for `normLapEig₁ H (Fintype.card V - 1)`
orthogonal to `sqrtDegVec H`. -/
theorem NoIsolated.exists_eigenvector_normLapEig₁_sub_one [Nonempty V] {H : Hypergraph V}
    (hno : NoIsolated H) (hge : HasCardGeTwoEdges H) (hV : V(H) = Set.univ) :
    ∃ z : V → ℝ, z ≠ 0 ∧
      normLapMatrix H *ᵥ z = (normLapEig₁ H (Fintype.card V - 1)) • z ∧
      z ⬝ᵥ sqrtDegVec H = 0 := by
  have hcard : 2 ≤ Fintype.card V := NoIsolated.two_le_card hno hge hV
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_normLapMatrix H)
  set b := hT.eigenvectorBasis finrank_euclideanSpace
  set idx₁ : Fin (Fintype.card V) := ⟨Fintype.card V - 2, by omega⟩
  set idx₂ : Fin (Fintype.card V) := ⟨Fintype.card V - 1, by omega⟩
  set u₁ : EuclideanSpace ℝ V := b idx₁
  set u₂ : EuclideanSpace ℝ V := b idx₂
  set v₀ : EuclideanSpace ℝ V := WithLp.toLp 2 (sqrtDegVec H)
  have hdot_inner : ∀ w : EuclideanSpace ℝ V, w.ofLp ⬝ᵥ sqrtDegVec H = ⟪w, v₀⟫_ℝ := fun w ↦ by
    simp [PiLp.inner_apply, RCLike.inner_apply, dotProduct, v₀, mul_comm]
  have hmul_eig : ∀ w : EuclideanSpace ℝ V, ∀ lam : ℝ,
      (normLapMatrix H).toEuclideanLin w = lam • w → normLapMatrix H *ᵥ w.ofLp = lam • w.ofLp :=
    fun w lam hw ↦ by have h := congrArg WithLp.ofLp hw; rw [Matrix.toLpLin_apply] at h; exact h
  have hlam₁ : (hT.eigenvalues finrank_euclideanSpace idx₁ : ℝ) =
      normLapEig₁ H (Fintype.card V - 1) := by
    change (isHermitian_normLapMatrix H).eigenvalues₀ idx₁ = normLapEig₁ H (Fintype.card V - 1)
    rw [← normLapEig₀_def, normLapEig₁_eq H (by omega) (by omega)]
    exact congrArg (normLapEig₀ H) (Fin.ext (by dsimp only [idx₁]; omega))
  have hu₁_eig : (normLapMatrix H).toEuclideanLin u₁ =
      normLapEig₁ H (Fintype.card V - 1) • u₁ := by
    rw [← hlam₁]; exact hT.apply_eigenvectorBasis finrank_euclideanSpace idx₁
  have hu₁_ne : u₁.ofLp ≠ 0 := ofLp_ne_zero_of_norm_eq_one (b.orthonormal.1 idx₁)
  rcases eq_or_lt_of_le (HasCardGeTwoEdges.normLapEig₁_nonneg hge (Fintype.card V - 1)) with
    hzero | hpos
  · have hlast0 : (hT.eigenvalues finrank_euclideanSpace idx₂ : ℝ) = 0 := by
      change (isHermitian_normLapMatrix H).eigenvalues₀ idx₂ = 0
      rw [← normLapEig₀_def, ← normLapEig₁_eq H Fintype.card_pos le_rfl]
      exact HasCardGeTwoEdges.normLapEig₁_last_eq_zero hge
    have hu₂_eig : (normLapMatrix H).toEuclideanLin u₂ = 0 := by
      rw [hT.apply_eigenvectorBasis finrank_euclideanSpace idx₂, hlast0]; simp
    have hu₁_eig0 : (normLapMatrix H).toEuclideanLin u₁ = 0 := by rw [hu₁_eig, ← hzero, zero_smul]
    by_cases horth1 : ⟪u₁, v₀⟫_ℝ = 0
    · exact ⟨u₁.ofLp, hu₁_ne, hmul_eig u₁ _ hu₁_eig, by rw [hdot_inner, horth1]⟩
    · set w : EuclideanSpace ℝ V := ⟪u₂, v₀⟫_ℝ • u₁ - ⟪u₁, v₀⟫_ℝ • u₂
      have hw_ne : w ≠ 0 := fun hw0 ↦ by
        have h12 : idx₁ ≠ idx₂ := fun h ↦ by
          have := congrArg Fin.val h; dsimp only [idx₁, idx₂] at this; omega
        have hinner0 : ⟪w, u₂⟫_ℝ = 0 := by rw [hw0, inner_zero_left]
        have hu₂_sq : ⟪u₂, u₂⟫_ℝ = 1 := by
          rw [real_inner_self_eq_norm_sq, b.orthonormal.1 idx₂, one_pow]
        rw [inner_sub_left, inner_smul_left, inner_smul_left, b.orthonormal.2 h12, hu₂_sq]
          at hinner0
        simp only [mul_zero, zero_sub, mul_one, neg_eq_zero] at hinner0
        exact horth1 hinner0
      have hw_ofLp : w.ofLp ≠ 0 := fun h0 ↦
        hw_ne (WithLp.ofLp_injective 2 (by simpa only [WithLp.ofLp_zero] using h0))
      have hw_eig : (normLapMatrix H).toEuclideanLin w =
          normLapEig₁ H (Fintype.card V - 1) • w := by
        rw [← hzero, zero_smul, map_sub, map_smul, map_smul, hu₁_eig0, hu₂_eig, smul_zero,
          smul_zero, sub_zero]
      have hw_orth : ⟪w, v₀⟫_ℝ = 0 := by
        rw [inner_sub_left, inner_smul_left, inner_smul_left]
        simp only [starRingEnd_apply, star_trivial]; ring
      exact ⟨w.ofLp, hw_ofLp, hmul_eig w _ hw_eig, by rw [hdot_inner, hw_orth]⟩
  · have horth1 : ⟪u₁, v₀⟫_ℝ = 0 := by
      have hsymm := hT u₁ v₀
      rw [toEuclideanLin_sqrtDegVec_eq_zero hge, inner_zero_right, hu₁_eig,
        real_inner_smul_left] at hsymm
      exact (mul_eq_zero.mp hsymm).resolve_left hpos.ne'
    exact ⟨u₁.ofLp, hu₁_ne, hmul_eig u₁ _ hu₁_eig, by rw [hdot_inner, horth1]⟩

/-- Under `[Nonempty V]`, `NoIsolated H`, `HasCardGeTwoEdges H`, and `V(H) = Set.univ`, for every
nonzero vector `y : V → ℝ` orthogonal to `u ↦ (H.degree u : ℝ)`,
`normLapEig₁ H (Fintype.card V - 1) ≤ rayleighH H y`. -/
theorem NoIsolated.normLapEig₁_sub_one_le_rayleighH_of_orth [Nonempty V] {H : Hypergraph V}
    (hno : NoIsolated H) (hge : HasCardGeTwoEdges H) (hV : V(H) = Set.univ)
    {y : V → ℝ} (hy : y ≠ 0) (horth : ∑ u : V, (H.degree u : ℝ) * y u = 0) :
    normLapEig₁ H (Fintype.card V - 1) ≤ rayleighH H y := by
  have hcard : 2 ≤ Fintype.card V := NoIsolated.two_le_card hno hge hV
  rcases eq_or_lt_of_le (HasCardGeTwoEdges.normLapEig₁_nonneg hge (Fintype.card V - 1)) with
    hzero | hpos
  · rw [← hzero, rayleighH_def]
    exact div_nonneg (HasCardGeTwoEdges.rayleighNum_nonneg hge y)
      (NoIsolated.rayleighDen_pos hno hV hy).le
  · have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_normLapMatrix H)
    set b := hT.eigenvectorBasis finrank_euclideanSpace
    set v₀ : EuclideanSpace ℝ V := WithLp.toLp 2 (sqrtDegVec H)
    have hv₀_ne : v₀ ≠ 0 := fun h0 ↦
      NoIsolated.sqrtDegVec_ne_zero hno hV (by simpa only [v₀, WithLp.toLp_eq_zero] using h0)
    have hlam_eq : normLapEig₁ H (Fintype.card V - 1) =
        normLapEig₀ H ⟨Fintype.card V - 2, by omega⟩ :=
      normLapEig₁_eq H (by omega) (by omega)
    have hv₀_repr : ∀ k : Fin (Fintype.card V), k.1 ≤ Fintype.card V - 2 →
        b.repr v₀ k = 0 := fun k hk ↦ by
      have hsymm := hT (b k) v₀
      rw [toEuclideanLin_sqrtDegVec_eq_zero hge, inner_zero_right,
        hT.apply_eigenvectorBasis finrank_euclideanSpace k, real_inner_smul_left] at hsymm
      have hk_pos : 0 < (isHermitian_normLapMatrix H).eigenvalues₀ k := by
        rw [← normLapEig₀_def]
        exact lt_of_lt_of_le (hlam_eq ▸ hpos)
          (normLapEig₀_antitone H (by rw [Fin.le_def]; exact hk))
      rw [b.repr_apply_apply]
      exact (mul_eq_zero.mp hsymm).resolve_left hk_pos.ne'
    set lastIdx : Fin (Fintype.card V) := ⟨Fintype.card V - 1, by omega⟩
    have hv₀_span : v₀ = (b.repr v₀ lastIdx) • b lastIdx := by
      conv_lhs => rw [← b.sum_repr v₀]
      rw [Finset.sum_eq_single lastIdx]
      · intro k _ hkne
        rw [hv₀_repr k (val_le_sub_two_of_ne_last hcard hkne), zero_smul]
      · exact fun hnot ↦ (hnot (Finset.mem_univ lastIdx)).elim
    have hc_ne : b.repr v₀ lastIdx ≠ 0 := fun h0 ↦ by
      rw [h0, zero_smul] at hv₀_span; exact hv₀_ne hv₀_span
    set x : EuclideanSpace ℝ V := WithLp.toLp 2 (sqrtDegMatrix H *ᵥ y)
    have hx_ne : x ≠ 0 := fun h0 ↦ sqrtDegMatrix_mulVec_ne_zero hno hV hy
      (by simpa only [x, WithLp.toLp_eq_zero] using h0)
    have hx_orth : ⟪x, v₀⟫_ℝ = 0 := by
      have hdot : x.ofLp ⬝ᵥ sqrtDegVec H = 0 := by
        rw [show x.ofLp = sqrtDegMatrix H *ᵥ y from rfl,
          sqrtDegMatrix_mulVec_dotProduct_sqrtDegVec H, horth]
      simpa [PiLp.inner_apply, RCLike.inner_apply, dotProduct, x, v₀, mul_comm] using hdot
    have hx_last : b.repr x lastIdx = 0 := by
      rw [hv₀_span, real_inner_smul_right, real_inner_comm, ← b.repr_apply_apply] at hx_orth
      exact (mul_eq_zero.mp hx_orth).resolve_left hc_ne
    have hquad : normLapEig₁ H (Fintype.card V - 1) * ‖x‖ ^ 2 ≤
        ⟪(normLapMatrix H).toEuclideanLin x, x⟫_ℝ := by
      rw [← RCLike.re_to_real (x := ⟪(normLapMatrix H).toEuclideanLin x, x⟫_ℝ),
        hT.re_inner_apply_self_eq_sum_eigenvalues_mul_sq finrank_euclideanSpace x]
      have hparseval : ∑ k : Fin (Fintype.card V), ‖b.repr x k‖ ^ 2 = ‖x‖ ^ 2 := by
        simpa only [b.repr_apply_apply] using b.sum_sq_norm_inner_right x
      rw [← hparseval, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      by_cases hkl : k = lastIdx
      · subst hkl
        have hlast_zero : (hT.eigenvectorBasis finrank_euclideanSpace).repr x lastIdx = 0 :=
          hx_last
        simp [hx_last, hlast_zero]
      · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [hlam_eq, normLapEig₀_def]
        exact (isHermitian_normLapMatrix H).eigenvalues₀_antitone
          (val_le_sub_two_of_ne_last hcard hkl)
    rw [← NoIsolated.rayleighQuotient_normLapMatrix_sqrtDeg hge hno hV y,
      show sqrtDegMatrix H *ᵥ y = x.ofLp from rfl,
      Matrix.rayleighQuotient_eq_re_inner_div_sq_norm, RCLike.re_to_real]
    exact (le_div_iff₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx_ne))).mpr hquad

/-- Under `[Nonempty V]`, `NoIsolated H`, `HasCardGeTwoEdges H`, and `V(H) = Set.univ`,
`normLapEig₁ H (Fintype.card V - 1)` is the least value of `rayleighH H y` over nonzero vectors
`y : V → ℝ` orthogonal to `u ↦ (H.degree u : ℝ)`. -/
theorem NoIsolated.isLeast_rayleighH_normLapEig₁_sub_one [Nonempty V] {H : Hypergraph V}
    (hno : NoIsolated H) (hge : HasCardGeTwoEdges H) (hV : V(H) = Set.univ) :
    IsLeast {r : ℝ | ∃ y : V → ℝ, y ≠ 0 ∧ (∑ u : V, (H.degree u : ℝ) * y u = 0) ∧
      rayleighH H y = r} (normLapEig₁ H (Fintype.card V - 1)) := by
  refine ⟨?_, fun _ ⟨y, hy, horth, hr⟩ ↦
    hr ▸ NoIsolated.normLapEig₁_sub_one_le_rayleighH_of_orth hno hge hV hy horth⟩
  obtain ⟨z, hz0, heig, horth_z⟩ :=
    NoIsolated.exists_eigenvector_normLapEig₁_sub_one hno hge hV
  let y : V → ℝ := (modSqrtLinearEquiv H).symm z
  have hy_ne : y ≠ 0 := fun h0 ↦
    hz0 (((modSqrtLinearEquiv H).symm_apply_eq.mp h0).trans (map_zero _))
  have hsqrt_y : sqrtDegMatrix H *ᵥ y = z := by
    rw [sqrtDegMatrix_eq_modSqrtMatrix hno hV, ← modSqrtLinearEquiv_apply H]
    exact (modSqrtLinearEquiv H).apply_symm_apply z
  refine ⟨y, hy_ne, ?_, ?_⟩
  · rw [← sqrtDegMatrix_mulVec_dotProduct_sqrtDegVec H y, hsqrt_y, horth_z]
  · rw [← NoIsolated.rayleighQuotient_normLapMatrix_sqrtDeg hge hno hV y, hsqrt_y,
      Matrix.rayleighQuotient_def, heig, dotProduct_smul, smul_eq_mul]
    have hzz : z ⬝ᵥ z ≠ 0 := fun h0 ↦ hz0 (dotProduct_self_eq_zero.mp h0)
    exact mul_div_cancel_right₀ _ hzz

/-- Under `[Nonempty V]`, `NoIsolated H`, `HasCardGeTwoEdges H`, and `V(H) = Set.univ`,
`normLapEig₁ H (Fintype.card V - 1)` equals the infimum of `rayleighH H y` over nonzero vectors
`y : V → ℝ` orthogonal to `u ↦ (H.degree u : ℝ)`. -/
theorem NoIsolated.normLapEig₁_sub_one_eq_sInf_rayleighH [Nonempty V] {H : Hypergraph V}
    (hno : NoIsolated H) (hge : HasCardGeTwoEdges H) (hV : V(H) = Set.univ) :
    normLapEig₁ H (Fintype.card V - 1) =
      sInf {r : ℝ | ∃ y : V → ℝ, y ≠ 0 ∧ (∑ u : V, (H.degree u : ℝ) * y u = 0) ∧
        rayleighH H y = r} :=
  (NoIsolated.isLeast_rayleighH_normLapEig₁_sub_one hno hge hV).csInf_eq.symm

end CourantFischerBridges

section UniformCoDegree

variable {V : Type*} [Fintype V]

/-- For any `k`-uniform hypergraph `H`, `rayleighH H y` equals
`((k : ℝ) - 1)⁻¹` times `(2⁻¹ * ∑ u, ∑ v, e_{uv} * (y u - y v) ^ 2) / (∑ u, d_u * y u ^ 2)`. -/
theorem IsUniform.rayleighH_eq_coDegree {H : Hypergraph V} {k : ℕ} (hu : H.IsUniform k)
    (y : V → ℝ) :
    rayleighH H y =
      ((k : ℝ) - 1)⁻¹ *
        ((2⁻¹ * ∑ u : V, ∑ v : V, (coDegree H u v : ℝ) * (y u - y v) ^ 2) /
          (∑ u : V, (H.degree u : ℝ) * y u ^ 2)) := by
  rw [rayleighH_def, IsUniform.rayleighNum_eq_sum_coDegree hu, rayleighDen_def, mul_div_assoc]

end UniformCoDegree

section UniformLemma

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For a `k`-uniform hypergraph (`2 ≤ k`) with `[Nonempty V]`, `NoIsolated H`, and
`V(H) = Set.univ`, the co-degree Rayleigh quotient at any nonzero `y : V → ℝ` is at most
`normLapEig₁ H 1`. -/
theorem IsUniform.coDegree_rayleigh_le_normLapEig₁_one [Nonempty V] {H : Hypergraph V} {k : ℕ}
    (hu : H.IsUniform k) (hk : 2 ≤ k) (hno : NoIsolated H) (hV : V(H) = Set.univ)
    {y : V → ℝ} (hy : y ≠ 0) :
    ((k : ℝ) - 1)⁻¹ *
        ((2⁻¹ * ∑ u : V, ∑ v : V, (coDegree H u v : ℝ) * (y u - y v) ^ 2) /
          (∑ u : V, (H.degree u : ℝ) * y u ^ 2)) ≤
      normLapEig₁ H 1 := by
  rw [← IsUniform.rayleighH_eq_coDegree hu]
  exact NoIsolated.rayleighH_le_normLapEig₁_one hno (IsUniform.hasCardGeTwoEdges hu hk) hV hy

/-- For a `k`-uniform hypergraph (`2 ≤ k`) with `[Nonempty V]`, `NoIsolated H`, and
`V(H) = Set.univ`, `normLapEig₁ H 1` is the greatest value of the normalized co-degree Rayleigh
quotient over nonzero vectors `y : V → ℝ`. -/
theorem IsUniform.isGreatest_coDegree_normLapEig₁_one [Nonempty V] {H : Hypergraph V} {k : ℕ}
    (hu : H.IsUniform k) (hk : 2 ≤ k) (hno : NoIsolated H) (hV : V(H) = Set.univ) :
    IsGreatest
      {r : ℝ | ∃ y : V → ℝ, y ≠ 0 ∧
        ((k : ℝ) - 1)⁻¹ *
          ((2⁻¹ * ∑ u : V, ∑ v : V, (coDegree H u v : ℝ) * (y u - y v) ^ 2) /
            (∑ u : V, (H.degree u : ℝ) * y u ^ 2)) = r}
      (normLapEig₁ H 1) := by
  simpa only [← IsUniform.rayleighH_eq_coDegree hu] using
    NoIsolated.isGreatest_rayleighH_normLapEig₁_one hno (IsUniform.hasCardGeTwoEdges hu hk) hV

/-- For a `k`-uniform hypergraph (`2 ≤ k`) with `[Nonempty V]`, `NoIsolated H`, and
`V(H) = Set.univ`, `normLapEig₁ H 1` equals `((k : ℝ) - 1)⁻¹` times the supremum of the
unnormalized co-degree Rayleigh quotient over nonzero vectors `y : V → ℝ`. -/
theorem IsUniform.normLapEig₁_one_eq_sSup_coDegree [Nonempty V] {H : Hypergraph V} {k : ℕ}
    (hu : H.IsUniform k) (hk : 2 ≤ k) (hno : NoIsolated H) (hV : V(H) = Set.univ) :
    normLapEig₁ H 1 =
      ((k : ℝ) - 1)⁻¹ *
        sSup {r : ℝ | ∃ y : V → ℝ, y ≠ 0 ∧
          (2⁻¹ * ∑ u : V, ∑ v : V, (coDegree H u v : ℝ) * (y u - y v) ^ 2) /
            (∑ u : V, (H.degree u : ℝ) * y u ^ 2) = r} := by
  have hk_pos : (0 : ℝ) < (k : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hk : (1 : ℝ) < k)
  obtain ⟨⟨y₀, hy₀, hmax⟩, hle⟩ :=
    NoIsolated.isGreatest_rayleighH_normLapEig₁_one hno (IsUniform.hasCardGeTwoEdges hu hk) hV
  have hgr : IsGreatest
      {r : ℝ | ∃ y : V → ℝ, y ≠ 0 ∧
        (2⁻¹ * ∑ u : V, ∑ v : V, (coDegree H u v : ℝ) * (y u - y v) ^ 2) /
          (∑ u : V, (H.degree u : ℝ) * y u ^ 2) = r}
      (((k : ℝ) - 1) * normLapEig₁ H 1) := by
    refine ⟨⟨y₀, hy₀, ?_⟩, ?_⟩
    · rw [← hmax, IsUniform.rayleighH_eq_coDegree hu, mul_inv_cancel_left₀ hk_pos.ne']
    · rintro _ ⟨y, hy, rfl⟩
      have hy_le := hle ⟨y, hy, rfl⟩
      rw [IsUniform.rayleighH_eq_coDegree hu, inv_mul_le_iff₀ hk_pos] at hy_le
      simpa only [mul_comm _ (normLapEig₁ H 1)] using hy_le
  rw [hgr.csSup_eq, inv_mul_cancel_left₀ hk_pos.ne']

/-- For a `k`-uniform hypergraph (`2 ≤ k`) with `[Nonempty V]`, `NoIsolated H`, and
`V(H) = Set.univ`, `normLapEig₁ H (Fintype.card V - 1)` is at most the normalized co-degree
Rayleigh quotient at any nonzero `y : V → ℝ` orthogonal to `u ↦ (H.degree u : ℝ)`. -/
theorem IsUniform.normLapEig₁_sub_one_le_coDegree_rayleigh_of_orth [Nonempty V]
    {H : Hypergraph V} {k : ℕ} (hu : H.IsUniform k) (hk : 2 ≤ k) (hno : NoIsolated H)
    (hV : V(H) = Set.univ) {y : V → ℝ} (hy : y ≠ 0)
    (horth : ∑ u : V, (H.degree u : ℝ) * y u = 0) :
    normLapEig₁ H (Fintype.card V - 1) ≤
      ((k : ℝ) - 1)⁻¹ *
        ((2⁻¹ * ∑ u : V, ∑ v : V, (coDegree H u v : ℝ) * (y u - y v) ^ 2) /
          (∑ u : V, (H.degree u : ℝ) * y u ^ 2)) := by
  rw [← IsUniform.rayleighH_eq_coDegree hu]
  exact NoIsolated.normLapEig₁_sub_one_le_rayleighH_of_orth hno
    (IsUniform.hasCardGeTwoEdges hu hk) hV hy horth

/-- For a `k`-uniform hypergraph (`2 ≤ k`) with `[Nonempty V]`, `NoIsolated H`, and
`V(H) = Set.univ`, `normLapEig₁ H (Fintype.card V - 1)` is the least value of the normalized
co-degree Rayleigh quotient over nonzero vectors `y : V → ℝ` orthogonal to `u ↦ (H.degree u : ℝ)`.
-/
theorem IsUniform.isLeast_coDegree_normLapEig₁_sub_one [Nonempty V] {H : Hypergraph V} {k : ℕ}
    (hu : H.IsUniform k) (hk : 2 ≤ k) (hno : NoIsolated H) (hV : V(H) = Set.univ) :
    IsLeast
      {r : ℝ | ∃ y : V → ℝ, y ≠ 0 ∧ (∑ u : V, (H.degree u : ℝ) * y u = 0) ∧
        ((k : ℝ) - 1)⁻¹ *
          ((2⁻¹ * ∑ u : V, ∑ v : V, (coDegree H u v : ℝ) * (y u - y v) ^ 2) /
            (∑ u : V, (H.degree u : ℝ) * y u ^ 2)) = r}
      (normLapEig₁ H (Fintype.card V - 1)) := by
  simpa only [← IsUniform.rayleighH_eq_coDegree hu] using
    NoIsolated.isLeast_rayleighH_normLapEig₁_sub_one hno (IsUniform.hasCardGeTwoEdges hu hk) hV

/-- For a `k`-uniform hypergraph (`2 ≤ k`) with `[Nonempty V]`, `NoIsolated H`, and
`V(H) = Set.univ`, `normLapEig₁ H (Fintype.card V - 1)` equals `((k : ℝ) - 1)⁻¹` times the
infimum of the unnormalized co-degree Rayleigh quotient over nonzero vectors `y : V → ℝ` orthogonal
to `u ↦ (H.degree u : ℝ)`. -/
theorem IsUniform.normLapEig₁_sub_one_eq_sInf_coDegree [Nonempty V] {H : Hypergraph V} {k : ℕ}
    (hu : H.IsUniform k) (hk : 2 ≤ k) (hno : NoIsolated H) (hV : V(H) = Set.univ) :
    normLapEig₁ H (Fintype.card V - 1) =
      ((k : ℝ) - 1)⁻¹ *
        sInf {r : ℝ | ∃ y : V → ℝ, y ≠ 0 ∧ (∑ u : V, (H.degree u : ℝ) * y u = 0) ∧
          (2⁻¹ * ∑ u : V, ∑ v : V, (coDegree H u v : ℝ) * (y u - y v) ^ 2) /
            (∑ u : V, (H.degree u : ℝ) * y u ^ 2) = r} := by
  have hk_pos : (0 : ℝ) < (k : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hk : (1 : ℝ) < k)
  obtain ⟨⟨y₀, hy₀, horth₀, hmin⟩, hge⟩ :=
    NoIsolated.isLeast_rayleighH_normLapEig₁_sub_one hno (IsUniform.hasCardGeTwoEdges hu hk) hV
  have hle : IsLeast
      {r : ℝ | ∃ y : V → ℝ, y ≠ 0 ∧ (∑ u : V, (H.degree u : ℝ) * y u = 0) ∧
        (2⁻¹ * ∑ u : V, ∑ v : V, (coDegree H u v : ℝ) * (y u - y v) ^ 2) /
          (∑ u : V, (H.degree u : ℝ) * y u ^ 2) = r}
      (((k : ℝ) - 1) * normLapEig₁ H (Fintype.card V - 1)) := by
    refine ⟨⟨y₀, hy₀, horth₀, ?_⟩, ?_⟩
    · rw [← hmin, IsUniform.rayleighH_eq_coDegree hu, mul_inv_cancel_left₀ hk_pos.ne']
    · rintro _ ⟨y, hy, horth, rfl⟩
      have h_le := hge ⟨y, hy, horth, rfl⟩
      rw [IsUniform.rayleighH_eq_coDegree hu, le_inv_mul_iff₀ hk_pos] at h_le
      simpa only [mul_comm _ (normLapEig₁ H (Fintype.card V - 1))] using h_le
  rw [hle.csInf_eq, inv_mul_cancel_left₀ hk_pos.ne']

end UniformLemma

end Hypergraph

end Papers.arxiv_2303_13145
