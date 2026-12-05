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
# Signed Graph Net-Laplacian Interlacing Properties

This module formalizes the eigenvalue interlacing and Weyl comparison theory for the
net-Laplacian matrix `Papers.arxiv_2310_11907.SignedSimpleGraph.netLapMatrix` of finite signed
simple graphs, covering Weyl comparison with the signed Laplacian matrix, global spectral enclosure,
edge-deletion interlacing for negative and positive edges, vertex-deletion interlacing,
sign-restricted vertex-deletion corollaries, and complete co-regular counterexamples and sharp
repairs.

## Main declarations

- **Weyl comparison and spectral enclosure**:
  `SignedSimpleGraph.netLaplacian_laplacian_weyl_bounds`,
  `SignedSimpleGraph.netLaplacian_eigenvaluesInc_bounds`.
- **Edge-deletion interlacing**:
  `SignedSimpleGraph.dotProduct_netLapMatrix_deleteEdge_neg`,
  `SignedSimpleGraph.netLaplacian_interlacing_deleteEdge_neg`,
  `SignedSimpleGraph.netLaplacian_interlacing_deleteEdge_pos`.
- **Vertex-deletion zero-extension and interlacing**:
  `SignedSimpleGraph.zeroExtend`,
  `SignedSimpleGraph.zeroExtend_def`,
  `SignedSimpleGraph.zeroExtend_apply_self`,
  `SignedSimpleGraph.zeroExtend_apply_ne`,
  `SignedSimpleGraph.zeroExtend_injective`,
  `SignedSimpleGraph.dotProduct_zeroExtend`,
  `SignedSimpleGraph.dotProduct_netLapMatrix_mulVec_zeroExtend`,
  `SignedSimpleGraph.netLaplacian_interlacing_deleteVertex`,
  `SignedSimpleGraph.netLaplacian_interlacing_deleteVertex_of_negDegree_eq_zero`,
  `SignedSimpleGraph.netLaplacian_interlacing_deleteVertex_of_posDegree_eq_zero`.
- **Complete co-regular counterexamples and sharp repair**:
  `SignedSimpleGraph.exists_completeCoregular_deleteVertex_left_counterexample`,
  `SignedSimpleGraph.exists_completeCoregular_deleteVertex_right_counterexample`,
  `SignedSimpleGraph.netLaplacian_completeCoregular_deleteVertex_interlacing`.

## Source correspondence

Corresponds to Section 3 of `arXiv:2310.11907`
(`main.tex`, lines 268–404):
- `\label{lem 3.1}`: `netLaplacian_laplacian_weyl_bounds`.
- `\label{theorem 3.2}`: `dotProduct_netLapMatrix_deleteEdge_neg`,
  `netLaplacian_interlacing_deleteEdge_neg` (together with the boundary bound
  `netLaplacian_eigenvaluesInc_bounds`).
- Theorem 3.3 (lines 317–321): `netLaplacian_interlacing_deleteEdge_pos`.
- `\label{thm 3.4}`: `dotProduct_netLapMatrix_mulVec_zeroExtend`,
  `netLaplacian_interlacing_deleteVertex` (generalizing the source statement by omitting the
  unused connectedness hypothesis).
- Corollary 3.5 (lines 369–375): `netLaplacian_interlacing_deleteVertex_of_negDegree_eq_zero`.
- Corollary 3.6 (lines 376–382): `netLaplacian_interlacing_deleteVertex_of_posDegree_eq_zero`.
- Corollary 3.7 (lines 383–404):
  `exists_completeCoregular_deleteVertex_left_counterexample`,
  `exists_completeCoregular_deleteVertex_right_counterexample`,
  `netLaplacian_completeCoregular_deleteVertex_interlacing`.

## Formalization Notes

In `main.tex` (`arXiv:2310.11907`), Corollary 3.7 states
`β_p + 2s ≤ α_p ≤ μ_p + (1 - 2s) ≤ α_{p+1} ≤ β_{p+1} + 2s` when passing from the Laplacian
eigenvalues `μ_p` of `Γ - v` to the net-Laplacian eigenvalues `β_p` of `Γ - v`. Both outer
inequalities omit the `(1 - 2s)` shift and replace the deleted-graph negative-degree extrema
`2 δ⁻(Γ - v)` and `2 Δ⁻(Γ - v)` with `2s`. On `3`-vertex complete signed graphs, `K₃⁻` refutes
`β_0 + 2s ≤ α_0` and `K₃⁺` refutes `α_1 ≤ β_1 + 2s`; sharp repaired bounds are proved in
`netLaplacian_completeCoregular_deleteVertex_interlacing`.
-/

@[expose] public section

namespace Papers.arxiv_2310_11907

open Finset Matrix SimpleGraph

namespace SignedSimpleGraph

/-! ### 1. Weyl Comparison and Global Net-Laplacian Spectral Enclosure -/

section WeylAndEnclosure

/-- Weyl comparison between the ascending net-Laplacian eigenvalues and ascending Laplacian
eigenvalues of a nonempty finite signed simple graph:
`λ_p(N(Γ)) + 2 δ⁻(Γ) ≤ λ_p(L(Γ)) ≤ λ_p(N(Γ)) + 2 Δ⁻(Γ)`. -/
theorem netLaplacian_laplacian_weyl_bounds {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (Γ : SignedSimpleGraph V) [DecidableRel Γ.graph.Adj] (p : Fin (Fintype.card V)) :
    Γ.isHermitian_netLapMatrix.eigenvaluesInc p + 2 * (Γ.minNegDegree : ℝ) ≤
        Γ.isHermitian_lapMatrix.eigenvaluesInc p ∧
      Γ.isHermitian_lapMatrix.eigenvaluesInc p ≤
        Γ.isHermitian_netLapMatrix.eigenvaluesInc p + 2 * (Γ.maxNegDegree : ℝ) := by
  have hcongr := Matrix.IsHermitian.eigenvaluesInc_congr
    Γ.lapMatrix_eq_netLapMatrix_add_two_negDeg Γ.isHermitian_lapMatrix
    (Γ.isHermitian_netLapMatrix.add
      (Matrix.isHermitian_diagonal (fun u ↦ 2 * (Γ.negDegree u : ℝ))))
  have hbounds := eigenvaluesInc_add_diagonal_bounds Γ.isHermitian_netLapMatrix
    (fun u ↦ 2 * (Γ.negDegree u : ℝ))
    (fun u ↦ ⟨mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Γ.minNegDegree_le u)) two_pos.le,
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Γ.le_maxNegDegree u)) two_pos.le⟩) p
  simpa only [hcongr] using hbounds

/-- Global spectral enclosure for the ascending net-Laplacian eigenvalues of a finite signed
simple graph: every eigenvalue lies in `[-|V|, |V|]`. -/
theorem netLaplacian_eigenvaluesInc_bounds {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SignedSimpleGraph V) [DecidableRel Γ.graph.Adj] (p : Fin (Fintype.card V)) :
    -(Fintype.card V : ℝ) ≤ Γ.isHermitian_netLapMatrix.eigenvaluesInc p ∧
      Γ.isHermitian_netLapMatrix.eigenvaluesInc p ≤ (Fintype.card V : ℝ) :=
  eigenvaluesInc_bounds Γ.isHermitian_netLapMatrix
    (fun x ↦ (Γ.dotProduct_netLapMatrix_mulVec_bounds x).1)
    (fun x ↦ (Γ.dotProduct_netLapMatrix_mulVec_bounds x).2) p

end WeylAndEnclosure

/-! ### 2. Edge-Deletion Interlacing -/

section EdgeDeletion

/-- Deleting a negative edge `u ~ v` shifts the net-Laplacian quadratic form by `(x u - x v) ^ 2`:
`x ⬝ᵥ N(Γ - uv) *ᵥ x = x ⬝ᵥ N(Γ) *ᵥ x + (x u - x v) ^ 2`. -/
theorem dotProduct_netLapMatrix_deleteEdge_neg {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SignedSimpleGraph V) [DecidableRel Γ.graph.Adj] {u v : V}
    (huv : Γ.graph.Adj u v) (hneg : Γ.sign s(u, v) = .neg) (x : V → ℝ) :
    x ⬝ᵥ (Γ.deleteEdge u v).netLapMatrix *ᵥ x =
      x ⬝ᵥ Γ.netLapMatrix *ᵥ x + (x u - x v) ^ 2 := by
  rw [(Γ.deleteEdge u v).dotProduct_netLapMatrix_mulVec_eq_pos_sub_neg,
    Γ.dotProduct_netLapMatrix_mulVec_eq_pos_sub_neg,
    (Γ.deleteEdge u v).posGraph.dotProduct_lapMatrix_mulVec_eq_half_sum,
    Γ.posGraph.dotProduct_lapMatrix_mulVec_eq_half_sum,
    (Γ.deleteEdge u v).negGraph.dotProduct_lapMatrix_mulVec_eq_half_sum,
    Γ.negGraph.dotProduct_lapMatrix_mulVec_eq_half_sum]
  have hpos :
      ∑ a : V, ∑ b : V,
          (if (Γ.deleteEdge u v).posGraph.Adj a b then (x a - x b) ^ 2 else 0) =
        ∑ a : V, ∑ b : V, (if Γ.posGraph.Adj a b then (x a - x b) ^ 2 else 0) := by
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    have hadj : (Γ.deleteEdge u v).posGraph.Adj a b ↔ Γ.posGraph.Adj a b := by
      simp only [posGraph_adj, deleteEdge_adj, deleteEdge_sign]
      refine ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, fun heq ↦ ?_⟩, h2⟩⟩
      rw [heq, hneg] at h2
      exact Graph.Sign.pos_ne_neg h2.symm
    simp only [hadj]
  have hne : u ≠ v := huv.ne
  have hneg_diff :
      ∑ a : V, ∑ b : V, (if Γ.negGraph.Adj a b then (x a - x b) ^ 2 else 0) -
        ∑ a : V, ∑ b : V,
          (if (Γ.deleteEdge u v).negGraph.Adj a b then (x a - x b) ^ 2 else 0) =
        2 * (x u - x v) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    have hterm :
        ∀ a b : V,
          (if Γ.negGraph.Adj a b then (x a - x b) ^ 2 else 0) -
            (if (Γ.deleteEdge u v).negGraph.Adj a b then (x a - x b) ^ 2 else 0) =
          (if a = u ∧ b = v then (x u - x v) ^ 2 else 0) +
            (if a = v ∧ b = u then (x v - x u) ^ 2 else 0) := by
      intro a b
      simp only [negGraph_adj, deleteEdge_adj, deleteEdge_sign]
      by_cases hab1 : a = u ∧ b = v
      · rcases hab1 with ⟨rfl, rfl⟩
        have h1 : Γ.graph.Adj a b ∧ Γ.sign s(a, b) = .neg := ⟨huv, hneg⟩
        simp [h1, hne]
      · by_cases hab2 : a = v ∧ b = u
        · rcases hab2 with ⟨rfl, rfl⟩
          have h1 : Γ.graph.Adj a b ∧ Γ.sign s(a, b) = .neg :=
            ⟨huv.symm, by rw [Sym2.eq_swap]; exact hneg⟩
          simp [h1, hne.symm]
        · have hsne : s(a, b) ≠ s(u, v) := by
            intro hs
            rcases Sym2.eq_iff.mp hs with h | h
            · exact hab1 h
            · exact hab2 h
          simp [hab1, hab2, hsne]
    calc ∑ a : V, (∑ b : V, (if Γ.negGraph.Adj a b then (x a - x b) ^ 2 else 0) -
            ∑ b : V, (if (Γ.deleteEdge u v).negGraph.Adj a b then (x a - x b) ^ 2 else 0))
        = ∑ a : V, ∑ b : V,
            ((if a = u ∧ b = v then (x u - x v) ^ 2 else 0) +
              (if a = v ∧ b = u then (x v - x u) ^ 2 else 0)) :=
          Finset.sum_congr rfl fun a _ ↦ by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun b _ ↦ hterm a b
      _ = (∑ a : V, ∑ b : V, if a = u ∧ b = v then (x u - x v) ^ 2 else 0) +
            (∑ a : V, ∑ b : V, if a = v ∧ b = u then (x v - x u) ^ 2 else 0) := by
          simp_rw [Finset.sum_add_distrib]
      _ = (x u - x v) ^ 2 + (x v - x u) ^ 2 := by
          simp [ite_and]
      _ = 2 * (x u - x v) ^ 2 := by ring
  rw [hpos]
  linarith

/-- Net-Laplacian interlacing under deleting a negative edge `u ~ v`:
`λ_p(N(Γ)) ≤ λ_p(N(Γ - uv)) ≤ λ_{p+1}(N(Γ))`, with the convention `λ_{|V|}(N(Γ)) = |V|`. -/
theorem netLaplacian_interlacing_deleteEdge_neg {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SignedSimpleGraph V) [DecidableRel Γ.graph.Adj] {u v : V}
    (huv : Γ.graph.Adj u v) (hneg : Γ.sign s(u, v) = .neg) (p : Fin (Fintype.card V)) :
    Γ.isHermitian_netLapMatrix.eigenvaluesInc p ≤
        (Γ.deleteEdge u v).isHermitian_netLapMatrix.eigenvaluesInc p ∧
      (Γ.deleteEdge u v).isHermitian_netLapMatrix.eigenvaluesInc p ≤
        (if h : p.1 + 1 < Fintype.card V then
          Γ.isHermitian_netLapMatrix.eigenvaluesInc ⟨p.1 + 1, h⟩
        else (Fintype.card V : ℝ)) := by
  refine ⟨?_, ?_⟩
  · have hlow := eigenvaluesInc_le_of_rayleigh_le
      (Γ.deleteEdge u v).isHermitian_netLapMatrix
      Γ.isHermitian_netLapMatrix (e := LinearMap.id) Function.injective_id (fun x _ ↦ by
        rw [LinearMap.id_apply, Matrix.rayleighQuotient_def, Matrix.rayleighQuotient_def]
        refine div_le_div_of_nonneg_right ?_
          (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i))
        rw [Γ.dotProduct_netLapMatrix_deleteEdge_neg huv hneg x]
        linarith [sq_nonneg (x u - x v)]) p
    exact (le_of_eq (congrArg Γ.isHermitian_netLapMatrix.eigenvaluesInc (Fin.ext rfl))).trans hlow
  · split_ifs with hp
    · let f : (V → ℝ) →ₗ[ℝ] ℝ :=
        { toFun := fun x ↦ x u - x v
          map_add' := fun x y ↦ by simp; ring
          map_smul' := fun c x ↦ by simp; ring }
      let H₀ : Submodule ℝ (V → ℝ) := LinearMap.ker f
      have hrange : LinearMap.range f = ⊤ := by
        rw [eq_top_iff]
        intro r _
        refine ⟨r • Pi.single u 1, ?_⟩
        simp [f, huv.ne]
      have hH₀ : Module.finrank ℝ H₀ + 1 = Fintype.card V := by
        have hrk := LinearMap.finrank_range_add_finrank_ker f
        rw [hrange, finrank_top, Module.finrank_self, Module.finrank_pi] at hrk
        simpa [H₀, add_comm] using hrk
      have hcoupled := eigenvaluesInc_le_of_coupled_rayleigh
        Γ.isHermitian_netLapMatrix
        (Γ.deleteEdge u v).isHermitian_netLapMatrix H₀ hH₀ LinearMap.id LinearMap.id
        Subtype.val_injective Subtype.val_injective (fun γ hγ _ ↦ by
          have hker : γ u = γ v := by
            have hz : f γ = 0 := hγ
            simp only [f, LinearMap.coe_mk, AddHom.coe_mk] at hz
            linarith
          simp only [LinearMap.id_apply, Matrix.rayleighQuotient_def,
            Γ.dotProduct_netLapMatrix_deleteEdge_neg huv hneg γ, hker, sub_self, ne_eq,
            OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, le_refl])
        ⟨p.1 + 1, hp⟩ (by simp)
      exact (le_of_eq (congrArg
        (Γ.deleteEdge u v).isHermitian_netLapMatrix.eigenvaluesInc (Fin.ext (by simp)))).trans
        hcoupled
    · exact ((Γ.deleteEdge u v).netLaplacian_eigenvaluesInc_bounds p).2

private lemma degree_eq_of_adj_iff' {V : Type*} [Fintype V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : ∀ a b, G.Adj a b ↔ H.Adj a b) (u : V) :
    G.degree u = H.degree u := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  congr 1
  ext v
  simp [mem_neighborFinset, h u v]

private lemma netLapMatrix_deleteEdge_negate {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SignedSimpleGraph V) [DecidableRel Γ.graph.Adj] (u v : V) :
    (Γ.negate.deleteEdge u v).netLapMatrix = -(Γ.deleteEdge u v).netLapMatrix := by
  rw [← (Γ.deleteEdge u v).netLapMatrix_negate]
  have hpos : ∀ w : V, (Γ.negate.deleteEdge u v).posDegree w =
      (Γ.deleteEdge u v).negate.posDegree w := fun w ↦ by
    rw [posDegree_def, posDegree_def]
    refine degree_eq_of_adj_iff' (fun a b ↦ ?_) w
    simp only [posGraph_adj, deleteEdge_adj, deleteEdge_sign, graph_negate, sign_negate]
  have hneg : ∀ w : V, (Γ.negate.deleteEdge u v).negDegree w =
      (Γ.deleteEdge u v).negate.negDegree w := fun w ↦ by
    rw [negDegree_def, negDegree_def]
    refine degree_eq_of_adj_iff' (fun a b ↦ ?_) w
    simp only [negGraph_adj, deleteEdge_adj, deleteEdge_sign, graph_negate, sign_negate]
  ext a b
  simp only [netLapMatrix_def, Matrix.sub_apply, Matrix.diagonal_apply, adjMatrix_apply,
    signedDegree_def, deleteEdge_adj, deleteEdge_sign, graph_negate, sign_negate, hpos, hneg]

/-- Net-Laplacian interlacing under deleting a positive edge `u ~ v`:
`λ_{p-1}(N(Γ)) ≤ λ_p(N(Γ - uv)) ≤ λ_p(N(Γ))`, with the convention `λ_{-1}(N(Γ)) = -|V|`. -/
theorem netLaplacian_interlacing_deleteEdge_pos {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SignedSimpleGraph V) [DecidableRel Γ.graph.Adj] {u v : V}
    (huv : Γ.graph.Adj u v) (hpos : Γ.sign s(u, v) = .pos) (p : Fin (Fintype.card V)) :
    (if h : 0 < p.1 then
        Γ.isHermitian_netLapMatrix.eigenvaluesInc
          ⟨p.1 - 1, Nat.lt_of_lt_of_le (Nat.sub_lt h Nat.one_pos) p.2.le⟩
      else -(Fintype.card V : ℝ)) ≤
        (Γ.deleteEdge u v).isHermitian_netLapMatrix.eigenvaluesInc p ∧
      (Γ.deleteEdge u v).isHermitian_netLapMatrix.eigenvaluesInc p ≤
        Γ.isHermitian_netLapMatrix.eigenvaluesInc p := by
  have huv' : Γ.negate.graph.Adj u v := by simpa only [graph_negate] using huv
  have hneg' : Γ.negate.sign s(u, v) = .neg := by
    simp only [sign_negate, hpos, Sign.flip_pos]
  have hneg_inter := Γ.negate.netLaplacian_interlacing_deleteEdge_neg huv' hneg' p.rev
  have hcongr_Γ := Matrix.IsHermitian.eigenvaluesInc_congr Γ.netLapMatrix_negate
    Γ.negate.isHermitian_netLapMatrix Γ.isHermitian_netLapMatrix.neg
  have hcongr_del := Matrix.IsHermitian.eigenvaluesInc_congr
    (Γ.netLapMatrix_deleteEdge_negate u v)
    (Γ.negate.deleteEdge u v).isHermitian_netLapMatrix
    (Γ.deleteEdge u v).isHermitian_netLapMatrix.neg
  have hβ : (Γ.deleteEdge u v).isHermitian_netLapMatrix.eigenvaluesInc p =
      -(Γ.negate.deleteEdge u v).isHermitian_netLapMatrix.eigenvaluesInc p.rev := by
    rw [eigenvaluesInc_neg_rev (Γ.deleteEdge u v).isHermitian_netLapMatrix p, hcongr_del]
  have hα : ∀ q : Fin (Fintype.card V),
      Γ.isHermitian_netLapMatrix.eigenvaluesInc q =
        -Γ.negate.isHermitian_netLapMatrix.eigenvaluesInc q.rev := fun q ↦ by
    rw [eigenvaluesInc_neg_rev Γ.isHermitian_netLapMatrix q, hcongr_Γ]
  refine ⟨?_, ?_⟩
  · split_ifs with hp
    · have hp_rev : p.rev.1 + 1 < Fintype.card V := by
        simp only [Fin.val_rev]; have := p.2; omega
      have hup := hneg_inter.2
      simp only [hp_rev, ↓reduceDIte] at hup
      have hrev_eq :
          (⟨p.rev.1 + 1, hp_rev⟩ : Fin (Fintype.card V)) =
            (⟨p.1 - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hp Nat.one_pos) p.2.le⟩ :
              Fin (Fintype.card V)).rev := by
        ext; simp only [Fin.val_rev]; have := p.2; omega
      rw [hβ, hα ⟨p.1 - 1, _⟩, ← hrev_eq]
      linarith
    · have hrev_not : ¬ (p.rev.1 + 1 < Fintype.card V) := by
        simp only [Fin.val_rev]; have := p.2; omega
      have hup := hneg_inter.2
      simp only [hrev_not, ↓reduceDIte] at hup
      rw [hβ]
      linarith
  · rw [hβ, hα p]
    linarith [hneg_inter.1]

end EdgeDeletion

/-! ### 3. Vertex-Deletion Interlacing -/

section VertexDeletion

/-- Zero-extension linear map from `{w : V // w ≠ v} → ℝ` to `V → ℝ`, setting the coordinate at
`v` to `0`. -/
def zeroExtend {V : Type*} [DecidableEq V] (v : V) :
    ({w : V // w ≠ v} → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun x u := if h : u = v then 0 else x ⟨u, h⟩
  map_add' x y := by ext u; by_cases h : u = v <;> simp [h]
  map_smul' c x := by ext u; by_cases h : u = v <;> simp [h]

theorem zeroExtend_def {V : Type*} [DecidableEq V] (v : V) (x : {w : V // w ≠ v} → ℝ) (u : V) :
    zeroExtend v x u = if h : u = v then 0 else x ⟨u, h⟩ := rfl

@[simp, grind =]
theorem zeroExtend_apply_self {V : Type*} [DecidableEq V] (v : V)
    (x : {w : V // w ≠ v} → ℝ) : zeroExtend v x v = 0 := by
  simp [zeroExtend_def]

@[simp, grind =]
theorem zeroExtend_apply_ne {V : Type*} [DecidableEq V] {v u : V} (h : u ≠ v)
    (x : {w : V // w ≠ v} → ℝ) : zeroExtend v x u = x ⟨u, h⟩ := by
  simp [zeroExtend_def, h]

/-- Zero-extension at `v` is injective. -/
theorem zeroExtend_injective {V : Type*} [DecidableEq V] (v : V) :
    Function.Injective (zeroExtend v) := by
  intro x y hxy
  ext w
  simpa only [zeroExtend_apply_ne w.2] using congrFun hxy w.1

private lemma sum_eq_apply_add_sum_ne {V M : Type*} [Fintype V] [DecidableEq V]
    [AddCommMonoid M] (v : V) (f : V → M) :
    ∑ u : V, f u = f v + ∑ w : {w : V // w ≠ v}, f w.1 := by
  let e : Option {w : V // w ≠ v} ≃ V :=
    { toFun := fun o ↦ match o with | none => v | some w => w.1
      invFun := fun u ↦ if h : u = v then none else some ⟨u, h⟩
      left_inv := fun o ↦ by
        rcases o with _ | w
        · simp
        · simp [w.2]
      right_inv := fun u ↦ by
        dsimp only
        split_ifs with h <;> simp [h] }
  rw [← Fintype.sum_equiv e (fun o ↦ f (e o)) f (fun _ ↦ rfl), Fintype.sum_option]
  rfl

/-- Zero-extension preserves the Euclidean `dotProduct`. -/
theorem dotProduct_zeroExtend {V : Type*} [Fintype V] [DecidableEq V] (v : V)
    (x : {w : V // w ≠ v} → ℝ) :
    (zeroExtend v x) ⬝ᵥ (zeroExtend v x) = x ⬝ᵥ x := by
  simp only [dotProduct, sum_eq_apply_add_sum_ne v, zeroExtend_apply_self, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [zeroExtend_apply_ne w.2]

private lemma dotProduct_lapMatrix_mulVec_zeroExtend {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SignedSimpleGraph V) [DecidableRel Γ.graph.Adj] (v : V)
    (x : {w : V // w ≠ v} → ℝ) :
    (zeroExtend v x) ⬝ᵥ Γ.lapMatrix *ᵥ (zeroExtend v x) =
      x ⬝ᵥ (Γ.deleteVertex v).lapMatrix *ᵥ x +
        ∑ w : {w : V // w ≠ v}, (if Γ.graph.Adj v w.1 then x w ^ 2 else 0) := by
  rw [Γ.dotProduct_lapMatrix_mulVec_eq_half_sum,
    (Γ.deleteVertex v).dotProduct_lapMatrix_mulVec_eq_half_sum]
  have hinner : ∀ a : {w : V // w ≠ v},
      ∑ b : V, (if Γ.graph.Adj a.1 b then
          (zeroExtend v x a.1 - Sign.toReal (Γ.sign s(a.1, b)) * zeroExtend v x b) ^ 2 else 0) =
        (if Γ.graph.Adj v a.1 then x a ^ 2 else 0) +
          ∑ b : {w : V // w ≠ v}, (if (Γ.deleteVertex v).graph.Adj a b then
            (x a - Sign.toReal ((Γ.deleteVertex v).sign s(a, b)) * x b) ^ 2 else 0) := by
    intro a
    rw [sum_eq_apply_add_sum_ne v]
    congr 1
    · rw [if_congr (Γ.graph.adj_comm a.1 v) rfl rfl]
      split_ifs <;> simp [zeroExtend_apply_ne a.2]
    · refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [deleteVertex_adj, deleteVertex_sign, zeroExtend_apply_ne a.2,
        zeroExtend_apply_ne b.2]
  rw [sum_eq_apply_add_sum_ne v]
  have hv_row :
      ∑ b : V, (if Γ.graph.Adj v b then
          (zeroExtend v x v - Sign.toReal (Γ.sign s(v, b)) * zeroExtend v x b) ^ 2 else 0) =
        ∑ w : {w : V // w ≠ v}, (if Γ.graph.Adj v w.1 then x w ^ 2 else 0) := by
    rw [sum_eq_apply_add_sum_ne v]
    simp only [Γ.graph.loopless.irrefl v, ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    split_ifs with hvw
    · rw [zeroExtend_apply_self, zeroExtend_apply_ne w.2, zero_sub, neg_sq, mul_pow,
        Sign.toReal_sq, one_mul]
    · rfl
  rw [hv_row]
  simp_rw [hinner, Finset.sum_add_distrib]
  ring

/-- Exact quadratic-form splitting for deleting a vertex `v` in the net-Laplacian:
`(e x) ⬝ᵥ N(Γ) *ᵥ (e x) = x ⬝ᵥ N(Γ - v) *ᵥ x + ∑_{w ≠ v, v ~ w} σ(vw) x_w^2`. -/
theorem dotProduct_netLapMatrix_mulVec_zeroExtend {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SignedSimpleGraph V) [DecidableRel Γ.graph.Adj] (v : V)
    (x : {w : V // w ≠ v} → ℝ) :
    (zeroExtend v x) ⬝ᵥ Γ.netLapMatrix *ᵥ (zeroExtend v x) =
      x ⬝ᵥ (Γ.deleteVertex v).netLapMatrix *ᵥ x +
        ∑ w : {w : V // w ≠ v},
          (if Γ.graph.Adj v w.1 then Sign.toReal (Γ.sign s(v, w.1)) * x w ^ 2 else 0) := by
  rw [Γ.dotProduct_netLapMatrix_mulVec_eq_lap_sub,
    (Γ.deleteVertex v).dotProduct_netLapMatrix_mulVec_eq_lap_sub,
    Γ.dotProduct_lapMatrix_mulVec_zeroExtend v x]
  have hneg_sum :
      ∑ u : V, (Γ.negDegree u : ℝ) * (zeroExtend v x u) ^ 2 =
        ∑ w : {w : V // w ≠ v},
          (((Γ.deleteVertex v).negDegree w : ℝ) +
            if Γ.graph.Adj v w.1 ∧ Γ.sign s(v, w.1) = .neg then 1 else 0) * x w ^ 2 := by
    rw [sum_eq_apply_add_sum_ne v]
    simp only [zeroExtend_apply_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_add]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [zeroExtend_apply_ne w.2]
    congr 1
    rw [negDegree_def, negDegree_def, Γ.negGraph.degree_eq_sum_if_adj (R := ℝ),
      (Γ.deleteVertex v).negGraph.degree_eq_sum_if_adj (R := ℝ), sum_eq_apply_add_sum_ne v]
    have hadj_v : Γ.negGraph.Adj w.1 v ↔ Γ.graph.Adj v w.1 ∧ Γ.sign s(v, w.1) = .neg := by
      simp only [negGraph_adj, Γ.graph.adj_comm w.1 v, Sym2.eq_swap]
    have hadj_w : ∀ w₂ : {w : V // w ≠ v},
        Γ.negGraph.Adj w.1 w₂.1 ↔ (Γ.deleteVertex v).negGraph.Adj w w₂ := fun w₂ ↦ by
      simp only [negGraph_adj, deleteVertex_adj, deleteVertex_sign]
    simp_rw [hadj_v, hadj_w]
    ring
  rw [hneg_sum]
  simp_rw [add_mul, Finset.sum_add_distrib]
  have hdiff :
      ∑ w : {w : V // w ≠ v}, (if Γ.graph.Adj v w.1 then x w ^ 2 else 0) -
        2 * ∑ w : {w : V // w ≠ v},
          (if Γ.graph.Adj v w.1 ∧ Γ.sign s(v, w.1) = .neg then 1 else 0) * x w ^ 2 =
        ∑ w : {w : V // w ≠ v},
          (if Γ.graph.Adj v w.1 then Sign.toReal (Γ.sign s(v, w.1)) * x w ^ 2 else 0) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hadj : Γ.graph.Adj v w.1
    · cases Γ.sign s(v, w.1)
      · simp [hadj]
      · simp [hadj]; ring
    · simp [hadj]
  linarith

private lemma deleteVertex_eigenvaluesInc_sub_le {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SignedSimpleGraph V) [DecidableRel Γ.graph.Adj] (v : V)
    {B : Matrix {w : V // w ≠ v} {w : V // w ≠ v} ℝ} (hB : B.IsHermitian)
    (hcard : Fintype.card {w : V // w ≠ v} + 1 = Fintype.card V)
    (p : Fin (Fintype.card {w : V // w ≠ v})) (c : ℝ)
    (hle : ∀ x : {w : V // w ≠ v} → ℝ,
      (zeroExtend v x) ⬝ᵥ Γ.netLapMatrix *ᵥ (zeroExtend v x) ≤ x ⬝ᵥ B *ᵥ x + c * (x ⬝ᵥ x)) :
    Γ.isHermitian_netLapMatrix.eigenvaluesInc (Fin.cast hcard p.castSucc) - c ≤
      hB.eigenvaluesInc p := by
  have hadd := hB.add (Matrix.isHermitian_diagonal (fun _ ↦ c))
  have hlow := eigenvaluesInc_le_of_rayleigh_le hadd Γ.isHermitian_netLapMatrix
    (zeroExtend_injective v) (fun x _ ↦ by
      rw [Matrix.rayleighQuotient_def, Matrix.rayleighQuotient_def, dotProduct_zeroExtend]
      refine div_le_div_of_nonneg_right ?_
        (Finset.sum_nonneg fun w _ ↦ mul_self_nonneg (x w))
      calc (zeroExtend v x) ⬝ᵥ Γ.netLapMatrix *ᵥ (zeroExtend v x)
          ≤ x ⬝ᵥ B *ᵥ x + c * (x ⬝ᵥ x) := hle x
        _ = x ⬝ᵥ (B + Matrix.diagonal (fun _ ↦ c)) *ᵥ x := by
            rw [Matrix.add_mulVec, dotProduct_add]
            congr 1
            simp only [dotProduct, mulVec_diagonal, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring) p
  rw [eigenvaluesInc_add_diagonal_const hB c p] at hlow
  have hidx : (Fin.castLE (by
      simpa only [Module.finrank_pi] using
        LinearMap.finrank_le_finrank_of_injective (zeroExtend_injective v)) p :
      Fin (Fintype.card V)) = Fin.cast hcard p.castSucc := by
    ext; simp [Fin.val_castSucc]
  rw [hidx] at hlow
  linarith

private lemma deleteVertex_le_eigenvaluesInc_add {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SignedSimpleGraph V) [DecidableRel Γ.graph.Adj] (v : V)
    {B : Matrix {w : V // w ≠ v} {w : V // w ≠ v} ℝ} (hB : B.IsHermitian)
    (hcard : Fintype.card {w : V // w ≠ v} + 1 = Fintype.card V)
    (p : Fin (Fintype.card {w : V // w ≠ v})) (c : ℝ)
    (hge : ∀ x : {w : V // w ≠ v} → ℝ,
      x ⬝ᵥ B *ᵥ x + c * (x ⬝ᵥ x) ≤ (zeroExtend v x) ⬝ᵥ Γ.netLapMatrix *ᵥ (zeroExtend v x)) :
    hB.eigenvaluesInc p + c ≤
      Γ.isHermitian_netLapMatrix.eigenvaluesInc (Fin.cast hcard p.succ) := by
  have hadd := hB.add (Matrix.isHermitian_diagonal (fun _ ↦ c))
  have hhigh := le_eigenvaluesInc_of_le_rayleigh hadd Γ.isHermitian_netLapMatrix
    (zeroExtend_injective v) (fun x _ ↦ by
      rw [Matrix.rayleighQuotient_def, Matrix.rayleighQuotient_def, dotProduct_zeroExtend]
      refine div_le_div_of_nonneg_right ?_
        (Finset.sum_nonneg fun w _ ↦ mul_self_nonneg (x w))
      calc x ⬝ᵥ (B + Matrix.diagonal (fun _ ↦ c)) *ᵥ x
          = x ⬝ᵥ B *ᵥ x + c * (x ⬝ᵥ x) := by
            rw [Matrix.add_mulVec, dotProduct_add]
            congr 1
            simp only [dotProduct, mulVec_diagonal, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ (zeroExtend v x) ⬝ᵥ Γ.netLapMatrix *ᵥ (zeroExtend v x) := hge x) p
  rw [eigenvaluesInc_add_diagonal_const hB c p] at hhigh
  have hidx : (⟨p.1 + (Fintype.card V - Fintype.card {w : V // w ≠ v}), by
      have hp := p.2; omega⟩ : Fin (Fintype.card V)) = Fin.cast hcard p.succ := by
    ext; simp only [Fin.val_cast, Fin.val_succ]; omega
  rwa [hidx] at hhigh

/-- Vertex-deletion net-Laplacian interlacing: for any vertex `v` of a finite signed simple graph
`Γ`, `λ_p(N(Γ)) - 1 ≤ λ_p(N(Γ - v)) ≤ λ_{p+1}(N(Γ)) + 1`. -/
theorem netLaplacian_interlacing_deleteVertex {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SignedSimpleGraph V) [DecidableRel Γ.graph.Adj] (v : V)
    (hcard : Fintype.card {w : V // w ≠ v} + 1 = Fintype.card V)
    (p : Fin (Fintype.card {w : V // w ≠ v})) :
    Γ.isHermitian_netLapMatrix.eigenvaluesInc (Fin.cast hcard p.castSucc) - 1 ≤
        (Γ.deleteVertex v).isHermitian_netLapMatrix.eigenvaluesInc p ∧
      (Γ.deleteVertex v).isHermitian_netLapMatrix.eigenvaluesInc p ≤
        Γ.isHermitian_netLapMatrix.eigenvaluesInc (Fin.cast hcard p.succ) + 1 := by
  have hlow : ∀ x : {w : V // w ≠ v} → ℝ,
      (zeroExtend v x) ⬝ᵥ Γ.netLapMatrix *ᵥ (zeroExtend v x) ≤
        x ⬝ᵥ (Γ.deleteVertex v).netLapMatrix *ᵥ x + 1 * (x ⬝ᵥ x) := fun x ↦ by
    rw [Γ.dotProduct_netLapMatrix_mulVec_zeroExtend v x, one_mul]
    refine add_le_add le_rfl (Finset.sum_le_sum fun w _ ↦ ?_)
    split_ifs
    · cases hs : Γ.sign s(v, w.1) <;> simp <;> nlinarith [sq_nonneg (x w)]
    · exact mul_self_nonneg (x w)
  have hhigh : ∀ x : {w : V // w ≠ v} → ℝ,
      x ⬝ᵥ (Γ.deleteVertex v).netLapMatrix *ᵥ x + (-1) * (x ⬝ᵥ x) ≤
        (zeroExtend v x) ⬝ᵥ Γ.netLapMatrix *ᵥ (zeroExtend v x) := fun x ↦ by
    rw [Γ.dotProduct_netLapMatrix_mulVec_zeroExtend v x]
    have hsum : -(x ⬝ᵥ x) ≤ ∑ w : {w : V // w ≠ v},
        (if Γ.graph.Adj v w.1 then Sign.toReal (Γ.sign s(v, w.1)) * x w ^ 2 else 0) := by
      rw [dotProduct, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun w _ ↦ ?_
      split_ifs
      · cases hs : Γ.sign s(v, w.1) <;> simp <;> nlinarith [sq_nonneg (x w)]
      · nlinarith [sq_nonneg (x w)]
    linarith
  refine ⟨deleteVertex_eigenvaluesInc_sub_le Γ v (Γ.deleteVertex v).isHermitian_netLapMatrix
      hcard p 1 hlow, ?_⟩
  have hup := deleteVertex_le_eigenvaluesInc_add Γ v (Γ.deleteVertex v).isHermitian_netLapMatrix
    hcard p (-1) hhigh
  linarith

/-- Stronger upper vertex-deletion interlacing when `v` has negative degree `0`:
`λ_p(N(Γ)) - 1 ≤ λ_p(N(Γ - v)) ≤ λ_{p+1}(N(Γ))`. -/
theorem netLaplacian_interlacing_deleteVertex_of_negDegree_eq_zero {V : Type*} [Fintype V]
    [DecidableEq V] (Γ : SignedSimpleGraph V) [DecidableRel Γ.graph.Adj] {v : V}
    (hneg0 : Γ.negDegree v = 0) (hcard : Fintype.card {w : V // w ≠ v} + 1 = Fintype.card V)
    (p : Fin (Fintype.card {w : V // w ≠ v})) :
    Γ.isHermitian_netLapMatrix.eigenvaluesInc (Fin.cast hcard p.castSucc) - 1 ≤
        (Γ.deleteVertex v).isHermitian_netLapMatrix.eigenvaluesInc p ∧
      (Γ.deleteVertex v).isHermitian_netLapMatrix.eigenvaluesInc p ≤
        Γ.isHermitian_netLapMatrix.eigenvaluesInc (Fin.cast hcard p.succ) := by
  have hlow := (Γ.netLaplacian_interlacing_deleteVertex v hcard p).1
  have hge : ∀ x : {w : V // w ≠ v} → ℝ,
      x ⬝ᵥ (Γ.deleteVertex v).netLapMatrix *ᵥ x + 0 * (x ⬝ᵥ x) ≤
        (zeroExtend v x) ⬝ᵥ Γ.netLapMatrix *ᵥ (zeroExtend v x) := fun x ↦ by
    rw [Γ.dotProduct_netLapMatrix_mulVec_zeroExtend v x, zero_mul, add_zero]
    refine le_add_of_nonneg_right (Finset.sum_nonneg fun w _ ↦ ?_)
    split_ifs with hadj
    · have hsign : Γ.sign s(v, w.1) = .pos := by
        by_contra hne
        have hneg : Γ.sign s(v, w.1) = .neg := Graph.Sign.eq_neg_iff_ne_pos.mpr hne
        have hmem : w.1 ∈ Γ.negGraph.neighborFinset v :=
          (Γ.negGraph.mem_neighborFinset v w.1).mpr ⟨hadj, hneg⟩
        have hpos_card : 0 < Γ.negDegree v := by
          rw [negDegree_def, ← card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨w.1, hmem⟩
        omega
      rw [hsign, Sign.toReal_pos, one_mul]
      exact sq_nonneg (x w)
    · exact le_rfl
  have hup := deleteVertex_le_eigenvaluesInc_add Γ v (Γ.deleteVertex v).isHermitian_netLapMatrix
    hcard p 0 hge
  rw [add_zero] at hup
  exact ⟨hlow, hup⟩

/-- Stronger lower vertex-deletion interlacing when `v` has positive degree `0`:
`λ_p(N(Γ)) ≤ λ_p(N(Γ - v)) ≤ λ_{p+1}(N(Γ)) + 1`. -/
theorem netLaplacian_interlacing_deleteVertex_of_posDegree_eq_zero {V : Type*} [Fintype V]
    [DecidableEq V] (Γ : SignedSimpleGraph V) [DecidableRel Γ.graph.Adj] {v : V}
    (hpos0 : Γ.posDegree v = 0) (hcard : Fintype.card {w : V // w ≠ v} + 1 = Fintype.card V)
    (p : Fin (Fintype.card {w : V // w ≠ v})) :
    Γ.isHermitian_netLapMatrix.eigenvaluesInc (Fin.cast hcard p.castSucc) ≤
        (Γ.deleteVertex v).isHermitian_netLapMatrix.eigenvaluesInc p ∧
      (Γ.deleteVertex v).isHermitian_netLapMatrix.eigenvaluesInc p ≤
        Γ.isHermitian_netLapMatrix.eigenvaluesInc (Fin.cast hcard p.succ) + 1 := by
  have hup := (Γ.netLaplacian_interlacing_deleteVertex v hcard p).2
  have hle : ∀ x : {w : V // w ≠ v} → ℝ,
      (zeroExtend v x) ⬝ᵥ Γ.netLapMatrix *ᵥ (zeroExtend v x) ≤
        x ⬝ᵥ (Γ.deleteVertex v).netLapMatrix *ᵥ x + 0 * (x ⬝ᵥ x) := fun x ↦ by
    rw [Γ.dotProduct_netLapMatrix_mulVec_zeroExtend v x, zero_mul, add_zero]
    refine add_le_of_nonpos_right (Finset.sum_nonpos fun w _ ↦ ?_)
    split_ifs with hadj
    · have hsign : Γ.sign s(v, w.1) = .neg := by
        by_contra hne
        have hpos : Γ.sign s(v, w.1) = .pos := Graph.Sign.eq_pos_iff_ne_neg.mpr hne
        have hmem : w.1 ∈ Γ.posGraph.neighborFinset v :=
          (Γ.posGraph.mem_neighborFinset v w.1).mpr ⟨hadj, hpos⟩
        have hpos_card : 0 < Γ.posDegree v := by
          rw [posDegree_def, ← card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨w.1, hmem⟩
        omega
      rw [hsign, Sign.toReal_neg]
      nlinarith [sq_nonneg (x w)]
    · exact le_rfl
  have hlow := deleteVertex_eigenvaluesInc_sub_le Γ v (Γ.deleteVertex v).isHermitian_netLapMatrix
    hcard p 0 hle
  rw [sub_zero] at hlow
  exact ⟨hlow, hup⟩

end VertexDeletion

/-! ### 4. Complete Co-Regular Counterexamples and Sharp Repair -/

section CompleteCoregularCounterexamplesAndRepair

/-- Counterexample refuting the left inequality `β_p + 2s ≤ α_p` of the unshifted complete
co-regular vertex-deletion claim on `K₃⁻`. -/
theorem exists_completeCoregular_deleteVertex_left_counterexample :
    ∃ (Γ : SignedSimpleGraph (Fin 3)) (_ : DecidableRel Γ.graph.Adj) (k : ℤ) (s : ℕ)
      (v : Fin 3) (hcard : Fintype.card {w : Fin 3 // w ≠ v} + 1 = Fintype.card (Fin 3))
      (p : Fin (Fintype.card {w : Fin 3 // w ≠ v})),
      Γ.IsCompleteCoregular k ∧ (∀ u : Fin 3, Γ.negDegree u = s) ∧
        p.1 + 1 < Fintype.card {w : Fin 3 // w ≠ v} ∧
        ¬ ((Γ.deleteVertex v).isHermitian_netLapMatrix.eigenvaluesInc p + 2 * (s : ℝ) ≤
          Γ.isHermitian_netLapMatrix.eigenvaluesInc (Fin.cast hcard p.castSucc)) := by
  let Γ : SignedSimpleGraph (Fin 3) := ⟨⊤, fun _ ↦ .neg⟩
  have hpos : ∀ u : Fin 3, Γ.posDegree u = 0 := fun u ↦ by
    rw [posDegree_def, ← card_neighborFinset_eq_degree, Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem]
    intro w hw
    have hw' := (Γ.posGraph.mem_neighborFinset u w).mp hw
    simp [posGraph_adj, Γ] at hw'
  have hneg : ∀ u : Fin 3, Γ.negDegree u = 2 := fun u ↦ by
    have hsum := Γ.posDegree_add_negDegree_eq_degree u
    have hdeg : Γ.graph.degree u = 2 :=
      ((⊤ : SimpleGraph (Fin 3)).degree_eq_card_sub_one u).mpr fun _ h ↦ (top_adj u _).mpr h
    rw [hpos u, zero_add, hdeg] at hsum
    exact hsum
  have hcore : Γ.IsCompleteCoregular (-2) := by
    refine ⟨?_, fun u ↦ ?_⟩
    · exact SimpleGraph.IsRegularOfDegree.top
    · rw [signedDegree_def, hpos u, hneg u]
      norm_num
  have hcard : Fintype.card {w : Fin 3 // w ≠ (2 : Fin 3)} + 1 = Fintype.card (Fin 3) := by
    decide
  let p : Fin (Fintype.card {w : Fin 3 // w ≠ (2 : Fin 3)}) := ⟨0, by decide⟩
  have hp : p.1 + 1 < Fintype.card {w : Fin 3 // w ≠ (2 : Fin 3)} := by decide
  refine ⟨Γ, inferInstance, -2, 2, 2, hcard, p, hcore, hneg, hp, ?_⟩
  intro hle
  let x : Fin 3 → ℝ := ![1, -1, 0]
  have hx0 : x ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    simp [x] at h0
  have hα0 : Γ.isHermitian_netLapMatrix.eigenvaluesInc (Fin.cast hcard p.castSucc) ≤ -3 := by
    have hray := Γ.isHermitian_netLapMatrix.eigenvaluesInc_zero_le_rayleighQuotient hx0
    have hidx : (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card (Fin 3))) =
        Fin.cast hcard p.castSucc := by
      ext; rfl
    rw [hidx, Matrix.rayleighQuotient_def] at hray
    have hxx : x ⬝ᵥ x = 2 := by
      simp [dotProduct, Fin.sum_univ_three, x]
      norm_num
    have hxNx : x ⬝ᵥ Γ.netLapMatrix *ᵥ x = -6 := by
      simp only [dotProduct, Matrix.mulVec, netLapMatrix_def, Matrix.sub_apply,
        Matrix.diagonal_apply, adjMatrix_apply, signedDegree_def, hpos, hneg]
      simp [Fin.sum_univ_three, x, Γ]
      norm_num
    rw [hxx, hxNx] at hray
    linarith
  have hβ0 : -2 ≤ (Γ.deleteVertex 2).isHermitian_netLapMatrix.eigenvaluesInc p := by
    have hb := ((Γ.deleteVertex 2).netLaplacian_eigenvaluesInc_bounds p).1
    have hcard2 : (Fintype.card {w : Fin 3 // w ≠ (2 : Fin 3)} : ℝ) = 2 := by
      rw [show Fintype.card {w : Fin 3 // w ≠ (2 : Fin 3)} = 2 by decide]
      norm_num
    rw [hcard2] at hb
    linarith
  norm_num at hle
  linarith

/-- Counterexample refuting the right inequality `α_{p+1} ≤ β_{p+1} + 2s` of the unshifted
complete co-regular vertex-deletion claim on `K₃⁺` (even when `Γ - v` also has constant negative
degree `s = 0`). -/
theorem exists_completeCoregular_deleteVertex_right_counterexample :
    ∃ (Γ : SignedSimpleGraph (Fin 3)) (_ : DecidableRel Γ.graph.Adj) (k : ℤ) (s : ℕ)
      (v : Fin 3) (hcard : Fintype.card {w : Fin 3 // w ≠ v} + 1 = Fintype.card (Fin 3))
      (p : Fin (Fintype.card {w : Fin 3 // w ≠ v}))
      (hp : p.1 + 1 < Fintype.card {w : Fin 3 // w ≠ v}),
      Γ.IsCompleteCoregular k ∧ (∀ u : Fin 3, Γ.negDegree u = s) ∧
        (∀ w : {w : Fin 3 // w ≠ v}, (Γ.deleteVertex v).negDegree w = s) ∧
        ¬ (Γ.isHermitian_netLapMatrix.eigenvaluesInc (Fin.cast hcard p.succ) ≤
          (Γ.deleteVertex v).isHermitian_netLapMatrix.eigenvaluesInc ⟨p.1 + 1, hp⟩ +
            2 * (s : ℝ)) := by
  let Γ : SignedSimpleGraph (Fin 3) := ⟨⊤, fun _ ↦ .pos⟩
  have hneg : ∀ u : Fin 3, Γ.negDegree u = 0 := fun u ↦ by
    rw [negDegree_def, ← card_neighborFinset_eq_degree, Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem]
    intro w hw
    have hw' := (Γ.negGraph.mem_neighborFinset u w).mp hw
    simp [negGraph_adj, Γ] at hw'
  have hpos : ∀ u : Fin 3, Γ.posDegree u = 2 := fun u ↦ by
    have hsum := Γ.posDegree_add_negDegree_eq_degree u
    have hdeg : Γ.graph.degree u = 2 :=
      ((⊤ : SimpleGraph (Fin 3)).degree_eq_card_sub_one u).mpr fun _ h ↦ (top_adj u _).mpr h
    rw [hneg u, add_zero, hdeg] at hsum
    exact hsum
  have hcore : Γ.IsCompleteCoregular 2 := by
    refine ⟨?_, fun u ↦ ?_⟩
    · exact SimpleGraph.IsRegularOfDegree.top
    · rw [signedDegree_def, hpos u, hneg u]
      norm_num
  have hcard : Fintype.card {w : Fin 3 // w ≠ (2 : Fin 3)} + 1 = Fintype.card (Fin 3) := by
    decide
  let p : Fin (Fintype.card {w : Fin 3 // w ≠ (2 : Fin 3)}) := ⟨0, by decide⟩
  have hp : p.1 + 1 < Fintype.card {w : Fin 3 // w ≠ (2 : Fin 3)} := by decide
  have hneg_del : ∀ w : {w : Fin 3 // w ≠ (2 : Fin 3)}, (Γ.deleteVertex 2).negDegree w = 0 := by
    intro w
    rw [negDegree_def, ← card_neighborFinset_eq_degree, Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem]
    intro w' hw'
    have hw'' := ((Γ.deleteVertex 2).negGraph.mem_neighborFinset w w').mp hw'
    simp [negGraph_adj, deleteVertex_sign, Γ] at hw''
  refine ⟨Γ, inferInstance, 2, 0, 2, hcard, p, hp, hcore, hneg, hneg_del, ?_⟩
  intro hle
  let f : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ x 0 + x 1 + x 2
      map_add' := fun x y ↦ by simp; ring
      map_smul' := fun c x ↦ by simp; ring }
  let H : Submodule ℝ (Fin 3 → ℝ) := LinearMap.ker f
  have hrange : LinearMap.range f = ⊤ := by
    rw [eq_top_iff]
    intro r _
    refine ⟨![r, 0, 0], ?_⟩
    simp [f]
  have hHdim : Module.finrank ℝ H = 2 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker f
    rw [hrange, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrk
    exact Nat.add_left_cancel (hrk.trans (by rfl : 3 = 1 + 2))
  have hα1 : 3 ≤ Γ.isHermitian_netLapMatrix.eigenvaluesInc (Fin.cast hcard p.succ) := by
    have hlow := le_eigenvaluesInc_of_subspace_rayleigh_ge Γ.isHermitian_netLapMatrix H
      (by norm_num) hHdim (c := 3) (fun x hxH hx0 ↦ by
        rw [Matrix.le_rayleighQuotient_iff hx0]
        have hsum0 : x 0 + x 1 + x 2 = 0 := by
          have hz : f x = 0 := hxH
          simpa [f] using hz
        have hxNx : x ⬝ᵥ Γ.netLapMatrix *ᵥ x =
            3 * (x ⬝ᵥ x) - (x 0 + x 1 + x 2) ^ 2 := by
          simp only [dotProduct, Matrix.mulVec, netLapMatrix_def, Matrix.sub_apply,
            Matrix.diagonal_apply, adjMatrix_apply, signedDegree_def, hpos, hneg]
          simp [Fin.sum_univ_three, Γ]
          ring
        rw [hxNx, hsum0]
        ring_nf
        exact le_rfl)
    have hidx : (⟨Fintype.card (Fin 3) - 2, by decide⟩ : Fin (Fintype.card (Fin 3))) =
        Fin.cast hcard p.succ := by
      ext; simp [p]
    rwa [hidx] at hlow
  have hβ1 : (Γ.deleteVertex 2).isHermitian_netLapMatrix.eigenvaluesInc ⟨p.1 + 1, hp⟩ ≤ 2 := by
    have hb := ((Γ.deleteVertex 2).netLaplacian_eigenvaluesInc_bounds ⟨p.1 + 1, hp⟩).2
    have hcard2 : (Fintype.card {w : Fin 3 // w ≠ (2 : Fin 3)} : ℝ) = 2 := by
      rw [show Fintype.card {w : Fin 3 // w ≠ (2 : Fin 3)} = 2 by decide]
      norm_num
    rw [hcard2] at hb
    exact hb
  norm_num at hle
  linarith

/-- Sharp repaired interlacing bounds for deleting a vertex `v` from a complete co-regular signed
simple graph `Γ` with constant negative degree `s`:
- middle Laplacian comparison:
  `λ_p(N(Γ)) ≤ λ_p(L(Γ - v)) + (1 - 2s) ≤ λ_{p+1}(N(Γ))`;
- shifted net-Laplacian comparisons using `δ⁻(Γ - v)` and `Δ⁻(Γ - v)`:
  `λ_p(N(Γ - v)) + 2δ⁻(Γ - v) + (1 - 2s) ≤ λ_{p+1}(N(Γ))`,
  `λ_p(N(Γ)) ≤ λ_p(N(Γ - v)) + 2Δ⁻(Γ - v) + (1 - 2s)`, and for `p + 1 < |V| - 1`,
  `λ_{p+1}(N(Γ)) ≤ λ_{p+1}(N(Γ - v)) + 2Δ⁻(Γ - v) + (1 - 2s) ≤ λ_{p+1}(N(Γ - v)) + 1`. -/
theorem netLaplacian_completeCoregular_deleteVertex_interlacing {V : Type*} [Fintype V]
    [DecidableEq V] (Γ : SignedSimpleGraph V) [DecidableRel Γ.graph.Adj] {k : ℤ} {s : ℕ}
    (hcore : Γ.IsCompleteCoregular k) (hs : ∀ u : V, Γ.negDegree u = s) (v : V)
    (hcard : Fintype.card {w : V // w ≠ v} + 1 = Fintype.card V)
    (p : Fin (Fintype.card {w : V // w ≠ v})) :
    have _hne : Nonempty {w : V // w ≠ v} := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt p.2)
    let Γ' := Γ.deleteVertex v
    let α := Γ.isHermitian_netLapMatrix.eigenvaluesInc
    let β := Γ'.isHermitian_netLapMatrix.eigenvaluesInc
    let μ := Γ'.isHermitian_lapMatrix.eigenvaluesInc
    (α (Fin.cast hcard p.castSucc) ≤ μ p + (1 - 2 * (s : ℝ)) ∧
        μ p + (1 - 2 * (s : ℝ)) ≤ α (Fin.cast hcard p.succ)) ∧
      β p + 2 * (Γ'.minNegDegree : ℝ) + (1 - 2 * (s : ℝ)) ≤ α (Fin.cast hcard p.succ) ∧
      α (Fin.cast hcard p.castSucc) ≤
        β p + 2 * (Γ'.maxNegDegree : ℝ) + (1 - 2 * (s : ℝ)) ∧
      (∀ hp : p.1 + 1 < Fintype.card {w : V // w ≠ v},
        α (Fin.cast hcard p.succ) ≤
            β ⟨p.1 + 1, hp⟩ + 2 * (Γ'.maxNegDegree : ℝ) + (1 - 2 * (s : ℝ)) ∧
          α (Fin.cast hcard p.succ) ≤ β ⟨p.1 + 1, hp⟩ + 1) := by
  have hne : Nonempty {w : V // w ≠ v} := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt p.2)
  have hquad : ∀ x : {w : V // w ≠ v} → ℝ,
      (zeroExtend v x) ⬝ᵥ Γ.netLapMatrix *ᵥ (zeroExtend v x) =
        x ⬝ᵥ (Γ.deleteVertex v).lapMatrix *ᵥ x + (1 - 2 * (s : ℝ)) * (x ⬝ᵥ x) := by
    intro x
    rw [Γ.dotProduct_netLapMatrix_mulVec_eq_lap_sub,
      Γ.dotProduct_lapMatrix_mulVec_zeroExtend v x]
    have huniv :
        ∑ w : {w : V // w ≠ v}, (if Γ.graph.Adj v w.1 then x w ^ 2 else 0) = x ⬝ᵥ x := by
      rw [dotProduct]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      have hadj : Γ.graph.Adj v w.1 := IsCompleteCoregular.isUniversal Γ hcore v w.2.symm
      simp only [hadj, ↓reduceIte, sq]
    have hneg_s :
        2 * ∑ u : V, (Γ.negDegree u : ℝ) * (zeroExtend v x u) ^ 2 =
          2 * (s : ℝ) * (x ⬝ᵥ x) := by
      simp_rw [hs]
      rw [← Finset.mul_sum]
      have hsq : (∑ u : V, (zeroExtend v x u) ^ 2) = x ⬝ᵥ x := by
        calc ∑ u : V, (zeroExtend v x u) ^ 2
            = (zeroExtend v x) ⬝ᵥ (zeroExtend v x) := by
              simp only [dotProduct, sq]
          _ = x ⬝ᵥ x := dotProduct_zeroExtend v x
      rw [hsq]
      ring
    rw [huniv, hneg_s]
    ring
  have hmid :
      ∀ q : Fin (Fintype.card {w : V // w ≠ v}),
        Γ.isHermitian_netLapMatrix.eigenvaluesInc (Fin.cast hcard q.castSucc) ≤
            (Γ.deleteVertex v).isHermitian_lapMatrix.eigenvaluesInc q + (1 - 2 * (s : ℝ)) ∧
          (Γ.deleteVertex v).isHermitian_lapMatrix.eigenvaluesInc q + (1 - 2 * (s : ℝ)) ≤
            Γ.isHermitian_netLapMatrix.eigenvaluesInc (Fin.cast hcard q.succ) := fun q ↦ by
    have h1 := deleteVertex_eigenvaluesInc_sub_le Γ v (Γ.deleteVertex v).isHermitian_lapMatrix
      hcard q (1 - 2 * (s : ℝ)) (fun x ↦ le_of_eq (hquad x))
    have h2 := deleteVertex_le_eigenvaluesInc_add Γ v (Γ.deleteVertex v).isHermitian_lapMatrix
      hcard q (1 - 2 * (s : ℝ)) (fun x ↦ le_of_eq (hquad x).symm)
    exact ⟨by linarith, h2⟩
  have hmid_p := hmid p
  have hweyl_p := (Γ.deleteVertex v).netLaplacian_laplacian_weyl_bounds p
  refine ⟨hmid_p, by linarith, by linarith, fun hp ↦ ?_⟩
  let q : Fin (Fintype.card {w : V // w ≠ v}) := ⟨p.1 + 1, hp⟩
  have hmid_q := hmid q
  have hweyl_q := (Γ.deleteVertex v).netLaplacian_laplacian_weyl_bounds q
  have hcast_eq : Fin.cast hcard q.castSucc = Fin.cast hcard p.succ := by
    ext; simp [q]
  have hmax_le : (Γ.deleteVertex v).maxNegDegree ≤ s := by
    obtain ⟨w₀, hw₀⟩ := (Γ.deleteVertex v).exists_negDegree_eq_maxNegDegree
    rw [← hw₀, negDegree_def, ← card_neighborFinset_eq_degree, ← hs w₀.1, negDegree_def,
      ← card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_injOn Subtype.val (fun w hw ↦ ?_)
      (fun a _ b _ h ↦ Subtype.ext h)
    have hadj : (Γ.deleteVertex v).negGraph.Adj w₀ w :=
      ((Γ.deleteVertex v).negGraph.mem_neighborFinset w₀ w).mp hw
    simp only [negGraph_adj, deleteVertex_adj, deleteVertex_sign] at hadj
    exact (Γ.negGraph.mem_neighborFinset w₀.1 w.1).mpr hadj
  have hmax_le_R : ((Γ.deleteVertex v).maxNegDegree : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hmax_le
  have hbound : Γ.isHermitian_netLapMatrix.eigenvaluesInc (Fin.cast hcard p.succ) ≤
      (Γ.deleteVertex v).isHermitian_netLapMatrix.eigenvaluesInc q +
        2 * ((Γ.deleteVertex v).maxNegDegree : ℝ) + (1 - 2 * (s : ℝ)) := by
    rw [← hcast_eq]
    linarith [hmid_q.1, hweyl_q.2]
  exact ⟨hbound, by linarith⟩

end CompleteCoregularCounterexamplesAndRepair

end SignedSimpleGraph

end Papers.arxiv_2310_11907
