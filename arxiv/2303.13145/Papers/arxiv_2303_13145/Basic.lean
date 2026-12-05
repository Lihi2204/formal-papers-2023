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

public import Papers.arxiv_2303_13145.Defs

import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Normalized Laplacian Foundations for Hypergraphs

Algebraic identities, structural bounds, congruence factorizations, eigenvalue monotonicity, and
quadratic-form bridges for the normalized Laplacian of finite hypergraphs (`arXiv:2303.13145v3`,
Sections 1–2 and 4). Foundational definitions live in `Papers.arxiv_2303_13145.Defs` and are
re-exported here.

## Main declarations

- **Standing assumptions, co-degrees, volumes, cuts, and Cheeger constant**:
  `Papers.arxiv_2303_13145.Hypergraph.IsUniform.hasCardGeTwoEdges`,
  `Papers.arxiv_2303_13145.Hypergraph.noIsolated_iff_forall_degree_pos`,
  `Papers.arxiv_2303_13145.Hypergraph.card_coEdgeFinset`,
  `Papers.arxiv_2303_13145.Hypergraph.cutMul_eq_sum_coDegree`,
  `Papers.arxiv_2303_13145.Hypergraph.cutMul_compl_self`,
  `Papers.arxiv_2303_13145.Hypergraph.exists_cheegerConst_eq`,
  `Papers.arxiv_2303_13145.Hypergraph.IsUniform.cheegerConst_le_sub_one`.
- **Banerjee adjacency, Laplacian, and normalized Laplacian factorizations**:
  `Papers.arxiv_2303_13145.Hypergraph.IsUniform.banerjeeAdjMatrix_apply_of_ne`,
  `Papers.arxiv_2303_13145.Hypergraph.HasCardGeTwoEdges.sum_banerjeeAdjMatrix_row`,
  `Papers.arxiv_2303_13145.Hypergraph.IsUniform.dotProduct_banerjeeAdjMatrix_indicator`,
  `sqrtDegMatrix_mul_normLapMatrix_mul_sqrtDegMatrix_eq_lapMatrix`,
  `sqrtDegMatrix_mul_one_sub_normLapMatrix_mul_sqrtDegMatrix_eq_banerjeeAdjMatrix`
  (in `Papers.arxiv_2303_13145.Hypergraph`),
  `Papers.arxiv_2303_13145.Hypergraph.modSqrtLinearEquiv`.
- **Eigenvalue properties and Rayleigh quadratic forms**:
  `Papers.arxiv_2303_13145.Hypergraph.normLapEig₀_antitone`,
  `Papers.arxiv_2303_13145.Hypergraph.normLapEig₁_antitone_on`,
  `Papers.arxiv_2303_13145.Hypergraph.sum_normLapEig₁_eq_trace`,
  `Papers.arxiv_2303_13145.Hypergraph.HasCardGeTwoEdges.rayleighNum_le_sum_sq`,
  `Papers.arxiv_2303_13145.Hypergraph.HasCardGeTwoEdges.dotProduct_lapMatrix_mulVec`,
  `Papers.arxiv_2303_13145.Hypergraph.HasCardGeTwoEdges.dotProduct_normLapMatrix_mulVec`,
  `Papers.arxiv_2303_13145.Hypergraph.HasCardGeTwoEdges.rayleighQuotient_normLapMatrix_modSqrt`,
  `Papers.arxiv_2303_13145.Hypergraph.NoIsolated.rayleighQuotient_normLapMatrix_sqrtDeg`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2303.13145v3`):
- Section 1: standing hyperedge-size condition, co-degrees, volumes, edge boundaries, Cheeger
  constant, `A(H)`, `B(H)`, `D(H)`, `L(H)`, `ℒ(H)`, and eigenvalue indexing.
- Section 2: no-isolated standing condition, Laplacian quadratic forms, and `R_H(\mathbf{y})`
  (eq. (1)).
- Section 3, eq. (2):
  `Papers.arxiv_2303_13145.Hypergraph.HasCardGeTwoEdges.rayleighNum_le_sum_sq`.
- Section 4, eq. (5) & Theorem 4.1: `Papers.arxiv_2303_13145.Hypergraph.modWeight`,
  `Papers.arxiv_2303_13145.Hypergraph.modRayleighH`, and extended integer eigenvalue indexing
  `Papers.arxiv_2303_13145.Hypergraph.normLapEigInt`.
- Section 6: `Papers.arxiv_2303_13145.Hypergraph.cutMul`,
  `Papers.arxiv_2303_13145.Hypergraph.cutMul_eq_sum_coDegree`,
  `Papers.arxiv_2303_13145.Hypergraph.cutMul_compl_self`, and
  `Papers.arxiv_2303_13145.Hypergraph.IsUniform.dotProduct_banerjeeAdjMatrix_indicator`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_13145

open scoped Matrix
open Finset _root_.Hypergraph

namespace Hypergraph

/-! ### 1. Standing Conditions, Co-Degrees, Volumes, Cuts, and Cheeger Constant -/

section BasicConditions

variable {V : Type*}

/-- Every `k`-uniform hypergraph with `2 ≤ k` satisfies `HasCardGeTwoEdges`. -/
theorem IsUniform.hasCardGeTwoEdges {H : Hypergraph V} {k : ℕ} (hu : H.IsUniform k)
    (hk : 2 ≤ k) : HasCardGeTwoEdges H :=
  fun e he ↦ ⟨hu.finite_of_mem he, by rw [hu.ncard_eq he]; exact hk⟩

/-- Any hypergraph with `HasCardGeTwoEdges` has nonempty hyperedges. -/
theorem HasCardGeTwoEdges.hasNonemptyEdges {H : Hypergraph V} (h : HasCardGeTwoEdges H) :
    H.HasNonemptyEdges := fun e he ↦
  (Set.ncard_pos (h e he).1).mp (by have := (h e he).2; omega)

/-- Deleting a hyperedge preserves `HasCardGeTwoEdges`. -/
theorem HasCardGeTwoEdges.deleteEdge {H : Hypergraph V} (h : HasCardGeTwoEdges H)
    (e : Set V) : HasCardGeTwoEdges (H.deleteEdge e) := fun _ hf ↦ h _ hf.1

/-- Every hyperedge finset element of a hypergraph satisfying `HasCardGeTwoEdges` has card at
least `2`. -/
theorem HasCardGeTwoEdges.card_ge_two_of_mem_edgeFinset [Fintype V] {H : Hypergraph V}
    (h : HasCardGeTwoEdges H) {e : Finset V} (he : e ∈ H.edgeFinset) : 2 ≤ #e := by
  rw [← Set.ncard_coe_finset e]
  exact (h (e : Set V) (mem_edgeFinset.mp he)).2

/-- On a finite vertex type with `V(H) = Set.univ`, `NoIsolated H` holds if and only if every
vertex has positive degree. -/
theorem noIsolated_iff_forall_degree_pos [Finite V] {H : Hypergraph V} (hV : V(H) = Set.univ) :
    NoIsolated H ↔ ∀ v : V, 0 < H.degree v := by
  constructor
  · intro hno v
    have hv : ¬ H.IsIsolated v := hno v (hV ▸ Set.mem_univ v)
    have hne : H.degree v ≠ 0 := by
      rwa [ne_eq, H.degree_eq_zero_iff_isIsolated (H.finite_incEdges (Set.toFinite V(H)) v)]
    exact Nat.pos_of_ne_zero hne
  · intro hpos v _
    rw [← H.degree_eq_zero_iff_isIsolated (H.finite_incEdges (Set.toFinite V(H)) v)]
    exact (hpos v).ne'

/-- Every vertex has positive degree under `NoIsolated H` and `V(H) = Set.univ`. -/
theorem NoIsolated.degree_pos [Finite V] {H : Hypergraph V} (hno : NoIsolated H)
    (hV : V(H) = Set.univ) (v : V) : 0 < H.degree v :=
  (noIsolated_iff_forall_degree_pos hV).mp hno v

/-- On a nonempty vertex type with `V(H) = Set.univ`, `NoIsolated H` implies `E(H).Nonempty`. -/
theorem NoIsolated.edgeSet_nonempty [Nonempty V] {H : Hypergraph V} (hno : NoIsolated H)
    (hV : V(H) = Set.univ) : E(H).Nonempty := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hv := hno v₀ (hV ▸ Set.mem_univ v₀)
  simp only [IsIsolated, not_forall, Classical.not_not] at hv
  obtain ⟨e, he, _⟩ := hv
  exact ⟨e, he⟩

/-- On a nonempty finite vertex type with `V(H) = Set.univ`, `NoIsolated H` together with
`HasCardGeTwoEdges` guarantees `2 ≤ Fintype.card V`. -/
theorem NoIsolated.two_le_card [Fintype V] [Nonempty V] {H : Hypergraph V}
    (hno : NoIsolated H) (hge : HasCardGeTwoEdges H) (hV : V(H) = Set.univ) :
    2 ≤ Fintype.card V := by
  obtain ⟨e, he⟩ := NoIsolated.edgeSet_nonempty hno hV
  have hle : e.ncard ≤ (Set.univ : Set V).ncard := Set.ncard_le_ncard (Set.subset_univ e)
  simpa [Set.ncard_univ] using (hge e he).2.trans hle

/-- On a nonempty finite vertex type with `V(H) = Set.univ`, `NoIsolated H` guarantees
`1 ≤ H.minDegree`. -/
theorem NoIsolated.one_le_minDegree [Finite V] [Nonempty V] {H : Hypergraph V}
    (hno : NoIsolated H) (hV : V(H) = Set.univ) : 1 ≤ H.minDegree := by
  have himg : (H.degree '' V(H)).Nonempty :=
    ⟨H.degree (Classical.arbitrary V), Classical.arbitrary V, hV ▸ Set.mem_univ _, rfl⟩
  obtain ⟨v, -, hv⟩ := Nat.sInf_mem himg
  rw [minDegree_def, ← hv]
  exact NoIsolated.degree_pos hno hV v

/-- Symmetry of `Hypergraph.coEdges`. -/
theorem coEdges_comm (H : Hypergraph V) (u v : V) : coEdges H u v = coEdges H v u := by
  ext e; simp [and_comm]

/-- Symmetry of `Hypergraph.coDegree`. -/
theorem coDegree_comm (H : Hypergraph V) (u v : V) : coDegree H u v = coDegree H v u := by
  rw [coDegree_def, coDegree_def, coEdges_comm H]

end BasicConditions

section CoEdgeFinset

variable {V : Type*} [Fintype V]

/-- The cardinality of `coEdgeFinset H u v` equals `coDegree H u v`. -/
theorem card_coEdgeFinset (H : Hypergraph V) (u v : V) :
    #(coEdgeFinset H u v) = coDegree H u v := by
  classical
  have hfin : (coEdges H u v).Finite :=
    (H.finite_edgeSet_of_finite_vertexSet (Set.toFinite V(H))).subset fun _ he ↦ he.1
  rw [coDegree_def, Set.ncard_eq_toFinset_card (coEdges H u v) hfin]
  refine Finset.card_bij (fun s _ ↦ (s : Set V))
    (fun s hs ↦ (Set.Finite.mem_toFinset _).mpr <| by
      rcases mem_coEdgeFinset.mp hs with ⟨he, hu, hv⟩
      exact mem_coEdges_iff.mpr ⟨he, hu, hv⟩)
    (fun _ _ _ _ h ↦ Finset.coe_injective h) (fun e he ↦ ?_)
  rcases mem_coEdges_iff.mp ((Set.Finite.mem_toFinset _).mp he) with ⟨heE, hu, hv⟩
  exact ⟨(Set.toFinite e).toFinset,
    mem_coEdgeFinset.mpr ⟨by simpa using heE, by simpa using hu, by simpa using hv⟩, by simp⟩

/-- Sum of co-degrees with distinct neighbors equals `∑ e ∈ incEdgeFinset u, (#e - 1)`. -/
theorem sum_coDegree_ne_eq_sum_card_sub_one [DecidableEq V] (H : Hypergraph V) (u : V) :
    ∑ v : V, (if v = u then 0 else coDegree H u v) =
      ∑ e ∈ H.incEdgeFinset u, (#e - 1) := by
  classical
  have step : ∀ v : V, (if v = u then 0 else coDegree H u v) =
      ∑ e ∈ H.incEdgeFinset u, if v ∈ e ∧ v ≠ u then 1 else 0 := fun v ↦ by
    by_cases hvu : v = u
    · subst hvu; simp
    · rw [ite_eq_right hvu, ← card_coEdgeFinset H, Finset.card_eq_sum_ones, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext e; simp [mem_coEdgeFinset, mem_incEdgeFinset, hvu]; tauto
  simp_rw [step]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hue : u ∈ e := (mem_incEdgeFinset.mp he).2
  have hfilt : (Finset.univ.filter fun v : V ↦ v ∈ e ∧ v ≠ u) = e.erase u := by
    ext v; simp [and_comm]
  rw [Finset.sum_boole, Nat.cast_id, hfilt, Finset.card_erase_of_mem hue]

/-- In a `k`-uniform hypergraph, the sum of `coDegree H u v` over `v ≠ u` equals
`(k - 1) * H.degree u`. -/
theorem IsUniform.sum_coDegree_ne_eq_mul_degree [DecidableEq V] {H : Hypergraph V} {k : ℕ}
    (hu : H.IsUniform k) (u : V) :
    ∑ v : V, (if v = u then 0 else coDegree H u v) = (k - 1) * H.degree u := by
  rw [sum_coDegree_ne_eq_sum_card_sub_one H]
  have hconst : ∀ e ∈ H.incEdgeFinset u, #e - 1 = k - 1 := fun e he ↦ by
    have hmem : e ∈ H.edgeFinset := mem_edgeFinset.mpr (mem_incEdgeFinset.mp he).1
    rw [hu.card_eq_of_mem_edgeFinset hmem]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, H.card_incEdgeFinset, mul_comm]

end CoEdgeFinset

section VolumeAndBoundary

variable {V : Type*}

/-- Lower bound `H.minDegree * #S ≤ volume H S` when `V(H) = Set.univ`. -/
theorem minDegree_mul_card_le_volume {H : Hypergraph V} (hV : V(H) = Set.univ) (S : Finset V) :
    H.minDegree * #S ≤ volume H S := by
  rw [volume_def, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun v _ ↦ H.minDegree_le_degree (hV ▸ Set.mem_univ v)

/-- Upper bound `volume H S ≤ H.maxDegree * #S` when `V(H) = Set.univ`. -/
theorem volume_le_maxDegree_mul_card [Finite V] {H : Hypergraph V} (hV : V(H) = Set.univ)
    (S : Finset V) : volume H S ≤ H.maxDegree * #S := by
  rw [volume_def, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun v _ ↦ H.degree_le_maxDegree (Set.toFinite _) (hV ▸ Set.mem_univ v)

/-- Any nonempty subset has positive volume when `NoIsolated H` and `V(H) = Set.univ`. -/
theorem NoIsolated.volume_pos_of_nonempty [Finite V] {H : Hypergraph V} (hno : NoIsolated H)
    (hV : V(H) = Set.univ) {S : Finset V} (hS : S.Nonempty) : 0 < volume H S := by
  obtain ⟨u, hu⟩ := hS
  exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨u, hu, NoIsolated.degree_pos hno hV u⟩

section FintypeVolume

variable [Fintype V]

/-- Partition identity `vol(S) + vol(Sᶜ) = vol(univ)`. -/
theorem volume_add_volume_compl [DecidableEq V] (H : Hypergraph V) (S : Finset V) :
    volume H S + volume H Sᶜ = volume H Finset.univ := by
  simp only [volume_def, Finset.sum_add_sum_compl]

/-- In a `k`-uniform hypergraph, `vol(S) + vol(Sᶜ) = k * H.size`. -/
theorem IsUniform.volume_add_volume_compl [DecidableEq V] {H : Hypergraph V} {k : ℕ}
    (hu : H.IsUniform k) (S : Finset V) : volume H S + volume H Sᶜ = k * H.size := by
  rw [Hypergraph.volume_add_volume_compl H, volume_def, hu.sum_degree_eq_mul_size_univ]

/-- In a `k`-uniform hypergraph, `vol(univ) = k * H.size`. -/
theorem IsUniform.volume_univ {H : Hypergraph V} {k : ℕ} (hu : H.IsUniform k) :
    volume H Finset.univ = k * H.size := by
  rw [volume_def, hu.sum_degree_eq_mul_size_univ]

/-- The full vertex set has positive volume under `[Nonempty V]`, `NoIsolated H`, and
`V(H) = Set.univ`. -/
theorem NoIsolated.volume_univ_pos [Nonempty V] {H : Hypergraph V} (hno : NoIsolated H)
    (hV : V(H) = Set.univ) : 0 < volume H Finset.univ :=
  NoIsolated.volume_pos_of_nonempty hno hV Finset.univ_nonempty

/-- Co-degree formula `m(X, Y) = ∑ u ∈ X, ∑ v ∈ Y, (if v = u then 0 else e_H(u, v))`. -/
theorem cutMul_eq_sum_coDegree [DecidableEq V] (H : Hypergraph V) (X Y : Finset V) :
    cutMul H X Y = ∑ u ∈ X, ∑ v ∈ Y, if v = u then 0 else coDegree H u v := by
  classical
  have hs : ∀ (s : Finset V) (f : V → ℕ),
      (∑ x ∈ s, f x) = ∑ x : V, if x ∈ s then f x else 0 := fun s f ↦ by
    symm
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl
  have h1 : cutMul H X Y =
      ∑ e ∈ H.edgeFinset, ∑ u ∈ X, ∑ v ∈ Y, if u ∈ e ∧ v ∈ e ∧ v ≠ u then 1 else 0 := by
    rw [cutMul_def]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.sum_filter, hs e]
    trans ∑ u : V, ∑ v : V, if u ∈ e ∧ u ∈ X ∧ v ∈ e ∧ v ∈ Y ∧ v ≠ u then 1 else 0
    · refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases hue : u ∈ e <;> by_cases huX : u ∈ X
      · simp only [hue, huX, ↓reduceIte, true_and]
        rw [Finset.card_eq_sum_ones, Finset.sum_filter, hs e]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases hve : v ∈ e <;> by_cases hvY : v ∈ Y <;> by_cases hvu : v = u <;>
          simp [hve, hvY, hvu]
      all_goals simp [hue, huX]
    · symm
      rw [hs X]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases huX : u ∈ X
      · simp only [huX, ↓reduceIte, hs Y]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases hue : u ∈ e <;> by_cases hve : v ∈ e <;> by_cases hvY : v ∈ Y <;>
          by_cases hvu : v = u <;> simp [hue, hve, hvY, hvu]
      · simp [huX]
  have h2 : (∑ e ∈ H.edgeFinset, ∑ u ∈ X, ∑ v ∈ Y, if u ∈ e ∧ v ∈ e ∧ v ≠ u then 1 else 0) =
      ∑ u ∈ X, ∑ v ∈ Y, ∑ e ∈ H.edgeFinset, if u ∈ e ∧ v ∈ e ∧ v ≠ u then 1 else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
  rw [h1, h2]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hvu : v = u
  · subst hvu; simp
  · rw [ite_eq_right hvu, ← card_coEdgeFinset H, Finset.card_eq_sum_ones, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext e; simp [mem_coEdgeFinset, hvu, and_comm]

/-- Symmetry `m(X, Y) = m(Y, X)`. -/
theorem cutMul_comm (H : Hypergraph V) (X Y : Finset V) : cutMul H X Y = cutMul H Y X := by
  classical
  rw [cutMul_eq_sum_coDegree H, cutMul_eq_sum_coDegree H, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hxy : x = y
  · subst hxy; simp
  · simp [hxy, Ne.symm hxy, coDegree_comm H]

/-- Exact identity `m(S, Sᶜ) = |∂S|`. -/
theorem cutMul_compl_self [DecidableEq V] (H : Hypergraph V) (S : Finset V) :
    cutMul H S Sᶜ = boundaryCard H S := by
  classical
  rw [cutMul_def, boundaryCard_def]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  trans ∑ _u ∈ e.filter (· ∈ S), #(e.filter (· ∈ Sᶜ))
  · refine Finset.sum_congr (by ext v; simp) fun u hu ↦ ?_
    have huS : u ∈ S := (Finset.mem_filter.mp hu).2
    congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_compl]
    exact ⟨fun ⟨hv, hvS, _⟩ ↦ ⟨hv, hvS⟩, fun ⟨hv, hvS⟩ ↦ ⟨hv, hvS, fun h ↦ hvS (h ▸ huS)⟩⟩
  · rw [Finset.sum_const, smul_eq_mul]
    congr 1
    · exact congrArg Finset.card (by ext v; simp)
    · exact congrArg Finset.card (by ext v; simp)

/-- Co-degree formula `|∂S| = ∑ u ∈ S, ∑ v ∈ Sᶜ, e_H(u, v)`. -/
theorem boundaryCard_eq_sum_coDegree [DecidableEq V] (H : Hypergraph V) (S : Finset V) :
    boundaryCard H S = ∑ u ∈ S, ∑ v ∈ Sᶜ, coDegree H u v := by
  rw [← cutMul_compl_self H, cutMul_eq_sum_coDegree H]
  refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ ?_
  exact ite_eq_right fun (h : v = u) ↦ (Finset.mem_compl.mp hv) (h ▸ hu)

/-- Complement symmetry `|∂(Sᶜ)| = |∂S|`. -/
theorem boundaryCard_compl [DecidableEq V] (H : Hypergraph V) (S : Finset V) :
    boundaryCard H Sᶜ = boundaryCard H S := by
  rw [← cutMul_compl_self H, compl_compl, cutMul_comm H, cutMul_compl_self H]

/-- In a `k`-uniform hypergraph, `|∂{u}| = (k - 1) * d_H(u)`. -/
theorem IsUniform.boundaryCard_singleton {H : Hypergraph V} {k : ℕ} (hu : H.IsUniform k)
    (u : V) : boundaryCard H {u} = (k - 1) * H.degree u := by
  classical
  rw [boundaryCard_eq_sum_coDegree H, Finset.sum_singleton]
  have hsum : ∑ v ∈ ({u} : Finset V)ᶜ, coDegree H u v =
      ∑ v : V, if v = u then 0 else coDegree H u v := by
    symm
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext v; simp
  rw [hsum, IsUniform.sum_coDegree_ne_eq_mul_degree hu u]

/-- In a `k`-uniform hypergraph, `|∂S| ≤ (k - 1) * vol(S)` for every `S`. -/
theorem IsUniform.boundaryCard_le_mul_volume {H : Hypergraph V} {k : ℕ} (hu : H.IsUniform k)
    (S : Finset V) : boundaryCard H S ≤ (k - 1) * volume H S := by
  classical
  rw [boundaryCard_eq_sum_coDegree H, volume_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun u huS ↦ ?_
  calc ∑ v ∈ Sᶜ, coDegree H u v
      ≤ ∑ v ∈ Finset.univ.erase u, coDegree H u v :=
        Finset.sum_le_sum_of_subset fun v hv ↦ Finset.mem_erase.mpr
          ⟨fun h ↦ (Finset.mem_compl.mp hv) (h ▸ huS), Finset.mem_univ v⟩
    _ = ∑ v : V, (if v = u then 0 else coDegree H u v) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext v; simp [Finset.mem_erase]
    _ = (k - 1) * H.degree u := IsUniform.sum_coDegree_ne_eq_mul_degree hu u

/-- When `2 ≤ Fintype.card V`, `cheegerFinsets H` is nonempty. -/
theorem cheegerFinsets_nonempty {H : Hypergraph V} (hcard : 2 ≤ Fintype.card V) :
    (cheegerFinsets H).Nonempty := by
  classical
  obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  have hne_univ : ({v₀} : Finset V) ≠ Finset.univ := fun h ↦ by
    have := congrArg Finset.card h
    simp only [Finset.card_singleton, Finset.card_univ] at this
    omega
  have hc_ne : ({v₀} : Finset V)ᶜ.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    have := congrArg Finset.card h0
    rw [Finset.card_compl, Finset.card_singleton, Finset.card_empty] at this
    have : Fintype.card V ≤ 1 := by omega
    omega
  have hc_ne_univ : ({v₀} : Finset V)ᶜ ≠ Finset.univ := fun h ↦ by
    have hmem : v₀ ∈ ({v₀} : Finset V)ᶜ := h ▸ Finset.mem_univ v₀
    simp at hmem
  by_cases hle : volume H {v₀} ≤ volume H ({v₀} : Finset V)ᶜ
  · exact ⟨{v₀}, mem_cheegerFinsets_iff.mpr ⟨Finset.singleton_nonempty v₀, hne_univ, hle⟩⟩
  · exact ⟨{v₀}ᶜ, mem_cheegerFinsets_iff.mpr
      ⟨hc_ne, hc_ne_univ, by simpa only [compl_compl] using le_of_not_ge hle⟩⟩

/-- When `2 ≤ Fintype.card V`, the Cheeger constant is attained by some `S ∈ cheegerFinsets H`. -/
theorem exists_cheegerConst_eq {H : Hypergraph V} (hcard : 2 ≤ Fintype.card V) :
    ∃ S ∈ cheegerFinsets H,
      cheegerConst H = (boundaryCard H S : ℝ) / (volume H S : ℝ) := by
  let f : Finset V → ℝ := fun S ↦ (boundaryCard H S : ℝ) / (volume H S : ℝ)
  obtain ⟨S, hS, hmin⟩ :=
    Finset.exists_min_image (cheegerFinsets H) f (cheegerFinsets_nonempty hcard)
  refine ⟨S, hS, le_antisymm ?_ ?_⟩
  · rw [cheegerConst_def]
    exact csInf_le ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ by positivity⟩ ⟨S, hS, rfl⟩
  · rw [cheegerConst_def]
    exact le_csInf ⟨f S, S, hS, rfl⟩ fun _ ⟨T, hT, hr⟩ ↦ hr ▸ hmin T hT

/-- The Cheeger constant `h(H)` is always nonnegative. -/
theorem cheegerConst_nonneg (H : Hypergraph V) : 0 ≤ cheegerConst H := by
  rw [cheegerConst_def]
  exact Real.sInf_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ by positivity

/-- For every admissible `S ∈ cheegerFinsets H`, `h(H) ≤ |∂S| / vol(S)`. -/
theorem cheegerConst_le_div {H : Hypergraph V} {S : Finset V} (hS : S ∈ cheegerFinsets H) :
    cheegerConst H ≤ (boundaryCard H S : ℝ) / (volume H S : ℝ) := by
  rw [cheegerConst_def]
  exact csInf_le ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ by positivity⟩ ⟨S, hS, rfl⟩

/-- For every nonempty proper subset `S` with `vol(S) ≤ vol(Sᶜ)`, `h(H) * vol(S) ≤ |∂S|`. -/
theorem NoIsolated.cheegerConst_mul_volume_le_boundaryCard [DecidableEq V] {H : Hypergraph V}
    (hno : NoIsolated H) (hV : V(H) = Set.univ) {S : Finset V} (hSne : S.Nonempty)
    (hSuniv : S ≠ Finset.univ) (hvol : volume H S ≤ volume H Sᶜ) :
    cheegerConst H * (volume H S : ℝ) ≤ (boundaryCard H S : ℝ) := by
  have hSmem : S ∈ cheegerFinsets H := mem_cheegerFinsets_iff.mpr ⟨hSne, hSuniv, hvol⟩
  have hpos : (0 : ℝ) < volume H S :=
    Nat.cast_pos.mpr (NoIsolated.volume_pos_of_nonempty hno hV hSne)
  exact (le_div_iff₀ hpos).mp (cheegerConst_le_div hSmem)

/-- In a `k`-uniform hypergraph (`2 ≤ k`) with `2 ≤ Fintype.card V` and no isolated vertices,
`h(H) ≤ k - 1`. -/
theorem IsUniform.cheegerConst_le_sub_one {H : Hypergraph V} {k : ℕ} (hu : H.IsUniform k)
    (hk : 2 ≤ k) (hcard : 2 ≤ Fintype.card V) (hno : NoIsolated H) (hV : V(H) = Set.univ) :
    cheegerConst H ≤ (k : ℝ) - 1 := by
  classical
  obtain ⟨S, hS, hEq⟩ := exists_cheegerConst_eq hcard
  have hSne : S.Nonempty := (mem_cheegerFinsets_iff.mp hS).1
  have hpos : (0 : ℝ) < volume H S :=
    Nat.cast_pos.mpr (NoIsolated.volume_pos_of_nonempty hno hV hSne)
  rw [hEq, div_le_iff₀ hpos]
  have hbound := IsUniform.boundaryCard_le_mul_volume hu S
  have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [← hk1, ← Nat.cast_mul]
  exact_mod_cast hbound

end FintypeVolume

end VolumeAndBoundary

/-! ### 2. Matrices, Scaling Factorizations, Eigenvalues, and Quadratic Forms -/

section BanerjeeMatrices

section WeightProps

variable {V : Type*}

/-- `modWeight H u` is always at least `1`. -/
theorem one_le_modWeight (H : Hypergraph V) (u : V) : 1 ≤ modWeight H u := by
  rw [modWeight_def]
  split_ifs with h <;> omega

/-- When `NoIsolated H` and `V(H) = Set.univ`, `modWeight H u = H.degree u`. -/
theorem NoIsolated.modWeight_eq_degree [Finite V] {H : Hypergraph V} (hno : NoIsolated H)
    (hV : V(H) = Set.univ) (u : V) : modWeight H u = H.degree u := by
  rw [modWeight_def]
  exact ite_eq_right fun h ↦ (NoIsolated.degree_pos hno hV u).ne' h

end WeightProps

section BanerjeeAdj

variable {V : Type*} [Fintype V]

/-- Off-diagonal entries of `A(H)` for a `k`-uniform hypergraph. -/
theorem IsUniform.banerjeeAdjMatrix_apply_of_ne {H : Hypergraph V} {k : ℕ}
    (hu : H.IsUniform k) {u v : V} (hne : u ≠ v) :
    banerjeeAdjMatrix H u v = (coDegree H u v : ℝ) / ((k : ℝ) - 1) := by
  rw [Hypergraph.banerjeeAdjMatrix_apply_of_ne H hne]
  have hterm : ∀ e ∈ coEdgeFinset H u v, ((#e : ℝ) - 1)⁻¹ = ((k : ℝ) - 1)⁻¹ := fun e he ↦ by
    have heE : e ∈ H.edgeFinset := mem_edgeFinset.mpr (mem_coEdgeFinset.mp he).1
    rw [hu.card_eq_of_mem_edgeFinset heE]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, card_coEdgeFinset H,
    div_eq_mul_inv]

/-- Banerjee's adjacency matrix `A(H)` is Hermitian. -/
theorem isHermitian_banerjeeAdjMatrix (H : Hypergraph V) : (banerjeeAdjMatrix H).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    isSymm_banerjeeAdjMatrix H]

/-- Row sum of `A(H)` equals vertex degree when every hyperedge has at least `2` vertices. -/
theorem HasCardGeTwoEdges.sum_banerjeeAdjMatrix_row {H : Hypergraph V}
    (hge : HasCardGeTwoEdges H) (u : V) :
    ∑ v : V, banerjeeAdjMatrix H u v = (H.degree u : ℝ) := by
  classical
  have hterm : ∀ v : V, banerjeeAdjMatrix H u v =
      ∑ e ∈ H.incEdgeFinset u, if v ≠ u ∧ v ∈ e then ((#e : ℝ) - 1)⁻¹ else 0 := fun v ↦ by
    by_cases hvu : v = u
    · subst hvu; simp
    · rw [banerjeeAdjMatrix_apply_of_ne H (Ne.symm hvu), ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext e; simp [mem_coEdgeFinset, mem_incEdgeFinset, hvu]; tauto
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hedge : ∀ e ∈ H.incEdgeFinset u,
      (∑ v : V, if v ≠ u ∧ v ∈ e then ((#e : ℝ) - 1)⁻¹ else 0) = 1 := fun e he ↦ by
    have hue : u ∈ e := (mem_incEdgeFinset.mp he).2
    have hcard : 2 ≤ #e :=
      HasCardGeTwoEdges.card_ge_two_of_mem_edgeFinset hge
        (mem_edgeFinset.mpr (mem_incEdgeFinset.mp he).1)
    have hsub : (Finset.univ.filter fun v : V ↦ v ≠ u ∧ v ∈ e) = e.erase u := by
      ext v; simp [Finset.mem_erase]
    rw [← Finset.sum_filter, hsub, Finset.sum_const, Finset.card_erase_of_mem hue, nsmul_eq_mul,
      Nat.cast_sub (by omega), Nat.cast_one]
    have hcard_real : (2 : ℝ) ≤ (#e : ℝ) := by exact_mod_cast hcard
    exact mul_inv_cancel₀ (by linarith)
  rw [Finset.sum_congr rfl hedge, Finset.sum_const, nsmul_eq_mul, mul_one, H.card_incEdgeFinset]

/-- Relation `B(H) = (k - 1) • A(H)` for `k`-uniform hypergraphs. -/
theorem IsUniform.smul_banerjeeAdjMatrix_eq_banerjeeBMatrix {H : Hypergraph V} {k : ℕ}
    (hu : H.IsUniform k) (hk : 2 ≤ k) :
    ((k : ℝ) - 1) • banerjeeAdjMatrix H = banerjeeBMatrix H := by
  ext u v
  simp only [Matrix.smul_apply, smul_eq_mul]
  by_cases huv : u = v
  · subst huv; simp
  · rw [banerjeeBMatrix_apply_of_ne H huv, IsUniform.banerjeeAdjMatrix_apply_of_ne hu huv]
    have hne : (k : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    exact mul_div_cancel₀ _ hne

/-- Bilinear evaluation `z_X^T A(H) z_Y = m(X, Y) / (k - 1)` for `k`-uniform hypergraphs. -/
theorem IsUniform.dotProduct_banerjeeAdjMatrix_indicator [DecidableEq V] {H : Hypergraph V}
    {k : ℕ} (hu : H.IsUniform k) (X Y : Finset V) :
    (fun u ↦ if u ∈ X then (1 : ℝ) else 0) ⬝ᵥ
        (banerjeeAdjMatrix H *ᵥ fun v ↦ if v ∈ Y then (1 : ℝ) else 0) =
      (cutMul H X Y : ℝ) / ((k : ℝ) - 1) := by
  classical
  have hmul : ∀ u : V, (banerjeeAdjMatrix H *ᵥ fun v ↦ if v ∈ Y then (1 : ℝ) else 0) u =
      ∑ v ∈ Y, if v = u then (0 : ℝ) else (coDegree H u v : ℝ) / ((k : ℝ) - 1) := fun u ↦ by
    rw [Matrix.mulVec, dotProduct]
    have hterm : ∀ v : V, banerjeeAdjMatrix H u v * (if v ∈ Y then (1 : ℝ) else 0) =
        if v ∈ Y then if v = u then 0 else (coDegree H u v : ℝ) / ((k : ℝ) - 1) else 0 :=
      fun v ↦ by
        split_ifs with hvY hvu
        · simp [hvu]
        · rw [mul_one, IsUniform.banerjeeAdjMatrix_apply_of_ne hu (Ne.symm hvu)]
        · simp
    simp_rw [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  calc (fun u ↦ if u ∈ X then (1 : ℝ) else 0) ⬝ᵥ
          (banerjeeAdjMatrix H *ᵥ fun v ↦ if v ∈ Y then (1 : ℝ) else 0)
      = ∑ u ∈ X, ∑ v ∈ Y, if v = u then (0 : ℝ) else (coDegree H u v : ℝ) / ((k : ℝ) - 1) := by
        simp_rw [dotProduct, hmul]
        have hterm : ∀ u : V,
            (if u ∈ X then (1 : ℝ) else 0) *
              (∑ v ∈ Y, if v = u then (0 : ℝ) else (coDegree H u v : ℝ) / ((k : ℝ) - 1)) =
            if u ∈ X then
              ∑ v ∈ Y, if v = u then (0 : ℝ) else (coDegree H u v : ℝ) / ((k : ℝ) - 1)
            else 0 := fun u ↦ by split_ifs <;> simp
        simp_rw [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ = (∑ u ∈ X, ∑ v ∈ Y, if v = u then (0 : ℝ) else (coDegree H u v : ℝ)) /
          ((k : ℝ) - 1) := by
        simp_rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
        split_ifs <;> simp
    _ = (cutMul H X Y : ℝ) / ((k : ℝ) - 1) := by
        rw [cutMul_eq_sum_coDegree H]
        push_cast
        refine congrArg (· / ((k : ℝ) - 1)) (Finset.sum_congr rfl fun u _ ↦
          Finset.sum_congr rfl fun v _ ↦ ?_)
        split_ifs <;> simp

private lemma banerjeeAdjMatrix_eq_zero_of_degree_zero (H : Hypergraph V) {u v : V}
    (hu : H.degree u = 0) : banerjeeAdjMatrix H u v = 0 := by
  classical
  have hinc : H.incEdgeFinset u = ∅ := Finset.card_eq_zero.mp (by rw [H.card_incEdgeFinset, hu])
  by_cases huv : u = v
  · subst huv; simp
  · rw [banerjeeAdjMatrix_def, Matrix.of_apply, ite_eq_right huv, hinc, Finset.sum_empty]

end BanerjeeAdj

section SpectralMatrices

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The Laplacian matrix `L(H)` is Hermitian. -/
theorem isHermitian_lapMatrix (H : Hypergraph V) : (lapMatrix H).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, isSymm_lapMatrix H]

/-- Unconditional congruence factorization `D(H)^{1/2} ℒ(H) D(H)^{1/2} = L(H)`. -/
theorem sqrtDegMatrix_mul_normLapMatrix_mul_sqrtDegMatrix_eq_lapMatrix (H : Hypergraph V) :
    sqrtDegMatrix H * normLapMatrix H * sqrtDegMatrix H = lapMatrix H := by
  ext u v
  rw [sqrtDegMatrix_def, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases huv : u = v
  · subst huv
    simp only [normLapMatrix_apply_self, lapMatrix_def, Matrix.sub_apply, degMatrix_def,
      Matrix.diagonal_apply_eq, banerjeeAdjMatrix_apply_self, sub_zero]
    by_cases hdeg : H.degree u = 0
    · simp [hdeg]
    · rw [ite_eq_right hdeg, mul_one]
      exact Real.mul_self_sqrt (Nat.cast_nonneg _)
  · rw [normLapMatrix_apply_of_ne H huv, lapMatrix_def, Matrix.sub_apply, degMatrix_def,
      Matrix.diagonal_apply_ne _ huv, zero_sub, Real.sqrt_mul (Nat.cast_nonneg _)]
    by_cases hu : H.degree u = 0
    · simp [hu, banerjeeAdjMatrix_eq_zero_of_degree_zero H hu]
    · by_cases hv : H.degree v = 0
      · have hba : banerjeeAdjMatrix H u v = 0 := by
          rw [← (isSymm_banerjeeAdjMatrix H).apply u v]
          exact banerjeeAdjMatrix_eq_zero_of_degree_zero H hv
        simp [hv, hba]
      · have husq : Real.sqrt (H.degree u) ≠ 0 :=
          (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hu))).ne'
        have hvsq : Real.sqrt (H.degree v) ≠ 0 :=
          (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hv))).ne'
        field_simp [husq, hvsq]

/-- Unconditional congruence factorization `D(H)^{1/2} (1 - ℒ(H)) D(H)^{1/2} = A(H)`. -/
theorem sqrtDegMatrix_mul_one_sub_normLapMatrix_mul_sqrtDegMatrix_eq_banerjeeAdjMatrix
    (H : Hypergraph V) :
    sqrtDegMatrix H * (1 - normLapMatrix H) * sqrtDegMatrix H = banerjeeAdjMatrix H := by
  calc sqrtDegMatrix H * (1 - normLapMatrix H) * sqrtDegMatrix H
      = sqrtDegMatrix H * sqrtDegMatrix H -
          sqrtDegMatrix H * normLapMatrix H * sqrtDegMatrix H := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    _ = degMatrix H - lapMatrix H := by
        rw [sqrtDegMatrix_mul_normLapMatrix_mul_sqrtDegMatrix_eq_lapMatrix H]
        congr 1
        ext u v
        rw [sqrtDegMatrix_def, Matrix.diagonal_mul_diagonal, degMatrix_def]
        by_cases huv : u = v
        · subst huv; simp [Real.mul_self_sqrt (Nat.cast_nonneg _)]
        · simp [huv]
    _ = banerjeeAdjMatrix H := by rw [lapMatrix_def, sub_sub_cancel]

/-- Trace of `ℒ(H)` equals the number of non-isolated vertices of `H`. -/
theorem trace_normLapMatrix (H : Hypergraph V) :
    (normLapMatrix H).trace = ∑ v : V, if H.degree v = 0 then (0 : ℝ) else 1 := by
  simp [Matrix.trace]

/-- Under `NoIsolated H` and `V(H) = Set.univ`, `trace ℒ(H) = Fintype.card V`. -/
theorem NoIsolated.trace_normLapMatrix {H : Hypergraph V} (hno : NoIsolated H)
    (hV : V(H) = Set.univ) : (normLapMatrix H).trace = Fintype.card V := by
  rw [Hypergraph.trace_normLapMatrix H]
  have hconst : ∀ v : V, (if H.degree v = 0 then (0 : ℝ) else 1) = 1 :=
    fun v ↦ ite_eq_right fun h ↦ (NoIsolated.degree_pos hno hV v).ne' h
  simp [hconst]

/-- `M^{1/2} * M^{-1/2} = 1`. -/
@[simp]
theorem modSqrtMatrix_mul_modInvSqrtMatrix (H : Hypergraph V) :
    modSqrtMatrix H * modInvSqrtMatrix H = 1 := by
  rw [modSqrtMatrix_def, modInvSqrtMatrix_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with u
  have hne : Real.sqrt (modWeight H u) ≠ 0 :=
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (one_le_modWeight H u))).ne'
  exact mul_inv_cancel₀ hne

/-- `M^{-1/2} * M^{1/2} = 1`. -/
@[simp]
theorem modInvSqrtMatrix_mul_modSqrtMatrix (H : Hypergraph V) :
    modInvSqrtMatrix H * modSqrtMatrix H = 1 := by
  rw [modInvSqrtMatrix_def, modSqrtMatrix_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with u
  have hne : Real.sqrt (modWeight H u) ≠ 0 :=
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (one_le_modWeight H u))).ne'
  exact inv_mul_cancel₀ hne

/-- Linear equivalence induced by multiplication by `M^{1/2}`. -/
noncomputable def modSqrtLinearEquiv (H : Hypergraph V) : (V → ℝ) ≃ₗ[ℝ] (V → ℝ) where
  toFun := (modSqrtMatrix H *ᵥ ·)
  map_add' x y := Matrix.mulVec_add _ x y
  map_smul' c x := Matrix.mulVec_smul _ c x
  invFun := (modInvSqrtMatrix H *ᵥ ·)
  left_inv := fun x ↦ by
    dsimp only; rw [Matrix.mulVec_mulVec, modInvSqrtMatrix_mul_modSqrtMatrix H, Matrix.one_mulVec]
  right_inv := fun x ↦ by
    dsimp only; rw [Matrix.mulVec_mulVec, modSqrtMatrix_mul_modInvSqrtMatrix H, Matrix.one_mulVec]

@[simp]
theorem modSqrtLinearEquiv_apply (H : Hypergraph V) (y : V → ℝ) :
    modSqrtLinearEquiv H y = modSqrtMatrix H *ᵥ y := rfl

@[simp]
theorem modSqrtLinearEquiv_symm_apply (H : Hypergraph V) (z : V → ℝ) :
    (modSqrtLinearEquiv H).symm z = modInvSqrtMatrix H *ᵥ z := rfl

/-- Decreasing monotonicity of `normLapEig₀`. -/
theorem normLapEig₀_antitone (H : Hypergraph V) : Antitone (normLapEig₀ H) :=
  (isHermitian_normLapMatrix H).eigenvalues₀_antitone

/-- Link between `normLapEig₀` and ascending eigenvalues `eigenvaluesInc`. -/
theorem normLapEig₀_eq_eigenvaluesInc_rev (H : Hypergraph V) (i : Fin (Fintype.card V)) :
    normLapEig₀ H i = (isHermitian_normLapMatrix H).eigenvaluesInc i.rev := by
  simp [normLapEig₀_def, Matrix.IsHermitian.eigenvaluesInc_rev_eq_eigenvalues₀]

/-- Antitonicity of `normLapEig₁` on `Finset.Icc 1 (Fintype.card V)`. -/
theorem normLapEig₁_antitone_on (H : Hypergraph V) {i j : ℕ} (hi1 : 1 ≤ i) (hij : i ≤ j)
    (hjn : j ≤ Fintype.card V) : normLapEig₁ H j ≤ normLapEig₁ H i := by
  rw [normLapEig₁_eq H (by omega) hjn, normLapEig₁_eq H hi1 (by omega)]
  exact normLapEig₀_antitone H (by simp only [Fin.le_def]; omega)

/-- Sum of `1`-based normalized Laplacian eigenvalues equals the trace of `ℒ(H)`. -/
theorem sum_normLapEig₁_eq_trace (H : Hypergraph V) :
    ∑ i ∈ Finset.Icc 1 (Fintype.card V), normLapEig₁ H i = (normLapMatrix H).trace := by
  symm
  have htr := (isHermitian_normLapMatrix H).trace_eq_sum_eigenvalues
  simp only [RCLike.ofReal_real_eq_id, id_eq] at htr
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  rw [htr, ← Fintype.sum_equiv e (fun i ↦ normLapEig₀ H i)
      (fun v ↦ (isHermitian_normLapMatrix H).eigenvalues v)
      (fun i ↦ by
        rw [normLapEig₀_def, ← (isHermitian_normLapMatrix H).eigenvalues_apply_equivOfCardEq i])]
  refine Finset.sum_bij (fun i _ ↦ i.1 + 1)
    (fun i _ ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos _, i.2⟩)
    (fun _ _ _ _ h ↦ Fin.ext (Nat.succ.inj h))
    (fun k hk ↦ have hk' := Finset.mem_Icc.mp hk
      ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩)
    (fun i _ ↦ by
      rw [normLapEig₁_eq H (by omega) (by omega)]
      rfl)

end SpectralMatrices

end BanerjeeMatrices

/-! ### 3. Quadratic Forms and Rayleigh Quotient Functionals -/

section RayleighEdgeBound

/-- Edgewise quadratic identity
`2⁻¹ * ∑ u ∈ e, ∑ v ∈ e, (y u - y v) ^ 2 = |e| * ∑ u ∈ e, y u ^ 2 - (∑ u ∈ e, y u) ^ 2`
and upper bound
`(|e| - 1)⁻¹ * (2⁻¹ * ∑ u ∈ e, ∑ v ∈ e, (y u - y v) ^ 2) ≤ (|e| / (|e| - 1)) * ∑ u ∈ e, y u ^ 2`
for a finset `e` with `2 ≤ #e`. -/
theorem rayleighNum_edge_eq_and_le {V : Type*} (e : Finset V) (he : 2 ≤ #e) (y : V → ℝ) :
    2⁻¹ * (∑ u ∈ e, ∑ v ∈ e, (y u - y v) ^ 2) =
        (#e : ℝ) * (∑ u ∈ e, y u ^ 2) - (∑ u ∈ e, y u) ^ 2 ∧
      ((#e : ℝ) - 1)⁻¹ * (2⁻¹ * ∑ u ∈ e, ∑ v ∈ e, (y u - y v) ^ 2) ≤
        ((#e : ℝ) / ((#e : ℝ) - 1)) * (∑ u ∈ e, y u ^ 2) := by
  have hid : 2⁻¹ * (∑ u ∈ e, ∑ v ∈ e, (y u - y v) ^ 2) =
      (#e : ℝ) * (∑ u ∈ e, y u ^ 2) - (∑ u ∈ e, y u) ^ 2 := by
    have hsplit : (∑ u ∈ e, ∑ v ∈ e, (y u - y v) ^ 2) =
        2 * (#e : ℝ) * (∑ u ∈ e, y u ^ 2) - 2 * (∑ u ∈ e, y u) ^ 2 := by
      have hexp : ∀ u v : V, (y u - y v) ^ 2 = y u ^ 2 + y v ^ 2 - 2 * (y u * y v) :=
        fun u v ↦ by ring
      have hs1 : (∑ u ∈ e, ∑ _v ∈ e, y u ^ 2) = (#e : ℝ) * (∑ u ∈ e, y u ^ 2) := by
        simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
      have hs2 : (∑ _u ∈ e, ∑ v ∈ e, y v ^ 2) = (#e : ℝ) * (∑ u ∈ e, y u ^ 2) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      have hs3 : (∑ u ∈ e, ∑ v ∈ e, 2 * (y u * y v)) = 2 * (∑ u ∈ e, y u) ^ 2 := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, hs1, hs2, hs3]
      ring
    rw [hsplit]; ring
  refine ⟨hid, ?_⟩
  rw [hid, div_eq_mul_inv]
  have hpos : (0 : ℝ) < (#e : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (#e : ℝ) := by exact_mod_cast he
    linarith
  calc ((#e : ℝ) - 1)⁻¹ * ((#e : ℝ) * (∑ u ∈ e, y u ^ 2) - (∑ u ∈ e, y u) ^ 2)
      ≤ ((#e : ℝ) - 1)⁻¹ * ((#e : ℝ) * (∑ u ∈ e, y u ^ 2)) :=
        mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (inv_nonneg.mpr hpos.le)
    _ = (#e : ℝ) * ((#e : ℝ) - 1)⁻¹ * (∑ u ∈ e, y u ^ 2) := by ring

end RayleighEdgeBound

section RayleighCore

variable {V : Type*} [Fintype V]

/-- The Rayleigh numerator `rayleighNum` is always nonnegative for hypergraphs with edges of card
at least `2`. -/
theorem HasCardGeTwoEdges.rayleighNum_nonneg {H : Hypergraph V} (hge : HasCardGeTwoEdges H)
    (y : V → ℝ) : 0 ≤ rayleighNum H y := by
  refine Finset.sum_nonneg fun e he ↦ mul_nonneg (inv_nonneg.mpr ?_)
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      sq_nonneg _))
  have hc : (2 : ℝ) ≤ (#e : ℝ) := by
    exact_mod_cast HasCardGeTwoEdges.card_ge_two_of_mem_edgeFinset hge he
  linarith

/-- Co-degree formula for `rayleighNum` on `k`-uniform hypergraphs. -/
theorem IsUniform.rayleighNum_eq_sum_coDegree {H : Hypergraph V} {k : ℕ}
    (hu : H.IsUniform k) (y : V → ℝ) :
    rayleighNum H y =
      ((k : ℝ) - 1)⁻¹ * (2⁻¹ * ∑ u : V, ∑ v : V, (coDegree H u v : ℝ) * (y u - y v) ^ 2) := by
  classical
  have h1 : rayleighNum H y = ((k : ℝ) - 1)⁻¹ * (2⁻¹ *
      ∑ e ∈ H.edgeFinset, ∑ u ∈ e, ∑ v ∈ e, (y u - y v) ^ 2) := by
    rw [rayleighNum_def, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [hu.card_eq_of_mem_edgeFinset he]
  have h2 : (∑ e ∈ H.edgeFinset, ∑ u ∈ e, ∑ v ∈ e, (y u - y v) ^ 2) =
      ∑ u : V, ∑ v : V, (coDegree H u v : ℝ) * (y u - y v) ^ 2 := by
    have hrewrite : ∀ e ∈ H.edgeFinset,
        (∑ u ∈ e, ∑ v ∈ e, (y u - y v) ^ 2) =
          ∑ u : V, ∑ v : V, if u ∈ e then if v ∈ e then (y u - y v) ^ 2 else 0 else 0 :=
      fun e _ ↦ by
        symm
        have hinner : ∀ u : V,
            (∑ v : V, if u ∈ e then if v ∈ e then (y u - y v) ^ 2 else 0 else 0) =
              if u ∈ e then ∑ v ∈ e, (y u - y v) ^ 2 else 0 := fun u ↦ by
          by_cases hu' : u ∈ e
          · simp only [hu', ↓reduceIte]
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
          · simp [hu']
        simp_rw [hinner, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [Finset.sum_congr rfl hrewrite, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hite : ∀ e : Finset V,
        (if u ∈ e then if v ∈ e then (y u - y v) ^ 2 else 0 else 0) =
          if u ∈ e ∧ v ∈ e then (y u - y v) ^ 2 else 0 := fun e ↦ by
      by_cases hu' : u ∈ e <;> by_cases hv' : v ∈ e <;> simp [hu', hv']
    simp_rw [hite, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hfilt : H.edgeFinset.filter (fun e ↦ u ∈ e ∧ v ∈ e) = coEdgeFinset H u v := by
      ext e; simp [mem_coEdgeFinset]
    rw [hfilt, card_coEdgeFinset H]
  rw [h1, h2]

/-- Scaling invariance of `rayleighNum` under zeroing out isolated vertices. -/
theorem rayleighNum_diag_mul (H : Hypergraph V) (y : V → ℝ) :
    rayleighNum H (fun u ↦ if H.degree u = 0 then 0 else y u) = rayleighNum H y := by
  classical
  rw [rayleighNum_def, rayleighNum_def]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hpos : ∀ u ∈ e, H.degree u ≠ 0 := fun u hu ↦
    (H.degree_pos_of_mem_edge (Set.toFinite V(H)) (mem_edgeFinset.mp he) hu).ne'
  congr 2
  refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ ?_
  rw [ite_eq_right (hpos u hu), ite_eq_right (hpos v hv)]

/-- Upper bound on `rayleighNum H y` obtained by summing the edgewise
`(|e| / (|e| - 1)) * ∑ u ∈ e, y u ^ 2` bound over `H.edgeFinset`. -/
theorem HasCardGeTwoEdges.rayleighNum_le_sum_sq {H : Hypergraph V}
    (hge : HasCardGeTwoEdges H) (y : V → ℝ) :
    rayleighNum H y ≤
      ∑ e ∈ H.edgeFinset, ((#e : ℝ) / ((#e : ℝ) - 1)) * (∑ u ∈ e, y u ^ 2) :=
  Finset.sum_le_sum fun e he ↦
    (rayleighNum_edge_eq_and_le e (HasCardGeTwoEdges.card_ge_two_of_mem_edgeFinset hge he) y).2

/-- `modRayleighDen H y` is positive whenever `y ≠ 0`. -/
theorem modRayleighDen_pos {H : Hypergraph V} {y : V → ℝ} (hy : y ≠ 0) :
    0 < modRayleighDen H y := by
  rw [modRayleighDen_def]
  obtain ⟨u, hu⟩ := Function.ne_iff.mp hy
  refine Finset.sum_pos' (fun v _ ↦ by positivity) ⟨u, Finset.mem_univ u, ?_⟩
  have hw : (0 : ℝ) < modWeight H u := Nat.cast_pos.mpr (one_le_modWeight H u)
  exact mul_pos hw (sq_pos_of_ne_zero hu)

/-- Under `NoIsolated H` and `V(H) = Set.univ`, `modRayleighDen H y = rayleighDen H y`. -/
theorem NoIsolated.modRayleighDen_eq_rayleighDen {H : Hypergraph V} (hno : NoIsolated H)
    (hV : V(H) = Set.univ) (y : V → ℝ) : modRayleighDen H y = rayleighDen H y := by
  rw [modRayleighDen_def, rayleighDen_def]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [NoIsolated.modWeight_eq_degree hno hV u]

/-- Under `NoIsolated H` and `V(H) = Set.univ`, `rayleighDen H y > 0` for every `y ≠ 0`. -/
theorem NoIsolated.rayleighDen_pos {H : Hypergraph V} (hno : NoIsolated H)
    (hV : V(H) = Set.univ) {y : V → ℝ} (hy : y ≠ 0) : 0 < rayleighDen H y := by
  rw [← NoIsolated.modRayleighDen_eq_rayleighDen hno hV y]
  exact modRayleighDen_pos hy

/-- Under `NoIsolated H` and `V(H) = Set.univ`, `modRayleighH H y = rayleighH H y`. -/
theorem NoIsolated.modRayleighH_eq_rayleighH {H : Hypergraph V} (hno : NoIsolated H)
    (hV : V(H) = Set.univ) (y : V → ℝ) : modRayleighH H y = rayleighH H y := by
  rw [modRayleighH_def, rayleighH_def, NoIsolated.modRayleighDen_eq_rayleighDen hno hV]

end RayleighCore

section RayleighMatrixBridge

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Combinatorial Laplacian quadratic form `y^T L(H) y = rayleighNum H y`. -/
theorem HasCardGeTwoEdges.dotProduct_lapMatrix_mulVec {H : Hypergraph V}
    (hge : HasCardGeTwoEdges H) (y : V → ℝ) :
    y ⬝ᵥ (lapMatrix H *ᵥ y) = rayleighNum H y := by
  classical
  have hL : y ⬝ᵥ (lapMatrix H *ᵥ y) =
      ∑ u : V, ∑ v : V, banerjeeAdjMatrix H u v * (y u ^ 2 - y u * y v) := by
    rw [lapMatrix_def, Matrix.sub_mulVec, dotProduct_sub, dotProduct, dotProduct]
    have hdeg : (∑ u : V, y u * (degMatrix H *ᵥ y) u) =
        ∑ u : V, ∑ v : V, banerjeeAdjMatrix H u v * y u ^ 2 := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [degMatrix_def, Matrix.mulVec_diagonal, ← Finset.sum_mul,
        HasCardGeTwoEdges.sum_banerjeeAdjMatrix_row hge u]
      ring
    have hadj : (∑ u : V, y u * (banerjeeAdjMatrix H *ᵥ y) u) =
        ∑ u : V, ∑ v : V, banerjeeAdjMatrix H u v * (y u * y v) := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ by ring
    rw [hdeg, hadj, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ by ring
  have hsymm :
      (∑ u : V, ∑ v : V, banerjeeAdjMatrix H u v * (y u ^ 2 - y u * y v)) =
        2⁻¹ * ∑ u : V, ∑ v : V, banerjeeAdjMatrix H u v * (y u - y v) ^ 2 := by
    have hswap : (∑ u : V, ∑ v : V, banerjeeAdjMatrix H u v * (y v ^ 2 - y v * y u)) =
        ∑ u : V, ∑ v : V, banerjeeAdjMatrix H u v * (y u ^ 2 - y u * y v) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      rw [(isSymm_banerjeeAdjMatrix H).apply v u]
    have hcomb : (∑ u : V, ∑ v : V, banerjeeAdjMatrix H u v * (y u - y v) ^ 2) =
        2 * ∑ u : V, ∑ v : V, banerjeeAdjMatrix H u v * (y u ^ 2 - y u * y v) := by
      have hsum : ∀ u v : V,
          banerjeeAdjMatrix H u v * (y u - y v) ^ 2 =
            banerjeeAdjMatrix H u v * (y u ^ 2 - y u * y v) +
              banerjeeAdjMatrix H u v * (y v ^ 2 - y v * y u) := fun u v ↦ by ring
      simp_rw [hsum, Finset.sum_add_distrib, hswap, two_mul]
    rw [hcomb, inv_mul_cancel_left₀ two_ne_zero]
  rw [hL, hsymm, rayleighNum_def]
  have hterm : ∀ u v : V, banerjeeAdjMatrix H u v * (y u - y v) ^ 2 =
      ∑ e ∈ H.edgeFinset,
        if u ∈ e then if v ∈ e then ((#e : ℝ) - 1)⁻¹ * (y u - y v) ^ 2 else 0 else 0 :=
    fun u v ↦ by
      by_cases huv : u = v
      · subst huv; simp
      · rw [banerjeeAdjMatrix_apply_of_ne H huv, Finset.sum_mul]
        symm
        have hite : ∀ e : Finset V,
            (if u ∈ e then if v ∈ e then ((#e : ℝ) - 1)⁻¹ * (y u - y v) ^ 2 else 0 else 0) =
              if u ∈ e ∧ v ∈ e then ((#e : ℝ) - 1)⁻¹ * (y u - y v) ^ 2 else 0 := fun e ↦ by
          by_cases hu : u ∈ e <;> by_cases hv : v ∈ e <;> simp [hu, hv]
        simp_rw [hite, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext e; simp [mem_coEdgeFinset]
  simp_rw [hterm]
  have hswap2 : (∑ x : V, ∑ e ∈ H.edgeFinset,
      ∑ v : V, if x ∈ e then if v ∈ e then ((#e : ℝ) - 1)⁻¹ * (y x - y v) ^ 2 else 0 else 0) =
      ∑ e ∈ H.edgeFinset, ∑ u ∈ e, ∑ v ∈ e, ((#e : ℝ) - 1)⁻¹ * (y u - y v) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hinner : ∀ u : V, (∑ v : V, if v ∈ e then ((#e : ℝ) - 1)⁻¹ * (y u - y v) ^ 2 else 0) =
        ∑ v ∈ e, ((#e : ℝ) - 1)⁻¹ * (y u - y v) ^ 2 := fun u ↦ by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hcond : ∀ u : V,
        (∑ v : V, if u ∈ e then if v ∈ e then ((#e : ℝ) - 1)⁻¹ * (y u - y v) ^ 2 else 0 else 0) =
          if u ∈ e then ∑ v ∈ e, ((#e : ℝ) - 1)⁻¹ * (y u - y v) ^ 2 else 0 := fun u ↦ by
      by_cases hu : u ∈ e
      · simp [hu, hinner]
      · simp [hu]
    simp_rw [hcond, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hinner : (∑ u : V, ∑ v : V, ∑ e ∈ H.edgeFinset,
      if u ∈ e then if v ∈ e then ((#e : ℝ) - 1)⁻¹ * (y u - y v) ^ 2 else 0 else 0) =
      ∑ e ∈ H.edgeFinset, ∑ u ∈ e, ∑ v ∈ e, ((#e : ℝ) - 1)⁻¹ * (y u - y v) ^ 2 := by
    calc (∑ u : V, ∑ v : V, ∑ e ∈ H.edgeFinset,
          if u ∈ e then if v ∈ e then ((#e : ℝ) - 1)⁻¹ * (y u - y v) ^ 2 else 0 else 0)
        = ∑ u : V, ∑ e ∈ H.edgeFinset, ∑ v : V,
            if u ∈ e then if v ∈ e then ((#e : ℝ) - 1)⁻¹ * (y u - y v) ^ 2 else 0 else 0 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ e ∈ H.edgeFinset, ∑ u ∈ e, ∑ v ∈ e, ((#e : ℝ) - 1)⁻¹ * (y u - y v) ^ 2 := hswap2
  have houter : ∀ e ∈ H.edgeFinset,
      2⁻¹ * (∑ u ∈ e, ∑ v ∈ e, ((#e : ℝ) - 1)⁻¹ * (y u - y v) ^ 2) =
        ((#e : ℝ) - 1)⁻¹ * (2⁻¹ * ∑ u ∈ e, ∑ v ∈ e, (y u - y v) ^ 2) := fun e _ ↦ by
    simp only [← Finset.mul_sum]; ring
  rw [hinner, Finset.mul_sum, Finset.sum_congr rfl houter]

/-- Normalized Laplacian quadratic form identity at any vector `x : V → ℝ`. -/
theorem HasCardGeTwoEdges.dotProduct_normLapMatrix_mulVec {H : Hypergraph V}
    (hge : HasCardGeTwoEdges H) (x : V → ℝ) :
    x ⬝ᵥ (normLapMatrix H *ᵥ x) = rayleighNum H (invSqrtDegMatrix H *ᵥ x) := by
  have hquad : x ⬝ᵥ (normLapMatrix H *ᵥ x) =
      (invSqrtDegMatrix H *ᵥ x) ⬝ᵥ (lapMatrix H *ᵥ (invSqrtDegMatrix H *ᵥ x)) := by
    rw [normLapMatrix_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec]
    have hsymm : x ᵥ* invSqrtDegMatrix H = invSqrtDegMatrix H *ᵥ x := by
      rw [← Matrix.vecMul_transpose, invSqrtDegMatrix_def, (Matrix.isSymm_diagonal _).eq]
    rw [hsymm]
  rw [hquad, HasCardGeTwoEdges.dotProduct_lapMatrix_mulVec hge]

/-- Modified Rayleigh denominator agrees with `‖M^{1/2} y‖₂^2`. -/
theorem modRayleighDen_eq_dotProduct (H : Hypergraph V) (y : V → ℝ) :
    (modSqrtMatrix H *ᵥ y) ⬝ᵥ (modSqrtMatrix H *ᵥ y) = modRayleighDen H y := by
  rw [modRayleighDen_def, dotProduct]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [modSqrtMatrix_def, Matrix.mulVec_diagonal, mul_mul_mul_comm,
    Real.mul_self_sqrt (Nat.cast_nonneg _), sq]

/-- Exact Rayleigh quotient bridge `rayleighQuotient ℒ(H) (M^{1/2} y) = M_H(y)` for every vector
`y : V → ℝ`. -/
theorem HasCardGeTwoEdges.rayleighQuotient_normLapMatrix_modSqrt {H : Hypergraph V}
    (hge : HasCardGeTwoEdges H) (y : V → ℝ) :
    Matrix.rayleighQuotient (normLapMatrix H) (modSqrtMatrix H *ᵥ y) = modRayleighH H y := by
  have harg : invSqrtDegMatrix H *ᵥ (modSqrtMatrix H *ᵥ y) =
      fun u ↦ if H.degree u = 0 then 0 else y u := by
    ext u
    rw [Matrix.mulVec_mulVec, invSqrtDegMatrix_def, modSqrtMatrix_def,
      Matrix.diagonal_mul_diagonal, Matrix.mulVec_diagonal]
    by_cases hu : H.degree u = 0
    · simp [hu]
    · have hne : Real.sqrt (H.degree u) ≠ 0 :=
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hu))).ne'
      simp only [hu, ↓reduceIte, modWeight_def]
      rw [inv_mul_cancel₀ hne, one_mul]
  rw [Matrix.rayleighQuotient_def, HasCardGeTwoEdges.dotProduct_normLapMatrix_mulVec hge, harg,
    rayleighNum_diag_mul H, modRayleighDen_eq_dotProduct H, modRayleighH_def]

/-- Exact Rayleigh quotient bridge `rayleighQuotient ℒ(H) (D^{1/2} y) = R_H(y)` under
`NoIsolated H` and `V(H) = Set.univ`. -/
theorem NoIsolated.rayleighQuotient_normLapMatrix_sqrtDeg {H : Hypergraph V}
    (hge : HasCardGeTwoEdges H) (hno : NoIsolated H) (hV : V(H) = Set.univ) (y : V → ℝ) :
    Matrix.rayleighQuotient (normLapMatrix H) (sqrtDegMatrix H *ᵥ y) = rayleighH H y := by
  have heq : sqrtDegMatrix H = modSqrtMatrix H := by
    rw [sqrtDegMatrix_def, modSqrtMatrix_def]
    congr 1; funext u; rw [NoIsolated.modWeight_eq_degree hno hV u]
  rw [heq, HasCardGeTwoEdges.rayleighQuotient_normLapMatrix_modSqrt hge,
    NoIsolated.modRayleighH_eq_rayleighH hno hV]

end RayleighMatrixBridge

end Hypergraph

end Papers.arxiv_2303_13145
