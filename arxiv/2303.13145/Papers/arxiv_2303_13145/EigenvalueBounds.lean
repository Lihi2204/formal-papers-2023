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

public import Papers.arxiv_2303_13145.SpectralCharacterization

import Mathlib.Algebra.Order.Chebyshev
import TauCeti.Analysis.InnerProductSpace.CourantFischer

/-!
# Eigenvalue Bounds for Hypergraph Normalized Laplacians

Upper and lower bounds on `λ₁(H)` and `λ_{n-1}(H)` (`arXiv:2303.13145v3`, Section 3 and the
`K_4^3` / `R_{4,3}` non-interlacing remark in Section 4).

## Main declarations

- **Cut & degree bounds for `λ₁`**:
  `Papers.arxiv_2303_13145.Hypergraph.IsUniform.normLapEig₁_one_ge_cut_bound`,
  `Papers.arxiv_2303_13145.Hypergraph.IsUniform.normLapEig₁_one_ge_maxDegree_bound`.
- **Independent sets**:
  `Papers.arxiv_2303_13145.Hypergraph.IsIndepSet`,
  `Papers.arxiv_2303_13145.Hypergraph.isIndepSet_def`,
  `Papers.arxiv_2303_13145.Hypergraph.isIndepSet_iff`,
  `Papers.arxiv_2303_13145.Hypergraph.isIndepSet_iff_primalGraph`,
  `Papers.arxiv_2303_13145.Hypergraph.indepNum`,
  `Papers.arxiv_2303_13145.Hypergraph.indepNum_def`,
  `Papers.arxiv_2303_13145.Hypergraph.exists_isIndepSet_card_eq_indepNum`,
  `Papers.arxiv_2303_13145.Hypergraph.IsIndepSet.card_le_indepNum`,
  `Papers.arxiv_2303_13145.Hypergraph.indepNum_eq_primalGraph_indepNum`,
  `Papers.arxiv_2303_13145.Hypergraph.IsUniform.boundaryCard_of_isIndepSet`,
  `Papers.arxiv_2303_13145.Hypergraph.IsUniform.normLapEig₁_one_ge_of_isIndepSet`,
  `Papers.arxiv_2303_13145.Hypergraph.IsUniform.normLapEig₁_one_ge_indepNum_minDegree`.
- **Upper bounds & characterizations for `λ₁`**:
  `Papers.arxiv_2303_13145.Hypergraph.HasCardGeTwoEdges.normLapEig₁_one_le_two`,
  `Papers.arxiv_2303_13145.Hypergraph.NoIsolated.normLapEig₁_one_eq_two_iff`,
  `Papers.arxiv_2303_13145.Hypergraph.IsUniform.normLapEig₁_one_le_div_sub_one`,
  `Papers.arxiv_2303_13145.Hypergraph.IsUniform.normLapEig₁_one_eq_div_sub_one_iff`,
  `Papers.arxiv_2303_13145.Hypergraph.IsUniform.normLapEig₁_one_eq_div_sub_one_of_size_lt`.
- **Explicit spectra**:
  `Papers.arxiv_2303_13145.Hypergraph.K43`, `Papers.arxiv_2303_13145.Hypergraph.R43`,
  `Papers.arxiv_2303_13145.Hypergraph.K43_isUniform`,
  `Papers.arxiv_2303_13145.Hypergraph.R43_isUniform`,
  `Papers.arxiv_2303_13145.Hypergraph.R43_normLapMatrix_apply`,
  `Papers.arxiv_2303_13145.Hypergraph.R43_adj`,
  `Papers.arxiv_2303_13145.Hypergraph.R43_ne_K43`,
  `Papers.arxiv_2303_13145.Hypergraph.R43_eq_deleteEdge_K43`,
  `Papers.arxiv_2303_13145.Hypergraph.K43_normLapEig₁`,
  `Papers.arxiv_2303_13145.Hypergraph.R43_normLapEig₁`,
  `Papers.arxiv_2303_13145.Hypergraph.one_lt_R43_normLapEig₁_three`,
  `Papers.arxiv_2303_13145.Hypergraph.not_K43_normLapEig₁_three_le_R43_normLapEig₁_two`.
- **Bounds for `λ_{n-1}`**:
  `Papers.arxiv_2303_13145.Hypergraph.NoIsolated.normLapEig₁_sub_one_le_one_of_not_adj`,
  `Papers.arxiv_2303_13145.Hypergraph.diameter`,
  `Papers.arxiv_2303_13145.Hypergraph.diameter_def`,
  `Papers.arxiv_2303_13145.Hypergraph.IsConnected.dist_le_diameter`,
  `Papers.arxiv_2303_13145.Hypergraph.IsConnected.one_le_diameter_of_nontrivial`,
  `Papers.arxiv_2303_13145.Hypergraph.IsUniform.normLapEig₁_sub_one_gt_diameter_bound`.

## Source correspondence

`main.tex` (`arXiv:2303.13145v3`): Theorem 3.1, Corollary 3.1, Corollary 3.2, Theorem 3.2,
`R_{4,3}`/`K_4^3` (Section 3 & Section 4), Theorem 3.3, and Theorem 3.4 (diameter bound).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_13145

open scoped InnerProductSpace Matrix
open Finset _root_.Hypergraph

namespace Hypergraph

/-! ### 1. Cut and Maximum-Degree Lower Bounds for `λ₁` -/

section CutAndMaxDegree

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma compl_nonempty_of_ne_univ {X : Finset V} (hXuniv : X ≠ Finset.univ) :
    Xᶜ.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]; intro h0; apply hXuniv; ext v
  simp only [Finset.mem_univ, iff_true]; by_contra hv
  exact Finset.notMem_empty v (h0 ▸ Finset.mem_compl.mpr hv)

omit [DecidableEq V] in
private lemma IsUniform.volume_compl_pos {H : Hypergraph V} {k : ℕ}
    (hu : H.IsUniform k) (hno : NoIsolated H) (hV : V(H) = Set.univ) {X : Finset V}
    (hXuniv : X ≠ Finset.univ) : (0 : ℝ) < (k : ℝ) * (H.size : ℝ) - (volume H X : ℝ) := by
  classical
  have hv : (volume H X : ℝ) + (volume H Xᶜ : ℝ) = (k : ℝ) * (H.size : ℝ) := by
    exact_mod_cast IsUniform.volume_add_volume_compl hu X
  have hvc : (0 : ℝ) < volume H Xᶜ :=
    Nat.cast_pos.mpr (NoIsolated.volume_pos_of_nonempty hno hV (compl_nonempty_of_ne_univ hXuniv))
  linarith

/-- Cut lower bound on `λ₁(H)` for a `k`-uniform hypergraph (`2 ≤ k`) without isolated vertices:
for every nonempty proper subset `X ⊂ V(H)`,
`|∂X| * k * m / ((k - 1) * vol(X) * (k * m - vol(X))) ≤ normLapEig₁ H 1`. -/
theorem IsUniform.normLapEig₁_one_ge_cut_bound {H : Hypergraph V} {k : ℕ}
    (hu : H.IsUniform k) (hk : 2 ≤ k) (hno : NoIsolated H) (hV : V(H) = Set.univ)
    {X : Finset V} (hXne : X.Nonempty) (hXuniv : X ≠ Finset.univ) :
    (boundaryCard H X : ℝ) * (k : ℝ) * (H.size : ℝ) /
        (((k : ℝ) - 1) * (volume H X : ℝ) * ((k : ℝ) * (H.size : ℝ) - (volume H X : ℝ))) ≤
      normLapEig₁ H 1 := by
  have ⟨u₀, hu₀⟩ := hXne; have hnonempty : Nonempty V := ⟨u₀⟩
  have hvX_pos : (0 : ℝ) < volume H X :=
    Nat.cast_pos.mpr (NoIsolated.volume_pos_of_nonempty hno hV hXne)
  have hvXc_pos : (0 : ℝ) < volume H Xᶜ :=
    Nat.cast_pos.mpr (NoIsolated.volume_pos_of_nonempty hno hV (compl_nonempty_of_ne_univ hXuniv))
  have hvol_sum : (volume H X : ℝ) + (volume H Xᶜ : ℝ) = (k : ℝ) * (H.size : ℝ) := by
    exact_mod_cast IsUniform.volume_add_volume_compl hu X
  have hk_sub_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := (by exact_mod_cast hk); linarith
  have hkm_pos : (0 : ℝ) < (k : ℝ) * (H.size : ℝ) := by linarith
  let x : V → ℝ := fun u ↦ if u ∈ X then -(volume H Xᶜ : ℝ) else (volume H X : ℝ)
  have hx_ne : x ≠ 0 := fun h0 ↦ hvXc_pos.ne' (by simpa [x, hu₀] using congrFun h0 u₀)
  have hsplit : ∀ f : V → ℝ, (∑ u : V, f u) = (∑ u ∈ X, f u) + ∑ u ∈ Xᶜ, f u :=
    fun f ↦ (Finset.sum_add_sum_compl X f).symm
  have hco_num : (∑ u : V, ∑ v : V, (coDegree H u v : ℝ) * (x u - x v) ^ 2) =
      2 * (boundaryCard H X : ℝ) * ((k : ℝ) * (H.size : ℝ)) ^ 2 := by
    have hrow : ∀ u : V, (∑ v : V, (coDegree H u v : ℝ) * (x u - x v) ^ 2) =
        (if u ∈ X then ∑ v ∈ Xᶜ, (coDegree H u v : ℝ) else ∑ v ∈ X, (coDegree H u v : ℝ)) *
          ((k : ℝ) * H.size) ^ 2 := fun u ↦ by
      by_cases hu : u ∈ X
      · rw [ite_eq_left hu, hsplit, Finset.sum_eq_zero (fun v hv ↦ by simp [x, hu, hv]),
          zero_add, Finset.sum_mul]
        exact Finset.sum_congr rfl fun v hv ↦ by
          rw [show x u - x v = -((k : ℝ) * H.size) by
            simp only [x, hu, ↓reduceIte, Finset.mem_compl.mp hv]; linarith, neg_sq]
      · have hXcXc : (∑ v ∈ Xᶜ, (coDegree H u v : ℝ) * (x u - x v) ^ 2) = 0 :=
          Finset.sum_eq_zero fun v hv ↦ by simp [x, hu, Finset.mem_compl.mp hv]
        rw [ite_eq_right hu, hsplit, hXcXc, add_zero, Finset.sum_mul]
        exact Finset.sum_congr rfl fun v hv ↦ by
          rw [show x u - x v = (k : ℝ) * H.size by simp only [x, hu, ↓reduceIte, hv]; linarith]
    have hb1 : (∑ u ∈ X, ∑ v ∈ Xᶜ, (coDegree H u v : ℝ)) = boundaryCard H X := by
      exact_mod_cast (boundaryCard_eq_sum_coDegree H X).symm
    have hb2 : (∑ u ∈ Xᶜ, ∑ v ∈ X, (coDegree H u v : ℝ)) = boundaryCard H X := by
      have hc := congrArg (Nat.cast (R := ℝ))
        ((boundaryCard_compl H X).symm.trans (boundaryCard_eq_sum_coDegree H Xᶜ))
      push_cast at hc; simpa only [compl_compl] using hc.symm
    simp_rw [hrow, hsplit]
    rw [Finset.sum_congr rfl (fun u hu ↦ by rw [ite_eq_left hu] : ∀ u ∈ X, _ = _),
      Finset.sum_congr rfl (fun u hu ↦ by rw [ite_eq_right (Finset.mem_compl.mp hu)] :
        ∀ u ∈ Xᶜ, _ = _), ← Finset.sum_mul, ← Finset.sum_mul, hb1, hb2]; ring
  have hden : (∑ u : V, (H.degree u : ℝ) * x u ^ 2) =
      (volume H X : ℝ) * (volume H Xᶜ : ℝ) * ((k : ℝ) * (H.size : ℝ)) := by
    have hvolX : (∑ u ∈ X, (H.degree u : ℝ)) = volume H X := by rw [volume_def]; push_cast; rfl
    have hvolXc : (∑ u ∈ Xᶜ, (H.degree u : ℝ)) = volume H Xᶜ := by rw [volume_def]; push_cast; rfl
    rw [hsplit, Finset.sum_congr rfl (fun u hu ↦ by simp [x, hu] :
        ∀ u ∈ X, (H.degree u : ℝ) * x u ^ 2 = (H.degree u : ℝ) * (volume H Xᶜ : ℝ) ^ 2),
      ← Finset.sum_mul, hvolX,
      Finset.sum_congr rfl (fun u hu ↦ by simp [x, Finset.mem_compl.mp hu] :
        ∀ u ∈ Xᶜ, (H.degree u : ℝ) * x u ^ 2 = (H.degree u : ℝ) * (volume H X : ℝ) ^ 2),
      ← Finset.sum_mul, hvolXc, ← hvol_sum]; ring
  have hray := IsUniform.coDegree_rayleigh_le_normLapEig₁_one hu hk hno hV hx_ne
  rw [hco_num, hden] at hray
  rwa [show (boundaryCard H X : ℝ) * (k : ℝ) * (H.size : ℝ) /
      (((k : ℝ) - 1) * (volume H X : ℝ) * ((k : ℝ) * (H.size : ℝ) - (volume H X : ℝ))) =
      ((k : ℝ) - 1)⁻¹ * ((2⁻¹ * (2 * (boundaryCard H X : ℝ) * ((k : ℝ) * (H.size : ℝ)) ^ 2)) /
        ((volume H X : ℝ) * (volume H Xᶜ : ℝ) * ((k : ℝ) * (H.size : ℝ)))) from by
    rw [show (k : ℝ) * (H.size : ℝ) - (volume H X : ℝ) = (volume H Xᶜ : ℝ) by linarith]
    field_simp [hk_sub_pos.ne', hvX_pos.ne', hvXc_pos.ne', hkm_pos.ne']]

/-- Maximum-degree lower bound on `λ₁(H)` for a `k`-uniform hypergraph (`2 ≤ k`) without isolated
vertices: `(k * m) / (k * m - Δ(H)) ≤ normLapEig₁ H 1`. -/
theorem IsUniform.normLapEig₁_one_ge_maxDegree_bound [Nonempty V] {H : Hypergraph V} {k : ℕ}
    (hu : H.IsUniform k) (hk : 2 ≤ k) (hno : NoIsolated H) (hV : V(H) = Set.univ) :
    ((k : ℝ) * (H.size : ℝ)) / ((k : ℝ) * (H.size : ℝ) - (H.maxDegree : ℝ)) ≤
      normLapEig₁ H 1 := by
  obtain ⟨u, -, hdu⟩ := Nat.sSup_mem (s := H.degree '' V(H))
    ⟨H.degree (Classical.arbitrary V), Classical.arbitrary V, hV ▸ Set.mem_univ _, rfl⟩
    (Set.Finite.bddAbove ((Set.toFinite V(H)).image H.degree))
  rw [← maxDegree_def] at hdu
  have hcard : 2 ≤ Fintype.card V :=
    NoIsolated.two_le_card hno (IsUniform.hasCardGeTwoEdges hu hk) hV
  have hne_univ : ({u} : Finset V) ≠ Finset.univ := fun h ↦ by
    have hc := congrArg Finset.card h; simp only [Finset.card_singleton, Finset.card_univ] at hc
    omega
  have hcut := IsUniform.normLapEig₁_one_ge_cut_bound hu hk hno hV
    (Finset.singleton_nonempty u) hne_univ
  have hbd : (boundaryCard H {u} : ℝ) = ((k : ℝ) - 1) * (H.maxDegree : ℝ) := by
    have hcast : (boundaryCard H {u} : ℝ) = ((k - 1 : ℕ) : ℝ) * (H.maxDegree : ℝ) := by
      exact_mod_cast (hdu ▸ IsUniform.boundaryCard_singleton hu u)
    rwa [Nat.cast_sub (by omega), Nat.cast_one] at hcast
  have hvol : (volume H {u} : ℝ) = (H.maxDegree : ℝ) := by rw [volume_singleton, hdu]
  have hmax_pos : (0 : ℝ) < H.maxDegree := by
    rw [← hdu]; exact Nat.cast_pos.mpr (NoIsolated.degree_pos hno hV u)
  have hk_sub_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := (by exact_mod_cast hk); linarith
  have hkm_sub_pos := hvol ▸ IsUniform.volume_compl_pos hu hno hV hne_univ
  rw [hbd, hvol] at hcut
  rwa [show ((k : ℝ) * (H.size : ℝ)) / ((k : ℝ) * (H.size : ℝ) - (H.maxDegree : ℝ)) =
      ((k : ℝ) - 1) * (H.maxDegree : ℝ) * (k : ℝ) * (H.size : ℝ) /
        (((k : ℝ) - 1) * (H.maxDegree : ℝ) * ((k : ℝ) * (H.size : ℝ) - (H.maxDegree : ℝ))) from by
    field_simp [hk_sub_pos.ne', hmax_pos.ne', hkm_sub_pos.ne']]

end CutAndMaxDegree

/-! ### 2. Independent Sets and Independence-Number Bounds -/

section IndependentSets

variable {V : Type*}

/-- An *independent set* of a hypergraph `H` is a vertex subset `X ⊆ V(H)` in which no two
distinct vertices belong to a common hyperedge of `H`. -/
def IsIndepSet (H : Hypergraph V) (X : Set V) : Prop :=
  X ⊆ V(H) ∧ ∀ ⦃u⦄, u ∈ X → ∀ ⦃v⦄, v ∈ X → u ≠ v → ¬ H.Adj u v

/-- Definitional unfolding of `Hypergraph.IsIndepSet`. -/
lemma isIndepSet_def (H : Hypergraph V) (X : Set V) :
    IsIndepSet H X ↔ X ⊆ V(H) ∧ ∀ ⦃u⦄, u ∈ X → ∀ ⦃v⦄, v ∈ X → u ≠ v → ¬ H.Adj u v := Iff.rfl

/-- Characterization of `Hypergraph.IsIndepSet`. -/
@[simp, grind =]
theorem isIndepSet_iff {H : Hypergraph V} {X : Set V} :
    IsIndepSet H X ↔ X ⊆ V(H) ∧ ∀ ⦃u⦄, u ∈ X → ∀ ⦃v⦄, v ∈ X → u ≠ v → ¬ H.Adj u v := Iff.rfl

/-- When `V(H) = Set.univ`, independent sets of `H` coincide with independent sets of the primal
graph `H.primalGraph`. -/
theorem isIndepSet_iff_primalGraph {H : Hypergraph V} (hV : V(H) = Set.univ) (X : Set V) :
    IsIndepSet H X ↔ H.primalGraph.IsIndepSet X := by
  rw [isIndepSet_iff, SimpleGraph.isIndepSet_iff]
  exact ⟨fun ⟨_, hX⟩ u hu v hv huv hadj ↦ hX hu hv huv (primalGraph_adj.mp hadj).2,
    fun hX ↦ ⟨hV ▸ Set.subset_univ X, fun u hu v hv huv hadj ↦
      hX hu hv huv (primalGraph_adj.mpr ⟨huv, hadj⟩)⟩⟩

/-- The *independence number* `α(H)` of a hypergraph `H`: the maximum cardinality of a finite
independent set of `H` (`0` when unbounded). -/
noncomputable def indepNum (H : Hypergraph V) : ℕ :=
  sSup {c : ℕ | ∃ X : Finset V, IsIndepSet H (X : Set V) ∧ #X = c}

/-- Definitional unfolding of `Hypergraph.indepNum`. -/
lemma indepNum_def (H : Hypergraph V) :
    indepNum H = sSup {c : ℕ | ∃ X : Finset V, IsIndepSet H (X : Set V) ∧ #X = c} := rfl

/-- On a finite vertex type, the independence number `indepNum H` is attained by some finite
independent set `X`. -/
theorem exists_isIndepSet_card_eq_indepNum [Finite V] (H : Hypergraph V) :
    ∃ X : Finset V, IsIndepSet H (X : Set V) ∧ #X = indepNum H := by
  rw [indepNum_def]
  exact Nat.sSup_mem (s := {c : ℕ | ∃ X : Finset V, IsIndepSet H (X : Set V) ∧ #X = c})
    ⟨0, (∅ : Finset V), ⟨by simp, fun _ h ↦ False.elim (by simp at h)⟩, Finset.card_empty⟩
    ⟨Nat.card V, fun _ ⟨X, _, hc⟩ ↦ hc ▸ Finset.card_le_natCard X⟩

/-- Every finite independent set `X` of `H` on a finite vertex type has cardinality at most
`indepNum H`. -/
theorem IsIndepSet.card_le_indepNum [Finite V] {H : Hypergraph V} {X : Finset V}
    (hX : IsIndepSet H (X : Set V)) : #X ≤ indepNum H := by
  rw [indepNum_def]
  exact le_csSup ⟨Nat.card V, fun _ ⟨Y, _, hc⟩ ↦ hc ▸ Finset.card_le_natCard Y⟩ ⟨X, hX, rfl⟩

/-- When `V(H) = Set.univ`, `indepNum H` equals the primal-graph independence number
`H.primalGraph.indepNum`. -/
theorem indepNum_eq_primalGraph_indepNum {H : Hypergraph V} (hV : V(H) = Set.univ) :
    indepNum H = H.primalGraph.indepNum := by
  rw [indepNum_def, SimpleGraph.indepNum]; congr 1; ext c
  simp only [Set.mem_ofPred_eq, SimpleGraph.isNIndepSet_iff, ← isIndepSet_iff_primalGraph hV]

end IndependentSets

section IndependentSetBounds

variable {V : Type*} [Fintype V]

/-- In a `k`-uniform hypergraph, every finite independent set `X` satisfies
`|∂X| = (k - 1) * vol(X)`. -/
theorem IsUniform.boundaryCard_of_isIndepSet {H : Hypergraph V} {k : ℕ} (hu : H.IsUniform k)
    {X : Finset V} (hX : IsIndepSet H (X : Set V)) :
    boundaryCard H X = (k - 1) * volume H X := by
  classical
  rw [boundaryCard_eq_sum_coDegree H, volume_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u huX ↦ ?_
  have hsum := IsUniform.sum_coDegree_ne_eq_mul_degree hu u
  rw [← Finset.sum_add_sum_compl X] at hsum
  have hzero : ∑ v ∈ X, (if v = u then 0 else coDegree H u v) = 0 :=
    Finset.sum_eq_zero fun v hvX ↦ by
      by_cases hvu : v = u
      · simp [hvu]
      · rw [ite_eq_right hvu, coDegree_def, Set.eq_empty_iff_forall_notMem.mpr fun e he ↦
          (isIndepSet_iff.mp hX).2 huX hvX (Ne.symm hvu)
            ⟨e, (mem_coEdges_iff.mp he).1, (mem_coEdges_iff.mp he).2⟩, Set.ncard_empty]
  have hcompl : (∑ v ∈ Xᶜ, if v = u then 0 else coDegree H u v) = ∑ v ∈ Xᶜ, coDegree H u v :=
    Finset.sum_congr rfl fun v hvXc ↦ ite_eq_right fun hvu ↦ Finset.mem_compl.mp (hvu ▸ hvXc) huX
  rw [hzero, zero_add, hcompl] at hsum; exact hsum

private lemma indepSet_ne_univ [Nonempty V] {H : Hypergraph V} {k : ℕ} (hu : H.IsUniform k)
    (hk : 2 ≤ k) (hno : NoIsolated H) (hV : V(H) = Set.univ) {X : Finset V}
    (hX : IsIndepSet H (X : Set V)) : X ≠ Finset.univ := by
  intro hXuniv; obtain ⟨e, he⟩ := NoIsolated.edgeSet_nonempty hno hV
  obtain ⟨u, hu_e, v, hv_e, huv⟩ := (Set.one_lt_ncard (hu.finite_of_mem he)).mp
    (by rw [hu.ncard_eq he]; omega : 1 < e.ncard)
  exact (isIndepSet_iff.mp hX).2 (hXuniv ▸ Finset.mem_univ u) (hXuniv ▸ Finset.mem_univ v)
    huv ⟨e, he, hu_e, hv_e⟩

/-- Independent-set lower bound on `λ₁(H)` for a `k`-uniform hypergraph (`2 ≤ k`) without isolated
vertices: `(k * m) / (k * m - vol(X)) ≤ normLapEig₁ H 1`. -/
theorem IsUniform.normLapEig₁_one_ge_of_isIndepSet [DecidableEq V] [Nonempty V]
    {H : Hypergraph V} {k : ℕ} (hu : H.IsUniform k) (hk : 2 ≤ k) (hno : NoIsolated H)
    (hV : V(H) = Set.univ) (X : Finset V) (hX : IsIndepSet H (X : Set V)) :
    ((k : ℝ) * (H.size : ℝ)) / ((k : ℝ) * (H.size : ℝ) - (volume H X : ℝ)) ≤
      normLapEig₁ H 1 := by
  rcases X.eq_empty_or_nonempty with rfl | hXne
  · have hkm_pos : (0 : ℝ) < (k : ℝ) * (H.size : ℝ) := by
      have hvp : 0 < volume H Finset.univ := NoIsolated.volume_univ_pos hno hV
      rw [IsUniform.volume_univ hu] at hvp; exact_mod_cast hvp
    rw [volume_empty, Nat.cast_zero, sub_zero, div_self hkm_pos.ne']
    have hcard : 2 ≤ Fintype.card V :=
      NoIsolated.two_le_card hno (IsUniform.hasCardGeTwoEdges hu hk) hV
    have hden_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
      have : (2 : ℝ) ≤ Fintype.card V := (by exact_mod_cast hcard); linarith
    exact ((le_div_iff₀ hden_pos).mpr (by linarith)).trans
      (NoIsolated.card_div_le_normLapEig₁_one hno (IsUniform.hasCardGeTwoEdges hu hk) hV)
  · have hXuniv := indepSet_ne_univ hu hk hno hV hX
    have hcut := IsUniform.normLapEig₁_one_ge_cut_bound hu hk hno hV hXne hXuniv
    have hbd : (boundaryCard H X : ℝ) = ((k : ℝ) - 1) * (volume H X : ℝ) := by
      have hcast : (boundaryCard H X : ℝ) = ((k - 1 : ℕ) : ℝ) * (volume H X : ℝ) := by
        exact_mod_cast IsUniform.boundaryCard_of_isIndepSet hu hX
      rwa [Nat.cast_sub (by omega), Nat.cast_one] at hcast
    have hvol_pos : (0 : ℝ) < volume H X :=
      Nat.cast_pos.mpr (NoIsolated.volume_pos_of_nonempty hno hV hXne)
    have hk_sub_pos : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ k := (by exact_mod_cast hk); linarith
    have hkm_sub_pos := IsUniform.volume_compl_pos hu hno hV hXuniv
    rw [hbd] at hcut
    rwa [show ((k : ℝ) * (H.size : ℝ)) / ((k : ℝ) * (H.size : ℝ) - (volume H X : ℝ)) =
        ((k : ℝ) - 1) * (volume H X : ℝ) * (k : ℝ) * (H.size : ℝ) /
          (((k : ℝ) - 1) * (volume H X : ℝ) * ((k : ℝ) * (H.size : ℝ) - (volume H X : ℝ))) from by
      field_simp [hk_sub_pos.ne', hvol_pos.ne', hkm_sub_pos.ne']]

/-- Independence-number and minimum-degree lower bound on `λ₁(H)` for a `k`-uniform hypergraph
(`2 ≤ k`) without isolated vertices:
`(k * m) / (k * m - α(H) * δ(H)) ≤ normLapEig₁ H 1`. -/
theorem IsUniform.normLapEig₁_one_ge_indepNum_minDegree [DecidableEq V] [Nonempty V]
    {H : Hypergraph V} {k : ℕ} (hu : H.IsUniform k) (hk : 2 ≤ k) (hno : NoIsolated H)
    (hV : V(H) = Set.univ) :
    ((k : ℝ) * (H.size : ℝ)) /
        ((k : ℝ) * (H.size : ℝ) - (indepNum H : ℝ) * (H.minDegree : ℝ)) ≤
      normLapEig₁ H 1 := by
  obtain ⟨X, hX, hXcard⟩ := exists_isIndepSet_card_eq_indepNum H
  have hle_vol : (indepNum H : ℝ) * (H.minDegree : ℝ) ≤ (volume H X : ℝ) := by
    have hnat : H.minDegree * #X ≤ volume H X := minDegree_mul_card_le_volume hV X
    rw [hXcard, mul_comm] at hnat; exact_mod_cast hnat
  exact (div_le_div_of_nonneg_left (by positivity)
    (IsUniform.volume_compl_pos hu hno hV (indepSet_ne_univ hu hk hno hV hX)) (by linarith)).trans
    (IsUniform.normLapEig₁_one_ge_of_isIndepSet hu hk hno hV X hX)

end IndependentSetBounds

/-! ### 3. Upper Bounds and Equality Characterizations for `λ₁` -/

section Lambda1UpperBounds

variable {V : Type*}

private lemma edge_rayleigh_eq_two_mul_iff {e : Finset V} (he : 2 ≤ #e) (y : V → ℝ) :
    ((#e : ℝ) - 1)⁻¹ * (2⁻¹ * ∑ u ∈ e, ∑ v ∈ e, (y u - y v) ^ 2) ≤ 2 * (∑ u ∈ e, y u ^ 2) ∧
      (((#e : ℝ) - 1)⁻¹ * (2⁻¹ * ∑ u ∈ e, ∑ v ∈ e, (y u - y v) ^ 2) = 2 * (∑ u ∈ e, y u ^ 2) ↔
        (∑ u ∈ e, y u = 0 ∧ (3 ≤ #e → ∀ u ∈ e, y u = 0))) := by
  have hid := (rayleighNum_edge_eq_and_le e he y).1
  have hden_pos : (0 : ℝ) < (#e : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (#e : ℝ) := (by exact_mod_cast he); linarith
  refine ⟨(rayleighNum_edge_eq_and_le e he y).2.trans (mul_le_mul_of_nonneg_right
    ((div_le_iff₀ hden_pos).mpr (by
      have hc2 : (2 : ℝ) ≤ (#e : ℝ) := (by exact_mod_cast he); linarith))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)), ?_⟩
  rw [hid]
  have hiff1 : ((#e : ℝ) - 1)⁻¹ * ((#e : ℝ) * (∑ u ∈ e, y u ^ 2) - (∑ u ∈ e, y u) ^ 2) =
      2 * (∑ u ∈ e, y u ^ 2) ↔ (∑ u ∈ e, y u) ^ 2 + ((#e : ℝ) - 2) * (∑ u ∈ e, y u ^ 2) = 0 :=
    ⟨fun h ↦ by
      have hmul := congrArg (((#e : ℝ) - 1) * ·) h
      rw [← mul_assoc, mul_inv_cancel₀ hden_pos.ne', one_mul] at hmul; linarith,
      fun h ↦ by rw [inv_mul_eq_iff_eq_mul₀ hden_pos.ne']; linarith⟩
  have h2_nn : 0 ≤ ((#e : ℝ) - 2) * (∑ u ∈ e, y u ^ 2) :=
    mul_nonneg (by have : (2 : ℝ) ≤ (#e : ℝ) := (by exact_mod_cast he); linarith)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [hiff1, add_eq_zero_iff_of_nonneg (sq_nonneg _) h2_nn, sq_eq_zero_iff, mul_eq_zero]
  refine ⟨fun ⟨hsum, h3⟩ ↦ ⟨hsum, fun hc u hu ↦ ?_⟩, fun ⟨hsum, h3⟩ ↦ ⟨hsum, ?_⟩⟩
  · have hc_pos : (0 : ℝ) < (#e : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (#e : ℝ) := (by exact_mod_cast hc); linarith
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
      (h3.resolve_left hc_pos.ne') u hu)
  · by_cases hc : 3 ≤ #e
    · exact Or.inr (Finset.sum_eq_zero fun u hu ↦ by rw [h3 hc u hu, zero_pow two_ne_zero])
    · exact Or.inl (by rw [show #e = 2 by omega]; norm_num)

section FintypeLambda1

variable [Fintype V]

private lemma rayleighDen_eq_sum_edgeFinset (H : Hypergraph V) (y : V → ℝ) :
    rayleighDen H y = ∑ e ∈ H.edgeFinset, ∑ u ∈ e, y u ^ 2 := by
  classical
  rw [rayleighDen_def]
  have hdeg : ∀ u : V, (H.degree u : ℝ) * y u ^ 2 =
      ∑ e ∈ H.edgeFinset, if u ∈ e then y u ^ 2 else 0 := fun u ↦ by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      show H.edgeFinset.filter (u ∈ ·) = H.incEdgeFinset u from by
        ext e; simp [mem_incEdgeFinset], H.card_incEdgeFinset]
  simp_rw [hdeg]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ ↦ by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

private lemma rayleighDen_le_modRayleighDen (H : Hypergraph V) (y : V → ℝ) :
    rayleighDen H y ≤ modRayleighDen H y := by
  rw [rayleighDen_def, modRayleighDen_def]
  refine Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [modWeight_def]; split_ifs with h
  · rw [h]; norm_num
  · exact le_rfl

private lemma IsUniform.rayleighNum_eq_div_sub_sum_sq {H : Hypergraph V} {k : ℕ}
    (hu : H.IsUniform k) (hk : 2 ≤ k) (y : V → ℝ) :
    rayleighNum H y = ((k : ℝ) / ((k : ℝ) - 1)) * rayleighDen H y -
      ((k : ℝ) - 1)⁻¹ * ∑ e ∈ H.edgeFinset, (∑ u ∈ e, y u) ^ 2 := by
  have hterm : ∀ e ∈ H.edgeFinset, ((#e : ℝ) - 1)⁻¹ * (2⁻¹ * ∑ u ∈ e, ∑ v ∈ e, (y u - y v) ^ 2) =
      ((k : ℝ) / ((k : ℝ) - 1)) * (∑ u ∈ e, y u ^ 2) - ((k : ℝ) - 1)⁻¹ * (∑ u ∈ e, y u) ^ 2 :=
    fun e he ↦ by
      have hc : #e = k := hu.card_eq_of_mem_edgeFinset he
      rw [(rayleighNum_edge_eq_and_le e (by omega) y).1, hc]; ring
  rw [rayleighNum_def, Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, rayleighDen_eq_sum_edgeFinset]

section DecidableLambda1

variable [DecidableEq V]

private lemma exists_ne_zero_modRayleighH_eq_normLapEig₁_one [Nonempty V] {H : Hypergraph V}
    (hge : HasCardGeTwoEdges H) : ∃ y : V → ℝ, y ≠ 0 ∧ modRayleighH H y = normLapEig₁ H 1 := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_normLapMatrix H)
  set b := hT.eigenvectorBasis finrank_euclideanSpace; set u := b ⟨0, Fintype.card_pos⟩
  have hu_norm : ‖u‖ = 1 := b.orthonormal.1 ⟨0, Fintype.card_pos⟩
  have hu_ne : u.ofLp ≠ 0 := fun h0 ↦ by
    have : u = 0 := WithLp.ofLp_injective 2 (by simpa only [WithLp.ofLp_zero] using h0)
    rw [this, norm_zero] at hu_norm; norm_num at hu_norm
  let y : V → ℝ := (modSqrtLinearEquiv H).symm u.ofLp
  refine ⟨y, fun h0 ↦ hu_ne (((modSqrtLinearEquiv H).symm_apply_eq.mp h0).trans (map_zero _)), ?_⟩
  have hmul : modSqrtMatrix H *ᵥ y = u.ofLp := (modSqrtLinearEquiv H).apply_symm_apply u.ofLp
  have heig : (normLapMatrix H).toEuclideanLin u =
      (isHermitian_normLapMatrix H).eigenvalues₀ ⟨0, Fintype.card_pos⟩ • u :=
    hT.apply_eigenvectorBasis finrank_euclideanSpace ⟨0, Fintype.card_pos⟩
  rw [← HasCardGeTwoEdges.rayleighQuotient_normLapMatrix_modSqrt hge y, hmul,
    Matrix.rayleighQuotient_eq_inner_of_norm_eq_one (normLapMatrix H) hu_norm, heig,
    real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one,
    ← normLapEig₁_one_eq_eigenvalues₀_zero H]

/-- Upper bound `normLapEig₁ H 1 ≤ 2` for every hypergraph whose edges all have size at least `2`.
-/
theorem HasCardGeTwoEdges.normLapEig₁_one_le_two {H : Hypergraph V} (hge : HasCardGeTwoEdges H) :
    normLapEig₁ H 1 ≤ 2 := by
  by_cases hne : Nonempty V
  · obtain ⟨y, hy_ne, hy_eq⟩ := exists_ne_zero_modRayleighH_eq_normLapEig₁_one hge
    rw [← hy_eq, modRayleighH_def, div_le_iff₀ (modRayleighDen_pos hy_ne)]
    calc rayleighNum H y
        ≤ ∑ e ∈ H.edgeFinset, ((#e : ℝ) / ((#e : ℝ) - 1)) * (∑ u ∈ e, y u ^ 2) :=
          HasCardGeTwoEdges.rayleighNum_le_sum_sq hge y
      _ ≤ ∑ e ∈ H.edgeFinset, 2 * (∑ u ∈ e, y u ^ 2) := Finset.sum_le_sum fun e he ↦ by
          have hc : (2 : ℝ) ≤ (#e : ℝ) :=
            (by exact_mod_cast HasCardGeTwoEdges.card_ge_two_of_mem_edgeFinset hge he)
          exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (by linarith)).mpr (by linarith))
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ = 2 * rayleighDen H y := by rw [← Finset.mul_sum, rayleighDen_eq_sum_edgeFinset]
      _ ≤ 2 * modRayleighDen H y :=
          mul_le_mul_of_nonneg_left (rayleighDen_le_modRayleighDen H y) (by norm_num)
  · rw [not_nonempty_iff] at hne
    rw [normLapEig₁_def, dite_eq_right (by simp [Fintype.card_eq_zero])]; norm_num

/-- Characterization of `normLapEig₁ H 1 = 2`: equality holds if and only if `H` has a `2`-uniform
bipartite connected component. -/
theorem NoIsolated.normLapEig₁_one_eq_two_iff [Nonempty V] {H : Hypergraph V}
    (hno : NoIsolated H) (hge : HasCardGeTwoEdges H) (hV : V(H) = Set.univ) :
    normLapEig₁ H 1 = 2 ↔
      ∃ C ∈ H.components, (H.induce C).IsUniform 2 ∧
        ∃ c : V → Bool, (H.induce C).IsProperColoring c := by
  constructor
  · intro h2
    obtain ⟨⟨y, hy_ne, hray⟩, -⟩ := NoIsolated.isGreatest_rayleighH_normLapEig₁_one hno hge hV
    rw [h2, rayleighH_def, div_eq_iff (NoIsolated.rayleighDen_pos hno hV hy_ne).ne',
      rayleighNum_def, rayleighDen_eq_sum_edgeFinset, Finset.mul_sum] at hray
    have hall : ∀ e ∈ H.edgeFinset, ∑ u ∈ e, y u = 0 ∧ (3 ≤ #e → ∀ u ∈ e, y u = 0) :=
      fun e he ↦
        (edge_rayleigh_eq_two_mul_iff
          (HasCardGeTwoEdges.card_ge_two_of_mem_edgeFinset hge he) y).2.mp
          ((Finset.sum_eq_sum_iff_of_le fun e' he' ↦
            (edge_rayleigh_eq_two_mul_iff
              (HasCardGeTwoEdges.card_ge_two_of_mem_edgeFinset hge he') y).1).mp hray e he)
    obtain ⟨u₀, hu₀⟩ := Function.ne_iff.mp hy_ne; let C := H.componentOf u₀
    let toFin : ∀ {e}, e ∈ E(H) → Finset V := fun {e} he ↦ (hge e he).1.toFinset
    have htoFin_mem : ∀ {e} (he : e ∈ E(H)), toFin he ∈ H.edgeFinset := fun {e} he ↦
      mem_edgeFinset.mpr (by simpa [toFin] using he)
    have hreach : ∀ w, Relation.ReflTransGen H.Adj u₀ w → y w ≠ 0 := fun w hw ↦ by
      induction hw with
      | refl => exact hu₀
      | @tail a b _ hadj ih =>
        obtain ⟨e, he, hae, hbe⟩ := hadj
        have h2le := HasCardGeTwoEdges.card_ge_two_of_mem_edgeFinset hge (htoFin_mem he)
        obtain ⟨hsum, h3⟩ := hall (toFin he) (htoFin_mem he)
        have haef : a ∈ toFin he := (Set.Finite.mem_toFinset _).mpr hae
        have hbef : b ∈ toFin he := (Set.Finite.mem_toFinset _).mpr hbe
        have hnot3 : ¬ 3 ≤ #(toFin he) := fun hc ↦ ih (h3 hc a haef)
        obtain ⟨p, q, hpq, hefw⟩ := Finset.card_eq_two.mp (by omega : #(toFin he) = 2)
        rw [hefw] at hsum haef hbef
        have hpqy : y p + y q = 0 := by simpa [Finset.sum_pair hpq] using hsum
        by_cases hab : a = b
        · exact hab ▸ ih
        · rcases Finset.mem_insert.mp haef with rfl | ha1 <;>
            rcases Finset.mem_insert.mp hbef with rfl | hb1
          · exact (hab rfl).elim
          · rw [Finset.mem_singleton.mp hb1]; intro hb0; exact ih (by linarith)
          · rw [Finset.mem_singleton.mp ha1] at ih; intro hb0; exact ih (by linarith)
          · exact (hab ((Finset.mem_singleton.mp ha1).trans
              (Finset.mem_singleton.mp hb1).symm)).elim
    have honC : ∀ u ∈ C, y u ≠ 0 := fun u huC ↦
      hreach u ((vertReachable_def H u₀ u).mp (mem_componentOf_iff.mp huC)).2.2
    have hCu : (H.induce C).IsUniform 2 := fun e ⟨he, heC⟩ ↦ by
      have h2le := HasCardGeTwoEdges.card_ge_two_of_mem_edgeFinset hge (htoFin_mem he)
      obtain ⟨u, hu_ef⟩ := Finset.card_pos.mp (by omega : 0 < #(toFin he))
      have hnot3 : ¬ 3 ≤ #(toFin he) := fun hc ↦
        honC u (heC ((Set.Finite.mem_toFinset _).mp hu_ef))
          ((hall (toFin he) (htoFin_mem he)).2 hc u hu_ef)
      have hef2 : #(toFin he) = 2 := by omega
      exact ⟨(hge e he).1, by
        rw [← Set.Finite.coe_toFinset (hge e he).1, Set.ncard_coe_finset]; exact hef2⟩
    let c : V → Bool := fun v ↦ decide (0 < y v)
    have hc : (H.induce C).IsProperColoring c := fun e ⟨he, heC⟩ ↦ by
      have hef2 : #(toFin he) = 2 := by
        rw [← Set.ncard_coe_finset (toFin he), Set.Finite.coe_toFinset (hge e he).1]
        exact hCu.ncard_eq ⟨he, heC⟩
      obtain ⟨u, v, huv, hefw⟩ := Finset.card_eq_two.mp hef2
      have hsum := (hall (toFin he) (htoFin_mem he)).1; rw [hefw, Finset.sum_pair huv] at hsum
      have hue : u ∈ e := (Set.Finite.mem_toFinset (hge e he).1).mp
        (by change u ∈ toFin he; rw [hefw]; simp)
      have hve : v ∈ e := (Set.Finite.mem_toFinset (hge e he).1).mp
        (by change v ∈ toFin he; rw [hefw]; simp)
      have hvy : y v = -y u := by linarith
      refine ⟨u, hue, v, hve, ?_⟩; simp only [c, hvy]
      rcases lt_or_gt_of_ne (honC u (heC hue)) with hlt | hgt
      · simp [hlt.not_gt, show 0 < -y u by linarith]
      · simp [hgt, show ¬ 0 < -y u by linarith]
    exact ⟨C, H.componentOf_mem_components (hV ▸ Set.mem_univ u₀), hCu, c, hc⟩
  · rintro ⟨C, hC, hCu, c, hc⟩; classical
    let y : V → ℝ := fun v ↦ if v ∈ C then (if c v then 1 else -1) else 0
    have hy_ne : y ≠ 0 := fun h0 ↦ by
      obtain ⟨v₀, hv₀⟩ := H.nonempty_of_mem_components hC
      have hv := congrFun h0 v₀; simp only [y, Pi.zero_apply] at hv; rw [ite_eq_left hv₀] at hv
      split_ifs at hv <;> norm_num at hv
    have hnum_eq : rayleighNum H y = 2 * rayleighDen H y := by
      rw [rayleighNum_def, rayleighDen_eq_sum_edgeFinset, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have heE : (e : Set V) ∈ E(H) := mem_edgeFinset.mp he
      by_cases hsub : (e : Set V) ⊆ C
      · have heC : (e : Set V) ∈ E(H.induce C) := ⟨heE, hsub⟩
        have he2 : #e = 2 := by rw [← Set.ncard_coe_finset e]; exact hCu.ncard_eq heC
        obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp he2
        obtain ⟨a, ha, b, hb, hcab⟩ := (isProperColoring_def _ _).mp hc _ heC
        have hcol : c u ≠ c v := by
          rcases (by simpa using ha : a = u ∨ a = v) with hau | hav <;>
            rcases (by simpa using hb : b = u ∨ b = v) with hbu | hbv <;> simp_all [ne_comm]
        have hyuv : y u + y v = 0 := by
          simp only [y]; rw [ite_eq_left (hsub (by simp)), ite_eq_left (hsub (by simp))]
          cases hcu : c u <;> cases hcv : c v <;> simp_all
        exact (edge_rayleigh_eq_two_mul_iff (by simp [Finset.card_pair huv]) y).2.mpr
          ⟨by rw [Finset.sum_pair huv, hyuv], fun h3 ↦ by rw [Finset.card_pair huv] at h3; omega⟩
      · have hzero : ∀ w ∈ e, y w = 0 := fun w hwe ↦ by
          have hwC : w ∉ C := fun hwC ↦ hsub fun z hze ↦ by
            rw [← H.componentOf_eq_of_mem_components hC hwC]
            exact H.subset_componentOf_of_mem_edgeSet heE hwe hze
          simp [y, hwC]
        rw [Finset.sum_eq_zero (fun a ha ↦ Finset.sum_eq_zero fun b hb ↦ by
          rw [hzero a ha, hzero b hb, sub_zero, zero_pow two_ne_zero]),
          Finset.sum_eq_zero (fun a ha ↦ by rw [hzero a ha, zero_pow two_ne_zero]),
          mul_zero, mul_zero, mul_zero]
    exact le_antisymm (HasCardGeTwoEdges.normLapEig₁_one_le_two hge)
      ((show rayleighH H y = 2 from by
        rw [rayleighH_def, hnum_eq,
          mul_div_cancel_right₀ _ (NoIsolated.rayleighDen_pos hno hV hy_ne).ne']) ▸
        NoIsolated.rayleighH_le_normLapEig₁_one hno hge hV hy_ne)

/-- Upper bound `normLapEig₁ H 1 ≤ k / (k - 1)` for every `k`-uniform hypergraph with `2 ≤ k`. -/
theorem IsUniform.normLapEig₁_one_le_div_sub_one {H : Hypergraph V} {k : ℕ} (hu : H.IsUniform k)
    (hk : 2 ≤ k) : normLapEig₁ H 1 ≤ (k : ℝ) / ((k : ℝ) - 1) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := (by exact_mod_cast hk); linarith
  have hdiv_nn : (0 : ℝ) ≤ (k : ℝ) / ((k : ℝ) - 1) := by positivity
  by_cases hne : Nonempty V
  · obtain ⟨y, hy_ne, hy_eq⟩ :=
      exists_ne_zero_modRayleighH_eq_normLapEig₁_one (IsUniform.hasCardGeTwoEdges hu hk)
    rw [← hy_eq, modRayleighH_def, div_le_iff₀ (modRayleighDen_pos hy_ne)]
    calc rayleighNum H y
        ≤ ∑ e ∈ H.edgeFinset, ((#e : ℝ) / ((#e : ℝ) - 1)) * (∑ u ∈ e, y u ^ 2) :=
          HasCardGeTwoEdges.rayleighNum_le_sum_sq (IsUniform.hasCardGeTwoEdges hu hk) y
      _ = ((k : ℝ) / ((k : ℝ) - 1)) * rayleighDen H y := by
          rw [rayleighDen_eq_sum_edgeFinset, Finset.mul_sum]
          exact Finset.sum_congr rfl fun e he ↦ by rw [hu.card_eq_of_mem_edgeFinset he]
      _ ≤ ((k : ℝ) / ((k : ℝ) - 1)) * modRayleighDen H y :=
          mul_le_mul_of_nonneg_left (rayleighDen_le_modRayleighDen H y) hdiv_nn
  · rw [not_nonempty_iff] at hne
    rw [normLapEig₁_def, dite_eq_right (by simp [Fintype.card_eq_zero])]; exact hdiv_nn

/-- Equality characterization for `normLapEig₁ H 1 = k / (k - 1)` in a `k`-uniform hypergraph
(`2 ≤ k`) without isolated vertices: equality holds if and only if there exists a nonzero vector
summing to `0` on every hyperedge. -/
theorem IsUniform.normLapEig₁_one_eq_div_sub_one_iff [Nonempty V] {H : Hypergraph V} {k : ℕ}
    (hu : H.IsUniform k) (hk : 2 ≤ k) (hno : NoIsolated H) (hV : V(H) = Set.univ) :
    normLapEig₁ H 1 = (k : ℝ) / ((k : ℝ) - 1) ↔
      ∃ y : V → ℝ, y ≠ 0 ∧ ∀ e ∈ H.edgeFinset, ∑ u ∈ e, y u = 0 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := (by exact_mod_cast hk); linarith
  have hge := IsUniform.hasCardGeTwoEdges hu hk
  constructor
  · intro heq
    obtain ⟨⟨y, hy_ne, hray⟩, -⟩ := NoIsolated.isGreatest_rayleighH_normLapEig₁_one hno hge hV
    rw [heq, rayleighH_def, div_eq_iff (NoIsolated.rayleighDen_pos hno hV hy_ne).ne',
      IsUniform.rayleighNum_eq_div_sub_sum_sq hu hk y] at hray
    have hsum0 : ∑ e ∈ H.edgeFinset, (∑ u ∈ e, y u) ^ 2 = 0 :=
      (mul_eq_zero.mp (by linarith : ((k : ℝ) - 1)⁻¹ * _ = 0)).resolve_left
        (inv_ne_zero hk_pos.ne')
    exact ⟨y, hy_ne, fun e he ↦ sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 e he)⟩
  · rintro ⟨y, hy_ne, hy_edge⟩
    have hnum := IsUniform.rayleighNum_eq_div_sub_sum_sq hu hk y
    rw [Finset.sum_eq_zero (fun e he ↦ by rw [hy_edge e he, zero_pow two_ne_zero]),
      mul_zero, sub_zero] at hnum
    exact le_antisymm (IsUniform.normLapEig₁_one_le_div_sub_one hu hk)
      ((show rayleighH H y = (k : ℝ) / ((k : ℝ) - 1) from by
        rw [rayleighH_def, hnum,
          mul_div_cancel_right₀ _ (NoIsolated.rayleighDen_pos hno hV hy_ne).ne']) ▸
        NoIsolated.rayleighH_le_normLapEig₁_one hno hge hV hy_ne)

/-- If a `k`-uniform hypergraph (`2 ≤ k`) without isolated vertices has `H.size < Fintype.card V`,
then `normLapEig₁ H 1 = k / (k - 1)`. -/
theorem IsUniform.normLapEig₁_one_eq_div_sub_one_of_size_lt [Nonempty V] {H : Hypergraph V} {k : ℕ}
    (hu : H.IsUniform k) (hk : 2 ≤ k) (hno : NoIsolated H) (hV : V(H) = Set.univ)
    (hsz : H.size < Fintype.card V) : normLapEig₁ H 1 = (k : ℝ) / ((k : ℝ) - 1) := by
  let T : (V → ℝ) →ₗ[ℝ] (H.edgeFinset → ℝ) :=
    { toFun := fun y e ↦ ∑ u ∈ e.1, y u
      map_add' := fun y₁ y₂ ↦ by ext e; simp [Finset.sum_add_distrib]
      map_smul' := fun c y ↦ by ext e; simp [Finset.mul_sum] }
  have hrk := LinearMap.finrank_range_add_finrank_ker T
  rw [Module.finrank_fintype_fun_eq_card] at hrk
  have hr_le : Module.finrank ℝ (LinearMap.range T) ≤ H.size :=
    (Submodule.finrank_le (LinearMap.range T)).trans_eq
      (by rw [Module.finrank_fintype_fun_eq_card ℝ, Fintype.card_coe, H.card_edgeFinset])
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker T) := by omega
  have hker_ne : LinearMap.ker T ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hker_pos; exact Nat.lt_irrefl 0 hker_pos
  obtain ⟨y, hy_mem, hy_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  exact (IsUniform.normLapEig₁_one_eq_div_sub_one_iff hu hk hno hV).mpr
    ⟨y, hy_ne, fun e he ↦ congrFun (LinearMap.mem_ker.mp hy_mem) ⟨e, he⟩⟩

end DecidableLambda1

end FintypeLambda1

end Lambda1UpperBounds

/-! ### 4. Explicit Spectra of `K_4^3` and `R_{4,3}` -/

section K43AndR43

/-- The complete `3`-uniform hypergraph `K_4^3` on `Fin 4`. -/
def K43 : Hypergraph (Fin 4) where
  vertexSet := Set.univ; edgeSet := {e : Set (Fin 4) | e.ncard = 3}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- Definitional unfolding of `Hypergraph.K43`. -/
lemma K43_def :
    K43 =
      { vertexSet := Set.univ
        edgeSet := {e : Set (Fin 4) | e.ncard = 3}
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } := rfl

@[simp]
theorem K43_vertexSet : V(K43) = Set.univ := rfl

@[simp, grind =]
theorem mem_K43_edgeSet_iff (e : Set (Fin 4)) : e ∈ E(K43) ↔ e.ncard = 3 := Iff.rfl

/-- The `4`-vertex `3`-uniform hypergraph `R_{4,3}` with edge set
`{{0, 1, 2}, {0, 1, 3}, {0, 2, 3}}`. -/
def R43 : Hypergraph (Fin 4) where
  vertexSet := Set.univ; edgeSet := {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- Definitional unfolding of `Hypergraph.R43`. -/
lemma R43_def :
    R43 =
      { vertexSet := Set.univ
        edgeSet := {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}}
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } := rfl

@[simp]
theorem R43_vertexSet : V(R43) = Set.univ := rfl

@[simp, grind =]
theorem mem_R43_edgeSet_iff (e : Set (Fin 4)) :
    e ∈ E(R43) ↔ e = {0, 1, 2} ∨ e = {0, 1, 3} ∨ e = {0, 2, 3} := Iff.rfl

private lemma K43_edgeFinset_eq :
    K43.edgeFinset = (Finset.univ : Finset (Fin 4)).powersetCard 3 := by
  ext s; rw [mem_edgeFinset, K43, Set.mem_ofPred_eq, Set.ncard_coe_finset, Finset.mem_powersetCard]
  simp

private lemma R43_edgeFinset_eq :
    R43.edgeFinset = ({({0, 1, 2} : Finset (Fin 4)), {0, 1, 3}, {0, 2, 3}} :
      Finset (Finset (Fin 4))) := by
  ext s; rw [mem_edgeFinset, R43]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
  have coe3 : ∀ a b c : Fin 4, (({a, b, c} : Finset (Fin 4)) : Set (Fin 4)) = {a, b, c} :=
    fun _ _ _ ↦ by simp
  simp_rw [← coe3, Finset.coe_injective.eq_iff]

/-- `R_{4,3}` is obtained from `K_4^3` by deleting the single hyperedge `{1, 2, 3}`. -/
theorem R43_eq_deleteEdge_K43 : R43 = K43.deleteEdge ({1, 2, 3} : Set (Fin 4)) := by
  ext x
  · simp [R43, K43]
  · simp only [deleteEdge_edgeSet, Set.mem_sdiff, Set.mem_singleton_iff]
    rw [R43, K43]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    let s : Finset (Fin 4) := (Set.toFinite x).toFinset
    have hcoe : (s : Set (Fin 4)) = x := Set.Finite.coe_toFinset _
    have heq_f : ∀ a b c : Fin 4, x = ({a, b, c} : Set (Fin 4)) ↔ s = {a, b, c} := fun a b c ↦ by
      rw [← hcoe, show ({a, b, c} : Set (Fin 4)) = (({a, b, c} : Finset (Fin 4)) : Set (Fin 4))
        from by simp, Finset.coe_injective.eq_iff]
    rw [heq_f 0 1 2, heq_f 0 1 3, heq_f 0 2 3, heq_f 1 2 3,
      show x.ncard = #s from by rw [← hcoe, Set.ncard_coe_finset]]
    exact (by decide : ∀ t : Finset (Fin 4),
      (t = {0, 1, 2} ∨ t = {0, 1, 3} ∨ t = {0, 2, 3}) ↔ (#t = 3 ∧ t ≠ {1, 2, 3})) s

/-- `K_4^3` is `3`-uniform. -/
theorem K43_isUniform : K43.IsUniform 3 := fun e he ↦
  ⟨Set.toFinite e, by simpa [K43] using he⟩

/-- `R_{4,3}` is `3`-uniform. -/
theorem R43_isUniform : R43.IsUniform 3 := fun e he ↦ ⟨Set.toFinite e, by
  rcases he with rfl | rfl | rfl <;>
    rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by decide)]⟩

/-- Every vertex of `K_4^3` has degree `3`. -/
theorem K43_degree_eq (u : Fin 4) : K43.degree u = 3 := by
  rw [← K43.card_incEdgeFinset, incEdgeFinset_def, K43_edgeFinset_eq]
  convert (by decide : ∀ x : Fin 4,
    #(((Finset.univ : Finset (Fin 4)).powersetCard 3).filter (fun s ↦ x ∈ s)) = 3) u

/-- Any two distinct vertices in `K_4^3` have co-degree `2`. -/
theorem K43_coDegree_eq {u v : Fin 4} (huv : u ≠ v) : coDegree K43 u v = 2 := by
  rw [← card_coEdgeFinset K43, coEdgeFinset_def, K43_edgeFinset_eq]
  convert (by decide : ∀ x y : Fin 4, x ≠ y →
    #(((Finset.univ : Finset (Fin 4)).powersetCard 3).filter (fun s ↦ x ∈ s ∧ y ∈ s)) = 2) u v huv

/-- Explicit entries of the normalized Laplacian matrix `ℒ(K_4^3)`. -/
theorem K43_normLapMatrix_apply (u v : Fin 4) :
    normLapMatrix K43 u v = if u = v then 1 else -(1 / 3 : ℝ) := by
  by_cases huv : u = v
  · subst huv; rw [normLapMatrix_apply_self K43, K43_degree_eq]; simp
  · rw [normLapMatrix_apply_of_ne K43 huv,
      IsUniform.banerjeeAdjMatrix_apply_of_ne K43_isUniform huv,
      K43_coDegree_eq huv, K43_degree_eq u, K43_degree_eq v, ite_eq_right huv]
    norm_num; rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num

/-- Vertex `0` in `R_{4,3}` has degree `3` and all other vertices have degree `2`. -/
theorem R43_degree_eq (u : Fin 4) : R43.degree u = if u = 0 then 3 else 2 := by
  rw [← R43.card_incEdgeFinset, incEdgeFinset_def, R43_edgeFinset_eq]
  convert (by decide : ∀ x : Fin 4, #(({({0, 1, 2} : Finset (Fin 4)), {0, 1, 3}, {0, 2, 3}} :
    Finset (Finset (Fin 4))).filter (fun s ↦ x ∈ s)) = if x = 0 then 3 else 2) u

/-- Co-degrees of distinct vertices in `R_{4,3}`: `2` when one is `0`, and `1` otherwise. -/
theorem R43_coDegree_eq {u v : Fin 4} (huv : u ≠ v) :
    coDegree R43 u v = if u = 0 ∨ v = 0 then 2 else 1 := by
  rw [← card_coEdgeFinset R43, coEdgeFinset_def, R43_edgeFinset_eq]
  convert (by decide : ∀ x y : Fin 4, x ≠ y →
    #(({({0, 1, 2} : Finset (Fin 4)), {0, 1, 3}, {0, 2, 3}} :
      Finset (Finset (Fin 4))).filter (fun s ↦ x ∈ s ∧ y ∈ s)) =
      if x = 0 ∨ y = 0 then 2 else 1) u v huv

/-- Explicit entries of the normalized Laplacian matrix `ℒ(R_{4,3})`. -/
theorem R43_normLapMatrix_apply (u v : Fin 4) :
    normLapMatrix R43 u v =
      if u = v then 1 else if u = 0 ∨ v = 0 then -(1 / Real.sqrt 6) else -(1 / 4 : ℝ) := by
  by_cases huv : u = v
  · subst huv; rw [normLapMatrix_apply_self R43, R43_degree_eq]; by_cases hu : u = 0 <;> simp [hu]
  · rw [normLapMatrix_apply_of_ne R43 huv,
      IsUniform.banerjeeAdjMatrix_apply_of_ne R43_isUniform huv,
      R43_coDegree_eq huv, R43_degree_eq u, R43_degree_eq v, ite_eq_right huv]
    by_cases h0 : u = 0 ∨ v = 0
    · rw [ite_eq_left h0, ite_eq_left h0]
      rcases h0 with rfl | rfl
      · rw [ite_eq_left rfl, ite_eq_right (Ne.symm huv)]; norm_num; ring
      · rw [ite_eq_right huv, ite_eq_left rfl]; norm_num; ring
    · push Not at h0
      have hnot : ¬ (u = 0 ∨ v = 0) := fun h ↦ h.elim h0.1 h0.2
      rw [ite_eq_right hnot, ite_eq_right hnot, ite_eq_right h0.1, ite_eq_right h0.2]
      norm_num; rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; ring

/-- Every pair of vertices in `R_{4,3}` is adjacent. -/
theorem R43_adj (u v : Fin 4) : R43.Adj u v := by
  fin_cases u <;> fin_cases v <;>
    first
    | refine ⟨{0, 1, 2}, Or.inl rfl, ?_, ?_⟩ <;> decide
    | refine ⟨{0, 1, 3}, Or.inr (Or.inl rfl), ?_, ?_⟩ <;> decide
    | refine ⟨{0, 2, 3}, Or.inr (Or.inr rfl), ?_, ?_⟩ <;> decide

/-- `R_{4,3}` is distinct from the complete `3`-uniform hypergraph `K_4^3`. -/
theorem R43_ne_K43 : R43 ≠ K43 := by
  intro h
  have hmem : ({1, 2, 3} : Set (Fin 4)) ∈ E(K43) := by
    rw [mem_K43_edgeSet_iff, Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by decide)]
  rw [← h, mem_R43_edgeSet_iff] at hmem
  have h0 : (0 : Fin 4) ∈ ({1, 2, 3} : Set (Fin 4)) := by
    rcases hmem with h1 | h1 | h1 <;> rw [h1] <;> simp
  simp at h0

private lemma normLapEig₁_fin_four_eq_of_eigenbasis {H : Hypergraph (Fin 4)}
    (v : Fin 4 → EuclideanSpace ℝ (Fin 4)) (hon : Orthonormal ℝ v) (μ : Fin 4 → ℝ) (hμ : Antitone μ)
    (hv : ∀ i : Fin 4, (normLapMatrix H).toEuclideanLin (v i) = μ i • v i) :
    normLapEig₁ H 1 = μ 0 ∧ normLapEig₁ H 2 = μ 1 ∧
      normLapEig₁ H 3 = μ 2 ∧ normLapEig₁ H 4 = μ 3 := by
  let b : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)) := OrthonormalBasis.mk hon
    ((Orthonormal.linearIndependent hon).span_eq_top_of_card_eq_finrank (by simp)).ge
  have hb : ∀ i : Fin 4, (normLapMatrix H).toEuclideanLin (b i) = μ i • b i := fun i ↦ by
    rw [OrthonormalBasis.coe_mk]; exact hv i
  have heig := (Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (isHermitian_normLapMatrix H)).eigenvalues_eq_of_eigenbasis finrank_euclideanSpace_fin b hμ hb
  have h0 : ∀ i : Fin 4, normLapEig₀ H (Fin.cast (Fintype.card_fin 4).symm i) = μ i := fun i ↦ by
    rw [normLapEig₀_def, Matrix.IsHermitian.eigenvalues₀]; exact congrFun heig i
  rw [normLapEig₁_eq H (by decide) (by decide), normLapEig₁_eq H (by decide) (by decide),
    normLapEig₁_eq H (by decide) (by decide), normLapEig₁_eq H (by decide) (by decide)]
  exact ⟨h0 0, h0 1, h0 2, h0 3⟩

private lemma inner_fin4 (x y : EuclideanSpace ℝ (Fin 4)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 := by
  rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial, Fin.sum_univ_four]; ring

private lemma mulVec_fin4 (A : Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) (a : Fin 4) :
    (A *ᵥ x) a = A a 0 * x 0 + A a 1 * x 1 + A a 2 * x 2 + A a 3 * x 3 := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- The normalized Laplacian eigenvalues of `K_4^3` are `4 / 3, 4 / 3, 4 / 3, 0`. -/
theorem K43_normLapEig₁ :
    normLapEig₁ K43 1 = 4 / 3 ∧ normLapEig₁ K43 2 = 4 / 3 ∧
      normLapEig₁ K43 3 = 4 / 3 ∧ normLapEig₁ K43 4 = 0 := by
  let v : Fin 4 → EuclideanSpace ℝ (Fin 4) := fun
    | 0 => WithLp.toLp 2 ![1 / 2, 1 / 2, -(1 / 2), -(1 / 2)]
    | 1 => WithLp.toLp 2 ![1 / 2, -(1 / 2), 1 / 2, -(1 / 2)]
    | 2 => WithLp.toLp 2 ![1 / 2, -(1 / 2), -(1 / 2), 1 / 2]
    | 3 => WithLp.toLp 2 ![1 / 2, 1 / 2, 1 / 2, 1 / 2]
  let μ : Fin 4 → ℝ := fun | 0 => 4 / 3 | 1 => 4 / 3 | 2 => 4 / 3 | 3 => 0
  refine normLapEig₁_fin_four_eq_of_eigenbasis v ?_ μ ?_ ?_
  · rw [orthonormal_iff_ite]; intro i j; rw [inner_fin4]
    fin_cases i <;> fin_cases j <;> norm_num [v]
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [μ] <;> norm_num
  · intro i; ext a
    rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      mulVec_fin4, K43_normLapMatrix_apply, K43_normLapMatrix_apply, K43_normLapMatrix_apply,
      K43_normLapMatrix_apply]
    fin_cases i <;> fin_cases a <;> norm_num [v, μ]

/-- The normalized Laplacian eigenvalues of `R_{4,3}` are `3 / 2, 5 / 4, 5 / 4, 0`. -/
theorem R43_normLapEig₁ :
    normLapEig₁ R43 1 = 3 / 2 ∧ normLapEig₁ R43 2 = 5 / 4 ∧
      normLapEig₁ R43 3 = 5 / 4 ∧ normLapEig₁ R43 4 = 0 := by
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs6_eq : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.sqrt_mul (by norm_num)]
  have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs6_ne : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  let v : Fin 4 → EuclideanSpace ℝ (Fin 4) := fun
    | 0 => WithLp.toLp 2 ![Real.sqrt 6 / 3, -(1 / 3), -(1 / 3), -(1 / 3)]
    | 1 => WithLp.toLp 2 ![0, 1 / Real.sqrt 2, -(1 / Real.sqrt 2), 0]
    | 2 => WithLp.toLp 2 ![0, 1 / Real.sqrt 6, 1 / Real.sqrt 6, -(2 / Real.sqrt 6)]
    | 3 => WithLp.toLp 2 ![Real.sqrt 3 / 3, Real.sqrt 2 / 3, Real.sqrt 2 / 3, Real.sqrt 2 / 3]
  let μ : Fin 4 → ℝ := fun | 0 => 3 / 2 | 1 => 5 / 4 | 2 => 5 / 4 | 3 => 0
  refine normLapEig₁_fin_four_eq_of_eigenbasis v ?_ μ ?_ ?_
  · rw [orthonormal_iff_ite]; intro i j; rw [inner_fin4]
    fin_cases i <;> fin_cases j <;> dsimp [v] <;> field_simp [hs2_ne, hs3_ne, hs6_ne] <;>
      (try rw [hs6_eq]) <;> ring_nf <;> (try rw [hs2_sq]) <;> rw [hs3_sq] <;> ring_nf
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [μ] <;> norm_num
  · intro i; ext a
    rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      mulVec_fin4]; simp only [R43_normLapMatrix_apply]
    fin_cases i <;> fin_cases a <;> dsimp [v, μ] <;> norm_num <;>
      field_simp [hs2_ne, hs3_ne, hs6_ne] <;>
      (try rw [hs6_eq]) <;> ring_nf <;> (try rw [hs2_sq]) <;> (try rw [hs3_sq]) <;> ring_nf

/-- The third normalized Laplacian eigenvalue of `R_{4,3}` satisfies `1 < normLapEig₁ R43 3`. -/
theorem one_lt_R43_normLapEig₁_three : 1 < normLapEig₁ R43 3 := by
  rw [R43_normLapEig₁.2.2.1]; norm_num

/-- Direct graph-style interlacing fails between `K_4^3` and `R_{4,3}`:
`¬ normLapEig₁ K43 3 ≤ normLapEig₁ R43 2`. -/
theorem not_K43_normLapEig₁_three_le_R43_normLapEig₁_two :
    ¬ normLapEig₁ K43 3 ≤ normLapEig₁ R43 2 := by
  rw [K43_normLapEig₁.2.2.1, R43_normLapEig₁.2.1]; norm_num

end K43AndR43

/-! ### 5. Non-Adjacency Upper Bound and Diameter Lower Bound for `λ_{n-1}` -/

section SubOneBounds

variable {V : Type*}

private lemma sum_two_point_support [Fintype V] [DecidableEq V] {z w : V} (hzw : z ≠ w)
    (a b : ℝ) : (∑ u : V, if u = w then a else if u = z then b else 0) = a + b := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ w), ite_eq_left rfl]; congr 1
  rw [Finset.sum_eq_single z (fun u hu huz ↦ by
    simp [(Finset.mem_erase.mp hu).1, huz])
    (fun hz ↦ (hz (Finset.mem_erase.mpr ⟨hzw, Finset.mem_univ z⟩)).elim)]
  simp [hzw]

private lemma sum_deg_two_point [Fintype V] [DecidableEq V] (H : Hypergraph V) {z w : V}
    (hzw : z ≠ w) (a b : ℝ) :
    (∑ u : V, (H.degree u : ℝ) * (if u = w then a else if u = z then b else 0)) =
      (H.degree w : ℝ) * a + (H.degree z : ℝ) * b := by
  rw [show (∑ u : V, (H.degree u : ℝ) * (if u = w then a else if u = z then b else 0)) =
      ∑ u : V, if u = w then (H.degree w : ℝ) * a
        else if u = z then (H.degree z : ℝ) * b else 0 from Finset.sum_congr rfl fun u _ ↦ by
    split_ifs with h1 h2 <;> [rw [h1]; rw [h2]; ring]]
  exact sum_two_point_support hzw _ _

private lemma edge_rayleigh_single_nonzero {e : Finset V} {a : V} {c : ℝ} {x : V → ℝ}
    (h2 : 2 ≤ #e) (hae : a ∈ e) (hxa : x a = c) (hx0 : ∀ u ∈ e, u ≠ a → x u = 0) :
    ((#e : ℝ) - 1)⁻¹ * (2⁻¹ * ∑ u ∈ e, ∑ v ∈ e, (x u - x v) ^ 2) = c ^ 2 := by
  have hc_pos : (0 : ℝ) < (#e : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (#e : ℝ) := (by exact_mod_cast h2); linarith
  have hs1 : (∑ u ∈ e, x u ^ 2) = c ^ 2 := by
    rw [Finset.sum_eq_single a (fun u hue hua ↦ by rw [hx0 u hue hua, zero_pow two_ne_zero])
      (fun ha ↦ (ha hae).elim), hxa]
  have hs2 : (∑ u ∈ e, x u) = c := by
    rw [Finset.sum_eq_single a (fun u hue hua ↦ hx0 u hue hua) (fun ha ↦ (ha hae).elim), hxa]
  rw [(rayleighNum_edge_eq_and_le e h2 x).1, hs1, hs2,
    show (#e : ℝ) * c ^ 2 - c ^ 2 = ((#e : ℝ) - 1) * c ^ 2 by ring, ← mul_assoc,
    inv_mul_cancel₀ hc_pos.ne', one_mul]

/-- If a hypergraph with `HasCardGeTwoEdges`, no isolated vertices, and `V(H) = Set.univ` has two
distinct non-adjacent vertices, then `normLapEig₁ H (Fintype.card V - 1) ≤ 1`. -/
theorem NoIsolated.normLapEig₁_sub_one_le_one_of_not_adj [Fintype V] [DecidableEq V]
    {H : Hypergraph V} (hge : HasCardGeTwoEdges H) (hno : NoIsolated H) (hV : V(H) = Set.univ)
    (hnonadj : ∃ z w : V, z ≠ w ∧ ¬ H.Adj z w) :
    normLapEig₁ H (Fintype.card V - 1) ≤ 1 := by
  obtain ⟨z, w, hzw, hnadj⟩ := hnonadj
  have hnonempty : Nonempty V := ⟨z⟩
  let x : V → ℝ := fun u ↦
    if u = w then (H.degree z : ℝ) else if u = z then -(H.degree w : ℝ) else 0
  have hdz_pos : (0 : ℝ) < H.degree z := Nat.cast_pos.mpr (NoIsolated.degree_pos hno hV z)
  have hx_ne : x ≠ 0 := fun h0 ↦ hdz_pos.ne' (by simpa [x] using congrFun h0 w)
  have horth : ∑ u : V, (H.degree u : ℝ) * x u = 0 := by rw [sum_deg_two_point H hzw]; ring
  have hden_eq : rayleighDen H x =
      (H.degree w : ℝ) * (H.degree z : ℝ) ^ 2 + (H.degree z : ℝ) * (H.degree w : ℝ) ^ 2 := by
    rw [rayleighDen_def, show (∑ u : V, (H.degree u : ℝ) * x u ^ 2) =
      ∑ u : V, (H.degree u : ℝ) * (if u = w then (H.degree z : ℝ) ^ 2
        else if u = z then (H.degree w : ℝ) ^ 2 else 0) from Finset.sum_congr rfl fun u _ ↦ by
      simp only [x]; split_ifs <;> ring, sum_deg_two_point H hzw]
  have hnum_eq : rayleighNum H x = rayleighDen H x := by
    rw [rayleighNum_def]
    have hterm : ∀ e ∈ H.edgeFinset,
        ((#e : ℝ) - 1)⁻¹ * (2⁻¹ * ∑ u ∈ e, ∑ v ∈ e, (x u - x v) ^ 2) =
          (if w ∈ e then (H.degree z : ℝ) ^ 2 else 0) +
            (if z ∈ e then (H.degree w : ℝ) ^ 2 else 0) := fun e he ↦ by
      have h2 := HasCardGeTwoEdges.card_ge_two_of_mem_edgeFinset hge he
      by_cases hwe : w ∈ e
      · have hze : z ∉ e := fun hze ↦ hnadj ⟨(e : Set V), mem_edgeFinset.mp he, hze, hwe⟩
        rw [ite_eq_left hwe, ite_eq_right hze, add_zero]
        exact edge_rayleigh_single_nonzero h2 hwe (by simp [x]) fun u hue huw ↦ by
          have huz : u ≠ z := fun h ↦ hze (h ▸ hue); simp [x, huw, huz]
      · by_cases hze : z ∈ e
        · rw [ite_eq_right hwe, ite_eq_left hze, zero_add, ← neg_sq (H.degree w : ℝ)]
          exact edge_rayleigh_single_nonzero h2 hze (by simp [x, hzw]) fun u hue huz ↦ by
            have huw : u ≠ w := fun h ↦ hwe (h ▸ hue); simp [x, huw, huz]
        · have hx0 : ∀ u ∈ e, x u = 0 := fun u hue ↦ by
            have huw : u ≠ w := fun h ↦ hwe (h ▸ hue)
            have huz : u ≠ z := fun h ↦ hze (h ▸ hue); simp [x, huw, huz]
          rw [ite_eq_right hwe, ite_eq_right hze, add_zero]
          exact mul_eq_zero.mpr (Or.inr (mul_eq_zero.mpr (Or.inr
            (Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun v hv ↦ by
              rw [hx0 u hu, hx0 v hv, sub_zero, zero_pow two_ne_zero]))))
    have hsum_ind : ∀ a : V, ∀ c : ℝ,
        (∑ e ∈ H.edgeFinset, if a ∈ e then c else 0) = (H.degree a : ℝ) * c := fun a c ↦ by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, show H.edgeFinset.filter (a ∈ ·) =
        H.incEdgeFinset a from by ext e; simp [mem_incEdgeFinset], H.card_incEdgeFinset]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, hsum_ind w _, hsum_ind z _, hden_eq]
  have hray_le := NoIsolated.normLapEig₁_sub_one_le_rayleighH_of_orth hno hge hV hx_ne horth
  rwa [rayleighH_def, hnum_eq, div_self (NoIsolated.rayleighDen_pos hno hV hx_ne).ne'] at hray_le

/-- The *diameter* of a hypergraph `H`: the diameter of the induced primal graph
`H.primalGraph.induce V(H)` (`0` if `H` is disconnected or `V(H)` has at most one vertex). -/
noncomputable def diameter (H : Hypergraph V) : ℕ := (H.primalGraph.induce V(H)).diam

/-- Definitional unfolding of `Hypergraph.diameter`. -/
lemma diameter_def (H : Hypergraph V) : diameter H = (H.primalGraph.induce V(H)).diam := rfl

private lemma IsConnected.primalGraph_induce_connected {H : Hypergraph V} (hc : H.IsConnected) :
    (H.primalGraph.induce V(H)).Connected := by
  rw [SimpleGraph.connected_iff]
  exact ⟨fun u v ↦ primalGraph_induce_reachable_iff.mpr (hc.2 u.2 v.2),
    ⟨⟨hc.1.some, hc.1.some_mem⟩⟩⟩

/-- In a connected finite hypergraph, the natural distance between any two vertices is at most
`diameter H`. -/
theorem IsConnected.dist_le_diameter [Finite V] {H : Hypergraph V} (hc : H.IsConnected)
    (u v : V) : H.dist u v ≤ diameter H := by
  by_cases huv : u ∈ V(H) ∧ v ∈ V(H)
  · have hne : Nonempty V(H) := ⟨⟨hc.1.some, hc.1.some_mem⟩⟩
    rw [show H.dist u v = (H.primalGraph.induce V(H)).dist ⟨u, huv.1⟩ ⟨v, huv.2⟩ from by
      rw [dist_def, SimpleGraph.dist, H.edist_eq_primalGraph_induce_edist ⟨u, huv.1⟩ ⟨v, huv.2⟩],
      diameter_def]
    exact SimpleGraph.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.mp
      (IsConnected.primalGraph_induce_connected hc))
  · rw [H.dist_eq_zero_of_not_vertReachable (fun hr ↦ huv ⟨hr.mem_left, hr.mem_right⟩)]
    exact Nat.zero_le _

/-- In a connected hypergraph on a finite vertex type with `V(H) = Set.univ` and
`2 ≤ Fintype.card V`, the diameter satisfies `1 ≤ diameter H`. -/
theorem IsConnected.one_le_diameter_of_nontrivial [Fintype V] {H : Hypergraph V}
    (hc : H.IsConnected) (hcard : 2 ≤ Fintype.card V) (hV : V(H) = Set.univ) :
    1 ≤ diameter H := by
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  have hpos : 0 < H.dist u v := by
    by_contra h0; have hdist0 : H.dist u v = 0 := by omega
    rw [hc.dist_eq_zero_iff (hV ▸ Set.mem_univ u) (hV ▸ Set.mem_univ v)] at hdist0; exact huv hdist0
  exact hpos.trans_le (IsConnected.dist_le_diameter hc u v)

private lemma walk_sub_le_sum_spread [Finite V] {H : Hypergraph V} (x : V → ℝ) :
    ∀ {u v : V} (q : H.Walk u v), x u - x v ≤ (q.edges.map fun e ↦
      let ef : Finset V := (Set.toFinite e).toFinset
      if he : ef.Nonempty then ef.sup' he x - ef.inf' he x else 0).sum
  | u, _, .nil _ => by simp
  | u, _, @Walk.cons _ _ _ v _ e _ hu hv _ r => by
    let ef : Finset V := (Set.toFinite e).toFinset
    have hue : u ∈ ef := (Set.Finite.mem_toFinset _).mpr hu
    have hve : v ∈ ef := (Set.Finite.mem_toFinset _).mpr hv
    have hef_ne : ef.Nonempty := ⟨u, hue⟩
    have hstep := sub_le_sub (Finset.le_sup' x hue) (Finset.inf'_le x hve)
    have hih := walk_sub_le_sum_spread x r
    simp only [Walk.edges_cons, List.map_cons, List.sum_cons]; rw [dite_eq_left hef_ne]; linarith

private lemma edge_spread_sq_le_sum_sq_diff {e : Finset V} (x : V → ℝ) (he : e.Nonempty) :
    (e.sup' he x - e.inf' he x) ^ 2 ≤ 2⁻¹ * ∑ u ∈ e, ∑ v ∈ e, (x u - x v) ^ 2 := by
  classical
  obtain ⟨u, hue, hu_eq⟩ := Finset.exists_mem_eq_sup' he x
  obtain ⟨v, hve, hv_eq⟩ := Finset.exists_mem_eq_inf' he x
  rw [hu_eq, hv_eq]
  by_cases huv : u = v
  · subst huv; simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  · have hinner_u := Finset.single_le_sum (f := fun b ↦ (x u - x b) ^ 2) (fun _ _ ↦ sq_nonneg _) hve
    have hinner_v := Finset.single_le_sum (f := fun b ↦ (x v - x b) ^ 2) (fun _ _ ↦ sq_nonneg _) hue
    have hsub : ({u, v} : Finset V) ⊆ e := Finset.insert_subset_iff.mpr ⟨hue, by simpa using hve⟩
    have hpair : (∑ b ∈ e, (x u - x b) ^ 2) + (∑ b ∈ e, (x v - x b) ^ 2) ≤
        ∑ a ∈ e, ∑ b ∈ e, (x a - x b) ^ 2 :=
      (by rw [Finset.sum_pair huv] : _ = ∑ a ∈ ({u, v} : Finset V), ∑ b ∈ e, (x a - x b) ^ 2)
        |>.trans_le (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hsq : (x u - x v) ^ 2 + (x v - x u) ^ 2 = 2 * (x u - x v) ^ 2 := by ring
    linarith

private lemma exists_extremal_eigenvector_sub_one [Fintype V] [DecidableEq V] [Nonempty V]
    {H : Hypergraph V} (hge : HasCardGeTwoEdges H) (hno : NoIsolated H) (hV : V(H) = Set.univ) :
    ∃ (x : V → ℝ) (w₀ : V), x ≠ 0 ∧ 0 < x w₀ ∧ (∀ u : V, |x u| ≤ x w₀) ∧
      (∑ u : V, (H.degree u : ℝ) * x u = 0) ∧
      rayleighH H x = normLapEig₁ H (Fintype.card V - 1) := by
  obtain ⟨⟨x₀, hx₀_ne, horth₀, hray₀⟩, -⟩ :=
    NoIsolated.isLeast_rayleighH_normLapEig₁_sub_one hno hge hV
  obtain ⟨w₀, -, hw₀_max⟩ :=
    Finset.exists_max_image Finset.univ (fun u ↦ |x₀ u|) Finset.univ_nonempty
  have hx₀w₀ : x₀ w₀ ≠ 0 := fun h0 ↦ by
    obtain ⟨u₀, hu₀⟩ := Function.ne_iff.mp hx₀_ne
    have hle := hw₀_max u₀ (Finset.mem_univ u₀); rw [h0, abs_zero] at hle
    exact hu₀ (abs_nonpos_iff.mp hle)
  by_cases hpos : 0 < x₀ w₀
  · exact ⟨x₀, w₀, hx₀_ne, hpos, fun u ↦ by
      rw [← abs_of_pos hpos]; exact hw₀_max u (Finset.mem_univ u), horth₀, hray₀⟩
  · have hneg : x₀ w₀ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hx₀w₀
    refine ⟨-x₀, w₀, neg_ne_zero.mpr hx₀_ne, neg_pos.mpr hneg, fun u ↦ ?_, by simp [horth₀], ?_⟩
    · simpa [abs_of_neg hneg] using hw₀_max u (Finset.mem_univ u)
    · have hnum : rayleighNum H (-x₀) = rayleighNum H x₀ := by
        rw [rayleighNum_def, rayleighNum_def]
        exact Finset.sum_congr rfl fun _ _ ↦ congrArg _ (congrArg _ (Finset.sum_congr rfl
          fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.neg_apply]; ring))
      have hden : rayleighDen H (-x₀) = rayleighDen H x₀ := by
        rw [rayleighDen_def, rayleighDen_def]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.neg_apply]; ring
      rw [rayleighH_def, hnum, hden, ← rayleighH_def, hray₀]

/-- Diameter lower bound on `λ_{n-1}(H)` for a connected `k`-uniform hypergraph (`2 ≤ k`) without
isolated vertices: `2 / (d * k * (k - 1)^2 * vol(V(H))) < normLapEig₁ H (Fintype.card V - 1)`. -/
theorem IsUniform.normLapEig₁_sub_one_gt_diameter_bound [Fintype V] [DecidableEq V] [Nonempty V]
    {H : Hypergraph V} {k : ℕ} (hu : H.IsUniform k) (hk : 2 ≤ k) (hno : NoIsolated H)
    (hc : H.IsConnected) (hV : V(H) = Set.univ) :
    2 / ((diameter H : ℝ) * (k : ℝ) * ((k : ℝ) - 1) ^ 2 * (volume H Finset.univ : ℝ)) <
      normLapEig₁ H (Fintype.card V - 1) := by
  have hge := IsUniform.hasCardGeTwoEdges hu hk
  have hd_pos : (0 : ℝ) < diameter H := Nat.cast_pos.mpr
    (IsConnected.one_le_diameter_of_nontrivial hc (NoIsolated.two_le_card hno hge hV) hV)
  have hvol_pos : (0 : ℝ) < volume H Finset.univ :=
    Nat.cast_pos.mpr (NoIsolated.volume_univ_pos hno hV)
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := (by exact_mod_cast hk); linarith
  obtain ⟨x, w₀, hx_ne, hxw_pos, hx_max, horth, hray_eq⟩ :=
    exists_extremal_eigenvector_sub_one hge hno hV
  obtain ⟨z, hxz_neg⟩ : ∃ z : V, x z < 0 := by
    by_contra hall; push Not at hall
    have hsum_pos : 0 < ∑ u : V, (H.degree u : ℝ) * x u := Finset.sum_pos'
      (fun u _ ↦ mul_nonneg (Nat.cast_nonneg _) (hall u))
      ⟨w₀, Finset.mem_univ w₀,
        mul_pos (Nat.cast_pos.mpr (NoIsolated.degree_pos hno hV w₀)) hxw_pos⟩
    linarith
  obtain ⟨p, hp_path, hp_len⟩ :=
    hc.exists_isPath_length_eq_dist (hV ▸ Set.mem_univ w₀) (hV ▸ Set.mem_univ z)
  let toFin : Set V → Finset V := fun e ↦ (Set.toFinite e).toFinset
  let EP_list : List (Finset V) := p.edges.map toFin; let EP : Finset (Finset V) := EP_list.toFinset
  have hEP_nodup : EP_list.Nodup := hp_path.2.map fun e₁ e₂ h ↦ by
    simpa [toFin] using congrArg (fun s : Finset V ↦ (s : Set V)) h
  have hEP_sub : EP ⊆ H.edgeFinset := fun ef hef ↦ by
    obtain ⟨e, he_edges, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hef)
    exact mem_edgeFinset.mpr (by simpa [toFin] using p.mem_edgeSet_of_mem_edges he_edges)
  have hEP_card_le : #EP ≤ diameter H := by
    rw [List.toFinset_card_of_nodup hEP_nodup]
    simp only [EP_list, List.length_map, p.length_edges, hp_len]
    exact IsConnected.dist_le_diameter hc w₀ z
  let spread : Finset V → ℝ := fun e ↦ if he : e.Nonempty then e.sup' he x - e.inf' he x else 0
  have hsum_spread : x w₀ - x z ≤ ∑ e ∈ EP, spread e := by
    rw [← (List.sum_toFinset spread hEP_nodup).symm]
    have hmap : EP_list.map spread = p.edges.map fun e ↦
        let ef : Finset V := (Set.toFinite e).toFinset
        if he : ef.Nonempty then ef.sup' he x - ef.inf' he x else 0 := by
      dsimp [EP_list, toFin, spread]; rw [List.map_map]; rfl
    rw [hmap]; exact walk_sub_le_sum_spread x p
  have hcs := (pow_le_pow_left₀ (by linarith) hsum_spread 2).trans
    (sq_sum_le_card_mul_sum_sq (s := EP) (f := spread))
  have hsum_ge_EP : ∑ e ∈ EP, spread e ^ 2 ≤
      ∑ e ∈ EP, (2⁻¹ * ∑ u ∈ e, ∑ v ∈ e, (x u - x v) ^ 2) :=
    Finset.sum_le_sum fun ef hef ↦ by
      have he_ne : ef.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro h0
        have hc2 := HasCardGeTwoEdges.card_ge_two_of_mem_edgeFinset hge (hEP_sub hef)
        rw [h0, Finset.card_empty] at hc2; omega
      simp only [spread]; rw [dite_eq_left he_ne]; exact edge_spread_sq_le_sum_sq_diff x he_ne
  have hnum_ge : (x w₀ ^ 2) / ((diameter H : ℝ) * ((k : ℝ) - 1)) < rayleighNum H x := by
    have hx_diff_gt : x w₀ ^ 2 < (x w₀ - x z) ^ 2 := by
      have h1 : x w₀ < x w₀ - x z := (by linarith); nlinarith
    have hstep1 : x w₀ ^ 2 / (diameter H : ℝ) <
        ∑ e ∈ EP, (2⁻¹ * ∑ u ∈ e, ∑ v ∈ e, (x u - x v) ^ 2) := by
      rw [div_lt_iff₀ hd_pos, mul_comm _ (diameter H : ℝ)]
      calc x w₀ ^ 2 < (#EP : ℝ) * ∑ e ∈ EP, spread e ^ 2 := hx_diff_gt.trans_le hcs
        _ ≤ (diameter H : ℝ) * ∑ e ∈ EP, spread e ^ 2 := mul_le_mul_of_nonneg_right
            (by exact_mod_cast hEP_card_le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        _ ≤ (diameter H : ℝ) * ∑ e ∈ EP, (2⁻¹ * ∑ u ∈ e, ∑ v ∈ e, (x u - x v) ^ 2) :=
            mul_le_mul_of_nonneg_left hsum_ge_EP hd_pos.le
    calc (x w₀ ^ 2) / ((diameter H : ℝ) * ((k : ℝ) - 1))
        = ((k : ℝ) - 1)⁻¹ * (x w₀ ^ 2 / (diameter H : ℝ)) := by field_simp [hd_pos.ne', hk1_pos.ne']
      _ < ((k : ℝ) - 1)⁻¹ * ∑ e ∈ EP, (2⁻¹ * ∑ u ∈ e, ∑ v ∈ e, (x u - x v) ^ 2) :=
          mul_lt_mul_of_pos_left hstep1 (inv_pos.mpr hk1_pos)
      _ ≤ rayleighNum H x := by
          rw [rayleighNum_def, Finset.mul_sum]
          calc ∑ e ∈ EP, ((k : ℝ) - 1)⁻¹ * (2⁻¹ * ∑ u ∈ e, ∑ v ∈ e, (x u - x v) ^ 2)
              = ∑ e ∈ EP, ((#e : ℝ) - 1)⁻¹ * (2⁻¹ * ∑ u ∈ e, ∑ v ∈ e, (x u - x v) ^ 2) :=
                Finset.sum_congr rfl fun e he ↦ by rw [hu.card_eq_of_mem_edgeFinset (hEP_sub he)]
            _ ≤ ∑ e ∈ H.edgeFinset, ((#e : ℝ) - 1)⁻¹ * (2⁻¹ * ∑ u ∈ e, ∑ v ∈ e, (x u - x v) ^ 2) :=
                Finset.sum_le_sum_of_subset_of_nonneg hEP_sub fun e he _ ↦ by
                  have hce : (2 : ℝ) ≤ (#e : ℝ) :=
                    (by exact_mod_cast HasCardGeTwoEdges.card_ge_two_of_mem_edgeFinset hge he)
                  exact mul_nonneg (inv_nonneg.mpr (by linarith)) (mul_nonneg (by positivity)
                    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hden_le : rayleighDen H x ≤ (volume H Finset.univ : ℝ) * x w₀ ^ 2 := by
    rw [rayleighDen_def, volume_def]; push_cast; rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left
      (by rw [← sq_abs (x u)]; exact pow_le_pow_left₀ (abs_nonneg _) (hx_max u) 2)
      (Nat.cast_nonneg _)
  have hxw_sq_pos : 0 < x w₀ ^ 2 := sq_pos_of_ne_zero hxw_pos.ne'
  have hstep_ray : 1 / ((diameter H : ℝ) * ((k : ℝ) - 1) * (volume H Finset.univ : ℝ)) <
      rayleighH H x := by
    calc 1 / ((diameter H : ℝ) * ((k : ℝ) - 1) * (volume H Finset.univ : ℝ))
        = (x w₀ ^ 2 / ((diameter H : ℝ) * ((k : ℝ) - 1))) /
            ((volume H Finset.univ : ℝ) * x w₀ ^ 2) := by
          field_simp [hd_pos.ne', hk1_pos.ne', hvol_pos.ne', hxw_sq_pos.ne']
      _ < rayleighNum H x / ((volume H Finset.univ : ℝ) * x w₀ ^ 2) :=
          div_lt_div_of_pos_right hnum_ge (mul_pos hvol_pos hxw_sq_pos)
      _ ≤ rayleighNum H x / rayleighDen H x := div_le_div_of_nonneg_left
          (HasCardGeTwoEdges.rayleighNum_nonneg hge x)
          (NoIsolated.rayleighDen_pos hno hV hx_ne) hden_le
      _ = rayleighH H x := rfl
  have hfinal_le :
      2 / ((diameter H : ℝ) * (k : ℝ) * ((k : ℝ) - 1) ^ 2 * (volume H Finset.univ : ℝ)) ≤
        1 / ((diameter H : ℝ) * ((k : ℝ) - 1) * (volume H Finset.univ : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hk_le : (2 : ℝ) ≤ (k : ℝ) := (by exact_mod_cast hk)
    have hk_mul : (2 : ℝ) ≤ (k : ℝ) * ((k : ℝ) - 1) := by nlinarith
    calc 2 * ((diameter H : ℝ) * ((k : ℝ) - 1) * (volume H Finset.univ : ℝ))
        ≤ ((k : ℝ) * ((k : ℝ) - 1)) *
            ((diameter H : ℝ) * ((k : ℝ) - 1) * (volume H Finset.univ : ℝ)) :=
          mul_le_mul_of_nonneg_right hk_mul (by positivity)
      _ = 1 * ((diameter H : ℝ) * (k : ℝ) * ((k : ℝ) - 1) ^ 2 * (volume H Finset.univ : ℝ)) := by
          ring
  exact hfinal_le.trans_lt (hstep_ray.trans_eq hray_eq)

end SubOneBounds

end Hypergraph

end Papers.arxiv_2303_13145
