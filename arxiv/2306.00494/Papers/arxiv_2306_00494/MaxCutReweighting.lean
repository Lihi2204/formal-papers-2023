module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moises Ponce, Rebekah Herrman, Phillip C.
   Lotshaw, Sarah Powers, George Siopsis, Travis Humble, James Ostrowski, "Graph decomposition
   techniques for solving combinatorial optimization problems with variational quantum
   algorithms", arXiv:2306.00494 (v1), https://arxiv.org/abs/2306.00494v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2306_00494.Defs

/-!
# MaxCut Cut-Set Reweighting for `|K| ≤ 3`, `|K| = 4` Sharpness, and the `K_{3,3}` Example

Formalizes the weighted MaxCut decomposition and reweighting theory of `arXiv:2306.00494v1`:
1. **Restricted subproblem and decomposition**: `keptCutVal`, `subproblemMaxCut`,
   `restrictedMaxWeightedCutExt`, `weightedCut_eq_keptCutVal_add_induce`,
   `subproblemMaxCut_bitFlipAll`, and `subproblemMaxCut_ofSimpleGraph_singleton_star`.
2. **Unique closed-form MaxCut patch for `|K| ≤ 3`**: `cutPatchVal`, `IsMaxCutPatch`,
   `reweightMatrix3`, `reweightMatrix3_det`, `isUnit_reweightMatrix3`, `fin3PatchWeights`,
   `existsUnique_maxCut_patch_fin3`, and `existsUnique_maxCut_patch_of_card_le_three`.
3. **Reduced graph, exact reweighting, and relaxed LP bounds**: `decompSimpleGraph`,
   `patchMaxCutGraph`, `IsApproxMaxCutPatch`, `reweightedMaxCutGraph`, `reweightedMaxCutOffset`,
   `maxCut_reweighting_of_card_le_three`, and `maxWeightedCut_patchMaxCutGraph_add_le`.
4. **Sharpness at `|K| = 4`**: `starFourExtGraph`, where every nonnegative-error QUBO or MaxCut
   patch satisfies `4 ≤ ∑ s, err s` (`∃ s, 0 < err s`), ruling out exact patches.
5. **Worked `K_{3,3}` example**: `fig3Graph`, `fig4WeightedGraph` (weights `-1 / 2`, offset `3`,
   optimum `6 + 3 = 9`), and witnesses for the necessity of `+ chat` and `V₂`-optimality.

## Source correspondence and errata (`arXiv:2306.00494v1`, `Main.tex`)

- `\label{eq:goal}`, `\label{thm:reweight}` (L448–483);
  `\label{alg:DecompAlg}`, `\label{alg:weight}` (L502–570);
  `\label{subsec:graphdecompexample}`, `\label{fig:exampledecomp}` (L602–757).
- In `Main.tex` (L472), `\label{thm:reweight}` omits `+ \hat{c}` in prose and states an unguarded
  converse from reduced optimality on `G'` to optimality on `G`; see
  `maxWeightedCut_fig4WeightedGraph_ne_fig3WeightedGraph`,
  `fig3SuboptimalLift_reweighted_optimal_and_not_optimal`,
  `isMaxWeightedCutBitstring_reweightedMaxCutGraph_iff`, and
  `isMaxWeightedCutBitstring_iff_reweightedMaxCutGraph_and_subproblem`.
-/

@[expose] public section

namespace Papers.arxiv_2306_00494

open Finset

/-! ### 1. Restricted MaxCut Subproblem, Cut Decomposition, and Bit-Flip Symmetry -/

section Subproblem

variable {V : Type*}

/-- Cut contribution on `↥(V₁ ∪ K)` from pairs having at least one endpoint in `V₁`. -/
noncomputable def keptCutVal [DecidableEq V] (W : WeightedSimpleGraph V) (V₁ K : Finset V)
    (z' : ↥(V₁ ∪ K : Finset V) → Bool) : ℝ :=
  (1 / 2 : ℝ) * ∑ u : ↥(V₁ ∪ K : Finset V), ∑ v : ↥(V₁ ∪ K : Finset V),
    if (u.1 ∈ V₁ ∨ v.1 ∈ V₁) ∧ z' u ≠ z' v then W.weights u.1 v.1 else 0

theorem keptCutVal_def [DecidableEq V] (W : WeightedSimpleGraph V) (V₁ K : Finset V)
    (z' : ↥(V₁ ∪ K : Finset V) → Bool) : keptCutVal W V₁ K z' =
    (1 / 2 : ℝ) * ∑ u : ↥(V₁ ∪ K : Finset V), ∑ v : ↥(V₁ ∪ K : Finset V),
      if (u.1 ∈ V₁ ∨ v.1 ∈ V₁) ∧ z' u ≠ z' v then W.weights u.1 v.1 else 0 := rfl

private lemma sum_subtype_ite [Fintype V] (P : V → Prop) [DecidablePred P]
    [Fintype {x : V // P x}] (g : V → ℝ) :
    (∑ u : {x : V // P x}, g u.1) = ∑ u : V, if P u then g u else 0 := by
  classical
  let emb : {x : V // P x} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  refine (Finset.sum_map Finset.univ emb g).symm.trans ?_
  rw [← Finset.sum_filter]; congr 1; ext v
  simp only [Finset.mem_map, Finset.mem_univ, true_and, emb, Function.Embedding.coeFn_mk,
    Finset.mem_filter]
  exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ u.2, fun hv ↦ ⟨⟨v, hv⟩, rfl⟩⟩

/-- Pointwise decomposition of `weightedCut W z` across a `VertexSeparation`. -/
theorem weightedCut_eq_keptCutVal_add_induce [Fintype V] [DecidableEq V]
    (W : WeightedSimpleGraph V) {V₁ V₂ K : Finset V}
    (hsep : VertexSeparation W.graph V₁ V₂ K) (z : V → Bool) :
    weightedCut W z = keptCutVal W V₁ K (fun u ↦ z u.1) +
      weightedCut (W.induce ↑(V₂ ∪ K : Finset V)) (fun u ↦ z u.1) := by
  rw [weightedCut_eq_half_sum_ne, keptCutVal_def, weightedCut_eq_half_sum_ne, ← mul_add]; congr 1
  have h1 : (∑ u : ↥(V₁ ∪ K : Finset V), ∑ v : ↥(V₁ ∪ K : Finset V),
      if (u.1 ∈ V₁ ∨ v.1 ∈ V₁) ∧ z u.1 ≠ z v.1 then W.weights u.1 v.1 else 0) =
      ∑ u : V, ∑ v : V, if u ∈ V₁ ∪ K ∧ v ∈ V₁ ∪ K ∧ (u ∈ V₁ ∨ v ∈ V₁) then
        (if z u ≠ z v then W.weights u v else 0) else 0 := by
    trans ∑ u : ↥(V₁ ∪ K : Finset V), ∑ v : V, if v ∈ V₁ ∪ K then
        if u.1 ∈ V₁ ∨ v ∈ V₁ then (if z u.1 ≠ z v then W.weights u.1 v else 0) else 0 else 0
    · refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← sum_subtype_ite (· ∈ V₁ ∪ K)
        (fun v ↦ if u.1 ∈ V₁ ∨ v ∈ V₁ then (if z u.1 ≠ z v then W.weights u.1 v else 0) else 0)]
      exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> tauto
    · rw [sum_subtype_ite (· ∈ V₁ ∪ K) (fun u ↦ ∑ v : V, if v ∈ V₁ ∪ K then
        if u ∈ V₁ ∨ v ∈ V₁ then (if z u ≠ z v then W.weights u v else 0) else 0 else 0)]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases hu : u ∈ V₁ ∪ K
      · simp only [hu, ↓reduceIte, true_and]
        exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> tauto
      · simp [hu]
  have h2 : (∑ u : ↑(↑(V₂ ∪ K : Finset V) : Set V), ∑ v : ↑(↑(V₂ ∪ K : Finset V) : Set V),
      if z u.1 ≠ z v.1 then (W.induce ↑(V₂ ∪ K : Finset V)).weights u v else 0) =
      ∑ u : V, ∑ v : V, if u ∈ V₂ ∪ K ∧ v ∈ V₂ ∪ K then
        (if z u ≠ z v then W.weights u v else 0) else 0 := by
    trans ∑ u : ↑(↑(V₂ ∪ K : Finset V) : Set V), ∑ v : V,
        if v ∈ (↑(V₂ ∪ K : Finset V) : Set V) then
          (if z u.1 ≠ z v then W.weights u.1 v else 0) else 0
    · refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← sum_subtype_ite (· ∈ (↑(V₂ ∪ K : Finset V) : Set V))
        (fun v ↦ if z u.1 ≠ z v then W.weights u.1 v else 0)]
      exact Finset.sum_congr rfl fun v _ ↦ by rw [WeightedSimpleGraph.induce_weights]
    · rw [sum_subtype_ite (· ∈ (↑(V₂ ∪ K : Finset V) : Set V))
        (fun u ↦ ∑ v : V, if v ∈ (↑(V₂ ∪ K : Finset V) : Set V) then
          (if z u ≠ z v then W.weights u v else 0) else 0)]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp only [Finset.mem_coe]; by_cases hu : u ∈ V₂ ∪ K <;> simp [hu]
  rw [h1, h2, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hd12 := Finset.disjoint_left.mp hsep.disjoint_V₁_V₂
  have hd1K := Finset.disjoint_left.mp hsep.disjoint_V₁_K
  have hd2K := Finset.disjoint_left.mp hsep.disjoint_V₂_K
  have hn21 : ∀ ⦃x : V⦄, x ∈ V₂ → x ∉ V₁ := fun _ hx h1 ↦ hd12 h1 hx
  have hnK1 : ∀ ⦃x : V⦄, x ∈ K → x ∉ V₁ := fun _ hx h1 ↦ hd1K h1 hx
  rcases hsep.mem_cases u with hu₁ | hu₂ | huK <;> rcases hsep.mem_cases v with hv₁ | hv₂ | hvK
  · simp [Finset.mem_union, hu₁, hv₁, hd12 hu₁, hd1K hu₁]
  · simp [W.eq_zero_of_not_adj (fun h : u = v ↦ hd12 hu₁ (h ▸ hv₂)) (hsep.not_adj hu₁ hv₂),
      Finset.mem_union, hu₁, hv₂, hd12 hu₁, hd1K hu₁, hd2K hv₂, hn21 hv₂]
  · simp [Finset.mem_union, hu₁, hvK, hd12 hu₁, hd1K hu₁]
  · simp [W.eq_zero_of_not_adj (fun h : u = v ↦ hd12 hv₁ (h.symm ▸ hu₂))
      (fun ha ↦ hsep.not_adj hv₁ hu₂ ha.symm),
      Finset.mem_union, hu₂, hv₁, hd12 hv₁, hd1K hv₁, hd2K hu₂, hn21 hu₂]
  · simp [Finset.mem_union, hu₂, hv₂, hn21 hu₂, hn21 hv₂, hd2K hu₂]
  · simp [Finset.mem_union, hu₂, hvK, hn21 hu₂, hnK1 hvK, hd2K hu₂]
  · simp [Finset.mem_union, huK, hv₁, hd12 hv₁, hd1K hv₁]
  · simp [Finset.mem_union, huK, hv₂, hnK1 huK, hn21 hv₂, hd2K hv₂]
  · simp [Finset.mem_union, huK, hvK, hnK1 huK, hnK1 hvK]

private lemma exists_prop_eq_max'_image {α : Type*} {p : α → Prop} [DecidablePred p] [Fintype α]
    (f : α → ℝ) (h : ((Finset.univ.filter p).image f).Nonempty) :
    ∃ x : α, p x ∧ f x = ((Finset.univ.filter p).image f).max' h := by
  obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp (Finset.max'_mem _ h)
  exact ⟨x, (Finset.mem_filter.mp hx).2, heq⟩

/-- Maximum of `weightedCut (W.induce ↑(V₂ ∪ K))` over all bitstrings extending `s : K → Bool`. -/
noncomputable def subproblemMaxCut [DecidableEq V] (W : WeightedSimpleGraph V)
    (V₂ K : Finset V) (s : K → Bool) : ℝ := by
  classical
  exact ((Finset.univ.filter fun z : ↑(↑(V₂ ∪ K : Finset V) : Set V) → Bool ↦
    ∀ k : K, z ⟨k.1, Finset.mem_coe.mpr (Finset.mem_union_right V₂ k.2)⟩ = s k).image
    (weightedCut (W.induce ↑(V₂ ∪ K : Finset V)))).max'
    (Finset.Nonempty.image ⟨fun u ↦ if hu : u.1 ∈ K then s ⟨u.1, hu⟩ else false,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k ↦ by simp only [k.2, ↓reduceDIte]⟩⟩ _)

/-- Every bitstring on `↑(V₂ ∪ K)` extending `s` achieves induced cut at most `subproblemMaxCut`. -/
theorem weightedCut_induce_le_subproblemMaxCut [DecidableEq V] (W : WeightedSimpleGraph V)
    {V₂ K : Finset V} {s : K → Bool} {z : ↑(↑(V₂ ∪ K : Finset V) : Set V) → Bool}
    (hz : ∀ k : K, z ⟨k.1, Finset.mem_coe.mpr (Finset.mem_union_right V₂ k.2)⟩ = s k) :
    weightedCut (W.induce ↑(V₂ ∪ K : Finset V)) z ≤ subproblemMaxCut W V₂ K s := by
  classical
  unfold subproblemMaxCut
  exact Finset.le_max' _ _
    (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩))

/-- Existence of a bitstring extending `s` that attains `subproblemMaxCut`. -/
theorem exists_weightedCut_induce_eq_subproblemMaxCut [DecidableEq V]
    (W : WeightedSimpleGraph V) (V₂ K : Finset V) (s : K → Bool) :
    ∃ z : ↑(↑(V₂ ∪ K : Finset V) : Set V) → Bool,
      (∀ k : K, z ⟨k.1, Finset.mem_coe.mpr (Finset.mem_union_right V₂ k.2)⟩ = s k) ∧
      weightedCut (W.induce ↑(V₂ ∪ K : Finset V)) z = subproblemMaxCut W V₂ K s := by
  unfold subproblemMaxCut; exact exists_prop_eq_max'_image _ _

/-- Upper-bound characterization of `subproblemMaxCut W V₂ K s`. -/
theorem subproblemMaxCut_le_iff [DecidableEq V] (W : WeightedSimpleGraph V)
    (V₂ K : Finset V) (s : K → Bool) {c : ℝ} :
    subproblemMaxCut W V₂ K s ≤ c ↔ ∀ z : ↑(↑(V₂ ∪ K : Finset V) : Set V) → Bool,
      (∀ k : K, z ⟨k.1, Finset.mem_coe.mpr (Finset.mem_union_right V₂ k.2)⟩ = s k) →
        weightedCut (W.induce ↑(V₂ ∪ K : Finset V)) z ≤ c := by
  refine ⟨fun h z hz ↦ (weightedCut_induce_le_subproblemMaxCut W hz).trans h, fun hall ↦ ?_⟩
  obtain ⟨z, hz, heq⟩ := exists_weightedCut_induce_eq_subproblemMaxCut W V₂ K s
  exact heq ▸ hall z hz

/-- Global bit-flip invariance of `subproblemMaxCut W V₂ K`. -/
@[simp]
theorem subproblemMaxCut_bitFlipAll [DecidableEq V] (W : WeightedSimpleGraph V)
    (V₂ K : Finset V) (s : K → Bool) :
    subproblemMaxCut W V₂ K (bitFlipAll s) = subproblemMaxCut W V₂ K s := by
  refine le_antisymm ((subproblemMaxCut_le_iff W V₂ K _).mpr fun z hz ↦ ?_)
    ((subproblemMaxCut_le_iff W V₂ K _).mpr fun z hz ↦ ?_)
  · simpa using weightedCut_induce_le_subproblemMaxCut W (s := s) (z := bitFlipAll z)
      fun k ↦ by simp [hz k]
  · simpa using weightedCut_induce_le_subproblemMaxCut W (s := bitFlipAll s) (z := bitFlipAll z)
      fun k ↦ by simp [hz k]

/-- Maximum of `weightedCut W z` over all full bitstrings agreeing with `z'` on `↥(V₁ ∪ K)`. -/
noncomputable def restrictedMaxWeightedCutExt [Fintype V] [DecidableEq V]
    (W : WeightedSimpleGraph V) (V₁ K : Finset V) (z' : ↥(V₁ ∪ K : Finset V) → Bool) : ℝ := by
  classical
  exact ((Finset.univ.filter fun z : V → Bool ↦
    (fun u : ↥(V₁ ∪ K : Finset V) ↦ z u.1) = z').image (weightedCut W)).max'
    (Finset.Nonempty.image ⟨fun v ↦ if hv : v ∈ V₁ ∪ K then z' ⟨v, hv⟩ else false,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by ext u; simp only [u.2, ↓reduceDIte]⟩⟩ _)

/-- Every extension of `z'` achieves `weightedCut W z ≤ restrictedMaxWeightedCutExt W V₁ K z'`. -/
theorem weightedCut_le_restrictedMaxWeightedCutExt [Fintype V] [DecidableEq V]
    (W : WeightedSimpleGraph V) {V₁ K : Finset V} {z' : ↥(V₁ ∪ K : Finset V) → Bool}
    {z : V → Bool} (hz : (fun u : ↥(V₁ ∪ K : Finset V) ↦ z u.1) = z') :
    weightedCut W z ≤ restrictedMaxWeightedCutExt W V₁ K z' := by
  classical
  unfold restrictedMaxWeightedCutExt
  exact Finset.le_max' _ _
    (Finset.mem_image_of_mem (weightedCut W) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩))

/-- Existence of a full bitstring extending `z'` on `↥(V₁ ∪ K)` attaining the restricted maximum. -/
theorem exists_weightedCut_eq_restrictedMaxWeightedCutExt [Fintype V] [DecidableEq V]
    (W : WeightedSimpleGraph V) (V₁ K : Finset V) (z' : ↥(V₁ ∪ K : Finset V) → Bool) :
    ∃ z : V → Bool, (fun u : ↥(V₁ ∪ K : Finset V) ↦ z u.1) = z' ∧
      weightedCut W z = restrictedMaxWeightedCutExt W V₁ K z' := by
  unfold restrictedMaxWeightedCutExt; exact exists_prop_eq_max'_image _ _

/-- Upper-bound characterization of `restrictedMaxWeightedCutExt`. -/
theorem restrictedMaxWeightedCutExt_le_iff [Fintype V] [DecidableEq V]
    (W : WeightedSimpleGraph V) (V₁ K : Finset V) (z' : ↥(V₁ ∪ K : Finset V) → Bool) {c : ℝ} :
    restrictedMaxWeightedCutExt W V₁ K z' ≤ c ↔
      ∀ z : V → Bool, (fun u : ↥(V₁ ∪ K : Finset V) ↦ z u.1) = z' → weightedCut W z ≤ c := by
  refine ⟨fun h z hz ↦ (weightedCut_le_restrictedMaxWeightedCutExt W hz).trans h, fun hall ↦ ?_⟩
  obtain ⟨z, hz, heq⟩ := exists_weightedCut_eq_restrictedMaxWeightedCutExt W V₁ K z'
  exact heq ▸ hall z hz

/-- `restrictedMaxWeightedCutExt W V₁ K z'` never exceeds `maxWeightedCut W`. -/
theorem restrictedMaxWeightedCutExt_le_maxWeightedCut [Fintype V] [DecidableEq V]
    (W : WeightedSimpleGraph V) (V₁ K : Finset V) (z' : ↥(V₁ ∪ K : Finset V) → Bool) :
    restrictedMaxWeightedCutExt W V₁ K z' ≤ maxWeightedCut W :=
  (restrictedMaxWeightedCutExt_le_iff W V₁ K z').mpr fun z _ ↦ weightedCut_le_maxWeightedCut W z

/-- Under a `VertexSeparation`, `restrictedMaxWeightedCutExt` splits into `keptCutVal` plus
`subproblemMaxCut`. -/
theorem restrictedMaxWeightedCutExt_eq_keptCutVal_add_subproblemMaxCut [Fintype V] [DecidableEq V]
    (W : WeightedSimpleGraph V) {V₁ V₂ K : Finset V}
    (hsep : VertexSeparation W.graph V₁ V₂ K) (z' : ↥(V₁ ∪ K : Finset V) → Bool) :
    restrictedMaxWeightedCutExt W V₁ K z' = keptCutVal W V₁ K z' +
      subproblemMaxCut W V₂ K (fun k ↦ z' ⟨k.1, Finset.mem_union_right V₁ k.2⟩) := by
  let s : K → Bool := fun k ↦ z' ⟨k.1, Finset.mem_union_right V₁ k.2⟩
  change restrictedMaxWeightedCutExt W V₁ K z' = keptCutVal W V₁ K z' + subproblemMaxCut W V₂ K s
  refine le_antisymm ((restrictedMaxWeightedCutExt_le_iff W V₁ K z').mpr fun z hz ↦ ?_) ?_
  · rw [weightedCut_eq_keptCutVal_add_induce W hsep z, hz]
    exact add_le_add_right (weightedCut_induce_le_subproblemMaxCut W
      fun k ↦ congr_fun hz ⟨k.1, Finset.mem_union_right V₁ k.2⟩) _
  · obtain ⟨z₂, hz₂, heq₂⟩ := exists_weightedCut_induce_eq_subproblemMaxCut W V₂ K s
    let z : V → Bool := fun v ↦
      if hv1 : v ∈ V₁ ∪ K then z' ⟨v, hv1⟩
      else if hv2 : v ∈ (↑(V₂ ∪ K : Finset V) : Set V) then z₂ ⟨v, hv2⟩ else false
    have hz1 : (fun u : ↥(V₁ ∪ K : Finset V) ↦ z u.1) = z' := by
      ext u; simp only [z, u.2, ↓reduceDIte]
    have hz2_eq : (fun u : ↑(↑(V₂ ∪ K : Finset V) : Set V) ↦ z u.1) = z₂ := by
      ext u; dsimp only [z]
      by_cases hv1 : u.1 ∈ V₁ ∪ K
      · simp only [hv1, ↓reduceDIte]
        rcases Finset.mem_union.mp hv1 with huV₁ | huK
        · rcases Finset.mem_union.mp (Finset.mem_coe.mp u.2) with huV₂ | huK'
          · exact (Finset.disjoint_left.mp hsep.disjoint_V₁_V₂ huV₁ huV₂).elim
          · exact (Finset.disjoint_left.mp hsep.disjoint_V₁_K huV₁ huK').elim
        · exact (hz₂ ⟨u.1, huK⟩).symm
      · simp only [hv1, ↓reduceDIte, u.2]
    have hle := weightedCut_le_restrictedMaxWeightedCutExt W hz1
    have hdec := weightedCut_eq_keptCutVal_add_induce W hsep z
    rw [hz1, hz2_eq, heq₂] at hdec; linarith

/-- Closed-form `subproblemMaxCut` for a single removed vertex `{v₀}` adjacent to every vertex of an
independent cut set `K` in an unweighted simple graph. -/
theorem subproblemMaxCut_ofSimpleGraph_singleton_star [DecidableEq V]
    (G : SimpleGraph V) {v₀ : V} {K : Finset V} (hv₀ : v₀ ∉ K) (hstar : ∀ k ∈ K, G.Adj v₀ k)
    (hindep : ∀ k₁ ∈ K, ∀ k₂ ∈ K, ¬ G.Adj k₁ k₂) (s : K → Bool) :
    subproblemMaxCut (WeightedSimpleGraph.ofSimpleGraph G) {v₀} K s =
      max ((Finset.univ.filter fun k : K ↦ s k = true).card : ℝ)
        ((K.card : ℝ) - ((Finset.univ.filter fun k : K ↦ s k = true).card : ℝ)) := by
  let m : ℕ := (Finset.univ.filter fun k : K ↦ s k = true).card
  change subproblemMaxCut (WeightedSimpleGraph.ofSimpleGraph G) {v₀} K s =
    max (m : ℝ) ((K.card : ℝ) - (m : ℝ))
  classical
  let W := WeightedSimpleGraph.ofSimpleGraph G
  let S : Set V := ↑({v₀} ∪ K : Finset V)
  let u₀ : ↑S := ⟨v₀, Finset.mem_coe.mpr (Finset.mem_union_left K (Finset.mem_singleton_self v₀))⟩
  have hval : ∀ z : ↑S → Bool,
      (∀ k : K, z ⟨k.1, Finset.mem_coe.mpr (Finset.mem_union_right {v₀} k.2)⟩ = s k) →
      weightedCut (W.induce S) z = if z u₀ = false then (m : ℝ) else (K.card : ℝ) - (m : ℝ) := by
    intro z hzK; rw [weightedCut_eq_half_sum_ne]
    have hleaf : ∀ u v : ↑S, u = u₀ → ∀ hv : v.1 ∈ K,
        (if z u ≠ z v then (W.induce S).weights u v else 0) =
          if s ⟨v.1, hv⟩ ≠ z u₀ then 1 else 0 := by
      intro u v hu hv; subst hu
      have hadj : G.Adj u₀.1 v.1 := hstar v.1 hv
      have hzv : z v = s ⟨v.1, hv⟩ := hzK ⟨v.1, hv⟩
      rw [WeightedSimpleGraph.induce_weights, WeightedSimpleGraph.ofSimpleGraph_weights, hzv]
      simp only [hadj, ↓reduceIte]; exact if_congr ne_comm rfl rfl
    have hne_u₀ : ∀ {w : ↑S}, w.1 ∈ K → w ≠ u₀ := fun {w} hw h ↦
      hv₀ ((show w.1 = v₀ from congrArg Subtype.val h) ▸ hw)
    have hterm : ∀ u v : ↑S,
        (if z u ≠ z v then (W.induce S).weights u v else 0) =
          (if u = u₀ ∧ ∃ hv : v.1 ∈ K, s ⟨v.1, hv⟩ ≠ z u₀ then 1 else 0) +
            (if v = u₀ ∧ ∃ hu : u.1 ∈ K, s ⟨u.1, hu⟩ ≠ z u₀ then 1 else 0) := by
      intro u v
      rcases Finset.mem_union.mp (Finset.mem_coe.mp u.2) with hu0 | huK <;>
        rcases Finset.mem_union.mp (Finset.mem_coe.mp v.2) with hv0 | hvK
      · have hu_eq : u = u₀ := Subtype.ext (Finset.mem_singleton.mp hu0)
        have hv_eq : v = u₀ := Subtype.ext (Finset.mem_singleton.mp hv0)
        rw [hu_eq, hv_eq]; have hnotK : u₀.1 ∉ K := hv₀; simp [hnotK]
      · have hu_eq : u = u₀ := Subtype.ext (Finset.mem_singleton.mp hu0)
        rw [hleaf u v hu_eq hvK]
        simp only [hu_eq, true_and, hne_u₀ hvK, false_and, ↓reduceIte, add_zero]
        by_cases hne : s ⟨v.1, hvK⟩ ≠ z u₀ <;> simp [hne, hvK]
      · have hv_eq : v = u₀ := Subtype.ext (Finset.mem_singleton.mp hv0)
        have hsym : (if z u ≠ z v then (W.induce S).weights u v else 0) =
            (if z v ≠ z u then (W.induce S).weights v u else 0) := by
          rw [(W.induce S).weights_symm u v]; exact if_congr ne_comm rfl rfl
        rw [hsym, hleaf v u hv_eq huK]
        simp only [hv_eq, hne_u₀ huK, false_and, ↓reduceIte, zero_add, true_and]
        by_cases hne : s ⟨u.1, huK⟩ ≠ z u₀ <;> simp [hne, huK]
      · rw [WeightedSimpleGraph.induce_weights, WeightedSimpleGraph.ofSimpleGraph_weights]
        simp [hindep u.1 huK v.1 hvK, hne_u₀ huK, hne_u₀ hvK]
    rw [Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ hterm u v]
    simp_rw [Finset.sum_add_distrib]
    have hsum1 : (∑ u : ↑S, ∑ v : ↑S,
        if u = u₀ ∧ ∃ hv : v.1 ∈ K, s ⟨v.1, hv⟩ ≠ z u₀ then (1 : ℝ) else 0) =
        ∑ k : K, if s k ≠ z u₀ then (1 : ℝ) else 0 := by
      rw [Finset.sum_eq_single u₀ (fun u _ hu ↦ by simp [hu]) (by simp)]; simp only [true_and]
      let emb : K ↪ ↑S := ⟨fun k ↦ ⟨k.1, Finset.mem_coe.mpr (Finset.mem_union_right {v₀} k.2)⟩,
        fun a b h ↦ Subtype.ext (Subtype.mk.inj h)⟩
      trans ∑ v ∈ Finset.univ.map emb, if ∃ hv : v.1 ∈ K, s ⟨v.1, hv⟩ ≠ z u₀ then (1 : ℝ) else 0
      · symm; refine Finset.sum_subset (Finset.subset_univ _) fun v _ hvnot ↦ ?_
        have hvk : v.1 ∉ K := fun h ↦
          hvnot (Finset.mem_map.mpr ⟨⟨v.1, h⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
        simp [hvk]
      · rw [Finset.sum_map]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hiff : (∃ hv : (emb k).1 ∈ K, s ⟨(emb k).1, hv⟩ ≠ z u₀) ↔ s k ≠ z u₀ :=
          ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨k.2, h⟩⟩
        simp [hiff]
    have hsum2 : (∑ u : ↑S, ∑ v : ↑S,
        if v = u₀ ∧ ∃ hu : u.1 ∈ K, s ⟨u.1, hu⟩ ≠ z u₀ then (1 : ℝ) else 0) =
        ∑ k : K, if s k ≠ z u₀ then (1 : ℝ) else 0 := by rw [Finset.sum_comm]; exact hsum1
    rw [hsum1, hsum2]
    have hm_sum : (m : ℝ) = ∑ k : K, if s k = true then (1 : ℝ) else 0 := by
      simp only [m, ← Finset.sum_boole]
    cases hzu₀ : z u₀
    · simp only [↓reduceIte]
      have hcard : (∑ k : K, if s k ≠ false then (1 : ℝ) else 0) = (m : ℝ) := by
        rw [hm_sum]; exact Finset.sum_congr rfl fun k _ ↦ by cases s k <;> simp
      linarith
    · simp only [Bool.true_eq_false, ↓reduceIte]
      have hpart : (∑ k : K, if s k ≠ true then (1 : ℝ) else 0) + (m : ℝ) = (K.card : ℝ) := by
        rw [hm_sum, ← Finset.sum_add_distrib]; trans ∑ _k : K, (1 : ℝ)
        · exact Finset.sum_congr rfl fun k _ ↦ by cases s k <;> simp
        · simp
      linarith
  let zB (b : Bool) : ↑S → Bool := fun u ↦ if hu : u.1 ∈ K then s ⟨u.1, hu⟩ else b
  have hzB : ∀ b, ∀ k : K, zB b ⟨k.1, Finset.mem_coe.mpr (Finset.mem_union_right {v₀} k.2)⟩ =
      s k := fun b k ↦ by simp only [zB, k.2, ↓reduceDIte]
  have hu₀B : ∀ b, zB b u₀ = b := fun b ↦ by simp only [zB, show u₀.1 ∉ K from hv₀, ↓reduceDIte]
  refine le_antisymm ((subproblemMaxCut_le_iff W {v₀} K s).mpr fun z hz ↦ ?_) (max_le ?_ ?_)
  · rw [hval z hz]; split_ifs <;> [exact le_max_left _ _; exact le_max_right _ _]
  · have h := weightedCut_induce_le_subproblemMaxCut W (hzB false)
    rw [hval (zB false) (hzB false), hu₀B false] at h; simpa using h
  · have h := weightedCut_induce_le_subproblemMaxCut W (hzB true)
    rw [hval (zB true) (hzB true), hu₀B true] at h; simpa using h

end Subproblem

/-! ### 2. Invertibility and Unique Solution of the MaxCut Patch System for `|K| ≤ 3` -/

section LinearSystem

/-- Weighted cut value on `ι` induced by a patch weight matrix `what : Matrix ι ι ℝ`. -/
noncomputable def cutPatchVal {ι : Type*} [Fintype ι] (what : Matrix ι ι ℝ) (s : ι → Bool) : ℝ :=
  by classical exact (1 / 2 : ℝ) * ∑ u : ι, ∑ v : ι, if u ≠ v ∧ s u ≠ s v then what u v else 0

theorem cutPatchVal_def {ι : Type*} [Fintype ι] [DecidableEq ι] (what : Matrix ι ι ℝ)
    (s : ι → Bool) : cutPatchVal what s =
    (1 / 2 : ℝ) * ∑ u : ι, ∑ v : ι, if u ≠ v ∧ s u ≠ s v then what u v else 0 := by
  unfold cutPatchVal; congr 1
  exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> rfl

@[simp]
theorem cutPatchVal_const {ι : Type*} [Fintype ι] (what : Matrix ι ι ℝ) (b : Bool) :
    cutPatchVal what (fun _ ↦ b) = 0 := by
  classical
  rw [cutPatchVal_def]; simp

@[simp]
theorem cutPatchVal_bitFlipAll {ι : Type*} [Fintype ι] (what : Matrix ι ι ℝ) (s : ι → Bool) :
    cutPatchVal what (bitFlipAll s) = cutPatchVal what s := by
  classical
  rw [cutPatchVal_def, cutPatchVal_def]; congr 1
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [bitFlipAll_apply]
  exact if_congr (and_congr_right fun _ ↦ by cases s u <;> cases s v <;> decide) rfl rfl

/-- Reindexing invariance of `cutPatchVal` along a bijection `e : ι₁ ≃ ι₂`. -/
theorem cutPatchVal_submatrix_equiv {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (e : ι₁ ≃ ι₂) (what : Matrix ι₂ ι₂ ℝ) (s : ι₂ → Bool) :
    cutPatchVal (what.submatrix e e) (s ∘ e) = cutPatchVal what s := by
  classical
  rw [cutPatchVal_def, cutPatchVal_def]; congr 1
  refine e.sum_comp (fun u ↦ ∑ v : ι₂, if u ≠ v ∧ s u ≠ s v then what u v else 0) ▸ ?_
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  refine e.sum_comp (fun v ↦ if e u ≠ v ∧ s (e u) ≠ s v then what (e u) v else 0) ▸ ?_
  exact Finset.sum_congr rfl fun v _ ↦ by simp [Matrix.submatrix_apply, e.injective.ne_iff]

/-- Symmetric zero-diagonal MaxCut patch `(what, chat)` representing `f : (ι → Bool) → ℝ`. -/
def IsMaxCutPatch {ι : Type*} [Fintype ι] (f : (ι → Bool) → ℝ)
    (what : Matrix ι ι ℝ) (chat : ℝ) : Prop :=
  what.IsSymm ∧ (∀ i : ι, what i i = 0) ∧ ∀ s : ι → Bool, cutPatchVal what s + chat = f s

theorem isMaxCutPatch_def {ι : Type*} [Fintype ι] (f : (ι → Bool) → ℝ)
    (what : Matrix ι ι ℝ) (chat : ℝ) : IsMaxCutPatch f what chat ↔ what.IsSymm ∧
    (∀ i : ι, what i i = 0) ∧ ∀ s : ι → Bool, cutPatchVal what s + chat = f s := Iff.rfl

/-- `3 × 3` cut-incidence matrix with zeros on the diagonal and ones off the diagonal. -/
def reweightMatrix3 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1

theorem reweightMatrix3_apply (i j : Fin 3) : reweightMatrix3 i j = if i = j then 0 else 1 := rfl

/-- The `3 × 3` MaxCut reweighting matrix has determinant `2`. -/
theorem reweightMatrix3_det : reweightMatrix3.det = 2 := by
  rw [Matrix.det_fin_three]; norm_num [reweightMatrix3_apply]

/-- Non-vanishing of `reweightMatrix3.det`. -/
theorem reweightMatrix3_det_ne_zero : reweightMatrix3.det ≠ 0 := by
  rw [reweightMatrix3_det]; norm_num

/-- Invertibility of `reweightMatrix3` in `Matrix (Fin 3) (Fin 3) ℝ`. -/
theorem isUnit_reweightMatrix3 : IsUnit reweightMatrix3 :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr reweightMatrix3_det_ne_zero)

/-- Closed-form symmetric zero-diagonal `3 × 3` MaxCut patch matrix for `f : (Fin 3 → Bool) → ℝ`. -/
noncomputable def fin3PatchWeights (f : (Fin 3 → Bool) → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let c := f ![false, false, false]
  let w01 := (f ![false, true, false] + f ![true, false, false] - f ![false, false, true] - c) / 2
  let w02 := (f ![false, false, true] + f ![true, false, false] - f ![false, true, false] - c) / 2
  let w12 := (f ![false, false, true] + f ![false, true, false] - f ![true, false, false] - c) / 2
  Matrix.of fun
    | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ => w01
    | ⟨0, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨0, _⟩ => w02
    | ⟨1, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨1, _⟩ => w12
    | _, _ => 0

/-- Explicit formula for entry `(0, 1)` of `fin3PatchWeights f`. -/
theorem fin3PatchWeights_zero_one (f : (Fin 3 → Bool) → ℝ) : fin3PatchWeights f 0 1 =
    (f ![false, true, false] + f ![true, false, false] -
      f ![false, false, true] - f ![false, false, false]) / 2 := rfl

/-- Explicit formula for entry `(0, 2)` of `fin3PatchWeights f`. -/
theorem fin3PatchWeights_zero_two (f : (Fin 3 → Bool) → ℝ) : fin3PatchWeights f 0 2 =
    (f ![false, false, true] + f ![true, false, false] -
      f ![false, true, false] - f ![false, false, false]) / 2 := rfl

/-- Explicit formula for entry `(1, 2)` of `fin3PatchWeights f`. -/
theorem fin3PatchWeights_one_two (f : (Fin 3 → Bool) → ℝ) : fin3PatchWeights f 1 2 =
    (f ![false, false, true] + f ![false, true, false] -
      f ![true, false, false] - f ![false, false, false]) / 2 := rfl

private lemma cutPatchVal_fin3_eq {what : Matrix (Fin 3) (Fin 3) ℝ} (hsymm : what.IsSymm)
    (s : Fin 3 → Bool) :
    cutPatchVal what s = (if s 0 ≠ s 1 then what 0 1 else 0) +
      (if s 0 ≠ s 2 then what 0 2 else 0) + (if s 1 ≠ s 2 then what 1 2 else 0) := by
  rw [cutPatchVal_def]; simp only [Fin.sum_univ_three]
  have h10 := hsymm.apply 0 1; have h20 := hsymm.apply 0 2; have h21 := hsymm.apply 1 2
  cases s 0 <;> cases s 1 <;> cases s 2 <;> simp [h10, h20, h21] <;> ring

/-- Linear system `reweightMatrix3.mulVec ![what 0 1, what 0 2, what 1 2]` for any `Fin 3` patch. -/
theorem reweightMatrix3_mulVec_of_isMaxCutPatch {f : (Fin 3 → Bool) → ℝ}
    {what : Matrix (Fin 3) (Fin 3) ℝ} {chat : ℝ} (h : IsMaxCutPatch f what chat) :
    reweightMatrix3.mulVec ![what 0 1, what 0 2, what 1 2] =
      ![f ![false, false, true] - chat, f ![false, true, false] - chat,
        f ![true, false, false] - chat] := by
  obtain ⟨hsymm, _, hall⟩ := h
  have h001 := hall ![false, false, true]; have h010 := hall ![false, true, false]
  have h100 := hall ![true, false, false]
  rw [cutPatchVal_fin3_eq hsymm] at h001 h010 h100
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at h001 h010 h100
  norm_num at h001 h010 h100
  ext i; dsimp only [Matrix.mulVec, dotProduct]; rw [Fin.sum_univ_three]
  fin_cases i <;> (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, reweightMatrix3_apply]; norm_num; linarith)

/-- `(fin3PatchWeights f, f ![false, false, false])` is a valid MaxCut patch for every
bit-flip-symmetric `f : (Fin 3 → Bool) → ℝ`. -/
theorem isMaxCutPatch_fin3PatchWeights {f : (Fin 3 → Bool) → ℝ}
    (hf : ∀ s, f (bitFlipAll s) = f s) :
    IsMaxCutPatch f (fin3PatchWeights f) (f ![false, false, false]) := by
  have hsymm : (fin3PatchWeights f).IsSymm :=
    Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  have hdiag : ∀ i : Fin 3, fin3PatchWeights f i i = 0 := fun i ↦ by fin_cases i <;> rfl
  have hfalse : ∀ b1 b2 : Bool,
      cutPatchVal (fin3PatchWeights f) ![false, b1, b2] + f ![false, false, false] =
        f ![false, b1, b2] := fun b1 b2 ↦ by
    cases b1 <;> cases b2
    · rw [show (![false, false, false] : Fin 3 → Bool) = fun _ ↦ false by
          ext i; fin_cases i <;> rfl, cutPatchVal_const, zero_add]
    · rw [cutPatchVal_fin3_eq hsymm]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, fin3PatchWeights_zero_two, fin3PatchWeights_one_two]; norm_num; ring
    · rw [cutPatchVal_fin3_eq hsymm]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, fin3PatchWeights_zero_one, fin3PatchWeights_one_two]; norm_num; ring
    · rw [show (![false, true, true] : Fin 3 → Bool) = bitFlipAll ![true, false, false] by
          ext i; fin_cases i <;> rfl, cutPatchVal_bitFlipAll, hf, cutPatchVal_fin3_eq hsymm]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        fin3PatchWeights_zero_one, fin3PatchWeights_zero_two]; norm_num; ring
  refine ⟨hsymm, hdiag, fun s ↦ ?_⟩
  cases hs0 : s 0
  · rw [show s = ![false, s 1, s 2] by ext i; fin_cases i <;> simp [hs0], hfalse]
  · have hs : bitFlipAll s = ![false, !(s 1), !(s 2)] := by ext i; fin_cases i <;> simp [hs0]
    have h1 := hfalse (!(s 1)) (!(s 2)); rwa [← hs, cutPatchVal_bitFlipAll, hf] at h1

/-- Unique solvability of the MaxCut patch system on `Fin 3` for bit-flip-symmetric `f`. -/
theorem existsUnique_maxCut_patch_fin3 {f : (Fin 3 → Bool) → ℝ}
    (hf : ∀ s, f (bitFlipAll s) = f s) :
    ∃! p : Matrix (Fin 3) (Fin 3) ℝ × ℝ, IsMaxCutPatch f p.1 p.2 := by
  refine ⟨(fin3PatchWeights f, f ![false, false, false]), isMaxCutPatch_fin3PatchWeights hf, ?_⟩
  rintro ⟨what, chat⟩ ⟨hsymm, hdiag, hall⟩
  have h000 := hall ![false, false, false]
  have hc0 : (![false, false, false] : Fin 3 → Bool) = fun _ ↦ false := by
    ext i; fin_cases i <;> rfl
  rw [hc0, cutPatchVal_const, zero_add, ← hc0] at h000
  have h001 := hall ![false, false, true]; have h010 := hall ![false, true, false]
  have h100 := hall ![true, false, false]
  rw [cutPatchVal_fin3_eq hsymm] at h001 h010 h100
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at h001 h010 h100
  norm_num at h001 h010 h100
  have hw01 : what 0 1 = fin3PatchWeights f 0 1 := by rw [fin3PatchWeights_zero_one]; linarith
  have hw02 : what 0 2 = fin3PatchWeights f 0 2 := by rw [fin3PatchWeights_zero_two]; linarith
  have hw12 : what 1 2 = fin3PatchWeights f 1 2 := by rw [fin3PatchWeights_one_two]; linarith
  refine Prod.ext (Matrix.ext fun i j ↦ ?_) h000
  fin_cases i <;> fin_cases j
  exacts [hdiag 0, hw01, hw02, (hsymm.apply 0 1).trans hw01, hdiag 1, hw12,
    (hsymm.apply 0 2).trans hw02, (hsymm.apply 1 2).trans hw12, hdiag 2]

private lemma existsUnique_maxCut_patch_fin0 (f : (Fin 0 → Bool) → ℝ) :
    ∃! p : Matrix (Fin 0) (Fin 0) ℝ × ℝ, IsMaxCutPatch f p.1 p.2 := by
  refine ⟨(0, f Fin.elim0), ⟨Matrix.isSymm_zero, fun i ↦ i.elim0, fun s ↦ ?_⟩, ?_⟩
  · rw [Subsingleton.elim s Fin.elim0, cutPatchVal_def]; simp
  · rintro ⟨what, chat⟩ ⟨_, _, hall⟩
    have h0 := hall Fin.elim0; rw [cutPatchVal_def] at h0
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, zero_add] at h0
    exact Prod.ext (Matrix.ext fun i ↦ i.elim0) h0

private lemma existsUnique_maxCut_patch_fin1 {f : (Fin 1 → Bool) → ℝ}
    (hf : ∀ s, f (bitFlipAll s) = f s) :
    ∃! p : Matrix (Fin 1) (Fin 1) ℝ × ℝ, IsMaxCutPatch f p.1 p.2 := by
  refine ⟨(0, f (fun _ ↦ false)), ⟨Matrix.isSymm_zero, fun _ ↦ rfl, fun s ↦ ?_⟩, ?_⟩
  · cases hs : s 0
    · rw [show s = fun _ ↦ false by ext i; fin_cases i; exact hs, cutPatchVal_const, zero_add]
    · rw [show s = bitFlipAll (fun _ ↦ false) by ext i; fin_cases i; simp [hs],
        cutPatchVal_bitFlipAll, cutPatchVal_const, zero_add, hf]
  · rintro ⟨what, chat⟩ ⟨_, hdiag, hall⟩
    have h0 := hall (fun _ ↦ false); rw [cutPatchVal_const, zero_add] at h0
    exact Prod.ext (Matrix.ext fun i j ↦ by fin_cases i; fin_cases j; exact hdiag 0) h0

private lemma existsUnique_maxCut_patch_fin2 {f : (Fin 2 → Bool) → ℝ}
    (hf : ∀ s, f (bitFlipAll s) = f s) :
    ∃! p : Matrix (Fin 2) (Fin 2) ℝ × ℝ, IsMaxCutPatch f p.1 p.2 := by
  let c := f ![false, false]; let w01 := f ![false, true] - c
  let W2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else w01
  have hcut2 : ∀ {M : Matrix (Fin 2) (Fin 2) ℝ}, M.IsSymm → ∀ s : Fin 2 → Bool,
      cutPatchVal M s = if s 0 ≠ s 1 then M 0 1 else 0 := fun hM s ↦ by
    rw [cutPatchVal_def, Fin.sum_univ_two]; simp only [Fin.sum_univ_two]
    cases s 0 <;> cases s 1 <;> simp [hM.apply 0 1] <;> ring
  have hW2symm : W2.IsSymm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  refine ⟨(W2, c), ⟨hW2symm, fun i ↦ by fin_cases i <;> rfl, fun s ↦ ?_⟩, ?_⟩
  · cases hs0 : s 0 <;> cases hs1 : s 1
    · rw [show s = ![false, false] by ext i; fin_cases i <;> simp [hs0, hs1], hcut2 hW2symm]
      simp [c]
    · rw [show s = ![false, true] by ext i; fin_cases i <;> simp [hs0, hs1], hcut2 hW2symm]
      simp [W2, w01, c]
    · rw [show s = bitFlipAll ![false, true] by ext i; fin_cases i <;> simp [hs0, hs1],
        cutPatchVal_bitFlipAll, hf, hcut2 hW2symm]; simp [W2, w01, c]
    · rw [show s = bitFlipAll ![false, false] by ext i; fin_cases i <;> simp [hs0, hs1],
        cutPatchVal_bitFlipAll, hf, hcut2 hW2symm]; simp [c]
  · rintro ⟨what, chat⟩ ⟨hsymm, hdiag, hall⟩
    have h00 := hall ![false, false]; have h01 := hall ![false, true]
    rw [hcut2 hsymm] at h00 h01
    simp only [ne_eq, Matrix.cons_val_zero, Matrix.cons_val_one, not_true_eq_false,
      Bool.false_eq_true, not_false_eq_true, ↓reduceIte, zero_add] at h00 h01
    have hw : what 0 1 = w01 := by dsimp [w01, c]; linarith
    refine Prod.ext (Matrix.ext fun i j ↦ ?_) h00
    fin_cases i <;> fin_cases j
    exacts [hdiag 0, hw, (hsymm.apply 0 1).trans hw, hdiag 1]

private lemma existsUnique_isMaxCutPatch_of_equiv {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (e : ι₁ ≃ ι₂) {f : (ι₁ → Bool) → ℝ}
    (hex : ∃! q : Matrix ι₂ ι₂ ℝ × ℝ, IsMaxCutPatch (fun s₂ ↦ f (s₂ ∘ e)) q.1 q.2) :
    ∃! p : Matrix ι₁ ι₁ ℝ × ℝ, IsMaxCutPatch f p.1 p.2 := by
  have hiff : ∀ (W2 : Matrix ι₂ ι₂ ℝ) (c : ℝ),
      IsMaxCutPatch f (W2.submatrix e e) c ↔ IsMaxCutPatch (fun s₂ ↦ f (s₂ ∘ e)) W2 c := fun W2 c ↦
    ⟨fun ⟨hs, hd, hall⟩ ↦ ⟨Matrix.IsSymm.ext fun i j ↦ by
        simpa [Matrix.submatrix_apply] using hs.apply (e.symm i) (e.symm j),
      fun i ↦ by simpa [Matrix.submatrix_apply] using hd (e.symm i),
      fun s₂ ↦ by rw [← cutPatchVal_submatrix_equiv e W2 s₂, hall]⟩,
     fun ⟨hs, hd, hall⟩ ↦ ⟨hs.submatrix e, fun i ↦ by simp [Matrix.submatrix_apply, hd (e i)],
      fun s₁ ↦ by
        have hs₁ : s₁ = (s₁ ∘ e.symm) ∘ e := by ext x; simp
        rw [hs₁, cutPatchVal_submatrix_equiv e W2 (s₁ ∘ e.symm), hall]⟩⟩
  obtain ⟨⟨W0, c0⟩, hW0, huniq⟩ := hex
  refine ⟨(W0.submatrix e e, c0), (hiff W0 c0).mpr hW0, fun ⟨W1, c1⟩ hW1 ↦ ?_⟩
  have hsub : W1 = (W1.submatrix e.symm e.symm).submatrix e e := by
    ext i j; simp [Matrix.submatrix_apply]
  have hW1' : IsMaxCutPatch (fun s₂ ↦ f (s₂ ∘ e)) (W1.submatrix e.symm e.symm) c1 := by
    rw [← hiff, ← hsub]; exact hW1
  obtain ⟨hW_eq, hc_eq⟩ := Prod.mk.inj (huniq (W1.submatrix e.symm e.symm, c1) hW1')
  exact Prod.ext (hsub.trans (congrArg (fun M ↦ M.submatrix e e) hW_eq)) hc_eq

/-- Unique solvability of the MaxCut patch system on any finite type of cardinality `≤ 3`. -/
theorem existsUnique_maxCut_patch_of_fintype_card_le_three {ι : Type*} [Fintype ι]
    (hι : Fintype.card ι ≤ 3) {f : (ι → Bool) → ℝ} (hf : ∀ s, f (bitFlipAll s) = f s) :
    ∃! p : Matrix ι ι ℝ × ℝ, IsMaxCutPatch f p.1 p.2 := by
  rcases Nat.lt_or_eq_of_le hι with hlt3 | h3
  · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt3) with hlt2 | h2
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt2) with hlt1 | h1
      · exact existsUnique_isMaxCutPatch_of_equiv
          (Fintype.equivFinOfCardEq (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hlt1)))
          (existsUnique_maxCut_patch_fin0 _)
      · exact existsUnique_isMaxCutPatch_of_equiv (Fintype.equivFinOfCardEq h1)
          (existsUnique_maxCut_patch_fin1 fun s ↦ hf (s ∘ _))
    · exact existsUnique_isMaxCutPatch_of_equiv (Fintype.equivFinOfCardEq h2)
         (existsUnique_maxCut_patch_fin2 fun s ↦ hf (s ∘ _))
  · exact existsUnique_isMaxCutPatch_of_equiv (Fintype.equivFinOfCardEq h3)
      (existsUnique_maxCut_patch_fin3 fun s ↦ hf (s ∘ _))

/-- Existence and uniqueness of a symmetric zero-diagonal MaxCut patch `(what, chat)` for every
finite cut set `K : Finset V` with `K.card ≤ 3` and bit-flip-symmetric `f : (K → Bool) → ℝ`. -/
theorem existsUnique_maxCut_patch_of_card_le_three {V : Type*} {K : Finset V}
    (hK : K.card ≤ 3) {f : (K → Bool) → ℝ} (hf : ∀ s, f (bitFlipAll s) = f s) :
    ∃! p : Matrix K K ℝ × ℝ, IsMaxCutPatch f p.1 p.2 :=
  existsUnique_maxCut_patch_of_fintype_card_le_three (by simpa [Fintype.card_coe] using hK) hf

end LinearSystem

/-! ### 3. Reduced Graph Construction, Exact Reweighting for `|K| ≤ 3`, and Relaxed Bounds -/

section Reweighting

variable {V : Type*}

/-- Clique-completed reduced simple graph on `↥(V₁ ∪ K)` joining all distinct pairs in `K`. -/
def decompSimpleGraph [DecidableEq V] (G : SimpleGraph V) (V₁ K : Finset V) :
    SimpleGraph ↥(V₁ ∪ K : Finset V) where
  Adj u v := u ≠ v ∧ (G.Adj u.1 v.1 ∨ (u.1 ∈ K ∧ v.1 ∈ K))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦
    ⟨hne.symm, h.elim (fun ha ↦ Or.inl ha.symm) (fun ⟨hu, hv⟩ ↦ Or.inr ⟨hv, hu⟩)⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

@[simp]
theorem decompSimpleGraph_adj [DecidableEq V] (G : SimpleGraph V) (V₁ K : Finset V)
    (u v : ↥(V₁ ∪ K : Finset V)) :
    (decompSimpleGraph G V₁ K).Adj u v ↔ u ≠ v ∧ (G.Adj u.1 v.1 ∨ (u.1 ∈ K ∧ v.1 ∈ K)) := Iff.rfl

/-- Computable decidability of adjacency in `decompSimpleGraph G V₁ K`. -/
instance instDecidableRelDecompSimpleGraphAdj [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (V₁ K : Finset V) : DecidableRel (decompSimpleGraph G V₁ K).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ (G.Adj u.1 v.1 ∨ (u.1 ∈ K ∧ v.1 ∈ K))))

/-- Reduced weighted MaxCut graph on `↥(V₁ ∪ K)` keeping `V₁`-incident edge weights of `W`,
zeroing diagonal vertex weights, and installing a symmetric patch `what` on `K × K`. -/
noncomputable def patchMaxCutGraph [DecidableEq V] (W : WeightedSimpleGraph V)
    (V₁ K : Finset V) (what : Matrix K K ℝ) (hsymm : what.IsSymm) :
    WeightedSimpleGraph ↥(V₁ ∪ K : Finset V) where
  graph := decompSimpleGraph W.graph V₁ K
  weights := Matrix.of fun u v ↦
    if u = v then 0
    else if hu : u.1 ∈ K then
      if hv : v.1 ∈ K then what ⟨u.1, hu⟩ ⟨v.1, hv⟩ else W.weights u.1 v.1
    else W.weights u.1 v.1
  isSymm := Matrix.IsSymm.ext fun u v ↦ by
    dsimp only [Matrix.of_apply]
    by_cases huv : u = v
    · subst huv; rfl
    · simp only [huv, Ne.symm huv, ↓reduceIte]
      by_cases hu : u.1 ∈ K <;> by_cases hv : v.1 ∈ K <;>
        simp [hu, hv, hsymm.apply, W.weights_symm v.1 u.1]
  eq_zero_of_not_adj u v hne hnadj := by
    rw [decompSimpleGraph_adj] at hnadj
    have hnot : ¬ W.graph.Adj u.1 v.1 ∧ ¬ (u.1 ∈ K ∧ v.1 ∈ K) := by tauto
    dsimp only [Matrix.of_apply]; simp only [hne, ↓reduceIte]
    by_cases hu : u.1 ∈ K
    · have hv : v.1 ∉ K := fun hv ↦ hnot.2 ⟨hu, hv⟩
      simp [hu, hv, W.eq_zero_of_not_adj (Subtype.coe_ne_coe.mpr hne) hnot.1]
    · simp [hu, W.eq_zero_of_not_adj (Subtype.coe_ne_coe.mpr hne) hnot.1]

@[simp]
theorem patchMaxCutGraph_graph [DecidableEq V] (W : WeightedSimpleGraph V) (V₁ K : Finset V)
    (what : Matrix K K ℝ) (hsymm : what.IsSymm) :
    (patchMaxCutGraph W V₁ K what hsymm).graph = decompSimpleGraph W.graph V₁ K := rfl

@[simp]
theorem patchMaxCutGraph_vertexWeight [DecidableEq V] (W : WeightedSimpleGraph V)
    (V₁ K : Finset V) (what : Matrix K K ℝ) (hsymm : what.IsSymm) (u : ↥(V₁ ∪ K : Finset V)) :
    (patchMaxCutGraph W V₁ K what hsymm).vertexWeight u = 0 := by
  simp [WeightedSimpleGraph.vertexWeight_def, patchMaxCutGraph]

/-- On distinct vertices inside `K`, `patchMaxCutGraph` assigns weight `what`. -/
theorem patchMaxCutGraph_weights_of_mem_K [DecidableEq V] (W : WeightedSimpleGraph V)
    (V₁ K : Finset V) (what : Matrix K K ℝ) (hsymm : what.IsSymm)
    {u v : ↥(V₁ ∪ K : Finset V)} (hne : u ≠ v) (hu : u.1 ∈ K) (hv : v.1 ∈ K) :
    (patchMaxCutGraph W V₁ K what hsymm).weights u v = what ⟨u.1, hu⟩ ⟨v.1, hv⟩ := by
  simp [patchMaxCutGraph, hne, hu, hv]

/-- On distinct vertices not both in `K`, `patchMaxCutGraph` preserves `W.weights`. -/
theorem patchMaxCutGraph_weights_of_not_both_mem_K [DecidableEq V] (W : WeightedSimpleGraph V)
    (V₁ K : Finset V) (what : Matrix K K ℝ) (hsymm : what.IsSymm)
    {u v : ↥(V₁ ∪ K : Finset V)} (hne : u ≠ v) (h : ¬ (u.1 ∈ K ∧ v.1 ∈ K)) :
    (patchMaxCutGraph W V₁ K what hsymm).weights u v = W.weights u.1 v.1 := by
  dsimp only [patchMaxCutGraph, Matrix.of_apply]; simp only [hne, ↓reduceIte]
  by_cases hu : u.1 ∈ K
  · have hv : v.1 ∉ K := fun hv ↦ h ⟨hu, hv⟩; simp [hu, hv]
  · simp [hu]

/-- Cut value on `patchMaxCutGraph` decomposes into `keptCutVal` plus `cutPatchVal`. -/
theorem weightedCut_patchMaxCutGraph [DecidableEq V] (W : WeightedSimpleGraph V)
    {V₁ K : Finset V} (hd : Disjoint V₁ K) (what : Matrix K K ℝ) (hsymm : what.IsSymm)
    (z' : ↥(V₁ ∪ K : Finset V) → Bool) :
    weightedCut (patchMaxCutGraph W V₁ K what hsymm) z' = keptCutVal W V₁ K z' +
      cutPatchVal what (fun k ↦ z' ⟨k.1, Finset.mem_union_right V₁ k.2⟩) := by
  rw [weightedCut_def, keptCutVal_def, cutPatchVal_def, ← mul_add]; congr 1
  let s : K → Bool := fun k ↦ z' ⟨k.1, Finset.mem_union_right V₁ k.2⟩
  let emb : K ↪ ↥(V₁ ∪ K : Finset V) := ⟨fun k ↦ ⟨k.1, Finset.mem_union_right V₁ k.2⟩,
    fun a b h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  let g : ↥(V₁ ∪ K : Finset V) → ↥(V₁ ∪ K : Finset V) → ℝ := fun u v ↦
    if u ≠ v ∧ z' u ≠ z' v then
      if hu : u.1 ∈ K then if hv : v.1 ∈ K then what ⟨u.1, hu⟩ ⟨v.1, hv⟩ else 0 else 0
    else 0
  have hpatch : (∑ u : K, ∑ v : K, if u ≠ v ∧ s u ≠ s v then what u v else 0) =
      ∑ u : ↥(V₁ ∪ K : Finset V), ∑ v : ↥(V₁ ∪ K : Finset V), g u v := by
    trans ∑ u ∈ Finset.univ.map emb, ∑ v ∈ Finset.univ.map emb, g u v
    · rw [Finset.sum_map]; refine Finset.sum_congr rfl fun ku _ ↦ ?_
      rw [Finset.sum_map]; refine Finset.sum_congr rfl fun kv _ ↦ ?_
      have hku : (emb ku).1 ∈ K := ku.2; have hkv : (emb kv).1 ∈ K := kv.2
      dsimp only [g, s]; simp only [emb.injective.ne_iff, hku, hkv, ↓reduceDIte]; rfl
    · refine (Finset.sum_subset (Finset.subset_univ _) fun u _ hunot ↦ ?_).trans ?_
      · have huK : u.1 ∉ K := fun hu ↦
          hunot (Finset.mem_map.mpr ⟨⟨u.1, hu⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
        exact Finset.sum_eq_zero fun v _ ↦ by dsimp [g]; split_ifs <;> simp_all
      · refine Finset.sum_congr rfl fun u _ ↦
          Finset.sum_subset (Finset.subset_univ _) fun v _ hvnot ↦ ?_
        have hvK : v.1 ∉ K := fun hv ↦
          hvnot (Finset.mem_map.mpr ⟨⟨v.1, hv⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
        dsimp [g]; split_ifs <;> simp_all
  rw [hpatch, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun v _ ↦ ?_
  dsimp only [g]
  by_cases huv : u = v
  · subst huv; simp
  · by_cases hz : z' u ≠ z' v
    · by_cases hK : u.1 ∈ K ∧ v.1 ∈ K
      · obtain ⟨huK, hvK⟩ := hK
        have hnotV₁ : ¬ (u.1 ∈ V₁ ∨ v.1 ∈ V₁) := by
          rintro (h | h) <;> exact Finset.disjoint_left.mp hd h ‹_›
        rw [patchMaxCutGraph_weights_of_mem_K W V₁ K what hsymm huv huK hvK]
        simp [huv, hz, huK, hvK, hnotV₁]
      · have horV₁ : u.1 ∈ V₁ ∨ v.1 ∈ V₁ :=
          (Finset.mem_union.mp u.2).elim Or.inl fun huK ↦
            (Finset.mem_union.mp v.2).elim Or.inr fun hvK ↦ (hK ⟨huK, hvK⟩).elim
        rw [patchMaxCutGraph_weights_of_not_both_mem_K W V₁ K what hsymm huv hK]
        by_cases huK : u.1 ∈ K
        · have hvK : v.1 ∉ K := fun hvK ↦ hK ⟨huK, hvK⟩; simp [huv, hz, horV₁, huK, hvK]
        · simp [huv, hz, horV₁, huK]
    · simp [hz]

/-- Relaxed nonnegative-error MaxCut patch solving `cutPatchVal + chat + err = f` with `err ≥ 0`. -/
def IsApproxMaxCutPatch {ι : Type*} [Fintype ι] (f : (ι → Bool) → ℝ)
    (what : Matrix ι ι ℝ) (chat : ℝ) (err : (ι → Bool) → ℝ) : Prop :=
  what.IsSymm ∧ (∀ i : ι, what i i = 0) ∧ (∀ s : ι → Bool, 0 ≤ err s) ∧
    ∀ s : ι → Bool, cutPatchVal what s + chat + err s = f s

/-- Nonnegative-error MaxCut reweighting upper bound on `patchMaxCutGraph`. -/
theorem maxWeightedCut_patchMaxCutGraph_add_le [Fintype V] [DecidableEq V]
    (W : WeightedSimpleGraph V) {V₁ V₂ K : Finset V} (hsep : VertexSeparation W.graph V₁ V₂ K)
    {what : Matrix K K ℝ} {chat : ℝ} {err : (K → Bool) → ℝ}
    (happrox : IsApproxMaxCutPatch (subproblemMaxCut W V₂ K) what chat err) :
    maxWeightedCut (patchMaxCutGraph W V₁ K what happrox.1) + chat ≤ maxWeightedCut W := by
  obtain ⟨z', hz'⟩ := exists_weightedCut_eq_maxWeightedCut (patchMaxCutGraph W V₁ K what happrox.1)
  rw [← hz', weightedCut_patchMaxCutGraph W hsep.disjoint_V₁_K what happrox.1 z']
  let s : K → Bool := fun k ↦ z' ⟨k.1, Finset.mem_union_right V₁ k.2⟩
  linarith [happrox.2.2.1 s, happrox.2.2.2 s,
    restrictedMaxWeightedCutExt_eq_keptCutVal_add_subproblemMaxCut W hsep z',
    restrictedMaxWeightedCutExt_le_maxWeightedCut W V₁ K z']

/-- Complementary lower bound for relaxed MaxCut reweighting when `∀ s, err s ≤ E`. -/
theorem le_maxWeightedCut_patchMaxCutGraph_add_of_err_le [Fintype V] [DecidableEq V]
    (W : WeightedSimpleGraph V) {V₁ V₂ K : Finset V} (hsep : VertexSeparation W.graph V₁ V₂ K)
    {what : Matrix K K ℝ} {chat : ℝ} {err : (K → Bool) → ℝ}
    (happrox : IsApproxMaxCutPatch (subproblemMaxCut W V₂ K) what chat err)
    {E : ℝ} (hE : ∀ s : K → Bool, err s ≤ E) :
    maxWeightedCut W - E ≤ maxWeightedCut (patchMaxCutGraph W V₁ K what happrox.1) + chat := by
  obtain ⟨z, hz⟩ := exists_weightedCut_eq_maxWeightedCut W
  let z' : ↥(V₁ ∪ K : Finset V) → Bool := fun u ↦ z u.1
  let s : K → Bool := fun k ↦ z' ⟨k.1, Finset.mem_union_right V₁ k.2⟩
  have hle_ext : maxWeightedCut W ≤ restrictedMaxWeightedCutExt W V₁ K z' :=
    hz ▸ weightedCut_le_restrictedMaxWeightedCutExt W rfl
  linarith [hle_ext, restrictedMaxWeightedCutExt_eq_keptCutVal_add_subproblemMaxCut W hsep z',
    weightedCut_patchMaxCutGraph W hsep.disjoint_V₁_K what happrox.1 z',
    weightedCut_le_maxWeightedCut (patchMaxCutGraph W V₁ K what happrox.1) z',
    happrox.2.2.2 s, hE s]

/-- Unique exact MaxCut patch matrix on `K` for the `V₂`-subproblem when `K.card ≤ 3`. -/
noncomputable def reweightedMaxCutWeights [DecidableEq V] (W : WeightedSimpleGraph V)
    (V₂ K : Finset V) (hK : K.card ≤ 3) : Matrix K K ℝ :=
  (existsUnique_maxCut_patch_of_card_le_three hK (subproblemMaxCut_bitFlipAll W V₂ K)).choose.1

/-- Unique exact MaxCut scalar offset `chat` for the `V₂`-subproblem when `K.card ≤ 3`. -/
noncomputable def reweightedMaxCutOffset [DecidableEq V] (W : WeightedSimpleGraph V)
    (V₂ K : Finset V) (hK : K.card ≤ 3) : ℝ :=
  (existsUnique_maxCut_patch_of_card_le_three hK (subproblemMaxCut_bitFlipAll W V₂ K)).choose.2

/-- Defining specification of `(reweightedMaxCutWeights, reweightedMaxCutOffset)`. -/
theorem isMaxCutPatch_reweightedMaxCutWeights [DecidableEq V] (W : WeightedSimpleGraph V)
    (V₂ K : Finset V) (hK : K.card ≤ 3) :
    IsMaxCutPatch (subproblemMaxCut W V₂ K)
      (reweightedMaxCutWeights W V₂ K hK) (reweightedMaxCutOffset W V₂ K hK) :=
  (existsUnique_maxCut_patch_of_card_le_three hK (subproblemMaxCut_bitFlipAll W V₂ K)).choose_spec.1

/-- Uniqueness characterization of `(reweightedMaxCutWeights, reweightedMaxCutOffset)`. -/
theorem reweightedMaxCutWeights_offset_eq_of_isMaxCutPatch [DecidableEq V]
    (W : WeightedSimpleGraph V) (V₂ K : Finset V) (hK : K.card ≤ 3)
    {what : Matrix K K ℝ} {chat : ℝ} (h : IsMaxCutPatch (subproblemMaxCut W V₂ K) what chat) :
    reweightedMaxCutWeights W V₂ K hK = what ∧ reweightedMaxCutOffset W V₂ K hK = chat :=
  Prod.mk.inj ((existsUnique_maxCut_patch_of_card_le_three hK
    (subproblemMaxCut_bitFlipAll W V₂ K)).choose_spec.2 (what, chat) h).symm

/-- Exact reduced weighted MaxCut graph on `↥(V₁ ∪ K)` for a cut set `K` with `K.card ≤ 3`. -/
noncomputable def reweightedMaxCutGraph [DecidableEq V] (W : WeightedSimpleGraph V)
    (V₁ V₂ K : Finset V) (hK : K.card ≤ 3) : WeightedSimpleGraph ↥(V₁ ∪ K : Finset V) :=
  patchMaxCutGraph W V₁ K (reweightedMaxCutWeights W V₂ K hK)
    (isMaxCutPatch_reweightedMaxCutWeights W V₂ K hK).1

@[simp]
theorem reweightedMaxCutGraph_graph [DecidableEq V] (W : WeightedSimpleGraph V)
    (V₁ V₂ K : Finset V) (hK : K.card ≤ 3) :
    (reweightedMaxCutGraph W V₁ V₂ K hK).graph = decompSimpleGraph W.graph V₁ K := rfl

@[simp]
theorem reweightedMaxCutGraph_vertexWeight [DecidableEq V] (W : WeightedSimpleGraph V)
    (V₁ V₂ K : Finset V) (hK : K.card ≤ 3) (u : ↥(V₁ ∪ K : Finset V)) :
    (reweightedMaxCutGraph W V₁ V₂ K hK).vertexWeight u = 0 :=
  patchMaxCutGraph_vertexWeight W V₁ K _ _ u

/-- Exact pointwise envelope for `|K| ≤ 3` at every `z' : ↥(V₁ ∪ K) → Bool`. -/
theorem weightedCut_reweightedMaxCutGraph_add_offset [Fintype V] [DecidableEq V]
    (W : WeightedSimpleGraph V) {V₁ V₂ K : Finset V}
    (hsep : VertexSeparation W.graph V₁ V₂ K) (hK : K.card ≤ 3) (z' : ↥(V₁ ∪ K : Finset V) → Bool) :
    weightedCut (reweightedMaxCutGraph W V₁ V₂ K hK) z' +
      reweightedMaxCutOffset W V₂ K hK = restrictedMaxWeightedCutExt W V₁ K z' := by
  rw [reweightedMaxCutGraph, weightedCut_patchMaxCutGraph W hsep.disjoint_V₁_K,
    restrictedMaxWeightedCutExt_eq_keptCutVal_add_subproblemMaxCut W hsep z']
  linarith [(isMaxCutPatch_reweightedMaxCutWeights W V₂ K hK).2.2
    (fun k ↦ z' ⟨k.1, Finset.mem_union_right V₁ k.2⟩)]

/-- Optimal MaxCut value preservation for `|K| ≤ 3`. -/
theorem maxWeightedCut_eq_reweightedMaxCutGraph_add_offset [Fintype V] [DecidableEq V]
    (W : WeightedSimpleGraph V) {V₁ V₂ K : Finset V}
    (hsep : VertexSeparation W.graph V₁ V₂ K) (hK : K.card ≤ 3) :
    maxWeightedCut W =
      maxWeightedCut (reweightedMaxCutGraph W V₁ V₂ K hK) + reweightedMaxCutOffset W V₂ K hK := by
  have hspec := isMaxCutPatch_reweightedMaxCutWeights W V₂ K hK
  have happrox : IsApproxMaxCutPatch (subproblemMaxCut W V₂ K)
      (reweightedMaxCutWeights W V₂ K hK) (reweightedMaxCutOffset W V₂ K hK) (fun _ ↦ 0) :=
    ⟨hspec.1, hspec.2.1, fun _ ↦ le_rfl, fun s ↦ by simpa using hspec.2.2 s⟩
  refine le_antisymm ?_ (maxWeightedCut_patchMaxCutGraph_add_le W hsep happrox)
  simpa [reweightedMaxCutGraph] using
    le_maxWeightedCut_patchMaxCutGraph_add_of_err_le W hsep happrox (E := 0) (fun _ ↦ le_rfl)

/-- Restricting any optimal MaxCut bitstring of `W` to `↥(V₁ ∪ K)` is optimal for
`reweightedMaxCutGraph`. -/
theorem IsMaxWeightedCutBitstring.reweightedMaxCutGraph [Fintype V] [DecidableEq V]
    {W : WeightedSimpleGraph V} {V₁ V₂ K : Finset V}
    (hsep : VertexSeparation W.graph V₁ V₂ K) (hK : K.card ≤ 3)
    {z : V → Bool} (hz : IsMaxWeightedCutBitstring W z) :
    IsMaxWeightedCutBitstring (Papers.arxiv_2306_00494.reweightedMaxCutGraph W V₁ V₂ K hK)
      (fun u ↦ z u.1) := by
  rw [isMaxWeightedCutBitstring_def] at hz ⊢
  let z' : ↥(V₁ ∪ K : Finset V) → Bool := fun u ↦ z u.1
  have h1 : maxWeightedCut W ≤ restrictedMaxWeightedCutExt W V₁ K z' :=
    hz ▸ weightedCut_le_restrictedMaxWeightedCutExt W rfl
  linarith [h1, restrictedMaxWeightedCutExt_le_maxWeightedCut W V₁ K z',
    weightedCut_reweightedMaxCutGraph_add_offset W hsep hK z',
    maxWeightedCut_eq_reweightedMaxCutGraph_add_offset W hsep hK]

/-- Sharp reduced-bitstring optimality equivalence: `z'` is optimal for `reweightedMaxCutGraph` iff
`z'` is the restriction of an optimal MaxCut bitstring of `W`. -/
theorem isMaxWeightedCutBitstring_reweightedMaxCutGraph_iff [Fintype V] [DecidableEq V]
    (W : WeightedSimpleGraph V) {V₁ V₂ K : Finset V}
    (hsep : VertexSeparation W.graph V₁ V₂ K) (hK : K.card ≤ 3) (z' : ↥(V₁ ∪ K : Finset V) → Bool) :
    IsMaxWeightedCutBitstring (reweightedMaxCutGraph W V₁ V₂ K hK) z' ↔
      ∃ z : V → Bool, IsMaxWeightedCutBitstring W z ∧
        (fun u : ↥(V₁ ∪ K : Finset V) ↦ z u.1) = z' := by
  refine ⟨fun hz' ↦ ?_, fun ⟨z, hz, hproj⟩ ↦ hproj ▸ hz.reweightedMaxCutGraph hsep hK⟩
  rw [isMaxWeightedCutBitstring_def] at hz'
  obtain ⟨z, hz_ext, hz_val⟩ := exists_weightedCut_eq_restrictedMaxWeightedCutExt W V₁ K z'
  refine ⟨z, ?_, hz_ext⟩
  rw [isMaxWeightedCutBitstring_def, hz_val,
    ← weightedCut_reweightedMaxCutGraph_add_offset W hsep hK z', hz',
    maxWeightedCut_eq_reweightedMaxCutGraph_add_offset W hsep hK]

/-- Sharp full-bitstring optimality equivalence characterizing global MaxCut optimality via
reduced optimality on `reweightedMaxCutGraph` and `V₂`-subproblem optimality. -/
theorem isMaxWeightedCutBitstring_iff_reweightedMaxCutGraph_and_subproblem
    [Fintype V] [DecidableEq V] (W : WeightedSimpleGraph V) {V₁ V₂ K : Finset V}
    (hsep : VertexSeparation W.graph V₁ V₂ K) (hK : K.card ≤ 3) (z : V → Bool) :
    IsMaxWeightedCutBitstring W z ↔
      IsMaxWeightedCutBitstring (reweightedMaxCutGraph W V₁ V₂ K hK) (fun u ↦ z u.1) ∧
        weightedCut (W.induce ↑(V₂ ∪ K : Finset V)) (fun u ↦ z u.1) =
          subproblemMaxCut W V₂ K (fun k ↦ z k.1) := by
  let z' : ↥(V₁ ∪ K : Finset V) → Bool := fun u ↦ z u.1
  let s : K → Bool := fun k ↦ z k.1
  simp only [isMaxWeightedCutBitstring_def]
  have hdec := weightedCut_eq_keptCutVal_add_induce W hsep z
  have henv := weightedCut_reweightedMaxCutGraph_add_offset W hsep hK z'
  have hsub_env := restrictedMaxWeightedCutExt_eq_keptCutVal_add_subproblemMaxCut W hsep z'
  have hopt := maxWeightedCut_eq_reweightedMaxCutGraph_add_offset W hsep hK
  have hle1 := weightedCut_le_maxWeightedCut (reweightedMaxCutGraph W V₁ V₂ K hK) z'
  have hle2 := weightedCut_induce_le_subproblemMaxCut W (V₂ := V₂) (s := s)
    (z := fun u ↦ z u.1) (fun _ ↦ rfl)
  change weightedCut W z = maxWeightedCut W ↔
    weightedCut (reweightedMaxCutGraph W V₁ V₂ K hK) z' =
      maxWeightedCut (reweightedMaxCutGraph W V₁ V₂ K hK) ∧
    weightedCut (W.induce ↑(V₂ ∪ K : Finset V)) (fun u ↦ z u.1) = subproblemMaxCut W V₂ K s
  have hs_eq : (fun k : K ↦ z' ⟨k.1, Finset.mem_union_right V₁ k.2⟩) = s := rfl
  rw [hs_eq] at hsub_env
  exact ⟨fun hmax ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ by linarith⟩

/-- Combined exact MaxCut reweighting theorem for `|K| ≤ 3`, packaging the pointwise envelope,
optimal value identity, and both reduced-bitstring and full-bitstring optimality equivalences. -/
theorem maxCut_reweighting_of_card_le_three [Fintype V] [DecidableEq V]
    (W : WeightedSimpleGraph V) {V₁ V₂ K : Finset V}
    (hsep : VertexSeparation W.graph V₁ V₂ K) (hK : K.card ≤ 3) :
    (∀ z' : ↥(V₁ ∪ K : Finset V) → Bool,
      weightedCut (reweightedMaxCutGraph W V₁ V₂ K hK) z' +
        reweightedMaxCutOffset W V₂ K hK = restrictedMaxWeightedCutExt W V₁ K z') ∧
    maxWeightedCut W =
      maxWeightedCut (reweightedMaxCutGraph W V₁ V₂ K hK) + reweightedMaxCutOffset W V₂ K hK ∧
    (∀ z' : ↥(V₁ ∪ K : Finset V) → Bool,
      IsMaxWeightedCutBitstring (reweightedMaxCutGraph W V₁ V₂ K hK) z' ↔
        ∃ z : V → Bool, IsMaxWeightedCutBitstring W z ∧
          (fun u : ↥(V₁ ∪ K : Finset V) ↦ z u.1) = z') ∧
    (∀ z : V → Bool,
      IsMaxWeightedCutBitstring W z ↔
        IsMaxWeightedCutBitstring (reweightedMaxCutGraph W V₁ V₂ K hK) (fun u ↦ z u.1) ∧
          weightedCut (W.induce ↑(V₂ ∪ K : Finset V)) (fun u ↦ z u.1) =
            subproblemMaxCut W V₂ K (fun k ↦ z k.1)) :=
  ⟨weightedCut_reweightedMaxCutGraph_add_offset W hsep hK,
   maxWeightedCut_eq_reweightedMaxCutGraph_add_offset W hsep hK,
   isMaxWeightedCutBitstring_reweightedMaxCutGraph_iff W hsep hK,
   isMaxWeightedCutBitstring_iff_reweightedMaxCutGraph_and_subproblem W hsep hK⟩

end Reweighting

/-! ### 4. Sharpness at `|K| = 4` (`K_{1,4}` Subproblem Obstruction) -/

section SharpnessFour

/-- Connected 6-vertex simple graph on `Fin 6` whose cut set `K = {1, 2, 3, 4}` of size `4`
separates `V₁ = {0}` (attached to `1`) from `V₂ = {5}` (center of a `K_{1,4}` star on `K`). -/
def starFourExtGraph : SimpleGraph (Fin 6) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 5 ∧ v ∈ ({1, 2, 3, 4} : Finset (Fin 6))) ∨ (v = 5 ∧ u ∈ ({1, 2, 3, 4} : Finset (Fin 6)))
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Computable decidability of adjacency in `starFourExtGraph`. -/
instance instDecidableRelStarFourExtGraphAdj : DecidableRel starFourExtGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 5 ∧ v ∈ ({1, 2, 3, 4} : Finset (Fin 6))) ∨ (v = 5 ∧ u ∈ ({1, 2, 3, 4} : Finset (Fin 6)))))

/-- `starFourExtGraph` is connected. -/
theorem starFourExtGraph_connected : starFourExtGraph.Connected := by
  have h5 : ∀ v : Fin 6, starFourExtGraph.Reachable 5 v := fun
    | ⟨0, _⟩ => (SimpleGraph.Adj.reachable (by decide : starFourExtGraph.Adj 5 1)).trans
        (SimpleGraph.Adj.reachable (by decide : starFourExtGraph.Adj 1 0))
    | ⟨1, _⟩ => SimpleGraph.Adj.reachable (by decide : starFourExtGraph.Adj 5 1)
    | ⟨2, _⟩ => SimpleGraph.Adj.reachable (by decide : starFourExtGraph.Adj 5 2)
    | ⟨3, _⟩ => SimpleGraph.Adj.reachable (by decide : starFourExtGraph.Adj 5 3)
    | ⟨4, _⟩ => SimpleGraph.Adj.reachable (by decide : starFourExtGraph.Adj 5 4)
    | ⟨5, _⟩ => .rfl
  exact (SimpleGraph.connected_iff _).mpr ⟨fun u v ↦ (h5 u).symm.trans (h5 v), ⟨5⟩⟩

/-- `({0}, {5}, {1, 2, 3, 4})` is a `VertexSeparation` of `starFourExtGraph` with `|K| = 4`. -/
theorem starFourExtGraph_vertexSeparation :
    VertexSeparation starFourExtGraph {0} {5} {1, 2, 3, 4} :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Closed-form `subproblemMaxCut` on `starFourExtGraph` across `K = {1, 2, 3, 4}`. -/
theorem starFourExtGraph_subproblemMaxCut_eq (s : ↥({1, 2, 3, 4} : Finset (Fin 6)) → Bool) :
    subproblemMaxCut (WeightedSimpleGraph.ofSimpleGraph starFourExtGraph) {5} {1, 2, 3, 4} s =
      max ((Finset.univ.filter fun k ↦ s k = true).card : ℝ)
        (4 - ((Finset.univ.filter fun k ↦ s k = true).card : ℝ)) := by
  have hcard : (({1, 2, 3, 4} : Finset (Fin 6)).card : ℝ) = 4 := by
    exact_mod_cast (by decide : ({1, 2, 3, 4} : Finset (Fin 6)).card = 4)
  rw [subproblemMaxCut_ofSimpleGraph_singleton_star starFourExtGraph
    (by decide : (5 : Fin 6) ∉ ({1, 2, 3, 4} : Finset (Fin 6)))
    (by decide : ∀ k ∈ ({1, 2, 3, 4} : Finset (Fin 6)), starFourExtGraph.Adj 5 k)
    (by decide : ∀ k₁ ∈ ({1, 2, 3, 4} : Finset (Fin 6)),
      ∀ k₂ ∈ ({1, 2, 3, 4} : Finset (Fin 6)), ¬ starFourExtGraph.Adj k₁ k₂) s, hcard]

/-- `subproblemMaxCut` on `starFourExtGraph` equals `4`, `3`, and `2` at weights `0`, `1`, `2`. -/
theorem starFourExtGraph_subproblemMaxCut_values :
    (subproblemMaxCut (WeightedSimpleGraph.ofSimpleGraph starFourExtGraph) {5} {1, 2, 3, 4}
      (fun _ ↦ false) = 4) ∧
    (∀ s : ↥({1, 2, 3, 4} : Finset (Fin 6)) → Bool,
      (Finset.univ.filter fun k ↦ s k = true).card = 1 →
      subproblemMaxCut
        (WeightedSimpleGraph.ofSimpleGraph starFourExtGraph) {5} {1, 2, 3, 4} s = 3) ∧
    (∀ s : ↥({1, 2, 3, 4} : Finset (Fin 6)) → Bool,
      (Finset.univ.filter fun k ↦ s k = true).card = 2 →
      subproblemMaxCut
        (WeightedSimpleGraph.ofSimpleGraph starFourExtGraph) {5} {1, 2, 3, 4} s = 2) :=
  ⟨by rw [starFourExtGraph_subproblemMaxCut_eq]; norm_num,
   fun s hs ↦ by rw [starFourExtGraph_subproblemMaxCut_eq, hs]; norm_num,
   fun s hs ↦ by rw [starFourExtGraph_subproblemMaxCut_eq, hs]; norm_num⟩

private def starCutEquiv : Fin 4 ≃ ↥({1, 2, 3, 4} : Finset (Fin 6)) where
  toFun | ⟨0, _⟩ => ⟨1, by decide⟩ | ⟨1, _⟩ => ⟨2, by decide⟩
        | ⟨2, _⟩ => ⟨3, by decide⟩ | ⟨3, _⟩ => ⟨4, by decide⟩
  invFun u := if u.1 = 1 then 0 else if u.1 = 2 then 1 else if u.1 = 3 then 2 else 3
  left_inv i := by fin_cases i <;> decide
  right_inv := by
    have hmem : ∀ v : Fin 6, v ∈ ({1, 2, 3, 4} : Finset (Fin 6)) →
        v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by decide
    rintro ⟨v, hv⟩; rcases hmem v hv with rfl | rfl | rfl | rfl <;> rfl

private def bool4Equiv : (Bool × Bool × Bool × Bool) ≃ (Fin 4 → Bool) where
  toFun b := ![b.1, b.2.1, b.2.2.1, b.2.2.2]
  invFun s := (s 0, s 1, s 2, s 3)
  left_inv _ := rfl
  right_inv s := by ext i; fin_cases i <;> rfl

private def paritySign4 (s : Fin 4 → Bool) : ℝ := ∏ i : Fin 4, (1 - 2 * bitVal (s i))

private lemma paritySign4_eq_one_or_neg_one (s : Fin 4 → Bool) :
    paritySign4 s = 1 ∨ paritySign4 s = -1 := by
  rw [paritySign4, Fin.prod_univ_four]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> norm_num

private lemma sum_paritySign4_mul_eq_zero_of_indep (k : Fin 4) (g : (Fin 4 → Bool) → ℝ)
    (hg : ∀ s : Fin 4 → Bool, g (Function.update s k (!(s k))) = g s) :
    (∑ s : Fin 4 → Bool, paritySign4 s * g s) = 0 := by
  let flip : (Fin 4 → Bool) ≃ (Fin 4 → Bool) :=
    { toFun := fun s ↦ Function.update s k (!(s k))
      invFun := fun s ↦ Function.update s k (!(s k))
      left_inv := fun s ↦ by ext i; by_cases hik : i = k <;> simp [hik]
      right_inv := fun s ↦ by ext i; by_cases hik : i = k <;> simp [hik] }
  have hsign : ∀ s : Fin 4 → Bool, paritySign4 (flip s) = -paritySign4 s := fun s ↦ by
    simp only [paritySign4, flip, Equiv.coe_fn_mk]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    have hrest : (∏ i ∈ Finset.univ.erase k, (1 - 2 * bitVal (Function.update s k (!(s k)) i))) =
        ∏ i ∈ Finset.univ.erase k, (1 - 2 * bitVal (s i)) :=
      Finset.prod_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
    rw [hrest, Function.update_self]; cases s k <;> simp <;> ring
  have hsum := flip.sum_comp (fun s ↦ paritySign4 s * g s)
  have hneg : (∑ s : Fin 4 → Bool, paritySign4 (flip s) * g (flip s)) =
      -(∑ s : Fin 4 → Bool, paritySign4 s * g s) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ by dsimp [flip] at hsign ⊢; rw [hsign s, hg s]; ring
  linarith

private lemma exists_fin4_ne_pair (i j : Fin 4) : ∃ k : Fin 4, k ≠ i ∧ k ≠ j := by
  revert i j; decide

private lemma sum_paritySign4_quboObj (A : Matrix (Fin 4) (Fin 4) ℝ) (b : Fin 4 → ℝ) (c : ℝ) :
    (∑ s : Fin 4 → Bool,
      paritySign4 s * Optimization.Qubo.quboObj A b c (fun i ↦ bitVal (s i))) = 0 := by
  simp_rw [Optimization.Qubo.quboObj_eq_sum, mul_add, Finset.sum_add_distrib]
  have hc := sum_paritySign4_mul_eq_zero_of_indep 0 (fun _ ↦ c) (fun _ ↦ rfl)
  have hb : (∑ s : Fin 4 → Bool, paritySign4 s * ∑ i : Fin 4, b i * bitVal (s i)) = 0 := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    obtain ⟨k, hki, _⟩ := exists_fin4_ne_pair i i
    exact sum_paritySign4_mul_eq_zero_of_indep k _ fun s ↦ by simp [hki.symm]
  have hA : (∑ s : Fin 4 → Bool,
      paritySign4 s * ∑ i : Fin 4, ∑ j : Fin 4, A i j * bitVal (s i) * bitVal (s j)) = 0 := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    obtain ⟨k, hki, hkj⟩ := exists_fin4_ne_pair i j
    exact sum_paritySign4_mul_eq_zero_of_indep k _ fun s ↦ by simp [hki.symm, hkj.symm]
  linarith

private lemma sum_paritySign4_cutPatchVal (what : Matrix (Fin 4) (Fin 4) ℝ) (chat : ℝ) :
    (∑ s : Fin 4 → Bool, paritySign4 s * (cutPatchVal what s + chat)) = 0 := by
  simp_rw [cutPatchVal_def, mul_add, Finset.sum_add_distrib]
  have hc := sum_paritySign4_mul_eq_zero_of_indep 0 (fun _ ↦ chat) (fun _ ↦ rfl)
  have hw : (∑ s : Fin 4 → Bool, paritySign4 s *
      ((1 / 2 : ℝ) * ∑ u : Fin 4, ∑ v : Fin 4, if u ≠ v ∧ s u ≠ s v then what u v else 0)) = 0 := by
    simp_rw [← mul_assoc, mul_comm (paritySign4 _) (1 / 2 : ℝ), mul_assoc, ← Finset.mul_sum]
    suffices h0 : (∑ s : Fin 4 → Bool, paritySign4 s *
        ∑ u : Fin 4, ∑ v : Fin 4, if u ≠ v ∧ s u ≠ s v then what u v else 0) = 0 by
      rw [h0, mul_zero]
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun u _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun v _ ↦ ?_
    obtain ⟨k, hku, hkv⟩ := exists_fin4_ne_pair u v
    exact sum_paritySign4_mul_eq_zero_of_indep k _ fun s ↦ by simp [hku.symm, hkv.symm]
  linarith

private lemma sum_paritySign4_starFour_subproblem :
    (∑ s : Fin 4 → Bool, paritySign4 s *
      subproblemMaxCut (WeightedSimpleGraph.ofSimpleGraph starFourExtGraph) {5} {1, 2, 3, 4}
        (s ∘ starCutEquiv.symm)) = -4 := by
  have hb_eq : ∀ b : Bool, (if b = true then (1 : ℝ) else 0) = bitVal b :=
    fun b ↦ by cases b <;> rfl
  have hcard_eq : ∀ s : Fin 4 → Bool,
      ((Finset.univ.filter fun k : ↥({1, 2, 3, 4} : Finset (Fin 6)) ↦
        (s ∘ starCutEquiv.symm) k = true).card : ℝ) =
      bitVal (s 0) + bitVal (s 1) + bitVal (s 2) + bitVal (s 3) := fun s ↦ by
    rw [← Finset.sum_boole]; simp_rw [Function.comp_apply, hb_eq]
    rw [← starCutEquiv.sum_comp (fun k ↦ bitVal (s (starCutEquiv.symm k)))]
    simp [Fin.sum_univ_four]
  simp_rw [starFourExtGraph_subproblemMaxCut_eq, hcard_eq]
  have hbool : ∀ g : Bool → ℝ, (∑ b : Bool, g b) = g false + g true := fun g ↦ by
    rw [show (Finset.univ : Finset Bool) = {false, true} by decide,
      Finset.sum_pair Bool.false_ne_true]
  rw [← bool4Equiv.sum_comp]
  have heval : ∀ b : Bool × Bool × Bool × Bool,
      paritySign4 (bool4Equiv b) * max (bitVal (bool4Equiv b 0) + bitVal (bool4Equiv b 1) +
        bitVal (bool4Equiv b 2) + bitVal (bool4Equiv b 3))
        (4 - (bitVal (bool4Equiv b 0) + bitVal (bool4Equiv b 1) +
          bitVal (bool4Equiv b 2) + bitVal (bool4Equiv b 3))) =
      (1 - 2 * bitVal b.1) * (1 - 2 * bitVal b.2.1) *
        (1 - 2 * bitVal b.2.2.1) * (1 - 2 * bitVal b.2.2.2) *
        max (bitVal b.1 + bitVal b.2.1 + bitVal b.2.2.1 + bitVal b.2.2.2)
          (4 - (bitVal b.1 + bitVal b.2.1 + bitVal b.2.2.1 + bitVal b.2.2.2)) := fun b ↦ by
    rw [paritySign4, Fin.prod_univ_four]; rfl
  simp_rw [heval]
  simp only [Fintype.sum_prod_type, hbool, bitVal_false, bitVal_true]; norm_num

private lemma starFour_four_le_sum_err
    {patch err : (↥({1, 2, 3, 4} : Finset (Fin 6)) → Bool) → ℝ}
    (hzero : (∑ s : Fin 4 → Bool, paritySign4 s * patch (s ∘ starCutEquiv.symm)) = 0)
    (herr : ∀ s, 0 ≤ err s)
    (heq : ∀ s, patch s + err s =
      subproblemMaxCut (WeightedSimpleGraph.ofSimpleGraph starFourExtGraph) {5} {1, 2, 3, 4} s) :
    4 ≤ ∑ s : ↥({1, 2, 3, 4} : Finset (Fin 6)) → Bool, err s := by
  let eS : (Fin 4 → Bool) ≃ (↥({1, 2, 3, 4} : Finset (Fin 6)) → Bool) :=
    Equiv.arrowCongr starCutEquiv (Equiv.refl Bool)
  have hsum_err : (∑ s, err s) = ∑ s : Fin 4 → Bool, err (eS s) := (eS.sum_comp err).symm
  have hpt : ∀ s : Fin 4 → Bool, -(paritySign4 s * err (eS s)) ≤ err (eS s) := fun s ↦ by
    have hnn := herr (eS s)
    rcases paritySign4_eq_one_or_neg_one s with h1 | hm1 <;> [rw [h1]; rw [hm1]] <;> linarith
  have hsum_le := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) ↦ hpt s
  have hmob := sum_paritySign4_starFour_subproblem
  have hrel : (∑ s : Fin 4 → Bool, paritySign4 s * err (eS s)) = -4 := by
    have h1 : ∀ s : Fin 4 → Bool, paritySign4 s *
        subproblemMaxCut (WeightedSimpleGraph.ofSimpleGraph starFourExtGraph) {5} {1, 2, 3, 4}
          (s ∘ starCutEquiv.symm) =
        paritySign4 s * patch (s ∘ starCutEquiv.symm) + paritySign4 s * err (eS s) := fun s ↦ by
      have heS : eS s = s ∘ starCutEquiv.symm := rfl; rw [← heS, ← heq (eS s), mul_add]
    simp_rw [h1, Finset.sum_add_distrib, hzero, zero_add] at hmob; exact hmob
  rw [hsum_err]; rw [Finset.sum_neg_distrib, hrel] at hsum_le; linarith

/-- Sharp LP error lower bound `4 ≤ ∑ s, err s` at `|K| = 4` for every nonnegative-error QUBO
patch on `starFourExtGraph`. -/
theorem starFourExtGraph_four_le_sum_err_of_qubo_patch
    (A : Matrix ↥({1, 2, 3, 4} : Finset (Fin 6)) ↥({1, 2, 3, 4} : Finset (Fin 6)) ℝ)
    (b : ↥({1, 2, 3, 4} : Finset (Fin 6)) → ℝ) (chat : ℝ)
    (err : (↥({1, 2, 3, 4} : Finset (Fin 6)) → Bool) → ℝ) (herr : ∀ s, 0 ≤ err s)
    (heq : ∀ s, Optimization.Qubo.quboObj A b chat (fun k ↦ bitVal (s k)) + err s =
      subproblemMaxCut (WeightedSimpleGraph.ofSimpleGraph starFourExtGraph) {5} {1, 2, 3, 4} s) :
    4 ≤ ∑ s : ↥({1, 2, 3, 4} : Finset (Fin 6)) → Bool, err s := by
  refine starFour_four_le_sum_err ?_ herr heq
  have hreidx : ∀ s : Fin 4 → Bool,
      Optimization.Qubo.quboObj A b chat (fun k ↦ bitVal ((s ∘ starCutEquiv.symm) k)) =
      Optimization.Qubo.quboObj (A.submatrix starCutEquiv starCutEquiv) (b ∘ starCutEquiv) chat
        (fun i ↦ bitVal (s i)) := fun s ↦ by
    simp only [Optimization.Qubo.quboObj_eq_sum, Function.comp_apply]
    have hq : (∑ i, ∑ j, A i j * bitVal (s (starCutEquiv.symm i)) *
        bitVal (s (starCutEquiv.symm j))) =
        ∑ i, ∑ j, A (starCutEquiv i) (starCutEquiv j) * bitVal (s i) * bitVal (s j) := by
      rw [← starCutEquiv.sum_comp]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← starCutEquiv.sum_comp]; exact Finset.sum_congr rfl fun j _ ↦ by simp
    have hl : (∑ i, b i * bitVal (s (starCutEquiv.symm i))) =
        ∑ i, b (starCutEquiv i) * bitVal (s i) := by
      rw [← starCutEquiv.sum_comp]; exact Finset.sum_congr rfl fun i _ ↦ by simp
    rw [hq, hl]; rfl
  simp_rw [hreidx]; exact sum_paritySign4_quboObj _ _ _

/-- Sharp error lower bound `4 ≤ ∑ s, err s` and strict positivity `∃ s, 0 < err s` for every
relaxed nonnegative-error MaxCut patch on `starFourExtGraph`. -/
theorem starFourExtGraph_exists_pos_err_of_approx_maxCut_patch
    {what : Matrix ↥({1, 2, 3, 4} : Finset (Fin 6)) ↥({1, 2, 3, 4} : Finset (Fin 6)) ℝ}
    {chat : ℝ} {err : (↥({1, 2, 3, 4} : Finset (Fin 6)) → Bool) → ℝ} (herr : ∀ s, 0 ≤ err s)
    (heq : ∀ s, cutPatchVal what s + chat + err s =
      subproblemMaxCut (WeightedSimpleGraph.ofSimpleGraph starFourExtGraph) {5} {1, 2, 3, 4} s) :
    4 ≤ (∑ s, err s) ∧ ∃ s, 0 < err s := by
  have h4 : 4 ≤ ∑ s, err s := by
    refine starFour_four_le_sum_err ?_ herr heq
    have hreidx : ∀ s : Fin 4 → Bool, cutPatchVal what (s ∘ starCutEquiv.symm) =
        cutPatchVal (what.submatrix starCutEquiv starCutEquiv) s := fun s ↦ by
      have hs : (s ∘ starCutEquiv.symm) ∘ starCutEquiv = s := by ext i; simp
      rw [← cutPatchVal_submatrix_equiv starCutEquiv what (s ∘ starCutEquiv.symm), hs]
    simp_rw [hreidx]; exact sum_paritySign4_cutPatchVal _ _
  refine ⟨h4, ?_⟩; by_contra! hall
  linarith [Finset.sum_nonpos fun s (_ : s ∈ Finset.univ) ↦ hall s]

/-- No exact MaxCut patch `(what, chat)` exists for the `|K| = 4` cut set of `starFourExtGraph`. -/
theorem starFourExtGraph_not_exists_exact_maxCut_patch :
    ¬ ∃ (what : Matrix ↥({1, 2, 3, 4} : Finset (Fin 6)) ↥({1, 2, 3, 4} : Finset (Fin 6)) ℝ)
        (chat : ℝ), ∀ s, cutPatchVal what s + chat = subproblemMaxCut
          (WeightedSimpleGraph.ofSimpleGraph starFourExtGraph) {5} {1, 2, 3, 4} s := by
  rintro ⟨what, chat, hall⟩
  obtain ⟨h4, _⟩ := starFourExtGraph_exists_pos_err_of_approx_maxCut_patch
    (what := what) (chat := chat) (err := fun _ ↦ 0) (fun _ ↦ le_rfl)
    (fun s ↦ by rw [add_zero]; exact hall s)
  norm_num at h4

/-- No exact QUBO patch `(A, b, chat)` exists for the `|K| = 4` cut set of `starFourExtGraph`. -/
theorem starFourExtGraph_not_exists_exact_qubo_patch :
    ¬ ∃ (A : Matrix ↥({1, 2, 3, 4} : Finset (Fin 6)) ↥({1, 2, 3, 4} : Finset (Fin 6)) ℝ)
        (b : ↥({1, 2, 3, 4} : Finset (Fin 6)) → ℝ) (chat : ℝ),
      ∀ s, Optimization.Qubo.quboObj A b chat (fun k ↦ bitVal (s k)) = subproblemMaxCut
        (WeightedSimpleGraph.ofSimpleGraph starFourExtGraph) {5} {1, 2, 3, 4} s := by
  rintro ⟨A, b, chat, hall⟩
  have h4 := starFourExtGraph_four_le_sum_err_of_qubo_patch A b chat (fun _ ↦ 0)
    (fun _ ↦ le_rfl) (fun s ↦ by rw [add_zero]; exact hall s)
  norm_num at h4

end SharpnessFour

/-! ### 5. Worked 3-Cut Example (`fig3Graph` = `K_{3,3}`) and Converse and Offset Counterexamples -/

section WorkedExample

/-- Complete bipartite graph `K_{{0,4,5}, {1,2,3}}` on `Fin 6` (`0..5` indexing labels `1..6`),
decomposed with `V₂ = {0}`, `K = {1, 2, 3}`, and `V₁ = {4, 5}`. -/
def fig3Graph : SimpleGraph (Fin 6) where
  Adj u v := (u ∈ ({0, 4, 5} : Finset (Fin 6)) ∧ v ∈ ({1, 2, 3} : Finset (Fin 6))) ∨
    (u ∈ ({1, 2, 3} : Finset (Fin 6)) ∧ v ∈ ({0, 4, 5} : Finset (Fin 6)))
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Computable decidability of adjacency in `fig3Graph`. -/
instance instDecidableRelFig3GraphAdj : DecidableRel fig3Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (
    (u ∈ ({0, 4, 5} : Finset (Fin 6)) ∧ v ∈ ({1, 2, 3} : Finset (Fin 6))) ∨
    (u ∈ ({1, 2, 3} : Finset (Fin 6)) ∧ v ∈ ({0, 4, 5} : Finset (Fin 6)))))

/-- Canonical unweighted `WeightedSimpleGraph` wrapper of `fig3Graph`. -/
noncomputable def fig3WeightedGraph : WeightedSimpleGraph (Fin 6) :=
  WeightedSimpleGraph.ofSimpleGraph fig3Graph

/-- `fig3Graph` is connected. -/
theorem fig3Graph_connected : fig3Graph.Connected := by
  have h0 : ∀ v : Fin 6, fig3Graph.Reachable 0 v := fun
    | ⟨0, _⟩ => .rfl
    | ⟨1, _⟩ => SimpleGraph.Adj.reachable (by decide : fig3Graph.Adj 0 1)
    | ⟨2, _⟩ => SimpleGraph.Adj.reachable (by decide : fig3Graph.Adj 0 2)
    | ⟨3, _⟩ => SimpleGraph.Adj.reachable (by decide : fig3Graph.Adj 0 3)
    | ⟨4, _⟩ => (SimpleGraph.Adj.reachable (by decide : fig3Graph.Adj 0 1)).trans
        (SimpleGraph.Adj.reachable (by decide : fig3Graph.Adj 1 4))
    | ⟨5, _⟩ => (SimpleGraph.Adj.reachable (by decide : fig3Graph.Adj 0 1)).trans
        (SimpleGraph.Adj.reachable (by decide : fig3Graph.Adj 1 5))
  exact (SimpleGraph.connected_iff _).mpr ⟨fun u v ↦ (h0 u).symm.trans (h0 v), ⟨0⟩⟩

/-- `fig3Graph` is `3`-regular (`K_{3,3}`). -/
theorem fig3Graph_isRegularOfDegree_three : fig3Graph.IsRegularOfDegree 3 := by
  intro v; fin_cases v <;> decide

/-- `({4, 5}, {0}, {1, 2, 3})` is a balanced `VertexSeparation` of `fig3Graph`. -/
theorem fig3Graph_vertexSeparation :
    VertexSeparation fig3Graph {4, 5} {0} {1, 2, 3} ∧
      ({0} : Finset (Fin 6)).card ≤ ({4, 5} : Finset (Fin 6)).card :=
  ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩, by decide⟩

/-- `{1, 2, 3}` (vertex labels `{2, 3, 4}`) is a minimum splitting vertex cut of `fig3Graph`. -/
theorem fig3Graph_isMinSplittingVertexCut : IsMinSplittingVertexCut fig3Graph {1, 2, 3} := by
  refine ⟨fig3Graph_vertexSeparation.1.isSplittingVertexCut, fun K' hK' ↦ ?_⟩
  change 3 ≤ K'.card; by_contra! hlt
  have hne_sdiff : ∀ S : Finset (Fin 6), S.card = 3 → (S \ K').Nonempty := fun S hS ↦ by
    rw [← Finset.card_pos]
    have := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left (s₁ := S) (s₂ := K'))
    have := Finset.card_le_card (Finset.inter_subset_right (s₁ := S) (s₂ := K'))
    rw [Finset.sdiff_inter_self_left] at *; omega
  obtain ⟨a, ha⟩ := hne_sdiff {0, 4, 5} (by decide)
  obtain ⟨b, hb⟩ := hne_sdiff {1, 2, 3} (by decide)
  obtain ⟨haL, haK⟩ := Finset.mem_sdiff.mp ha; obtain ⟨hbR, hbK⟩ := Finset.mem_sdiff.mp hb
  let a' : ↑((K' : Set (Fin 6))ᶜ) := ⟨a, haK⟩; let b' : ↑((K' : Set (Fin 6))ᶜ) := ⟨b, hbK⟩
  have hab : (fig3Graph.induce (K' : Set (Fin 6))ᶜ).Adj a' b' := Or.inl ⟨haL, hbR⟩
  have hLR_all : ∀ v : Fin 6, v ∈ ({0, 4, 5} : Finset (Fin 6)) ∨
      v ∈ ({1, 2, 3} : Finset (Fin 6)) := by decide
  have hreach_a : ∀ u : ↑((K' : Set (Fin 6))ᶜ),
      (fig3Graph.induce (K' : Set (Fin 6))ᶜ).Reachable a' u := fun u ↦
    (hLR_all u.1).elim
      (fun huL ↦ hab.reachable.trans (SimpleGraph.Adj.reachable (Or.inr ⟨hbR, huL⟩)))
      (fun huR ↦ SimpleGraph.Adj.reachable (Or.inl ⟨haL, huR⟩))
  exact hK'.2 fun u v ↦ (hreach_a u).symm.trans (hreach_a v)

/-- Partial assignment builder on the 3-vertex cut `K = {1, 2, 3}` of `fig3Graph`. -/
def fig3CutAssign (b₁ b₂ b₃ : Bool) : ↥({1, 2, 3} : Finset (Fin 6)) → Bool :=
  fun k ↦ if k.1 = 1 then b₁ else if k.1 = 2 then b₂ else b₃

private def fig3CutEquiv : Fin 3 ≃ ↥({1, 2, 3} : Finset (Fin 6)) where
  toFun | ⟨0, _⟩ => ⟨1, by decide⟩ | ⟨1, _⟩ => ⟨2, by decide⟩ | ⟨2, _⟩ => ⟨3, by decide⟩
  invFun u := if u.1 = 1 then 0 else if u.1 = 2 then 1 else 2
  left_inv i := by fin_cases i <;> decide
  right_inv := by
    have hmem : ∀ v : Fin 6, v ∈ ({1, 2, 3} : Finset (Fin 6)) → v = 1 ∨ v = 2 ∨ v = 3 := by decide
    rintro ⟨v, hv⟩; rcases hmem v hv with rfl | rfl | rfl <;> rfl

private lemma fig3_subproblemMaxCut_assign (b₁ b₂ b₃ : Bool) :
    subproblemMaxCut fig3WeightedGraph {0} {1, 2, 3} (fig3CutAssign b₁ b₂ b₃) =
      max (bitVal b₁ + bitVal b₂ + bitVal b₃) (3 - (bitVal b₁ + bitVal b₂ + bitVal b₃)) := by
  have hcard : (({1, 2, 3} : Finset (Fin 6)).card : ℝ) = 3 := by
    exact_mod_cast (by decide : ({1, 2, 3} : Finset (Fin 6)).card = 3)
  rw [fig3WeightedGraph, subproblemMaxCut_ofSimpleGraph_singleton_star fig3Graph
    (by decide : (0 : Fin 6) ∉ ({1, 2, 3} : Finset (Fin 6)))
    (by decide : ∀ k ∈ ({1, 2, 3} : Finset (Fin 6)), fig3Graph.Adj 0 k)
    (by decide : ∀ k₁ ∈ ({1, 2, 3} : Finset (Fin 6)),
      ∀ k₂ ∈ ({1, 2, 3} : Finset (Fin 6)), ¬ fig3Graph.Adj k₁ k₂), hcard]
  have hb_eq : ∀ b : Bool, (if b = true then (1 : ℝ) else 0) = bitVal b :=
    fun b ↦ by cases b <;> rfl
  have hm : ((Finset.univ.filter fun k : ↥({1, 2, 3} : Finset (Fin 6)) ↦
      fig3CutAssign b₁ b₂ b₃ k = true).card : ℝ) = bitVal b₁ + bitVal b₂ + bitVal b₃ := by
    rw [← Finset.sum_boole]; simp_rw [hb_eq, ← fig3CutEquiv.sum_comp]
    simp only [Fin.sum_univ_three, fig3CutEquiv, Equiv.coe_fn_mk, fig3CutAssign]; norm_num
  rw [hm]

/-- All eight partial-assignment subproblem values on `fig3Graph` (`3` on `000, 111`, else `2`). -/
theorem fig3Graph_table_subproblemMaxCut :
    subproblemMaxCut fig3WeightedGraph {0} {1, 2, 3} (fig3CutAssign false false false) = 3 ∧
    subproblemMaxCut fig3WeightedGraph {0} {1, 2, 3} (fig3CutAssign false false true) = 2 ∧
    subproblemMaxCut fig3WeightedGraph {0} {1, 2, 3} (fig3CutAssign false true false) = 2 ∧
    subproblemMaxCut fig3WeightedGraph {0} {1, 2, 3} (fig3CutAssign true false false) = 2 ∧
    subproblemMaxCut fig3WeightedGraph {0} {1, 2, 3} (fig3CutAssign false true true) = 2 ∧
    subproblemMaxCut fig3WeightedGraph {0} {1, 2, 3} (fig3CutAssign true true false) = 2 ∧
    subproblemMaxCut fig3WeightedGraph {0} {1, 2, 3} (fig3CutAssign true false true) = 2 ∧
    subproblemMaxCut fig3WeightedGraph {0} {1, 2, 3} (fig3CutAssign true true true) = 3 := by
  simp only [fig3_subproblemMaxCut_assign, bitVal_false, bitVal_true]; norm_num

/-- Decomposed 5-vertex weighted MaxCut graph obtained from `fig3WeightedGraph`. -/
noncomputable def fig4WeightedGraph : WeightedSimpleGraph ↥({4, 5} ∪ {1, 2, 3} : Finset (Fin 6)) :=
  reweightedMaxCutGraph fig3WeightedGraph {4, 5} {0} {1, 2, 3} (by decide)

private noncomputable def fig4ExplicitPatch :
    Matrix ↥({1, 2, 3} : Finset (Fin 6)) ↥({1, 2, 3} : Finset (Fin 6)) ℝ :=
  Matrix.of fun u v ↦ if u = v then 0 else -(1 / 2 : ℝ)

private lemma isMaxCutPatch_fig4ExplicitPatch :
    IsMaxCutPatch (subproblemMaxCut fig3WeightedGraph {0} {1, 2, 3}) fig4ExplicitPatch 3 := by
  have hsymm : fig4ExplicitPatch.IsSymm := Matrix.IsSymm.ext fun u v ↦ by
    dsimp only [fig4ExplicitPatch, Matrix.of_apply]
    by_cases h : u = v <;> [subst h; simp [h, Ne.symm h]]; rfl
  refine ⟨hsymm, fun u ↦ by simp [fig4ExplicitPatch], fun s ↦ ?_⟩
  let b₁ := s ⟨1, by decide⟩; let b₂ := s ⟨2, by decide⟩; let b₃ := s ⟨3, by decide⟩
  have hmem3 : ∀ v : Fin 6, v ∈ ({1, 2, 3} : Finset (Fin 6)) → v = 1 ∨ v = 2 ∨ v = 3 := by decide
  have hs_eq : s = fig3CutAssign b₁ b₂ b₃ := by
    ext ⟨k, hk⟩; rcases hmem3 k hk with rfl | rfl | rfl <;> rfl
  rw [hs_eq, fig3_subproblemMaxCut_assign, cutPatchVal_def, ← fig3CutEquiv.sum_comp]
  have hinner : ∀ i : Fin 3,
      (∑ v : ↥({1, 2, 3} : Finset (Fin 6)),
        if fig3CutEquiv i ≠ v ∧
            fig3CutAssign b₁ b₂ b₃ (fig3CutEquiv i) ≠ fig3CutAssign b₁ b₂ b₃ v then
          fig4ExplicitPatch (fig3CutEquiv i) v else 0) =
      ∑ j : Fin 3, if i ≠ j ∧ fig3CutAssign b₁ b₂ b₃ (fig3CutEquiv i) ≠
          fig3CutAssign b₁ b₂ b₃ (fig3CutEquiv j) then -(1 / 2 : ℝ) else 0 := fun i ↦ by
    rw [← fig3CutEquiv.sum_comp]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, fig3CutEquiv.injective.ne hij, fig4ExplicitPatch]
  simp_rw [hinner, Fin.sum_univ_three]
  cases b₁ <;> cases b₂ <;> cases b₃ <;>
    simp [fig3CutEquiv, fig3CutAssign, bitVal_false, bitVal_true] <;> norm_num

/-- The unique scalar offset `chat` for `fig3Graph`'s 3-cut decomposition equals `3`. -/
theorem fig3Graph_reweightedMaxCutOffset_eq_three :
    reweightedMaxCutOffset fig3WeightedGraph {0} {1, 2, 3} (by decide) = 3 :=
  (reweightedMaxCutWeights_offset_eq_of_isMaxCutPatch fig3WeightedGraph {0} {1, 2, 3} (by decide)
    isMaxCutPatch_fig4ExplicitPatch).2

/-- Explicit edge weights of `fig4WeightedGraph`: `-1 / 2` inside `K`, `1` across `K × V₁`, and
`0` between `4` and `5`. -/
theorem fig4WeightedGraph_weights_spec :
    (∀ u v : ↥({4, 5} ∪ {1, 2, 3} : Finset (Fin 6)),
      u ≠ v → u.1 ∈ ({1, 2, 3} : Finset (Fin 6)) → v.1 ∈ ({1, 2, 3} : Finset (Fin 6)) →
      fig4WeightedGraph.weights u v = -(1 / 2 : ℝ)) ∧
    (∀ u v : ↥({4, 5} ∪ {1, 2, 3} : Finset (Fin 6)),
      u.1 ∈ ({1, 2, 3} : Finset (Fin 6)) → v.1 ∈ ({4, 5} : Finset (Fin 6)) →
      fig4WeightedGraph.weights u v = 1) ∧
    fig4WeightedGraph.weights ⟨4, by decide⟩ ⟨5, by decide⟩ = 0 := by
  have hw_eq := (reweightedMaxCutWeights_offset_eq_of_isMaxCutPatch fig3WeightedGraph {0} {1, 2, 3}
    (by decide) isMaxCutPatch_fig4ExplicitPatch).1
  have hdisj45 : ∀ v : Fin 6, v ∈ ({4, 5} : Finset (Fin 6)) →
      v ∉ ({1, 2, 3} : Finset (Fin 6)) := by decide
  have hadj_cross : ∀ u v : Fin 6, u ∈ ({1, 2, 3} : Finset (Fin 6)) →
      v ∈ ({4, 5} : Finset (Fin 6)) → fig3Graph.Adj u v := by decide
  refine ⟨fun u v hne hu hv ↦ ?_, fun u v hu hv ↦ ?_, ?_⟩
  · rw [fig4WeightedGraph, reweightedMaxCutGraph,
      patchMaxCutGraph_weights_of_mem_K _ _ _ _ _ hne hu hv, hw_eq]
    simp [fig4ExplicitPatch, show (⟨u.1, hu⟩ : ↥({1, 2, 3} : Finset (Fin 6))) ≠ ⟨v.1, hv⟩ from
      fun h ↦ hne (Subtype.ext (Subtype.mk.inj h))]
  · have hv_not_K : v.1 ∉ ({1, 2, 3} : Finset (Fin 6)) := hdisj45 v.1 hv
    have huv : u ≠ v := fun h ↦ hv_not_K (h ▸ hu)
    rw [fig4WeightedGraph, reweightedMaxCutGraph, patchMaxCutGraph_weights_of_not_both_mem_K _ _ _ _
      _ huv (fun h ↦ hv_not_K h.2), fig3WeightedGraph, WeightedSimpleGraph.ofSimpleGraph_weights]
    simp [hadj_cross u.1 v.1 hu hv]
  · rw [fig4WeightedGraph, reweightedMaxCutGraph,
      patchMaxCutGraph_weights_of_not_both_mem_K _ _ _ _ _ (by decide) (by decide),
      fig3WeightedGraph, WeightedSimpleGraph.ofSimpleGraph_weights]
    simp [show ¬ fig3Graph.Adj 4 5 by decide]

/-- Optimal bipartition bitstring on `fig3Graph` placing `{0, 4, 5}` on `true`. -/
def fig3OptBitstring : Fin 6 → Bool := fun v ↦ decide (v ∈ ({0, 4, 5} : Finset (Fin 6)))

/-- Optimal bipartition bitstring on `fig4WeightedGraph` placing `V₁ = {4, 5}` on `true`. -/
def fig4OptBitstring : ↥({4, 5} ∪ {1, 2, 3} : Finset (Fin 6)) → Bool :=
  fun u ↦ decide (u.1 ∈ ({4, 5} : Finset (Fin 6)))

/-- `fig3Graph.maxCutSize = 9` and `maxWeightedCut fig3WeightedGraph = 9`. -/
theorem fig3Graph_maxCutSize_and_maxWeightedCut :
    fig3Graph.maxCutSize = 9 ∧ maxWeightedCut fig3WeightedGraph = 9 := by
  have hcut9 : weightedCut fig3WeightedGraph fig3OptBitstring = 9 := by
    rw [fig3WeightedGraph, weightedCut_ofSimpleGraph]
    exact_mod_cast (by decide : fig3Graph.cutEdgeCount
      (Finset.univ.filter fun v ↦ fig3OptBitstring v = true)
      (Finset.univ.filter fun v ↦ fig3OptBitstring v = false) = 9)
  have hle9 : maxWeightedCut fig3WeightedGraph ≤ 9 := by
    rw [fig3WeightedGraph, maxWeightedCut_ofSimpleGraph]
    exact_mod_cast fig3Graph.maxCutSize_le_card_edgeFinset.trans
      (le_of_eq (by decide : fig3Graph.edgeFinset.card = 9))
  have hmax9 : maxWeightedCut fig3WeightedGraph = 9 :=
    le_antisymm hle9 (hcut9 ▸ weightedCut_le_maxWeightedCut fig3WeightedGraph fig3OptBitstring)
  exact ⟨by exact_mod_cast (maxWeightedCut_ofSimpleGraph fig3Graph).symm.trans hmax9, hmax9⟩

/-- On `fig4WeightedGraph`, `fig4OptBitstring` achieves `6 = maxWeightedCut` and `6 + 3 = 9`. -/
theorem fig4WeightedGraph_maxWeightedCut_and_opt :
    maxWeightedCut fig4WeightedGraph = 6 ∧
    weightedCut fig4WeightedGraph fig4OptBitstring = 6 ∧
    IsMaxWeightedCutBitstring fig4WeightedGraph fig4OptBitstring ∧
    maxWeightedCut fig4WeightedGraph +
      reweightedMaxCutOffset fig3WeightedGraph {0} {1, 2, 3} (by decide) =
      maxWeightedCut fig3WeightedGraph := by
  have hopt_eq := maxWeightedCut_eq_reweightedMaxCutGraph_add_offset fig3WeightedGraph
    fig3Graph_vertexSeparation.1 (by decide)
  change maxWeightedCut fig3WeightedGraph = maxWeightedCut fig4WeightedGraph +
    reweightedMaxCutOffset fig3WeightedGraph {0} {1, 2, 3} (by decide) at hopt_eq
  have hmax6 : maxWeightedCut fig4WeightedGraph = 6 := by
    linarith [fig3Graph_maxCutSize_and_maxWeightedCut.2, fig3Graph_reweightedMaxCutOffset_eq_three]
  have hmem5 : ∀ v : Fin 6, v ∈ ({4, 5} ∪ {1, 2, 3} : Finset (Fin 6)) →
      (v ∈ ({0, 4, 5} : Finset (Fin 6)) ↔ v ∈ ({4, 5} : Finset (Fin 6))) := by decide
  have hproj : (fun u : ↥({4, 5} ∪ {1, 2, 3} : Finset (Fin 6)) ↦ fig3OptBitstring u.1) =
      fig4OptBitstring := by ext ⟨v, hv⟩; simp [fig3OptBitstring, fig4OptBitstring, hmem5 v hv]
  have hz3_opt : IsMaxWeightedCutBitstring fig3WeightedGraph fig3OptBitstring := by
    rw [isMaxWeightedCutBitstring_def, fig3Graph_maxCutSize_and_maxWeightedCut.2,
      fig3WeightedGraph, weightedCut_ofSimpleGraph]
    exact_mod_cast (by decide : fig3Graph.cutEdgeCount
      (Finset.univ.filter fun v ↦ fig3OptBitstring v = true)
      (Finset.univ.filter fun v ↦ fig3OptBitstring v = false) = 9)
  have hz4_opt : IsMaxWeightedCutBitstring fig4WeightedGraph fig4OptBitstring :=
    hproj ▸ hz3_opt.reweightedMaxCutGraph fig3Graph_vertexSeparation.1 (by decide)
  exact ⟨hmax6, hz4_opt.trans hmax6, hz4_opt, hopt_eq.symm⟩

/-- Offset necessity witness: `maxWeightedCut fig4WeightedGraph = 6 ≠ 9`. -/
theorem maxWeightedCut_fig4WeightedGraph_ne_fig3WeightedGraph :
    maxWeightedCut fig4WeightedGraph ≠ maxWeightedCut fig3WeightedGraph := by
  rw [fig4WeightedGraph_maxWeightedCut_and_opt.1, fig3Graph_maxCutSize_and_maxWeightedCut.2]
  norm_num

/-- Full bitstring extending `fig4OptBitstring` with the suboptimal assignment `false` on `{0}`. -/
def fig3SuboptimalLift : Fin 6 → Bool := fun v ↦ decide (v ∈ ({4, 5} : Finset (Fin 6)))

/-- Unguarded converse counterexample: `fig3SuboptimalLift` projects to an optimum on
`fig4WeightedGraph`, yet achieves cut `6 < 9` and is not optimal on `fig3WeightedGraph`. -/
theorem fig3SuboptimalLift_reweighted_optimal_and_not_optimal :
    IsMaxWeightedCutBitstring fig4WeightedGraph
      (fun u : ↥({4, 5} ∪ {1, 2, 3} : Finset (Fin 6)) ↦ fig3SuboptimalLift u.1) ∧
    weightedCut fig3WeightedGraph fig3SuboptimalLift = 6 ∧
    ¬ IsMaxWeightedCutBitstring fig3WeightedGraph fig3SuboptimalLift := by
  have hproj : (fun u : ↥({4, 5} ∪ {1, 2, 3} : Finset (Fin 6)) ↦ fig3SuboptimalLift u.1) =
      fig4OptBitstring := rfl
  have hcut6 : weightedCut fig3WeightedGraph fig3SuboptimalLift = 6 := by
    rw [fig3WeightedGraph, weightedCut_ofSimpleGraph]
    exact_mod_cast (by decide : fig3Graph.cutEdgeCount
      (Finset.univ.filter fun v ↦ fig3SuboptimalLift v = true)
      (Finset.univ.filter fun v ↦ fig3SuboptimalLift v = false) = 6)
  refine ⟨hproj ▸ fig4WeightedGraph_maxWeightedCut_and_opt.2.2.1, hcut6, ?_⟩
  rw [isMaxWeightedCutBitstring_def, hcut6, fig3Graph_maxCutSize_and_maxWeightedCut.2]; norm_num

end WorkedExample

end Papers.arxiv_2306_00494
