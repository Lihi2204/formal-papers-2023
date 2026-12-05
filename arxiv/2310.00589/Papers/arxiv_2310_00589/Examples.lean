module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Sanand Amita Dilip, Chirayu D. Athalye,
   "Structural Controllability of Bilinear Systems on $\mathbb{SE(n)}$", arXiv:2310.00589,
   https://arxiv.org/abs/2310.00589, DOI: https://doi.org/10.1007/s00498-026-00442-2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_00589.Controllability

/-!
# Worked Examples, Figures, and Solid/Broken Closure Illustrations on `SE(3)`

This module formalizes the worked $\mathrm{SE}(3)$ examples illustrating structural
controllability and accessibility, solid/broken transitive closure iterations, and the contrast
with $\mathfrak{gl}(n)/\mathfrak{sl}(n)$ graphs.

## Main declarations

* `example31Pattern`, `example31Inputs`, `isSEStructurallyControllable_example31Pattern`,
  `isSEStructurallyAccessible_example31Pattern`, `connected_example31Pattern`,
  `lieSpan_example31Inputs_eq_top`, `isSEMStructurallyControllable_example31Pattern_three`.
* `example32Pattern`, `connected_patternGraph_example32Pattern`,
  `not_connected_patternRotationGraph_example32Pattern`,
  `patternTransitiveClosure_example32Pattern_ne_top`,
  `not_isSEStructurallyControllable_example32Pattern`,
  `not_isSEStructurallyAccessible_example32Pattern`.

## Source correspondence

From `struct_ctrl_bilinear1.tex` (`arXiv:2310.00589`):
* Section 3:
  `example31Pattern`, `pattern{Solid,Broken}EdgeSet_example31Pattern`,
  `graph{Solid,Broken}EdgeSet_example31_step{1,2}`,
  `patternTransitiveClosureIter_example31_{one_ne_top,two_eq_top}`,
  `patternTransitiveClosure_example31Pattern_eq_top`, `connected_example31Pattern`,
  `example31Inputs`, `lieSpan_example31Inputs_eq_top`,
  `isSEMStructurallyControllable_example31Pattern_three`.
* Section 3 & Remark A.1: `example32Pattern`,
  `pattern{Solid,Broken}EdgeSet_example32Pattern`, `connected_patternGraph_example32Pattern`,
  `not_connected_patternRotationGraph_example32Pattern`,
  `graph{Solid,Broken}EdgeSet_patternTransitiveClosure_example32Pattern`,
  `patternTransitiveClosure_example32Pattern_ne_top`,
  `not_isSEStructurally{Controllable,Accessible}_example32Pattern`, and realization lemmas.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_00589

open Matrix LieAlgebra.SpecialEuclidean PaperLib.Matrix PaperLib.LieAlgebra.SpecialEuclidean

/-! ### Private finite-graph helpers on `Fin 4` -/

private lemma patternGraph_adj_of_finset {Λ : SEPattern 3} {E : Finset (Sym2 (Fin 4))}
    (hrot : ∀ i j : Fin 3,
      ((i < j ∧ (i, j.castSucc) ∈ Λ) ∨ (j < i ∧ (j, i.castSucc) ∈ Λ)) ↔
        s(i.castSucc, j.castSucc) ∈ E)
    (htrans : ∀ k : Fin 3, (k, Fin.last 3) ∈ Λ ↔ s(k.castSucc, Fin.last 3) ∈ E)
    (hdiag : ∀ u : Fin 4, s(u, u) ∉ E) :
    ∀ u v : Fin 4, (patternGraph Λ).Adj u v ↔ s(u, v) ∈ E := by
  intro u v
  cases u using Fin.lastCases with
  | last => cases v using Fin.lastCases with
    | last => simp [hdiag]
    | cast j => rw [patternGraph_adj_last_castSucc, htrans j, Sym2.eq_swap]
  | cast i => cases v using Fin.lastCases with
    | last => rw [patternGraph_adj_castSucc_last, htrans i]
    | cast j => rw [patternGraph_adj_castSucc_castSucc, hrot i j]

private lemma sym2_mem_edgeSet_iff_fin4 {G : SimpleGraph (Fin 4)} {E : Finset (Sym2 (Fin 4))}
    (hG : ∀ u v : Fin 4, G.Adj u v ↔ s(u, v) ∈ E) : G.edgeSet = (E : Set (Sym2 (Fin 4))) := by
  ext e; refine Sym2.ind (fun u v ↦ ?_) e; rw [SimpleGraph.mem_edgeSet, Finset.mem_coe, hG]

private lemma graphSolidEdgeSet_eq_of_adj_fin4 {G : SimpleGraph (Fin 4)}
    {E : Finset (Sym2 (Fin 4))} (S : Finset (Sym2 (Fin 4)))
    (hG : ∀ u v : Fin 4, G.Adj u v ↔ s(u, v) ∈ E)
    (hS : ∀ u v : Fin 4, (∃ i j : Fin 3, s(u, v) = s(i.castSucc, j.castSucc) ∧
      s(i.castSucc, j.castSucc) ∈ E) ↔ s(u, v) ∈ S) :
    graphSolidEdgeSet G = (S : Set (Sym2 (Fin 4))) := by
  ext e; refine Sym2.ind (fun u v ↦ ?_) e
  rw [graphSolidEdgeSet_def, Set.mem_ofPred_eq, Finset.mem_coe, ← hS u v]
  exact ⟨fun ⟨i, j, hij, heq⟩ ↦ ⟨i, j, heq.symm, (hG i.castSucc j.castSucc).mp hij⟩,
    fun ⟨i, j, heq, hij⟩ ↦ ⟨i, j, (hG i.castSucc j.castSucc).mpr hij, heq.symm⟩⟩

private lemma graphBrokenEdgeSet_eq_of_adj_fin4 {G : SimpleGraph (Fin 4)}
    {E : Finset (Sym2 (Fin 4))} (B : Finset (Sym2 (Fin 4)))
    (hG : ∀ u v : Fin 4, G.Adj u v ↔ s(u, v) ∈ E)
    (hB : ∀ u v : Fin 4, (∃ k : Fin 3, s(u, v) = s(k.castSucc, Fin.last 3) ∧
      s(k.castSucc, Fin.last 3) ∈ E) ↔ s(u, v) ∈ B) :
    graphBrokenEdgeSet G = (B : Set (Sym2 (Fin 4))) := by
  ext e; refine Sym2.ind (fun u v ↦ ?_) e
  rw [graphBrokenEdgeSet_def, Set.mem_ofPred_eq, Finset.mem_coe, ← hB u v]
  exact ⟨fun ⟨k, hk, heq⟩ ↦ ⟨k, heq.symm, (hG k.castSucc (Fin.last 3)).mp hk⟩,
    fun ⟨k, heq, hk⟩ ↦ ⟨k, (hG k.castSucc (Fin.last 3)).mpr hk, heq.symm⟩⟩

private lemma seTransitiveClosureStep_adj_of_finset {G : SimpleGraph (Fin 4)}
    {E₁ E₂ : Finset (Sym2 (Fin 4))} (hG : ∀ u v : Fin 4, G.Adj u v ↔ s(u, v) ∈ E₁)
    (hstep : ∀ u v : Fin 4, (u ≠ v ∧ (s(u, v) ∈ E₁ ∨
      ∃ j : Fin 3, s(u, j.castSucc) ∈ E₁ ∧ s(j.castSucc, v) ∈ E₁)) ↔ s(u, v) ∈ E₂) :
    ∀ u v : Fin 4, (seTransitiveClosureStep G).Adj u v ↔ s(u, v) ∈ E₂ := by
  intro u v; rw [seTransitiveClosureStep_adj]; simp only [hG]; exact hstep u v

/-! ### Structurally controllable pattern on `SE(3)` and transitive closure steps -/

section Example31

/-- The three-edge interconnection pattern `{(0, 1), (1, 2), (0, 3)}` on `SE(3)`. -/
def example31Pattern : SEPattern 3 := {(0, 1), (1, 2), (0, 3)}

theorem example31Pattern_def : example31Pattern = {(0, 1), (1, 2), (0, 3)} := by rfl

@[simp, grind =] theorem mem_example31Pattern_iff {p : Fin 3 × Fin 4} :
    p ∈ example31Pattern ↔ p = (0, 1) ∨ p = (1, 2) ∨ p = (0, 3) := by
  rw [example31Pattern_def]; simp only [Finset.mem_insert, Finset.mem_singleton]

theorem isUpperSEPattern_example31Pattern : IsUpperSEPattern example31Pattern := by
  rw [isUpperSEPattern_iff_castSucc_lt]; intro p hp
  rcases mem_example31Pattern_iff.mp hp with rfl | rfl | rfl <;> decide

@[simp] theorem upperSEPattern_example31Pattern :
    upperSEPattern example31Pattern = example31Pattern :=
  upperSEPattern_eq_self_iff.mpr isUpperSEPattern_example31Pattern

theorem card_example31Pattern : example31Pattern.card = 3 := by rw [example31Pattern_def]; decide

theorem finrank_patternSubspace_example31Pattern :
    Module.finrank ℝ (patternSubspace example31Pattern) = 3 := by
  rw [finrank_patternSubspace isUpperSEPattern_example31Pattern, card_example31Pattern]

theorem patternGraph_example31Pattern_adj (u v : Fin 4) :
    (patternGraph example31Pattern).Adj u v ↔
      s(u, v) ∈ ({s(0, 1), s(1, 2), s(0, 3)} : Finset (Sym2 (Fin 4))) := by
  refine patternGraph_adj_of_finset ?_ ?_ (by decide) u v
  · intro i j; rw [example31Pattern_def]; fin_cases i <;> fin_cases j <;> decide
  · intro k; rw [example31Pattern_def]; fin_cases k <;> decide

/-- Solid rotation edges of `patternGraph example31Pattern`. -/
theorem patternSolidEdgeSet_example31Pattern :
    patternSolidEdgeSet example31Pattern = {s(0, 1), s(1, 2)} := by
  rw [patternSolidEdgeSet_def, ← graphSolidEdgeSet_subspaceGraph, ← patternGraph_def]
  simpa only [Finset.coe_insert, Finset.coe_singleton] using graphSolidEdgeSet_eq_of_adj_fin4
    {s(0, 1), s(1, 2)} patternGraph_example31Pattern_adj (by decide)

/-- Broken translation edges of `patternGraph example31Pattern`. -/
theorem patternBrokenEdgeSet_example31Pattern :
    patternBrokenEdgeSet example31Pattern = {s(0, 3)} := by
  rw [patternBrokenEdgeSet_def, ← graphBrokenEdgeSet_subspaceGraph, ← patternGraph_def]
  simpa only [Finset.coe_singleton] using
    graphBrokenEdgeSet_eq_of_adj_fin4 {s(0, 3)} patternGraph_example31Pattern_adj (by decide)

theorem patternTransitiveClosureIter_example31_one_adj (u v : Fin 4) :
    (patternTransitiveClosureIter example31Pattern 1).Adj u v ↔
      s(u, v) ∈ ({s(0, 1), s(1, 2), s(0, 2), s(0, 3), s(1, 3)} : Finset (Sym2 (Fin 4))) := by
  rw [patternTransitiveClosureIter_succ, patternTransitiveClosureIter_zero]
  refine seTransitiveClosureStep_adj_of_finset patternGraph_example31Pattern_adj ?_ u v
  intro a b; fin_cases a <;> fin_cases b <;> decide

/-- Solid rotation edges at closure step `1` of `example31Pattern`. -/
theorem graphSolidEdgeSet_example31_step1 :
    graphSolidEdgeSet (patternTransitiveClosureIter example31Pattern 1) =
      {s(0, 1), s(1, 2), s(0, 2)} := by
  simpa only [Finset.coe_insert, Finset.coe_singleton] using graphSolidEdgeSet_eq_of_adj_fin4
    {s(0, 1), s(1, 2), s(0, 2)} patternTransitiveClosureIter_example31_one_adj (by decide)

/-- Broken translation edges at closure step `1` of `example31Pattern`. -/
theorem graphBrokenEdgeSet_example31_step1 :
    graphBrokenEdgeSet (patternTransitiveClosureIter example31Pattern 1) =
      {s(0, 3), s(1, 3)} := by
  simpa only [Finset.coe_insert, Finset.coe_singleton] using graphBrokenEdgeSet_eq_of_adj_fin4
    {s(0, 3), s(1, 3)} patternTransitiveClosureIter_example31_one_adj (by decide)

theorem not_adj_2_3_patternTransitiveClosureIter_example31_one :
    ¬ (patternTransitiveClosureIter example31Pattern 1).Adj 2 3 := by
  rw [patternTransitiveClosureIter_example31_one_adj]; decide

/-- The first-step transitive closure of `example31Pattern` is not yet complete. -/
theorem patternTransitiveClosureIter_example31_one_ne_top :
    patternTransitiveClosureIter example31Pattern 1 ≠ ⊤ := fun htop ↦
  not_adj_2_3_patternTransitiveClosureIter_example31_one
    (htop ▸ (by simp : (⊤ : SimpleGraph (Fin 4)).Adj 2 3))

theorem patternTransitiveClosureIter_example31_two_adj (u v : Fin 4) :
    (patternTransitiveClosureIter example31Pattern 2).Adj u v ↔ s(u, v) ∈
      ({s(0, 1), s(1, 2), s(0, 2), s(0, 3), s(1, 3), s(2, 3)} : Finset (Sym2 (Fin 4))) := by
  rw [patternTransitiveClosureIter_succ]
  refine seTransitiveClosureStep_adj_of_finset
    patternTransitiveClosureIter_example31_one_adj ?_ u v
  intro a b; fin_cases a <;> fin_cases b <;> decide

/-- Solid rotation edges at closure step `2` of `example31Pattern`. -/
theorem graphSolidEdgeSet_example31_step2 :
    graphSolidEdgeSet (patternTransitiveClosureIter example31Pattern 2) =
      {s(0, 1), s(1, 2), s(0, 2)} := by
  simpa only [Finset.coe_insert, Finset.coe_singleton] using graphSolidEdgeSet_eq_of_adj_fin4
    {s(0, 1), s(1, 2), s(0, 2)} patternTransitiveClosureIter_example31_two_adj (by decide)

/-- Broken translation edges at closure step `2` of `example31Pattern`. -/
theorem graphBrokenEdgeSet_example31_step2 :
    graphBrokenEdgeSet (patternTransitiveClosureIter example31Pattern 2) =
      {s(0, 3), s(1, 3), s(2, 3)} := by
  simpa only [Finset.coe_insert, Finset.coe_singleton] using graphBrokenEdgeSet_eq_of_adj_fin4
    {s(0, 3), s(1, 3), s(2, 3)} patternTransitiveClosureIter_example31_two_adj (by decide)

/-- At step `2`, the transitive closure of `example31Pattern` equals the complete graph `⊤`. -/
theorem patternTransitiveClosureIter_example31_two_eq_top :
    patternTransitiveClosureIter example31Pattern 2 = ⊤ := by
  ext u v; rw [patternTransitiveClosureIter_example31_two_adj, SimpleGraph.top_adj]
  revert u v; decide

/-- The full transitive closure `patternTransitiveClosure example31Pattern` equals `⊤`. -/
theorem patternTransitiveClosure_example31Pattern_eq_top :
    patternTransitiveClosure example31Pattern = ⊤ := by
  rw [patternTransitiveClosure_def, patternTransitiveClosureIter_def]
  exact top_unique <|
    (le_of_eq (patternTransitiveClosureIter_example31_two_eq_top.symm.trans
      (patternTransitiveClosureIter_def _ 2))).trans
      (seTransitiveClosureIter_mono (patternGraph example31Pattern) (by decide : 2 ≤ 3))

theorem derivedDistribution_example31_two_eq_top :
    derivedDistribution (patternSubspace example31Pattern) 2 = ⊤ := by
  rw [← graphSubspace_patternTransitiveClosureIter,
    patternTransitiveClosureIter_example31_two_eq_top, graphSubspace_eq_top_iff]

/-- The pattern `example31Pattern` is structurally controllable on `SE(3)`. -/
theorem isSEStructurallyControllable_example31Pattern :
    IsSEStructurallyControllable example31Pattern :=
  (isSEStructurallyControllable_iff_patternTransitiveClosure_eq_top example31Pattern).mpr
    patternTransitiveClosure_example31Pattern_eq_top

/-- The pattern `example31Pattern` is structurally accessible on `SE(3)`. -/
theorem isSEStructurallyAccessible_example31Pattern :
    IsSEStructurallyAccessible example31Pattern :=
  (isSEStructurallyAccessible_iff_patternTransitiveClosure_eq_top example31Pattern).mpr
    patternTransitiveClosure_example31Pattern_eq_top

/-- Both `patternGraph example31Pattern` and its rotation subgraph are connected. -/
theorem connected_example31Pattern :
    (patternGraph example31Pattern).Connected ∧
      (patternRotationGraph example31Pattern).Connected :=
  (isSEStructurallyControllable_iff_connected (by decide) example31Pattern).mp
    isSEStructurallyControllable_example31Pattern

/-- Explicit three-input realization `B₁ = Ω̃₁₂`, `B₂ = Ω̃₂₃`, `B₃ = E₁₄` in `se 3`. -/
def example31Inputs : Fin 3 → se 3
  | 0 => seRotGenLie 0 1
  | 1 => seRotGenLie 1 2
  | 2 => seTransGenLie 0

theorem example31Inputs_def :
    example31Inputs = fun i : Fin 3 ↦ match i with
      | 0 => seRotGenLie 0 1 | 1 => seRotGenLie 1 2 | 2 => seTransGenLie 0 := by
  funext i; fin_cases i <;> rfl

@[simp, grind =] theorem example31Inputs_zero : example31Inputs 0 = seRotGenLie 0 1 := by rfl

@[simp, grind =] theorem example31Inputs_one : example31Inputs 1 = seRotGenLie 1 2 := by rfl

@[simp, grind =] theorem example31Inputs_two : example31Inputs 2 = seTransGenLie 0 := by rfl

theorem example31Inputs_mem_patternSubspace :
    ∀ i : Fin 3, example31Inputs i ∈ patternSubspace example31Pattern := by
  intro i; fin_cases i
  · change example31Inputs 0 ∈ patternSubspace example31Pattern
    rw [example31Inputs_zero, seRotGenLie_mem_patternSubspace_iff (by decide : (0 : Fin 3) < 1)]
    exact mem_example31Pattern_iff.mpr (Or.inl rfl)
  · change example31Inputs 1 ∈ patternSubspace example31Pattern
    rw [example31Inputs_one, seRotGenLie_mem_patternSubspace_iff (by decide : (1 : Fin 3) < 2)]
    exact mem_example31Pattern_iff.mpr (Or.inr (Or.inl rfl))
  · change example31Inputs 2 ∈ patternSubspace example31Pattern
    rw [example31Inputs_two, seTransGenLie_mem_patternSubspace_iff]
    exact mem_example31Pattern_iff.mpr (Or.inr (Or.inr rfl))

/-- The Lie subalgebra generated by `example31Inputs` equals all of `se 3`. -/
theorem lieSpan_example31Inputs_eq_top :
    LieSubalgebra.lieSpan ℝ (se 3) (Set.range example31Inputs) = ⊤ := by
  let L := LieSubalgebra.lieSpan ℝ (se 3) (Set.range example31Inputs)
  have h01 : seRotGenLie (0 : Fin 3) 1 ∈ L := LieSubalgebra.subset_lieSpan ⟨0, rfl⟩
  have h12 : seRotGenLie (1 : Fin 3) 2 ∈ L := LieSubalgebra.subset_lieSpan ⟨1, rfl⟩
  have ht0 : seTransGenLie (0 : Fin 3) ∈ L := LieSubalgebra.subset_lieSpan ⟨2, rfl⟩
  have h02 : seRotGenLie (0 : Fin 3) 2 ∈ L := by
    rw [← bracket_seRotGenLie_adjacent (by decide : (0 : Fin 3) ≠ 1)
      (by decide : (1 : Fin 3) ≠ 2)]
    exact L.lie_mem h01 h12
  have ht1 : seTransGenLie (1 : Fin 3) ∈ L := by
    rw [← neg_neg (seTransGenLie (1 : Fin 3)),
      ← bracket_seRotGenLie_seTransGenLie_left (by decide : (0 : Fin 3) ≠ 1)]
    exact L.neg_mem (L.lie_mem h01 ht0)
  have ht2 : seTransGenLie (2 : Fin 3) ∈ L := by
    rw [← neg_neg (seTransGenLie (2 : Fin 3)),
      ← bracket_seRotGenLie_seTransGenLie_left (by decide : (1 : Fin 3) ≠ 2)]
    exact L.neg_mem (L.lie_mem h12 ht1)
  rw [eq_top_iff]; intro X _; rw [se_eq_sum_generators X]
  refine L.add_mem
    (Submodule.sum_mem L.toSubmodule fun p _ ↦ Submodule.smul_mem L.toSubmodule _ ?_)
    (Submodule.sum_mem L.toSubmodule fun k _ ↦ Submodule.smul_mem L.toSubmodule _ ?_)
  · rcases p with ⟨⟨i, j⟩, hij⟩; fin_cases i <;> fin_cases j <;> simp at hij
    exacts [h01, h02, h12]
  · fin_cases k; exacts [ht0, ht1, ht2]

theorem isSEDriftlessControllable_example31Inputs : IsSEDriftlessControllable example31Inputs :=
  (isSEDriftlessControllable_iff_lieSpan_eq_top example31Inputs).mpr
    lieSpan_example31Inputs_eq_top

theorem isMatrixODEControllable_example31Inputs :
    IsMatrixODEControllable (Matrix.specialEuclideanSubgroup 3) 0 (fun i ↦ (example31Inputs i).1) :=
  (isSEDriftlessControllable_iff_ode example31Inputs).mp isSEDriftlessControllable_example31Inputs

/-- The pattern `example31Pattern` is `3`-structurally controllable on `SE(3)`. -/
theorem isSEMStructurallyControllable_example31Pattern_three :
    IsSEMStructurallyControllable example31Pattern 3 :=
  (isSEMStructurallyControllable_def example31Pattern 3).mpr
    ⟨by decide, example31Inputs, example31Inputs_mem_patternSubspace,
      isSEDriftlessControllable_example31Inputs⟩

theorem isSEMStructurallyAccessible_example31Pattern_three :
    IsSEMStructurallyAccessible example31Pattern 3 := by
  refine (isSEMStructurallyAccessible_def example31Pattern 3).mpr
    ⟨by decide, 0, example31Inputs, zero_mem _, example31Inputs_mem_patternSubspace, ?_⟩
  rw [isSEDriftAccessible_iff_lieSpan_eq_top, eq_top_iff, ← lieSpan_example31Inputs_eq_top]
  exact LieSubalgebra.lieSpan_mono (Set.subset_insert _ _)

end Example31

/-! ### Structurally uncontrollable pattern on `SE(3)` and solid/broken closure contrast -/

section Example32

/-- The three-edge interconnection pattern `{(0, 3), (2, 3), (0, 1)}` on `SE(3)`. -/
def example32Pattern : SEPattern 3 := {(0, 3), (2, 3), (0, 1)}

theorem example32Pattern_def : example32Pattern = {(0, 3), (2, 3), (0, 1)} := by rfl

@[simp, grind =] theorem mem_example32Pattern_iff {p : Fin 3 × Fin 4} :
    p ∈ example32Pattern ↔ p = (0, 3) ∨ p = (2, 3) ∨ p = (0, 1) := by
  rw [example32Pattern_def]; simp only [Finset.mem_insert, Finset.mem_singleton]

theorem isUpperSEPattern_example32Pattern : IsUpperSEPattern example32Pattern := by
  rw [isUpperSEPattern_iff_castSucc_lt]; intro p hp
  rcases mem_example32Pattern_iff.mp hp with rfl | rfl | rfl <;> decide

@[simp] theorem upperSEPattern_example32Pattern :
    upperSEPattern example32Pattern = example32Pattern :=
  upperSEPattern_eq_self_iff.mpr isUpperSEPattern_example32Pattern

theorem card_example32Pattern : example32Pattern.card = 3 := by rw [example32Pattern_def]; decide

theorem finrank_patternSubspace_example32Pattern :
    Module.finrank ℝ (patternSubspace example32Pattern) = 3 := by
  rw [finrank_patternSubspace isUpperSEPattern_example32Pattern, card_example32Pattern]

theorem patternGraph_example32Pattern_adj (u v : Fin 4) :
    (patternGraph example32Pattern).Adj u v ↔
      s(u, v) ∈ ({s(0, 1), s(0, 3), s(2, 3)} : Finset (Sym2 (Fin 4))) := by
  refine patternGraph_adj_of_finset ?_ ?_ (by decide) u v
  · intro i j; rw [example32Pattern_def]; fin_cases i <;> fin_cases j <;> decide
  · intro k; rw [example32Pattern_def]; fin_cases k <;> decide

/-- Solid rotation edges of `patternGraph example32Pattern`. -/
theorem patternSolidEdgeSet_example32Pattern :
    patternSolidEdgeSet example32Pattern = {s(0, 1)} := by
  rw [patternSolidEdgeSet_def, ← graphSolidEdgeSet_subspaceGraph, ← patternGraph_def]
  simpa only [Finset.coe_singleton] using
    graphSolidEdgeSet_eq_of_adj_fin4 {s(0, 1)} patternGraph_example32Pattern_adj (by decide)

/-- Broken translation edges of `patternGraph example32Pattern`. -/
theorem patternBrokenEdgeSet_example32Pattern :
    patternBrokenEdgeSet example32Pattern = {s(0, 3), s(2, 3)} := by
  rw [patternBrokenEdgeSet_def, ← graphBrokenEdgeSet_subspaceGraph, ← patternGraph_def]
  simpa only [Finset.coe_insert, Finset.coe_singleton] using graphBrokenEdgeSet_eq_of_adj_fin4
    {s(0, 3), s(2, 3)} patternGraph_example32Pattern_adj (by decide)

/-- Vertices `0` and `2` are reachable in `patternGraph example32Pattern` via `0 - 3 - 2`. -/
theorem reachable_0_2_patternGraph_example32Pattern :
    (patternGraph example32Pattern).Reachable 0 2 :=
  ((patternGraph_example32Pattern_adj 0 3).mpr (by decide)).reachable.trans
    ((patternGraph_example32Pattern_adj 3 2).mpr (by decide)).reachable

/-- The pattern graph `patternGraph example32Pattern` is connected on `Fin 4`. -/
theorem connected_patternGraph_example32Pattern : (patternGraph example32Pattern).Connected := by
  refine ((patternGraph example32Pattern).connected_iff_exists_forall_reachable).mpr
    ⟨0, fun u ↦ ?_⟩
  fin_cases u
  · exact SimpleGraph.Reachable.rfl
  · exact ((patternGraph_example32Pattern_adj 0 1).mpr (by decide)).reachable
  · exact reachable_0_2_patternGraph_example32Pattern
  · exact ((patternGraph_example32Pattern_adj 0 3).mpr (by decide)).reachable

theorem not_reachable_0_2_patternRotationGraph_example32Pattern :
    ¬ (patternRotationGraph example32Pattern).Reachable 0 2 := by
  rintro ⟨w⟩
  cases hrev : w.reverse with
  | @cons _ v _ hadj _ =>
    have hadj' : (patternGraph example32Pattern).Adj (2 : Fin 3).castSucc v.castSucc :=
      patternRotationGraph_adj.mp hadj
    rw [patternGraph_example32Pattern_adj] at hadj'
    fin_cases v <;> exact absurd hadj' (by decide)

/-- The rotation subgraph `patternRotationGraph example32Pattern` is not connected. -/
theorem not_connected_patternRotationGraph_example32Pattern :
    ¬ (patternRotationGraph example32Pattern).Connected := fun hconn ↦
  not_reachable_0_2_patternRotationGraph_example32Pattern (hconn.preconnected 0 2)

theorem patternTransitiveClosureIter_example32_one_adj (u v : Fin 4) :
    (patternTransitiveClosureIter example32Pattern 1).Adj u v ↔
      s(u, v) ∈ ({s(0, 1), s(0, 3), s(1, 3), s(2, 3)} : Finset (Sym2 (Fin 4))) := by
  rw [patternTransitiveClosureIter_succ, patternTransitiveClosureIter_zero]
  refine seTransitiveClosureStep_adj_of_finset patternGraph_example32Pattern_adj ?_ u v
  intro a b; fin_cases a <;> fin_cases b <;> decide

private lemma patternTransitiveClosureIter_example32_two_eq_one :
    patternTransitiveClosureIter example32Pattern 2 =
      patternTransitiveClosureIter example32Pattern 1 := by
  ext u v; rw [patternTransitiveClosureIter_succ]
  refine (seTransitiveClosureStep_adj_of_finset patternTransitiveClosureIter_example32_one_adj
    ?_ u v).trans (patternTransitiveClosureIter_example32_one_adj u v).symm
  intro a b; fin_cases a <;> fin_cases b <;> decide

theorem patternTransitiveClosure_example32Pattern_eq_step1 :
    patternTransitiveClosure example32Pattern =
      patternTransitiveClosureIter example32Pattern 1 := by
  rw [patternTransitiveClosure_def]
  change patternTransitiveClosureIter example32Pattern (2 + 1) =
    patternTransitiveClosureIter example32Pattern 1
  rw [patternTransitiveClosureIter_succ, patternTransitiveClosureIter_example32_two_eq_one,
    ← patternTransitiveClosureIter_succ]
  exact patternTransitiveClosureIter_example32_two_eq_one

/-- Solid rotation edges of `patternTransitiveClosure example32Pattern`. -/
theorem graphSolidEdgeSet_patternTransitiveClosure_example32Pattern :
    graphSolidEdgeSet (patternTransitiveClosure example32Pattern) = {s(0, 1)} := by
  rw [patternTransitiveClosure_example32Pattern_eq_step1]
  simpa only [Finset.coe_singleton] using graphSolidEdgeSet_eq_of_adj_fin4 {s(0, 1)}
    patternTransitiveClosureIter_example32_one_adj (by decide)

/-- Broken translation edges of `patternTransitiveClosure example32Pattern`. -/
theorem graphBrokenEdgeSet_patternTransitiveClosure_example32Pattern :
    graphBrokenEdgeSet (patternTransitiveClosure example32Pattern) =
      {s(0, 3), s(1, 3), s(2, 3)} := by
  rw [patternTransitiveClosure_example32Pattern_eq_step1]
  simpa only [Finset.coe_insert, Finset.coe_singleton] using graphBrokenEdgeSet_eq_of_adj_fin4
    {s(0, 3), s(1, 3), s(2, 3)} patternTransitiveClosureIter_example32_one_adj (by decide)

/-- Vertices `0` and `2` are not adjacent in `patternTransitiveClosure example32Pattern`. -/
theorem not_adj_0_2_patternTransitiveClosure_example32Pattern :
    ¬ (patternTransitiveClosure example32Pattern).Adj 0 2 := by
  rw [patternTransitiveClosure_example32Pattern_eq_step1,
    patternTransitiveClosureIter_example32_one_adj]; decide

/-- The solid/broken transitive closure of `example32Pattern` is strictly smaller than `⊤`. -/
theorem patternTransitiveClosure_example32Pattern_ne_top :
    patternTransitiveClosure example32Pattern ≠ ⊤ := fun htop ↦
  not_adj_0_2_patternTransitiveClosure_example32Pattern
    (htop ▸ (by simp : (⊤ : SimpleGraph (Fin 4)).Adj 0 2))

theorem bracket_example32_broken_gens_eq_zero :
    ⁅seTransGenLie (0 : Fin 3), seTransGenLie (2 : Fin 3)⁆ = 0 := bracket_seTransGenLie 0 2

theorem seRotGenLie_0_2_notMem_lieSpan_example32Pattern :
    seRotGenLie (0 : Fin 3) 2 ∉
      LieSubalgebra.lieSpan ℝ (se 3) (patternSubspace example32Pattern : Set (se 3)) := by
  intro hmem
  have hmem' : seRotGenLie (0 : Fin 3) 2 ∈
      graphSubspace (patternTransitiveClosure example32Pattern) := by
    rw [patternTransitiveClosure_def, graphSubspace_patternTransitiveClosureIter,
      ← lieSpan_patternSubspace_toSubmodule_eq]
    exact hmem
  rw [seRotGenLie_mem_graphSubspace_iff (by decide : (0 : Fin 3) ≠ 2)] at hmem'
  exact not_adj_0_2_patternTransitiveClosure_example32Pattern hmem'

theorem lieSpan_patternSubspace_example32Pattern_ne_top :
    LieSubalgebra.lieSpan ℝ (se 3) (patternSubspace example32Pattern : Set (se 3)) ≠ ⊤ := fun h ↦
  seRotGenLie_0_2_notMem_lieSpan_example32Pattern (by rw [h]; trivial)

theorem finrank_lieSpan_patternSubspace_example32Pattern :
    Module.finrank ℝ (LieSubalgebra.lieSpan ℝ (se 3)
      (patternSubspace example32Pattern : Set (se 3))).toSubmodule = 4 := by
  rw [lieSpan_patternSubspace_toSubmodule_eq, ← graphSubspace_patternTransitiveClosureIter,
    ← patternTransitiveClosure_def, finrank_graphSubspace,
    patternTransitiveClosure_example32Pattern_eq_step1,
    sym2_mem_edgeSet_iff_fin4 patternTransitiveClosureIter_example32_one_adj]
  simp only [Nat.card_eq_fintype_card]; decide

/-- The pattern `example32Pattern` is not structurally controllable on `SE(3)`. -/
theorem not_isSEStructurallyControllable_example32Pattern :
    ¬ IsSEStructurallyControllable example32Pattern := by
  rw [isSEStructurallyControllable_iff_connected (by decide)]
  exact fun ⟨_, hrot⟩ ↦ not_connected_patternRotationGraph_example32Pattern hrot

/-- The pattern `example32Pattern` is not structurally accessible on `SE(3)`. -/
theorem not_isSEStructurallyAccessible_example32Pattern :
    ¬ IsSEStructurallyAccessible example32Pattern := by
  rw [isSEStructurallyAccessible_iff_isSEStructurallyControllable]
  exact not_isSEStructurallyControllable_example32Pattern

/-- Every numerical realization in `patternSubspace example32Pattern` fails controllability. -/
theorem not_isSEDriftlessControllable_of_mem_example32Pattern {m : ℕ} (B : Fin m → se 3)
    (hB : ∀ i, B i ∈ patternSubspace example32Pattern) : ¬ IsSEDriftlessControllable B := by
  intro hctrl; rw [isSEDriftlessControllable_iff_lieSpan_eq_top] at hctrl
  apply lieSpan_patternSubspace_example32Pattern_ne_top
  rw [eq_top_iff, ← hctrl]; exact LieSubalgebra.lieSpan_mono (by rintro _ ⟨i, rfl⟩; exact hB i)

theorem not_isMatrixODEControllable_of_mem_example32Pattern {m : ℕ} (B : Fin m → se 3)
    (hB : ∀ i, B i ∈ patternSubspace example32Pattern) :
    ¬ IsMatrixODEControllable (Matrix.specialEuclideanSubgroup 3) 0 (fun i ↦ (B i).1) := by
  rw [← isSEDriftlessControllable_iff_ode]
  exact not_isSEDriftlessControllable_of_mem_example32Pattern B hB

theorem not_isSEMStructurallyControllable_example32Pattern (m : ℕ) :
    ¬ IsSEMStructurallyControllable example32Pattern m := fun hm ↦
  not_isSEStructurallyControllable_example32Pattern
    ((isSEStructurallyControllable_def example32Pattern).mpr ⟨m, hm⟩)

/-- Every numerical realization in `patternSubspace example32Pattern` fails accessibility. -/
theorem not_isSEDriftAccessible_of_mem_example32Pattern {m : ℕ} (B₀ : se 3) (B : Fin m → se 3)
    (hB₀ : B₀ ∈ patternSubspace example32Pattern)
    (hB : ∀ i, B i ∈ patternSubspace example32Pattern) : ¬ IsSEDriftAccessible B₀ B := by
  intro hacc; rw [isSEDriftAccessible_iff_lieSpan_eq_top] at hacc
  apply lieSpan_patternSubspace_example32Pattern_ne_top
  rw [eq_top_iff, ← hacc]; refine LieSubalgebra.lieSpan_mono ?_
  rintro _ (rfl | ⟨i, rfl⟩); exacts [hB₀, hB i]

theorem not_isMatrixODEAccessible_of_mem_example32Pattern {m : ℕ} (B₀ : se 3) (B : Fin m → se 3)
    (hB₀ : B₀ ∈ patternSubspace example32Pattern)
    (hB : ∀ i, B i ∈ patternSubspace example32Pattern) :
    ¬ IsMatrixODEAccessible (Matrix.specialEuclideanSubgroup 3) B₀.1 (fun i ↦ (B i).1) := by
  rw [← isSEDriftAccessible_iff_ode]
  exact not_isSEDriftAccessible_of_mem_example32Pattern B₀ B hB₀ hB

theorem not_isSEMStructurallyAccessible_example32Pattern (m : ℕ) :
    ¬ IsSEMStructurallyAccessible example32Pattern m := fun hm ↦
  not_isSEStructurallyAccessible_example32Pattern
    ((isSEStructurallyAccessible_def example32Pattern).mpr ⟨m, hm⟩)

end Example32

end Papers.arxiv_2310_00589
