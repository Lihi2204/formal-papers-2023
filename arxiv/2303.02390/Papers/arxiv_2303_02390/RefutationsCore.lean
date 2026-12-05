module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Manoussakis, "Efficient maximal
   cliques enumeration in weakly closed graphs", arXiv:2303.02390,
   https://arxiv.org/abs/2303.02390. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_02390.MoonMoserFox

import Mathlib.Tactic.FinCases

/-!
# Core Algorithmic Refutations (`arXiv:2303.02390`)

Unconditionally refutes the core algorithmic correctness claims of `arXiv:2303.02390` on concrete
small `c`-closed graphs under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Algorithm 2 (`CClosedClique2`, `main.tex:198-212`) exactness**: `refute_alg2_exactness_paw` on
  the 4-vertex `2`-closed paw graph `graphPaw`, even when `DoubleScan` is replaced by an exact
  maximal-clique oracle for `G_{v_i}`.
- **Theorem 4 (`\label{mainth}`, `main.tex:176-180`)**: `refute_theorem_mainth` on the 7-vertex
  `3`-closed graph `graphG7` under both `stepUnionGraph` and `stepInducedGraph`.
- **Theorem 5 (`\label{cor}`, `main.tex:305-312`)**:
  - `refute_theorem_cor_G7` on `graphG7` (`3`-closed; fails both soundness and completeness for
    every ordering `us` of `A_0` and every linear order `ord`),
  - `refute_theorem_cor_G8` on `graphG8` (`4`-closed, where Theorem 4 *does* hold and `{0,1,2,3}`
    is a genuine Type-3 maximal clique): fails soundness for **every** `us` and **every** `ord`,
    for both the exact stateful `doubleScanCliques` and the stronger `doubleScanIdealized`,
  - `refute_cor_proof_prefix_claim` on `graphGPref` (`4`-closed, 8 vertices), refuting the key
    prefix assertion in `main.tex:311` under every valid `IsValidSigmaC` ordering.
-/

public section

namespace Papers.arxiv_2303_02390

/-! ### Concrete Counterexample Graphs -/

section ConcreteGraphs

/-- Symmetric irreflexive simple graph built from a Boolean relation on `Fin m`. -/
@[expose] def mkFinGraph {m : ℕ} (adj : Fin m → Fin m → Bool) : SimpleGraph (Fin m) where
  Adj u v := u ≠ v ∧ (adj u v = true ∨ adj v u = true)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidability of adjacency for `mkFinGraph`. -/
instance instDecidableRelMkFinGraph {m : ℕ} (adj : Fin m → Fin m → Bool) :
    DecidableRel (mkFinGraph adj).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ (adj u v = true ∨ adj v u = true)))

/-- The 4-vertex `2`-closed paw graph (`0 = v`, `1 = w`, `2 = a`, `3 = u`): triangle `{0,1,2}`
plus pendant edge `{2,3}`. -/
@[expose] def graphPaw : SimpleGraph (Fin 4) :=
  mkFinGraph fun u v ↦
    (u == 0 && (v == 1 || v == 2)) || (u == 1 && v == 2) || (u == 2 && v == 3)

/-- Decidability of adjacency for `graphPaw`. -/
instance instDecidableRelGraphPaw : DecidableRel graphPaw.Adj :=
  instDecidableRelMkFinGraph _

/-- The 7-vertex `3`-closed graph `G_7` (`0 = v`, `1 = a`, `2 = b`, `3 = c`, `4 = u₁`, `5 = u₂`,
`6 = u₃`): triangle `{1,2,3}`, `0` adjacent to `{1,2,3}`, `4` to `{1,2}`, `5` to `{2,3}`, `6` to
`{1,3}`. -/
@[expose] def graphG7 : SimpleGraph (Fin 7) :=
  mkFinGraph fun u v ↦
    (u == 0 && (v == 1 || v == 2 || v == 3)) ||
    (u == 1 && (v == 2 || v == 3)) || (u == 2 && v == 3) ||
    (u == 4 && (v == 1 || v == 2)) ||
    (u == 5 && (v == 2 || v == 3)) ||
    (u == 6 && (v == 1 || v == 3))

/-- Decidability of adjacency for `graphG7`. -/
instance instDecidableRelGraphG7 : DecidableRel graphG7.Adj :=
  instDecidableRelMkFinGraph _

/-- The 8-vertex `4`-closed graph `G_8`: `G_7` plus vertex `7 = u₄` adjacent to `{1,2,3}`. -/
@[expose] def graphG8 : SimpleGraph (Fin 8) :=
  mkFinGraph fun u v ↦
    (u == 0 && (v == 1 || v == 2 || v == 3)) ||
    (u == 1 && (v == 2 || v == 3)) || (u == 2 && v == 3) ||
    (u == 4 && (v == 1 || v == 2)) ||
    (u == 5 && (v == 2 || v == 3)) ||
    (u == 6 && (v == 1 || v == 3)) ||
    (u == 7 && (v == 1 || v == 2 || v == 3))

/-- Decidability of adjacency for `graphG8`. -/
instance instDecidableRelGraphG8 : DecidableRel graphG8.Adj :=
  instDecidableRelMkFinGraph _

/-- The 8-vertex `4`-closed graph `G_pref` (`0 = v`, `1 = a`, `2 = b`, `3 = c`, `4 = u₁`, `5 = u₂`,
`6 = u₃`, `7 = u₄`): triangle `{1,2,3}`, `0` adjacent to `{1,2,3}`, `4` to `{1}`, `5` to `{2}`,
`6` to `{1,3}`, `7` to `{1,2,3}`. -/
@[expose] def graphGPref : SimpleGraph (Fin 8) :=
  mkFinGraph fun u v ↦
    (u == 0 && (v == 1 || v == 2 || v == 3)) ||
    (u == 1 && (v == 2 || v == 3)) || (u == 2 && v == 3) ||
    (u == 4 && v == 1) ||
    (u == 5 && v == 2) ||
    (u == 6 && (v == 1 || v == 3)) ||
    (u == 7 && (v == 1 || v == 2 || v == 3))

/-- Decidability of adjacency for `graphGPref`. -/
instance instDecidableRelGraphGPref : DecidableRel graphGPref.Adj :=
  instDecidableRelMkFinGraph _

/-- Decidable verification criterion for `IsCClosed` on finite graphs `Fin m`. -/
private lemma isCClosed_of_card_filter_lt {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (c : ℕ) (h : ∀ u v : Fin m, u ≠ v → ¬ G.Adj u v →
      (Finset.univ.filter fun w : Fin m ↦ G.Adj u w ∧ G.Adj v w).card < c) :
    IsCClosed G c := by
  rw [isCClosed_iff_commonNeighborCount]
  intro u v hne hcnt
  by_contra hna
  have hlt := h u v hne hna
  have heq : G.commonNeighborCount u v =
      (Finset.univ.filter fun w : Fin m ↦ G.Adj u w ∧ G.Adj v w).card := by
    rw [SimpleGraph.commonNeighborCount_def]
    apply congrArg Finset.card
    ext w
    simp [SimpleGraph.mem_commonNeighborFinset]
  omega

/-- Decidable verification of `stepNonNeighbors` under `Equiv.refl`. -/
private lemma stepNonNeighbors_eq_of_forall {m : ℕ} (G : SimpleGraph (Fin m))
    [DecidableRel G.Adj] (i : Fin m) (S : Finset (Fin m))
    (h : ∀ u : Fin m, u ∈ S ↔ i < u ∧ ¬ G.Adj i u) :
    stepNonNeighbors G (Equiv.refl (Fin m)) i = S := by
  ext u
  rw [mem_stepNonNeighbors_iff]
  simpa using (h u).symm

/-- Decidable verification of `stepWedgeNeighbors` under `Equiv.refl`. -/
private lemma stepWedgeNeighbors_eq_of_forall {m : ℕ} (G : SimpleGraph (Fin m))
    [DecidableRel G.Adj] (i : Fin m) (u : Fin m) (S : Finset (Fin m))
    (h : ∀ w : Fin m, w ∈ S ↔ i ≤ w ∧ G.Adj i w ∧ G.Adj u w) :
    stepWedgeNeighbors G (Equiv.refl (Fin m)) i u = S := by
  ext w
  rw [mem_stepWedgeNeighbors_iff, mem_suffixSet_iff]
  simpa using (h w).symm

/-- Decidable verification of `stepVertexUnion` under `Equiv.refl`. -/
private lemma stepVertexUnion_eq_of_forall {m : ℕ} (G : SimpleGraph (Fin m))
    [DecidableRel G.Adj] (i : Fin m) (S : Finset (Fin m))
    (h : ∀ w : Fin m, w ∈ S ↔
      ∃ u : Fin m, (i < u ∧ ¬ G.Adj i u) ∧ (i ≤ w ∧ G.Adj i w ∧ G.Adj u w)) :
    stepVertexUnion G (Equiv.refl (Fin m)) i = S := by
  ext w
  rw [mem_stepVertexUnion_iff]
  simp only [mem_stepNonNeighbors_iff, mem_stepWedgeNeighbors_iff, mem_suffixSet_iff,
    Equiv.refl_apply, Equiv.refl_symm]
  exact (h w).symm

/-- `graphPaw` is `2`-closed. -/
theorem isCClosed_graphPaw : IsCClosed graphPaw 2 :=
  isCClosed_of_card_filter_lt _ 2 (by decide)

/-- `graphG7` is `3`-closed. -/
theorem isCClosed_graphG7 : IsCClosed graphG7 3 :=
  isCClosed_of_card_filter_lt _ 3 (by decide)

/-- `graphG8` is `4`-closed. -/
theorem isCClosed_graphG8 : IsCClosed graphG8 4 :=
  isCClosed_of_card_filter_lt _ 4 (by decide)

/-- `graphGPref` is `4`-closed. -/
theorem isCClosed_graphGPref : IsCClosed graphGPref 4 :=
  isCClosed_of_card_filter_lt _ 4 (by decide)

end ConcreteGraphs

/-! ### Refutation 1: Algorithm 2 Exactness on the 4-Vertex `2`-Closed Paw Graph
(`main.tex:198-212`) -/

section RefuteAlg2Paw

/-- Exact non-neighbors and wedge neighborhoods of `graphPaw` at step `0`. -/
private lemma graphPaw_step0 :
    stepNonNeighbors graphPaw (Equiv.refl (Fin 4)) 0 = {3} ∧
    stepWedgeNeighbors graphPaw (Equiv.refl (Fin 4)) 0 3 = {2} ∧
    stepVertexUnion graphPaw (Equiv.refl (Fin 4)) 0 = {2} :=
  ⟨stepNonNeighbors_eq_of_forall _ _ _ (by decide),
   stepWedgeNeighbors_eq_of_forall _ _ _ _ (by decide),
   stepVertexUnion_eq_of_forall _ _ _ (by decide)⟩

/-- On `graphPaw` at step `0`, the unique maximal clique of `G_{v_0}` (under both `stepUnionGraph`
and `stepInducedGraph`) is `{2}`. -/
private lemma graphPaw_step0_maximalCliques :
    stepUnionMaximalCliques graphPaw (Equiv.refl (Fin 4)) 0 = {{2}} ∧
    stepInducedMaximalCliques graphPaw (Equiv.refl (Fin 4)) 0 = {{2}} := by
  have ⟨_, _, hU⟩ := graphPaw_step0
  have hInd : stepInducedMaximalCliques graphPaw (Equiv.refl (Fin 4)) 0 = {{2}} := by
    ext K
    rw [mem_stepInducedMaximalCliques_iff, hU, Finset.mem_singleton]
    constructor
    · rintro ⟨hsub, _, hmax⟩
      have h2 : (2 : Fin 4) ∈ K := by
        by_contra hnot
        obtain ⟨y, hyK, _⟩ := hmax 2 (Finset.mem_singleton_self 2) hnot
        exact hnot (Finset.mem_singleton.mp (hsub hyK) ▸ hyK)
      exact Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr h2)
    · rintro rfl
      exact ⟨Finset.Subset.rfl, by simp, fun w hw hnot ↦ absurd hw hnot⟩
  have hGraphEq : stepUnionGraph graphPaw (Equiv.refl (Fin 4)) 0 =
      stepInducedGraph graphPaw (Equiv.refl (Fin 4)) 0 := by
    ext x y
    constructor
    · exact fun h ↦ stepUnionGraph_le_stepInducedGraph _ _ _ h
    · intro h
      have hx2 : x.1 = 2 := Finset.mem_singleton.mp (hU ▸ x.2)
      have hy2 : y.1 = 2 := Finset.mem_singleton.mp (hU ▸ y.2)
      exact absurd (hx2.trans hy2.symm) (graphPaw.ne_of_adj ((stepInducedGraph_adj_iff ..).mp h))
  exact ⟨(stepUnionMaximalCliques_eq_stepInducedMaximalCliques_of_eq hGraphEq).trans hInd, hInd⟩

/-- **Disproof of Algorithm 2 (`CClosedClique2`, `main.tex:198-212`) exactness**: even on the
4-vertex `2`-closed paw graph `graphPaw`, and even when `DoubleScan` is replaced by an **exact**
maximal-clique oracle for `G_{v_i}` (`stepUnionMaximalCliques` or `stepInducedMaximalCliques`),
Algorithm 2 outputs the non-maximal clique `{0, 2}` (strictly contained in `{0, 1, 2}`). -/
theorem refute_alg2_exactness_paw :
    IsCClosed graphPaw 2 ∧
    IsWeaklyCClosedOrdering graphPaw 2 (Equiv.refl (Fin 4)) ∧
    ({0, 2} : Finset (Fin 4)) ∈
      alg2Cliques graphPaw (by decide) (Equiv.refl (Fin 4))
        (stepUnionMaximalCliques graphPaw (Equiv.refl (Fin 4))) ∧
    ({0, 2} : Finset (Fin 4)) ∈
      alg2Cliques graphPaw (by decide) (Equiv.refl (Fin 4))
        (stepInducedMaximalCliques graphPaw (Equiv.refl (Fin 4))) ∧
    ({0, 2} : Finset (Fin 4)) ∉ graphPaw.maximalCliquesFinset := by
  have hmc := graphPaw_step0_maximalCliques
  have hnotmax : ({0, 2} : Finset (Fin 4)) ∉ graphPaw.maximalCliquesFinset := by
    rw [SimpleGraph.mem_maximalCliquesFinset_iff,
      SimpleGraph.maximal_isClique_iff_forall_notMem_exists_not_adj]
    intro ⟨_, hmax⟩
    obtain ⟨y, hy, hna⟩ := hmax 1 (by decide)
    have : y = 0 ∨ y = 2 := by simpa using hy
    rcases this with rfl | rfl <;> exact hna (by decide)
  refine ⟨isCClosed_graphPaw, isCClosed_graphPaw.isWeaklyCClosedOrdering _, ?_, ?_, hnotmax⟩
  · exact mem_alg2Cliques_of_stepZero graphPaw (by decide) (Equiv.refl (Fin 4))
      (stepUnionMaximalCliques graphPaw (Equiv.refl (Fin 4))) (by
        change ({2} : Finset (Fin 4)) ∈ stepUnionMaximalCliques graphPaw (Equiv.refl (Fin 4)) 0
        rw [hmc.1]; simp)
  · exact mem_alg2Cliques_of_stepZero graphPaw (by decide) (Equiv.refl (Fin 4))
      (stepInducedMaximalCliques graphPaw (Equiv.refl (Fin 4))) (by
        change ({2} : Finset (Fin 4)) ∈ stepInducedMaximalCliques graphPaw (Equiv.refl (Fin 4)) 0
        rw [hmc.2]; simp)

end RefuteAlg2Paw

/-! ### Refutation 2: Theorem 4 (`\label{mainth}`, `main.tex:176-180`) on `graphG7` -/

section RefuteMainthAndCorG7

/-- Step-0 subsets of `graphG7`. -/
private lemma graphG7_step0 :
    stepNonNeighbors graphG7 (Equiv.refl (Fin 7)) 0 = {4, 5, 6} ∧
    stepWedgeNeighbors graphG7 (Equiv.refl (Fin 7)) 0 4 = {1, 2} ∧
    stepWedgeNeighbors graphG7 (Equiv.refl (Fin 7)) 0 5 = {2, 3} ∧
    stepWedgeNeighbors graphG7 (Equiv.refl (Fin 7)) 0 6 = {1, 3} ∧
    stepVertexUnion graphG7 (Equiv.refl (Fin 7)) 0 = {1, 2, 3} :=
  ⟨stepNonNeighbors_eq_of_forall _ _ _ (by decide),
   stepWedgeNeighbors_eq_of_forall _ _ _ _ (by decide),
   stepWedgeNeighbors_eq_of_forall _ _ _ _ (by decide),
   stepWedgeNeighbors_eq_of_forall _ _ _ _ (by decide),
   stepVertexUnion_eq_of_forall _ _ _ (by decide)⟩

/-- On `graphG7`, `stepUnionGraph = stepInducedGraph = K_3` on `{1, 2, 3}`, so `{1, 2, 3}` is the
unique maximal clique of `G_{v_0}` under both definitions. -/
private lemma graphG7_step0_maximalCliques :
    stepUnionMaximalCliques graphG7 (Equiv.refl (Fin 7)) 0 = {{1, 2, 3}} ∧
    stepInducedMaximalCliques graphG7 (Equiv.refl (Fin 7)) 0 = {{1, 2, 3}} := by
  have ⟨hA, hW4, hW5, hW6, hU⟩ := graphG7_step0
  have hGraphEq : stepUnionGraph graphG7 (Equiv.refl (Fin 7)) 0 =
      stepInducedGraph graphG7 (Equiv.refl (Fin 7)) 0 := by
    ext x y
    constructor
    · exact fun h ↦ stepUnionGraph_le_stepInducedGraph _ _ _ h
    · intro hadj
      have hadj' : graphG7.Adj x.1 y.1 := (stepInducedGraph_adj_iff ..).mp hadj
      rw [stepUnionGraph_adj_iff]
      have hx : x.1 ∈ ({1, 2, 3} : Finset (Fin 7)) := hU ▸ x.2
      have hy : y.1 ∈ ({1, 2, 3} : Finset (Fin 7)) := hU ▸ y.2
      have hne : x.1 ≠ y.1 := graphG7.ne_of_adj hadj'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with hx1 | hx2 | hx3 <;> rcases hy with hy1 | hy2 | hy3
      · exact absurd (hx1.trans hy1.symm) hne
      · exact ⟨hadj', 4, by rw [hA]; decide,
          by rw [hW4, hx1]; decide, by rw [hW4, hy2]; decide⟩
      · exact ⟨hadj', 6, by rw [hA]; decide,
          by rw [hW6, hx1]; decide, by rw [hW6, hy3]; decide⟩
      · exact ⟨hadj', 4, by rw [hA]; decide,
          by rw [hW4, hx2]; decide, by rw [hW4, hy1]; decide⟩
      · exact absurd (hx2.trans hy2.symm) hne
      · exact ⟨hadj', 5, by rw [hA]; decide,
          by rw [hW5, hx2]; decide, by rw [hW5, hy3]; decide⟩
      · exact ⟨hadj', 6, by rw [hA]; decide,
          by rw [hW6, hx3]; decide, by rw [hW6, hy1]; decide⟩
      · exact ⟨hadj', 5, by rw [hA]; decide,
          by rw [hW5, hx3]; decide, by rw [hW5, hy2]; decide⟩
      · exact absurd (hx3.trans hy3.symm) hne
  have hcl123 : graphG7.IsClique (({1, 2, 3} : Finset (Fin 7)) : Set (Fin 7)) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact absurd rfl hxy | decide
  have hInd : stepInducedMaximalCliques graphG7 (Equiv.refl (Fin 7)) 0 = {{1, 2, 3}} := by
    ext K
    rw [mem_stepInducedMaximalCliques_iff, hU, Finset.mem_singleton]
    constructor
    · rintro ⟨hsub, _, hmax⟩
      refine Finset.Subset.antisymm hsub ?_
      intro x hx
      by_contra hxK
      obtain ⟨y, hyK, hna⟩ := hmax x hx hxK
      exact hna (hcl123 hx (hsub hyK) (fun h ↦ hxK (h ▸ hyK)))
    · rintro rfl
      exact ⟨Finset.Subset.rfl, hcl123, fun w hw hnot ↦ absurd hw hnot⟩
  exact ⟨(stepUnionMaximalCliques_eq_stepInducedMaximalCliques_of_eq hGraphEq).trans hInd, hInd⟩

/-- Exact `wedgeMaximalCliques` of `graphG7` at step `0` for each `u ∈ {4, 5, 6}`. -/
private lemma graphG7_wedgeMaximalCliques :
    wedgeMaximalCliques graphG7 (Equiv.refl (Fin 7)) 0 4 = {{1, 2}} ∧
    wedgeMaximalCliques graphG7 (Equiv.refl (Fin 7)) 0 5 = {{2, 3}} ∧
    wedgeMaximalCliques graphG7 (Equiv.refl (Fin 7)) 0 6 = {{1, 3}} := by
  have ⟨_, hW4, hW5, hW6, _⟩ := graphG7_step0
  have helper : ∀ (u : Fin 7) (a b : Fin 7),
      stepWedgeNeighbors graphG7 (Equiv.refl (Fin 7)) 0 u = {a, b} →
      graphG7.Adj a b →
      wedgeMaximalCliques graphG7 (Equiv.refl (Fin 7)) 0 u = {{a, b}} := by
    intro u a b hW hab
    ext K
    rw [mem_wedgeMaximalCliques_iff, hW, Finset.mem_singleton]
    constructor
    · rintro ⟨hsub, _, hmax⟩
      refine Finset.Subset.antisymm hsub ?_
      intro x hx
      by_contra hxK
      obtain ⟨y, hyK, hna⟩ := hmax x hx hxK
      have hxa : x = a ∨ x = b := by simpa using hx
      have hya : y = a ∨ y = b := by simpa using hsub hyK
      rcases hxa with rfl | rfl <;> rcases hya with rfl | rfl
      · exact hxK hyK
      · exact hna hab
      · exact hna hab.symm
      · exact hxK hyK
    · rintro rfl
      refine ⟨Finset.Subset.rfl, ?_, fun w hw hnot ↦ absurd hw hnot⟩
      intro x hx y hy hxy
      have hxa : x = a ∨ x = b := by simpa using hx
      have hya : y = a ∨ y = b := by simpa using hy
      rcases hxa with rfl | rfl <;> rcases hya with rfl | rfl
      · exact absurd rfl hxy
      · exact hab
      · exact hab.symm
      · exact absurd rfl hxy
  exact ⟨helper 4 1 2 hW4 (by decide), helper 5 2 3 hW5 (by decide),
    helper 6 1 3 hW6 (by decide)⟩

/-- **Disproof of Theorem 4 (`\label{mainth}`, `main.tex:176-180`)**: on the 7-vertex `3`-closed
graph `graphG7`, the clique `K = {1, 2}` is maximal in `G[N_H(4)]`, is NOT maximal in `G_{v_0}`
(under BOTH `stepUnionGraph` and `stepInducedGraph`), yet NO vertex `u' ∈ A_0 \ {4}` satisfies
`K ⊆ N_H(u')`. -/
theorem refute_theorem_mainth :
    ∃ (G : SimpleGraph (Fin 7)) (_ : DecidableRel G.Adj) (σ : Fin 7 ≃ Fin 7) (i : Fin 7)
      (u : Fin 7) (K : Finset (Fin 7)),
      IsCClosed G 3 ∧
      IsWeaklyCClosedOrdering G 3 σ ∧
      u ∈ stepNonNeighbors G σ i ∧
      K ∈ wedgeMaximalCliques G σ i u ∧
      K ∉ stepUnionMaximalCliques G σ i ∧
      K ∉ stepInducedMaximalCliques G σ i ∧
      ∀ u' ∈ stepNonNeighbors G σ i, u' ≠ u → ¬ (K ⊆ stepWedgeNeighbors G σ i u') := by
  refine ⟨graphG7, instDecidableRelGraphG7, Equiv.refl (Fin 7), 0, 4, {1, 2},
    isCClosed_graphG7, isCClosed_graphG7.isWeaklyCClosedOrdering _, ?_, ?_, ?_, ?_, ?_⟩
  · rw [graphG7_step0.1]; decide
  · rw [graphG7_wedgeMaximalCliques.1]; simp
  · rw [graphG7_step0_maximalCliques.1]; decide
  · rw [graphG7_step0_maximalCliques.2]; decide
  · intro u' hu' hne
    rw [graphG7_step0.1] at hu'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu'
    rcases hu' with rfl | rfl | rfl
    · exact absurd rfl hne
    · rw [graphG7_step0.2.2.1]; decide
    · rw [graphG7_step0.2.2.2.1]; decide

/-- **Disproof of Theorem 5 (`\label{cor}`, `main.tex:305-312`) on `graphG7`**: for EVERY ordering
`us` of `A_0` and EVERY linear order `ord`, `DoubleScan` on the `3`-closed graph `graphG7` outputs
the non-maximal clique `{1, 2}` (unsound) AND omits the unique maximal clique `{1, 2, 3}` of
`G_{v_0}` (incomplete). -/
theorem refute_theorem_cor_G7 (us : List (Fin 7))
    (hus_eq : us.toFinset = stepNonNeighbors graphG7 (Equiv.refl (Fin 7)) 0)
    (ord : Fin 7 ≃ Fin 7) :
    IsCClosed graphG7 3 ∧
    ({1, 2} : Finset (Fin 7)) ∈ doubleScanCliques graphG7 (Equiv.refl (Fin 7)) 0 us ord ∧
    ({1, 2} : Finset (Fin 7)) ∉ stepUnionMaximalCliques graphG7 (Equiv.refl (Fin 7)) 0 ∧
    ({1, 2} : Finset (Fin 7)) ∉ stepInducedMaximalCliques graphG7 (Equiv.refl (Fin 7)) 0 ∧
    ({1, 2, 3} : Finset (Fin 7)) ∈ stepUnionMaximalCliques graphG7 (Equiv.refl (Fin 7)) 0 ∧
    ({1, 2, 3} : Finset (Fin 7)) ∉ doubleScanCliques graphG7 (Equiv.refl (Fin 7)) 0 us ord := by
  have hcand : candidateCliques
      (fun u ↦ (wedgeMaximalCliques graphG7 (Equiv.refl (Fin 7)) 0 u).toList) us =
      {{1, 2}, {2, 3}, {1, 3}} := by
    ext K
    rw [mem_candidateCliques_iff]
    simp only [Finset.mem_toList]
    constructor
    · rintro ⟨u, hu, hKu⟩
      have huA : u ∈ ({4, 5, 6} : Finset (Fin 7)) := by
        rw [← graphG7_step0.1, ← hus_eq]
        exact List.mem_toFinset.mpr hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at huA
      rcases huA with rfl | rfl | rfl
      · rw [graphG7_wedgeMaximalCliques.1, Finset.mem_singleton] at hKu; subst hKu; decide
      · rw [graphG7_wedgeMaximalCliques.2.1, Finset.mem_singleton] at hKu; subst hKu; decide
      · rw [graphG7_wedgeMaximalCliques.2.2, Finset.mem_singleton] at hKu; subst hKu; decide
    · intro hK
      have h4 : (4 : Fin 7) ∈ us := List.mem_toFinset.mp (by rw [hus_eq, graphG7_step0.1]; decide)
      have h5 : (5 : Fin 7) ∈ us := List.mem_toFinset.mp (by rw [hus_eq, graphG7_step0.1]; decide)
      have h6 : (6 : Fin 7) ∈ us := List.mem_toFinset.mp (by rw [hus_eq, graphG7_step0.1]; decide)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hK
      rcases hK with rfl | rfl | rfl
      · exact ⟨4, h4, by rw [graphG7_wedgeMaximalCliques.1]; simp⟩
      · exact ⟨5, h5, by rw [graphG7_wedgeMaximalCliques.2.1]; simp⟩
      · exact ⟨6, h6, by rw [graphG7_wedgeMaximalCliques.2.2]; simp⟩
  have h12_ideal : ({1, 2} : Finset (Fin 7)) ∈
      doubleScanIdealized
        (fun u ↦ (wedgeMaximalCliques graphG7 (Equiv.refl (Fin 7)) 0 u).toList) us ord := by
    rw [mem_doubleScanIdealized_iff, hcand]
    refine ⟨by decide, ?_, ?_⟩
    · intro K' hK' hpref
      have hlen : (sortFinset ord ({1, 2} : Finset (Fin 7))).length =
          (sortFinset ord K').length := by
        simp only [length_sortFinset]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hK'
        rcases hK' with rfl | rfl | rfl <;> decide
      exact sortFinset_injective ord (List.IsPrefix.eq_of_length hpref hlen).symm
    · intro K' hK' hpref
      have hlen : (sortFinset (revOrd ord) ({1, 2} : Finset (Fin 7))).length =
          (sortFinset (revOrd ord) K').length := by
        simp only [length_sortFinset]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hK'
        rcases hK' with rfl | rfl | rfl <;> decide
      exact sortFinset_injective (revOrd ord) (List.IsPrefix.eq_of_length hpref hlen).symm
  have h12_ds := doubleScanIdealized_subset_doubleScanCliques graphG7 (Equiv.refl (Fin 7)) 0
    us ord h12_ideal
  have h123_not_ds : ({1, 2, 3} : Finset (Fin 7)) ∉
      doubleScanCliques graphG7 (Equiv.refl (Fin 7)) 0 us ord := by
    intro hmem
    have hKC := doubleScanCliques_subset_candidateCliques graphG7 (Equiv.refl (Fin 7)) 0
      us ord hmem
    rw [hcand] at hKC
    exact absurd hKC (by decide)
  exact ⟨isCClosed_graphG7, h12_ds,
    by rw [graphG7_step0_maximalCliques.1]; decide,
    by rw [graphG7_step0_maximalCliques.2]; decide,
    by rw [graphG7_step0_maximalCliques.1]; simp,
    h123_not_ds⟩

end RefuteMainthAndCorG7

/-! ### Refutation 3: Theorem 5 (`\label{cor}`, `main.tex:305-312`) on `graphG8`
(Even When Theorem 4 Holds!) -/

section RefuteCorG8

/-- Step-0 subsets of `graphG8`. -/
private lemma graphG8_step0 :
    stepNonNeighbors graphG8 (Equiv.refl (Fin 8)) 0 = {4, 5, 6, 7} ∧
    stepWedgeNeighbors graphG8 (Equiv.refl (Fin 8)) 0 4 = {1, 2} ∧
    stepWedgeNeighbors graphG8 (Equiv.refl (Fin 8)) 0 5 = {2, 3} ∧
    stepWedgeNeighbors graphG8 (Equiv.refl (Fin 8)) 0 6 = {1, 3} ∧
    stepWedgeNeighbors graphG8 (Equiv.refl (Fin 8)) 0 7 = {1, 2, 3} ∧
    stepVertexUnion graphG8 (Equiv.refl (Fin 8)) 0 = {1, 2, 3} :=
  ⟨stepNonNeighbors_eq_of_forall _ _ _ (by decide),
   stepWedgeNeighbors_eq_of_forall _ _ _ _ (by decide),
   stepWedgeNeighbors_eq_of_forall _ _ _ _ (by decide),
   stepWedgeNeighbors_eq_of_forall _ _ _ _ (by decide),
   stepWedgeNeighbors_eq_of_forall _ _ _ _ (by decide),
   stepVertexUnion_eq_of_forall _ _ _ (by decide)⟩

/-- On `graphG8`, `{1, 2, 3}` is the unique maximal clique of `G_{v_0}` under both
`stepUnionGraph` and `stepInducedGraph`. -/
private lemma graphG8_step0_maximalCliques :
    stepUnionMaximalCliques graphG8 (Equiv.refl (Fin 8)) 0 = {{1, 2, 3}} ∧
    stepInducedMaximalCliques graphG8 (Equiv.refl (Fin 8)) 0 = {{1, 2, 3}} := by
  have ⟨hA, _, _, _, hW7, hU⟩ := graphG8_step0
  have hGraphEq : stepUnionGraph graphG8 (Equiv.refl (Fin 8)) 0 =
      stepInducedGraph graphG8 (Equiv.refl (Fin 8)) 0 := by
    ext x y
    constructor
    · exact fun h ↦ stepUnionGraph_le_stepInducedGraph _ _ _ h
    · intro hadj
      rw [stepUnionGraph_adj_iff]
      exact ⟨(stepInducedGraph_adj_iff ..).mp hadj, 7, by rw [hA]; decide,
        by rw [hW7, ← hU]; exact x.2, by rw [hW7, ← hU]; exact y.2⟩
  have hcl123 : graphG8.IsClique (({1, 2, 3} : Finset (Fin 8)) : Set (Fin 8)) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact absurd rfl hxy | decide
  have hInd : stepInducedMaximalCliques graphG8 (Equiv.refl (Fin 8)) 0 = {{1, 2, 3}} := by
    ext K
    rw [mem_stepInducedMaximalCliques_iff, hU, Finset.mem_singleton]
    constructor
    · rintro ⟨hsub, _, hmax⟩
      refine Finset.Subset.antisymm hsub ?_
      intro x hx
      by_contra hxK
      obtain ⟨y, hyK, hna⟩ := hmax x hx hxK
      exact hna (hcl123 hx (hsub hyK) (fun h ↦ hxK (h ▸ hyK)))
    · rintro rfl
      exact ⟨Finset.Subset.rfl, hcl123, fun w hw hnot ↦ absurd hw hnot⟩
  exact ⟨(stepUnionMaximalCliques_eq_stepInducedMaximalCliques_of_eq hGraphEq).trans hInd, hInd⟩

/-- Exact `wedgeMaximalCliques` of `graphG8` at step `0`. -/
private lemma graphG8_wedgeMaximalCliques :
    wedgeMaximalCliques graphG8 (Equiv.refl (Fin 8)) 0 4 = {{1, 2}} ∧
    wedgeMaximalCliques graphG8 (Equiv.refl (Fin 8)) 0 5 = {{2, 3}} ∧
    wedgeMaximalCliques graphG8 (Equiv.refl (Fin 8)) 0 6 = {{1, 3}} ∧
    wedgeMaximalCliques graphG8 (Equiv.refl (Fin 8)) 0 7 = {{1, 2, 3}} := by
  have ⟨_, hW4, hW5, hW6, hW7, _⟩ := graphG8_step0
  have helper : ∀ (u : Fin 8) (S : Finset (Fin 8)),
      stepWedgeNeighbors graphG8 (Equiv.refl (Fin 8)) 0 u = S →
      graphG8.IsClique (S : Set (Fin 8)) →
      wedgeMaximalCliques graphG8 (Equiv.refl (Fin 8)) 0 u = {S} := by
    intro u S hW hcl
    ext K
    rw [mem_wedgeMaximalCliques_iff, hW, Finset.mem_singleton]
    constructor
    · rintro ⟨hsub, _, hmax⟩
      refine Finset.Subset.antisymm hsub ?_
      intro x hx
      by_contra hxK
      obtain ⟨y, hyK, hna⟩ := hmax x hx hxK
      exact hna (hcl hx (hsub hyK) (fun h ↦ hxK (h ▸ hyK)))
    · rintro rfl
      exact ⟨Finset.Subset.rfl, hcl, fun w hw hnot ↦ absurd hw hnot⟩
  have hcl12 : graphG8.IsClique (({1, 2} : Finset (Fin 8)) : Set (Fin 8)) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      first | exact absurd rfl hxy | decide
  have hcl23 : graphG8.IsClique (({2, 3} : Finset (Fin 8)) : Set (Fin 8)) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      first | exact absurd rfl hxy | decide
  have hcl13 : graphG8.IsClique (({1, 3} : Finset (Fin 8)) : Set (Fin 8)) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      first | exact absurd rfl hxy | decide
  have hcl123 : graphG8.IsClique (({1, 2, 3} : Finset (Fin 8)) : Set (Fin 8)) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact absurd rfl hxy | decide
  exact ⟨helper 4 _ hW4 hcl12, helper 5 _ hW5 hcl23, helper 6 _ hW6 hcl13,
    helper 7 _ hW7 hcl123⟩

/-- Helper: given `ord x < ord y < ord z`, `sortFinset ord {x, z} = [x, z]` and
`sortFinset ord {x, y, z} = [x, y, z]`. -/
private lemma sortFinset_pair_and_triple {m : ℕ} (ord : Fin m ≃ Fin m) {x y z : Fin m}
    (hxy : ord x < ord y) (hyz : ord y < ord z) :
    sortFinset ord ({x, z} : Finset (Fin m)) = [x, z] ∧
    sortFinset ord ({x, y, z} : Finset (Fin m)) = [x, y, z] := by
  have hxz : ord x < ord z := lt_trans hxy hyz
  have eq_of_sorted : ∀ (K : Finset (Fin m)) (l : List (Fin m)),
      l.Pairwise (fun a b ↦ ord a < ord b) →
      (∀ w, w ∈ l ↔ w ∈ K) →
      sortFinset ord K = l := by
    intro K l hl hmem
    have hp := pairwise_lt_sortFinset ord K
    have hnd1 : (sortFinset ord K).Nodup :=
      hp.imp (fun {a b} (h : ord a < ord b) (heq : a = b) ↦ lt_irrefl _ (heq ▸ h))
    have hnd2 : l.Nodup :=
      hl.imp (fun {a b} (h : ord a < ord b) (heq : a = b) ↦ lt_irrefl _ (heq ▸ h))
    have hperm : (sortFinset ord K).Perm l := by
      rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
      intro w
      rw [mem_sortFinset_iff, hmem]
    exact list_eq_of_perm_of_pairwise_lt hperm hp hl
  constructor
  · exact eq_of_sorted {x, z} [x, z] (by simp [hxz]) (by intro w; simp)
  · exact eq_of_sorted {x, y, z} [x, y, z] (by simp [hxy, hxz, hyz]) (by intro w; simp)

/-- **Disproof of Theorem 5 (`\label{cor}`, `main.tex:305-312`) on `graphG8` for ALL orderings**:
even on the `4`-closed graph `graphG8` (where Theorem 4's hypothesis and conclusion BOTH hold and
`{0, 1, 2, 3}` is a genuine Type-3 maximal clique), for **every** ordering `us` of `A_0` and
**every** linear order `ord` on the vertices, BOTH `doubleScanCliques` and `doubleScanIdealized`
output a strictly non-maximal clique of `G_{v_0}`. -/
theorem refute_theorem_cor_G8 (us : List (Fin 8))
    (hus_eq : us.toFinset = stepNonNeighbors graphG8 (Equiv.refl (Fin 8)) 0)
    (ord : Fin 8 ≃ Fin 8) :
    IsCClosed graphG8 4 ∧
    (∀ u ∈ stepNonNeighbors graphG8 (Equiv.refl (Fin 8)) 0,
      ∀ K ∈ wedgeMaximalCliques graphG8 (Equiv.refl (Fin 8)) 0 u,
      K ∉ stepUnionMaximalCliques graphG8 (Equiv.refl (Fin 8)) 0 →
      ∃ u' ∈ stepNonNeighbors graphG8 (Equiv.refl (Fin 8)) 0,
        u' ≠ u ∧ K ⊆ stepWedgeNeighbors graphG8 (Equiv.refl (Fin 8)) 0 u') ∧
    ∃ K : Finset (Fin 8),
      K ∈ doubleScanCliques graphG8 (Equiv.refl (Fin 8)) 0 us ord ∧
      K ∈ doubleScanIdealized
        (fun u ↦ (wedgeMaximalCliques graphG8 (Equiv.refl (Fin 8)) 0 u).toList) us ord ∧
      K ∉ stepUnionMaximalCliques graphG8 (Equiv.refl (Fin 8)) 0 ∧
      K ∉ stepInducedMaximalCliques graphG8 (Equiv.refl (Fin 8)) 0 := by
  have hcand : candidateCliques
      (fun u ↦ (wedgeMaximalCliques graphG8 (Equiv.refl (Fin 8)) 0 u).toList) us =
      {{1, 2}, {2, 3}, {1, 3}, {1, 2, 3}} := by
    ext K
    rw [mem_candidateCliques_iff]
    simp only [Finset.mem_toList]
    constructor
    · rintro ⟨u, hu, hKu⟩
      have huA : u ∈ ({4, 5, 6, 7} : Finset (Fin 8)) := by
        rw [← graphG8_step0.1, ← hus_eq]
        exact List.mem_toFinset.mpr hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at huA
      rcases huA with rfl | rfl | rfl | rfl
      · rw [graphG8_wedgeMaximalCliques.1, Finset.mem_singleton] at hKu; subst hKu; decide
      · rw [graphG8_wedgeMaximalCliques.2.1, Finset.mem_singleton] at hKu; subst hKu; decide
      · rw [graphG8_wedgeMaximalCliques.2.2.1, Finset.mem_singleton] at hKu; subst hKu; decide
      · rw [graphG8_wedgeMaximalCliques.2.2.2, Finset.mem_singleton] at hKu; subst hKu; decide
    · intro hK
      have h4 : (4 : Fin 8) ∈ us := List.mem_toFinset.mp (by rw [hus_eq, graphG8_step0.1]; decide)
      have h5 : (5 : Fin 8) ∈ us := List.mem_toFinset.mp (by rw [hus_eq, graphG8_step0.1]; decide)
      have h6 : (6 : Fin 8) ∈ us := List.mem_toFinset.mp (by rw [hus_eq, graphG8_step0.1]; decide)
      have h7 : (7 : Fin 8) ∈ us := List.mem_toFinset.mp (by rw [hus_eq, graphG8_step0.1]; decide)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hK
      rcases hK with rfl | rfl | rfl | rfl
      · exact ⟨4, h4, by rw [graphG8_wedgeMaximalCliques.1]; simp⟩
      · exact ⟨5, h5, by rw [graphG8_wedgeMaximalCliques.2.1]; simp⟩
      · exact ⟨6, h6, by rw [graphG8_wedgeMaximalCliques.2.2.1]; simp⟩
      · exact ⟨7, h7, by rw [graphG8_wedgeMaximalCliques.2.2.2]; simp⟩
  refine ⟨isCClosed_graphG8, ?_, ?_⟩
  · intro u hu K hKu hnotmax
    rw [graphG8_step0.1] at hu
    rw [graphG8_step0_maximalCliques.1] at hnotmax
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · rw [graphG8_wedgeMaximalCliques.1, Finset.mem_singleton] at hKu; subst hKu
      exact ⟨7, by rw [graphG8_step0.1]; decide, by decide,
        by rw [graphG8_step0.2.2.2.2.1]; decide⟩
    · rw [graphG8_wedgeMaximalCliques.2.1, Finset.mem_singleton] at hKu; subst hKu
      exact ⟨7, by rw [graphG8_step0.1]; decide, by decide,
        by rw [graphG8_step0.2.2.2.2.1]; decide⟩
    · rw [graphG8_wedgeMaximalCliques.2.2.1, Finset.mem_singleton] at hKu; subst hKu
      exact ⟨7, by rw [graphG8_step0.1]; decide, by decide,
        by rw [graphG8_step0.2.2.2.2.1]; decide⟩
    · rw [graphG8_wedgeMaximalCliques.2.2.2, Finset.mem_singleton] at hKu; subst hKu
      exact absurd (Finset.mem_singleton_self _) hnotmax
  · have hlen3 : (sortFinset ord ({1, 2, 3} : Finset (Fin 8))).length = 3 := by
      rw [length_sortFinset]; decide
    match hlist : sortFinset ord ({1, 2, 3} : Finset (Fin 8)) with
    | [x, y, z] =>
      have hp := pairwise_lt_sortFinset ord ({1, 2, 3} : Finset (Fin 8))
      rw [hlist] at hp
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hp
      rcases hp with ⟨⟨hxy, hxz⟩, hyz, -⟩
      have hne_yz : y ≠ z := fun h ↦ lt_irrefl _ (h ▸ hyz)
      have hne_yx : y ≠ x := fun h ↦ lt_irrefl _ (h ▸ hxy)
      have hne_xz : x ≠ z := fun h ↦ lt_irrefl _ (h ▸ hxz)
      have hset : ({x, y, z} : Finset (Fin 8)) = {1, 2, 3} := by
        rw [← toFinset_sortFinset ord ({1, 2, 3} : Finset (Fin 8)), hlist]
        simp
      have hxz_in_cand : ({x, z} : Finset (Fin 8)) ∈
          ({({1, 2} : Finset (Fin 8)), {2, 3}, {1, 3}, {1, 2, 3}} : Finset (Finset (Fin 8))) := by
        have hx : x ∈ ({1, 2, 3} : Finset (Fin 8)) := by rw [← hset]; simp
        have hz : z ∈ ({1, 2, 3} : Finset (Fin 8)) := by rw [← hset]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hz
        rcases hx with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl <;>
          first | exact absurd rfl hne_xz | decide
      have hxz_ne_123 : ({x, z} : Finset (Fin 8)) ≠ {1, 2, 3} := by
        intro heq
        have hy_mem : y ∈ ({x, z} : Finset (Fin 8)) := by
          rw [heq, ← hset]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy_mem
        rcases hy_mem with h | h
        · exact hne_yx h
        · exact hne_yz h
      have hpair := sortFinset_pair_and_triple ord hxy hyz
      have hxz_card : ({x, z} : Finset (Fin 8)).card = 2 := Finset.card_pair hne_xz
      have hxz_ideal : ({x, z} : Finset (Fin 8)) ∈
          doubleScanIdealized
            (fun u ↦ (wedgeMaximalCliques graphG8 (Equiv.refl (Fin 8)) 0 u).toList) us ord := by
        rw [mem_doubleScanIdealized_iff, hcand]
        refine ⟨hxz_in_cand, ?_, ?_⟩
        · intro K' hK' hpref
          by_cases hK'123 : K' = {1, 2, 3}
          · subst hK'123
            rw [hpair.1, hlist] at hpref
            rcases hpref with ⟨t, ht⟩
            simp only [List.cons_append, List.cons.injEq] at ht
            exact absurd ht.2.1 hne_yz.symm
          · have hK'card : K'.card = 2 := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hK'
              rcases hK' with rfl | rfl | rfl | rfl
              · decide
              · decide
              · decide
              · exact absurd rfl hK'123
            have hlen_eq : (sortFinset ord ({x, z} : Finset (Fin 8))).length =
                (sortFinset ord K').length := by
              rw [length_sortFinset, length_sortFinset, hxz_card, hK'card]
            exact sortFinset_injective ord (List.IsPrefix.eq_of_length hpref hlen_eq).symm
        · intro K' hK' hpref
          by_cases hK'123 : K' = {1, 2, 3}
          · subst hK'123
            rw [sortFinset_revOrd, sortFinset_revOrd, hpair.1, hlist] at hpref
            rcases hpref with ⟨t, ht⟩
            simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
              List.cons.injEq] at ht
            exact absurd ht.2.1 hne_yx.symm
          · have hK'card : K'.card = 2 := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hK'
              rcases hK' with rfl | rfl | rfl | rfl
              · decide
              · decide
              · decide
              · exact absurd rfl hK'123
            have hlen_eq : (sortFinset (revOrd ord) ({x, z} : Finset (Fin 8))).length =
                (sortFinset (revOrd ord) K').length := by
              rw [length_sortFinset, length_sortFinset, hxz_card, hK'card]
            exact sortFinset_injective (revOrd ord) (List.IsPrefix.eq_of_length hpref hlen_eq).symm
      refine ⟨{x, z},
        doubleScanIdealized_subset_doubleScanCliques graphG8 (Equiv.refl (Fin 8)) 0 us ord
          hxz_ideal,
        hxz_ideal, ?_, ?_⟩
      · rw [graphG8_step0_maximalCliques.1, Finset.mem_singleton]; exact hxz_ne_123
      · rw [graphG8_step0_maximalCliques.2, Finset.mem_singleton]; exact hxz_ne_123
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ =>
      rw [hlist] at hlen3
      simp at hlen3

end RefuteCorG8

/-! ### Refutation 4: Proof of Theorem 5 Prefix Claim (`main.tex:311`) on `graphGPref` -/

section RefutePrefixClaim

/-- Step-0 subsets of `graphGPref`. -/
private lemma graphGPref_step0 :
    stepNonNeighbors graphGPref (Equiv.refl (Fin 8)) 0 = {4, 5, 6, 7} ∧
    stepWedgeNeighbors graphGPref (Equiv.refl (Fin 8)) 0 4 = {1} ∧
    stepWedgeNeighbors graphGPref (Equiv.refl (Fin 8)) 0 5 = {2} ∧
    stepWedgeNeighbors graphGPref (Equiv.refl (Fin 8)) 0 6 = {1, 3} ∧
    stepWedgeNeighbors graphGPref (Equiv.refl (Fin 8)) 0 7 = {1, 2, 3} ∧
    stepVertexUnion graphGPref (Equiv.refl (Fin 8)) 0 = {1, 2, 3} :=
  ⟨stepNonNeighbors_eq_of_forall _ _ _ (by decide),
   stepWedgeNeighbors_eq_of_forall _ _ _ _ (by decide),
   stepWedgeNeighbors_eq_of_forall _ _ _ _ (by decide),
   stepWedgeNeighbors_eq_of_forall _ _ _ _ (by decide),
   stepWedgeNeighbors_eq_of_forall _ _ _ _ (by decide),
   stepVertexUnion_eq_of_forall _ _ _ (by decide)⟩

/-- **Disproof of the key prefix lemma in the proof of Theorem 5 (`main.tex:311`)**:
on the `4`-closed graph `graphGPref` with `us = [4, 5, 6, 7]`, EVERY valid `σ_c` ordering
(`IsValidSigmaC`) forces `ord 1 < ord 2 < ord 3`, yet `K = {1, 3}` is maximal in `G[N_H(6)]`
and strictly contained in the maximal clique `K' = {1, 2, 3}` of `G[N_H(7)]` (with `7` after `6`),
while `sortFinset ord K` is NOT a prefix of `sortFinset ord K'` AND `sortFinset (revOrd ord) K`
is NOT a prefix of `sortFinset (revOrd ord) K'`. -/
theorem refute_cor_proof_prefix_claim :
    IsCClosed graphGPref 4 ∧
    IsValidSigmaC graphGPref (Equiv.refl (Fin 8)) 0 [4, 5, 6, 7] (Equiv.refl (Fin 8)) ∧
    ({1, 3} : Finset (Fin 8)) ∈ wedgeMaximalCliques graphGPref (Equiv.refl (Fin 8)) 0 6 ∧
    ({1, 2, 3} : Finset (Fin 8)) ∈ wedgeMaximalCliques graphGPref (Equiv.refl (Fin 8)) 0 7 ∧
    ∀ (ord : Fin 8 ≃ Fin 8),
      IsValidSigmaC graphGPref (Equiv.refl (Fin 8)) 0 [4, 5, 6, 7] ord →
      ¬ (sortFinset ord ({1, 3} : Finset (Fin 8)) <+:
          sortFinset ord ({1, 2, 3} : Finset (Fin 8))) ∧
      ¬ (sortFinset (revOrd ord) ({1, 3} : Finset (Fin 8)) <+:
          sortFinset (revOrd ord) ({1, 2, 3} : Finset (Fin 8))) := by
  have ⟨hA, hW4, hW5, hW6, hW7, hU⟩ := graphGPref_step0
  have h13 : ({1, 3} : Finset (Fin 8)) ∈
      wedgeMaximalCliques graphGPref (Equiv.refl (Fin 8)) 0 6 := by
    rw [mem_wedgeMaximalCliques_iff, hW6]
    refine ⟨Finset.Subset.rfl, ?_, fun w hw hnot ↦ absurd hw hnot⟩
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      first | exact absurd rfl hxy | decide
  have h123 : ({1, 2, 3} : Finset (Fin 8)) ∈
      wedgeMaximalCliques graphGPref (Equiv.refl (Fin 8)) 0 7 := by
    rw [mem_wedgeMaximalCliques_iff, hW7]
    refine ⟨Finset.Subset.rfl, ?_, fun w hw hnot ↦ absurd hw hnot⟩
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact absurd rfl hxy | decide
  have hidx1 : [4, 5, 6, 7].findIdx
      (fun u ↦ decide ((1 : Fin 8) ∈ stepWedgeNeighbors graphGPref (Equiv.refl (Fin 8)) 0 u)) =
      0 := by
    simp [List.findIdx_cons, hW4]
  have hidx2 : [4, 5, 6, 7].findIdx
      (fun u ↦ decide ((2 : Fin 8) ∈ stepWedgeNeighbors graphGPref (Equiv.refl (Fin 8)) 0 u)) =
      1 := by
    simp [List.findIdx_cons, hW4, hW5]
  have hidx3 : [4, 5, 6, 7].findIdx
      (fun u ↦ decide ((3 : Fin 8) ∈ stepWedgeNeighbors graphGPref (Equiv.refl (Fin 8)) 0 u)) =
      2 := by
    simp [List.findIdx_cons, hW4, hW5, hW6]
  have hvalid_refl :
      IsValidSigmaC graphGPref (Equiv.refl (Fin 8)) 0 [4, 5, 6, 7] (Equiv.refl (Fin 8)) := by
    rw [isValidSigmaC_iff]
    refine ⟨by decide, by rw [hA]; decide, ?_⟩
    intro x hx y hy hlt
    rw [hU] at hx hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      simp only [hidx1, hidx2, hidx3] at hlt <;> first | omega | decide
  refine ⟨isCClosed_graphGPref, hvalid_refl, h13, h123, ?_⟩
  intro ord hval
  rw [isValidSigmaC_iff] at hval
  have h12 : ord 1 < ord 2 :=
    hval.2.2 1 (by rw [hU]; decide) 2 (by rw [hU]; decide) (by rw [hidx1, hidx2]; decide)
  have h23 : ord 2 < ord 3 :=
    hval.2.2 2 (by rw [hU]; decide) 3 (by rw [hU]; decide) (by rw [hidx2, hidx3]; decide)
  have hpair := sortFinset_pair_and_triple ord h12 h23
  constructor
  · rw [hpair.1, hpair.2]
    rintro ⟨t, ht⟩
    simp only [List.cons_append, List.cons.injEq] at ht
    exact absurd ht.2.1 (by decide)
  · rw [sortFinset_revOrd, sortFinset_revOrd, hpair.1, hpair.2]
    rintro ⟨t, ht⟩
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.cons.injEq] at ht
    exact absurd ht.2.1 (by decide)

end RefutePrefixClaim

end Papers.arxiv_2303_02390
