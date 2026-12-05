module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joni Driessen, Joost de Kruijf, Joachim
   Arts, Geert-Jan van Houtum, "Optimal Design of Lines Replaceable Units", arXiv:2308.03388 (v1),
   https://arxiv.org/abs/2308.03388. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_03388.Model

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Disassembly Successor Algorithms, Cog-Wheel Chain Counterexample, and Cover LRU Design

This module formalizes Appendices A, B, and C of Driessen, de Kruijff, Arts, and van Houtum,
*Optimal Design of Line Replaceable Units* (`arXiv:2308.03388v1`):

1. **Appendix A**:
   the bottom-up topological peeling algorithms `degreeSinks` (`\textsc{Degree}`) and
   `removalEdges` / `removalEdgesAux` (`\textsc{RemovalEdges}`) that compute the successor closure
   $H(e)$ of every edge $e \in E$ on any finite acyclic precedence digraph `D`, together with
   nonemptiness of `degreeSinks` on nonempty subsets (`degreeSinks_nonempty_of_isAcyclic`) and
   exact correctness `removalEdges_eq_reachable` and `removalEdges_eq_successorEdges`.
2. **Appendix B (`\label{sec:app:chain}`, Figures 7–9)**: the two cog-wheels with a 12-link chain
   example (`ChainCogwheelPart`, `chainCogwheelGraph`, `chainCogwheelPrecedence`, `chainLRU`),
   proving connectedness (`isConnected_chainCogwheelGraph`), adjacent-edge precedence
   (`isAdjacentEdgePrecedence_chainCogwheel`), acyclicity (`isAcyclic_chainCogwheelPrecedence`),
   exact computation $\Gamma(\mathrm{chainLRU}) = \{\{A, 3\}, \{B, 3\}, \{3, 4\}\}$
   (`disassemblyEdges_chainLRU`), and the modeling property that the internal chain connection
   $\{3, 4\}$ lies in $\Gamma(\mathrm{chainLRU}) \setminus B(\mathrm{chainLRU})$
   (`internal_edge_mem_disassemblyEdges_chainLRU`).
3. **Appendix C**: the relaxation `\textsc{C--LRU Design}` without the
   partitioning constraint on replacement sets (`CoverLRU`, `IsCoverLRUDesign`, `coverLRUCost`,
   `coverDesignCost`, `IsOptimalCoverLRUDesign`), the canonical embedding
   `finpartitionToCoverDesign` preserving design feasibility and cost under additive failure rates
   (`isCoverLRUDesign_finpartitionToCoverDesign`, `coverDesignCost_finpartitionToCoverDesign_eq`),
   existence of an optimal `C-LRU` design (`exists_isOptimalCoverLRUDesign`), the dominance bound
   `coverDesignCost_le_partitionCost_of_isOptimalCoverLRUDesign`, and a 4-vertex separation witness
   (`exists_coverDesignCost_lt_partitionCost`) showing strict improvement over every partition.

## Main declarations

- `Papers.arxiv_2308_03388.degreeSinks`,
  `Papers.arxiv_2308_03388.degreeSinks_nonempty_of_isAcyclic`,
  `Papers.arxiv_2308_03388.removalEdgesAux`, `Papers.arxiv_2308_03388.removalEdges`,
  `Papers.arxiv_2308_03388.removalEdges_eq_reachable`,
  `Papers.arxiv_2308_03388.removalEdges_eq_successorEdges`
- `Papers.arxiv_2308_03388.ChainCogwheelPart`, `Papers.arxiv_2308_03388.chainCogwheelGraph`,
  `Papers.arxiv_2308_03388.chainCogwheelPrecedence`, `Papers.arxiv_2308_03388.chainLRU`,
  `Papers.arxiv_2308_03388.isConnected_chainCogwheelGraph`,
  `Papers.arxiv_2308_03388.isAdjacentEdgePrecedence_chainCogwheel`,
  `Papers.arxiv_2308_03388.isAcyclic_chainCogwheelPrecedence`,
  `Papers.arxiv_2308_03388.disassemblyEdges_chainLRU`,
  `Papers.arxiv_2308_03388.internal_edge_mem_disassemblyEdges_chainLRU`
- `Papers.arxiv_2308_03388.CoverLRU`, `Papers.arxiv_2308_03388.IsCoverLRUDesign`,
  `Papers.arxiv_2308_03388.coverLRUCost`, `Papers.arxiv_2308_03388.coverDesignCost`,
  `Papers.arxiv_2308_03388.IsOptimalCoverLRUDesign`,
  `Papers.arxiv_2308_03388.finpartitionToCoverDesign`,
  `Papers.arxiv_2308_03388.isCoverLRUDesign_finpartitionToCoverDesign`,
  `Papers.arxiv_2308_03388.coverDesignCost_finpartitionToCoverDesign_eq`,
  `Papers.arxiv_2308_03388.exists_isOptimalCoverLRUDesign`,
  `Papers.arxiv_2308_03388.coverDesignCost_le_partitionCost_of_isOptimalCoverLRUDesign`,
  `Papers.arxiv_2308_03388.exists_coverDesignCost_lt_partitionCost`

## Source correspondence

- `main4.tex` (`arXiv:2308.03388v1`):
  - Appendix A (`\label{app:algorithms}`, lines 1518–1565): Algorithms 1 and 2.
  - Appendix B (`\label{sec:app:chain}`, lines 1572–1642): Figures 7, 8, and 9.
  - Appendix C (`\label{app:cover_LRU}`, lines 1652–1680): `\label{eq:cost_cover}` and
    `\textsc{C--LRU Design}`.

## Formalization Notes

- In `main4.tex` line 1667 (`arXiv:2308.03388v1`), the pairwise disjointness condition for a
  `C-LRU` design is written as `$F_Q \cap F_{Q'} = \emptyset$ for all $Q, Q' \in S_c :
  F_Q \neq F_{Q'}$` together with `$\emptyset \notin S_c$`, which literally would permit two
  distinct tuples `(R₁, F)` and `(R₂, F)` with the same failure set `F` or an empty failure set
  `F = ∅`, contradicting the stated requirement at line 1659 that the failure sets partition `V`
  and every part belongs to exactly one failure set. `IsCoverLRUDesign` formalizes the intended
  partition condition directly via `∀ Q ∈ S_c, Q.failureSet.Nonempty`,
  `(S_c : Set (CoverLRU V)).PairwiseDisjoint CoverLRU.failureSet`, and
  `S_c.biUnion CoverLRU.failureSet = Finset.univ`.
-/

@[expose] public section

namespace Papers.arxiv_2308_03388

open Finset Relation

/-! ### Appendix A: Algorithms 1 and 2 -/

section Algorithms

/-- All vertices in `E_hat` with out-degree `0` in the induced digraph `D[E_hat]`. -/
def degreeSinks {E : Type*} (D : Digraph E) [DecidableRel D.Adj] (E_hat : Finset E) : Finset E :=
  E_hat.filter fun e ↦ ∀ z ∈ E_hat, ¬ D.Adj e z

/-- Definitional unfolding of `degreeSinks`. -/
lemma degreeSinks_def {E : Type*} (D : Digraph E) [DecidableRel D.Adj] (E_hat : Finset E) :
    degreeSinks D E_hat = E_hat.filter fun e ↦ ∀ z ∈ E_hat, ¬ D.Adj e z :=
  rfl

/-- Membership characterization for `degreeSinks`. -/
@[simp, grind =]
theorem mem_degreeSinks_iff {E : Type*} {D : Digraph E} [DecidableRel D.Adj]
    {E_hat : Finset E} {e : E} :
    e ∈ degreeSinks D E_hat ↔ e ∈ E_hat ∧ ∀ z ∈ E_hat, ¬ D.Adj e z :=
  Finset.mem_filter

/-- Every vertex returned by `degreeSinks D E_hat` belongs to `E_hat`. -/
theorem degreeSinks_subset {E : Type*} (D : Digraph E) [DecidableRel D.Adj] (E_hat : Finset E) :
    degreeSinks D E_hat ⊆ E_hat :=
  Finset.filter_subset _ _

/-- On an acyclic digraph `D`, every nonempty finite subset `E_hat` contains at least one sink in
the induced digraph `D[E_hat]`. -/
theorem degreeSinks_nonempty_of_isAcyclic {E : Type*} {D : Digraph E} [DecidableRel D.Adj]
    (hD : D.IsAcyclic) {E_hat : Finset E} (hE : E_hat.Nonempty) :
    (degreeSinks D E_hat).Nonempty := by
  obtain ⟨e₀, he₀⟩ := hE
  have hne : Nonempty (E_hat : Set E) := ⟨⟨e₀, he₀⟩⟩
  have hfin : Finite (E_hat : Set E) := E_hat.finite_toSet.to_subtype
  obtain ⟨⟨e, he⟩, hsink⟩ :=
    @Digraph.IsAcyclic.exists_isSink (E_hat : Set E) hfin hne (D.induce (E_hat : Set E))
      (hD.induce (E_hat : Set E))
  refine ⟨e, mem_degreeSinks_iff.mpr ⟨he, fun z hz hadj ↦ ?_⟩⟩
  exact hsink ⟨z, hz⟩ (Digraph.induce_adj.mpr hadj)

/-- Recursive sink-peeling step that removes `E_tilde = degreeSinks D E_hat` layer by layer,
updating `H(e) := {e} ∪ ⋃_{(e, z) ∈ A} H(z)` for `e ∈ E_tilde` until no sinks remain in `E_hat`. -/
def removalEdgesAux {E : Type*} [Fintype E] [DecidableEq E]
    (D : Digraph E) [DecidableRel D.Adj] (E_hat : Finset E) (H : E → Finset E) :
    E → Finset E :=
  let E_tilde := degreeSinks D E_hat
  if hne : E_tilde.Nonempty then
    let H' : E → Finset E := fun e ↦
      if e ∈ E_tilde then {e} ∪ (Finset.univ.filter (D.Adj e)).biUnion H else H e
    removalEdgesAux D (E_hat \ E_tilde) H'
  else H
termination_by E_hat.card
decreasing_by
  obtain ⟨s, hs⟩ := hne
  have hs_hat : s ∈ E_hat := degreeSinks_subset D E_hat hs
  exact Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.sdiff_subset, fun heq ↦ (Finset.mem_sdiff.mp (heq ▸ hs_hat)).2 hs⟩)

/-- Bottom-up sink-peeling procedure computing the reachable closure `H(e)` for every `e : E`
starting from `E_hat = Finset.univ` and `H₀ = fun _ ↦ ∅`. -/
def removalEdges {E : Type*} [Fintype E] [DecidableEq E]
    (D : Digraph E) [DecidableRel D.Adj] : E → Finset E :=
  removalEdgesAux D Finset.univ (fun _ ↦ ∅)

/-- Definitional unfolding of `removalEdges`. -/
lemma removalEdges_def {E : Type*} [Fintype E] [DecidableEq E]
    (D : Digraph E) [DecidableRel D.Adj] :
    removalEdges D = removalEdgesAux D Finset.univ (fun _ ↦ ∅) :=
  rfl

private lemma removalEdgesAux_spec {E : Type*} [Fintype E] [DecidableEq E]
    {D : Digraph E} [DecidableRel D.Adj] (hD : D.IsAcyclic) :
    ∀ (n : ℕ) (E_hat : Finset E) (H : E → Finset E),
      E_hat.card ≤ n →
      (∀ ⦃x z : E⦄, x ∉ E_hat → D.Adj x z → z ∉ E_hat) →
      (∀ ⦃x : E⦄, x ∉ E_hat → ∀ y : E, y ∈ H x ↔ ReflTransGen D.Adj x y) →
      ∀ e e' : E, e' ∈ removalEdgesAux D E_hat H e ↔ ReflTransGen D.Adj e e' := by
  intro n
  induction n with
  | zero =>
    intro E_hat H hcard _ hcorrect e e'
    have hE_empty : E_hat = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    have htilde_empty : ¬ (degreeSinks D E_hat).Nonempty := by
      rw [hE_empty]
      rintro ⟨x, hx⟩
      exact Finset.notMem_empty x (degreeSinks_subset D ∅ hx)
    rw [removalEdgesAux]
    split_ifs
    exact hcorrect (by rw [hE_empty]; exact Finset.notMem_empty e) e'
  | succ m ih =>
    intro E_hat H hcard hclosed hcorrect e e'
    rw [removalEdgesAux]
    split_ifs with hne
    · let E_tilde := degreeSinks D E_hat
      let H' : E → Finset E := fun x ↦
        if x ∈ E_tilde then {x} ∪ (Finset.univ.filter (D.Adj x)).biUnion H else H x
      have hcard' : (E_hat \ E_tilde).card ≤ m := by
        obtain ⟨s, hs⟩ := hne
        have hs_hat : s ∈ E_hat := degreeSinks_subset D E_hat hs
        have hlt : (E_hat \ E_tilde).card < E_hat.card :=
          Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.mpr
              ⟨Finset.sdiff_subset, fun heq ↦ (Finset.mem_sdiff.mp (heq ▸ hs_hat)).2 hs⟩)
        omega
      have hclosed' : ∀ ⦃x z : E⦄, x ∉ E_hat \ E_tilde → D.Adj x z → z ∉ E_hat \ E_tilde := by
        intro x z hx hadj hz
        rw [Finset.mem_sdiff] at hx hz
        by_cases hx_hat : x ∈ E_hat
        · have hx_tilde : x ∈ E_tilde := by tauto
          exact (mem_degreeSinks_iff.mp hx_tilde).2 z hz.1 hadj
        · exact hclosed hx_hat hadj hz.1
      have hcorrect' :
          ∀ ⦃x : E⦄, x ∉ E_hat \ E_tilde → ∀ y : E, y ∈ H' x ↔ ReflTransGen D.Adj x y := by
        intro x hx y
        by_cases hx_hat : x ∈ E_hat
        · have hx_tilde : x ∈ E_tilde := by
            rw [Finset.mem_sdiff] at hx
            tauto
          have hH' : H' x = {x} ∪ (Finset.univ.filter (D.Adj x)).biUnion H := by
            simp only [H']
            split_ifs
            rfl
          rw [hH']
          simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion,
            Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro (rfl | ⟨z, hadj, hyz⟩)
            · exact .refl
            · have hz_not : z ∉ E_hat := fun hz_hat ↦
                (mem_degreeSinks_iff.mp hx_tilde).2 z hz_hat hadj
              exact .head hadj ((hcorrect hz_not y).mp hyz)
          · intro hxy
            rcases ReflTransGen.cases_head hxy with rfl | ⟨z, hadj, hzy⟩
            · exact Or.inl rfl
            · have hz_not : z ∉ E_hat := fun hz_hat ↦
                (mem_degreeSinks_iff.mp hx_tilde).2 z hz_hat hadj
              exact Or.inr ⟨z, hadj, (hcorrect hz_not y).mpr hzy⟩
        · have hx_not_tilde : x ∉ E_tilde := fun hx_t ↦ hx_hat (degreeSinks_subset D E_hat hx_t)
          have hH' : H' x = H x := by
            simp only [H']
            split_ifs
            rfl
          rw [hH']
          exact hcorrect hx_hat y
      exact ih (E_hat \ E_tilde) H' hcard' hclosed' hcorrect' e e'
    · have hE_empty : E_hat = ∅ := by
        by_contra hne_hat
        exact hne (degreeSinks_nonempty_of_isAcyclic hD (Finset.nonempty_iff_ne_empty.mpr hne_hat))
      exact hcorrect (by rw [hE_empty]; exact Finset.notMem_empty e) e'

/-- Membership characterization for `removalEdges`: on any finite acyclic digraph `D`,
`e' ∈ removalEdges D e` if and only if `e'` is reachable from `e` along `D`. -/
@[simp, grind =]
theorem mem_removalEdges_iff {E : Type*} [Fintype E] [DecidableEq E] {D : Digraph E}
    [DecidableRel D.Adj] (hD : D.IsAcyclic) {e e' : E} :
    e' ∈ removalEdges D e ↔ ReflTransGen D.Adj e e' := by
  rw [removalEdges_def]
  exact removalEdgesAux_spec hD Finset.univ.card Finset.univ (fun _ ↦ ∅) le_rfl
    (fun x _ hx _ ↦ False.elim (hx (Finset.mem_univ x)))
    (fun x hx _ ↦ False.elim (hx (Finset.mem_univ x))) e e'

/-- For any finite acyclic digraph `D`, `removalEdges D e` equals the set of all vertices reachable
from `e` in `D`. -/
theorem removalEdges_eq_reachable {E : Type*} [Fintype E] [DecidableEq E] {D : Digraph E}
    [DecidableRel D.Adj] (hD : D.IsAcyclic) (e : E) :
    removalEdges D e =
      @Finset.filter E (fun e' ↦ ReflTransGen D.Adj e e') (Classical.decPred _) Finset.univ := by
  ext e'
  rw [mem_removalEdges_iff hD, @Finset.mem_filter E _ (Classical.decPred _) Finset.univ e']
  exact (and_iff_right (Finset.mem_univ e')).symm

/-- For an acyclic precedence digraph `D : Digraph G.edgeSet`, `removalEdges D e` equals
`successorEdges D e` ($H(e)$). -/
theorem removalEdges_eq_successorEdges {V : Type*} [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] [DecidableEq G.edgeSet] {D : Digraph G.edgeSet} [DecidableRel D.Adj]
    (hD : D.IsAcyclic) (e : G.edgeSet) :
    removalEdges D e = successorEdges D e := by
  ext e'
  rw [mem_removalEdges_iff hD, mem_successorEdges_iff]

end Algorithms

/-! ### Appendix B: Two Cog-Wheels with a Chain (`\label{sec:app:chain}`, Figures 7–9) -/

section ChainCogwheelExample

/-- Parts of the two cog-wheels with a 12-link chain system. Link `k ∈ {1, ..., 12}` corresponds to
`.link (k : Fin 12)` modulo 12 (so link `12` is `.link 0`, link `3` is `.link 3`, and link `4` is
`.link 4`). -/
inductive ChainCogwheelPart : Type
  | cogA
  | cogB
  | link (i : Fin 12)
  deriving DecidableEq, Inhabited

/-- Explicit equivalence witnessing finiteness of `ChainCogwheelPart` (14 parts). -/
def chainCogwheelPartEquiv : ChainCogwheelPart ≃ Unit ⊕ Unit ⊕ Fin 12 where
  toFun
    | .cogA => Sum.inl ()
    | .cogB => Sum.inr (Sum.inl ())
    | .link i => Sum.inr (Sum.inr i)
  invFun
    | Sum.inl () => .cogA
    | Sum.inr (Sum.inl ()) => .cogB
    | Sum.inr (Sum.inr i) => .link i
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | _ | _ <;> rfl

instance instFintypeChainCogwheelPart : Fintype ChainCogwheelPart :=
  Fintype.ofEquiv (Unit ⊕ Unit ⊕ Fin 12) chainCogwheelPartEquiv.symm

/-- Adjacency relation for `chainCogwheelGraph`: a 12-cycle among `link 0, ..., link 11`
together with edges `{cogA, link 3}` and `{cogB, link 3}`. -/
def chainCogwheelAdj : ChainCogwheelPart → ChainCogwheelPart → Prop
  | .cogA, .link i => i = 3
  | .link i, .cogA => i = 3
  | .cogB, .link i => i = 3
  | .link i, .cogB => i = 3
  | .link i, .link j => j = i + 1 ∨ i = j + 1
  | _, _ => False

instance instDecidableRelChainCogwheelAdj : DecidableRel chainCogwheelAdj := fun u v ↦
  match u, v with
  | .cogA, .cogA => isFalse False.elim
  | .cogA, .cogB => isFalse False.elim
  | .cogA, .link i => inferInstanceAs (Decidable (i = 3))
  | .cogB, .cogA => isFalse False.elim
  | .cogB, .cogB => isFalse False.elim
  | .cogB, .link i => inferInstanceAs (Decidable (i = 3))
  | .link i, .cogA => inferInstanceAs (Decidable (i = 3))
  | .link i, .cogB => inferInstanceAs (Decidable (i = 3))
  | .link i, .link j => inferInstanceAs (Decidable (j = i + 1 ∨ i = j + 1))

/-- Connection graph for the two cog-wheels with a 12-link chain. -/
def chainCogwheelGraph : SimpleGraph ChainCogwheelPart where
  Adj := chainCogwheelAdj
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> simp_all [chainCogwheelAdj, or_comm]⟩
  loopless := ⟨fun u h ↦ by
    cases u with
    | cogA | cogB => exact h
    | link i =>
      change i = i + 1 ∨ i = i + 1 at h
      omega⟩

/-- Characterization of adjacency in `chainCogwheelGraph`. -/
@[simp, grind =]
lemma chainCogwheelGraph_adj (u v : ChainCogwheelPart) :
    chainCogwheelGraph.Adj u v ↔ chainCogwheelAdj u v :=
  Iff.rfl

instance instDecidableRelChainCogwheelGraphAdj : DecidableRel chainCogwheelGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (chainCogwheelAdj u v))

/-- The connection graph `chainCogwheelGraph` is connected. -/
theorem isConnected_chainCogwheelGraph : chainCogwheelGraph.Connected := by
  have hlink : ∀ i : Fin 12, chainCogwheelGraph.Reachable (.link 0) (.link i) := by
    intro ⟨n, hn⟩
    induction n with
    | zero => exact .refl _
    | succ k ih =>
      have hk : k < 12 := Nat.lt_of_succ_lt hn
      have hadj : chainCogwheelGraph.Adj (.link ⟨k, hk⟩) (.link ⟨k + 1, hn⟩) := by
        rw [chainCogwheelGraph_adj]
        refine Or.inl ?_
        ext
        simp [Fin.val_add]
        omega
      exact (ih hk).trans hadj.reachable
  have h03 : chainCogwheelGraph.Reachable (.link 0) (.link 3) := hlink 3
  have h3A : chainCogwheelGraph.Reachable (.link 3) .cogA :=
    SimpleGraph.Adj.reachable ((chainCogwheelGraph_adj (.link 3) .cogA).mpr rfl)
  have h3B : chainCogwheelGraph.Reachable (.link 3) .cogB :=
    SimpleGraph.Adj.reachable ((chainCogwheelGraph_adj (.link 3) .cogB).mpr rfl)
  have hroot : ∀ v : ChainCogwheelPart, chainCogwheelGraph.Reachable (.link 0) v := by
    intro v
    cases v with
    | cogA => exact h03.trans h3A
    | cogB => exact h03.trans h3B
    | link i => exact hlink i
  exact ⟨fun u v ↦ (hroot u).symm.trans (hroot v)⟩

/-- Edge `{A, 3}` connecting cog-wheel `A` to link `3`. -/
def chainEdgeA3 : chainCogwheelGraph.edgeSet :=
  ⟨s(.cogA, .link 3),
    chainCogwheelGraph.mem_edgeSet.mpr ((chainCogwheelGraph_adj .cogA (.link 3)).mpr rfl)⟩

/-- Edge `{B, 3}` connecting cog-wheel `B` to link `3`. -/
def chainEdgeB3 : chainCogwheelGraph.edgeSet :=
  ⟨s(.cogB, .link 3),
    chainCogwheelGraph.mem_edgeSet.mpr ((chainCogwheelGraph_adj .cogB (.link 3)).mpr rfl)⟩

/-- Internal chain edge `{3, 4}` connecting links `3` and `4`. -/
def chainEdge34 : chainCogwheelGraph.edgeSet :=
  ⟨s(.link 3, .link 4),
    chainCogwheelGraph.mem_edgeSet.mpr
      ((chainCogwheelGraph_adj (.link 3) (.link 4)).mpr (Or.inl rfl))⟩

/-- Precedence digraph for the cog-wheel and chain system, with directed arcs `{A, 3} → {3, 4}` and
`{B, 3} → {3, 4}`. -/
def chainCogwheelPrecedence : Digraph chainCogwheelGraph.edgeSet where
  Adj e₁ e₂ := (e₁ = chainEdgeA3 ∨ e₁ = chainEdgeB3) ∧ e₂ = chainEdge34

/-- Characterization of adjacency in `chainCogwheelPrecedence`. -/
@[simp, grind =]
lemma chainCogwheelPrecedence_adj (e₁ e₂ : chainCogwheelGraph.edgeSet) :
    chainCogwheelPrecedence.Adj e₁ e₂ ↔
      (e₁ = chainEdgeA3 ∨ e₁ = chainEdgeB3) ∧ e₂ = chainEdge34 :=
  Iff.rfl

instance instDecidableRelChainCogwheelPrecedenceAdj : DecidableRel chainCogwheelPrecedence.Adj :=
  fun e₁ e₂ ↦
    inferInstanceAs (Decidable ((e₁ = chainEdgeA3 ∨ e₁ = chainEdgeB3) ∧ e₂ = chainEdge34))

private lemma chainEdge34_ne_chainEdgeA3 : chainEdge34 ≠ chainEdgeA3 := by
  intro h
  have hmem : ChainCogwheelPart.cogA ∈ (chainEdge34 : Sym2 ChainCogwheelPart) := by
    rw [h]
    exact Sym2.mem_mk_left ChainCogwheelPart.cogA (ChainCogwheelPart.link 3)
  rcases Sym2.mem_iff.mp hmem with h1 | h2
  · cases h1
  · cases h2

private lemma chainEdge34_ne_chainEdgeB3 : chainEdge34 ≠ chainEdgeB3 := by
  intro h
  have hmem : ChainCogwheelPart.cogB ∈ (chainEdge34 : Sym2 ChainCogwheelPart) := by
    rw [h]
    exact Sym2.mem_mk_left ChainCogwheelPart.cogB (ChainCogwheelPart.link 3)
  rcases Sym2.mem_iff.mp hmem with h1 | h2
  · cases h1
  · cases h2

/-- Every arc of `chainCogwheelPrecedence` connects distinct adjacent edges sharing link `3`. -/
theorem isAdjacentEdgePrecedence_chainCogwheel :
    IsAdjacentEdgePrecedence chainCogwheelGraph chainCogwheelPrecedence := by
  rw [isAdjacentEdgePrecedence_iff]
  rintro e₁ e₂ ⟨hleft, rfl⟩
  rcases hleft with rfl | rfl
  · refine ⟨chainEdge34_ne_chainEdgeA3.symm, ChainCogwheelPart.link 3,
      Sym2.mem_mk_right ChainCogwheelPart.cogA (ChainCogwheelPart.link 3),
      Sym2.mem_mk_left (ChainCogwheelPart.link 3) (ChainCogwheelPart.link 4)⟩
  · refine ⟨chainEdge34_ne_chainEdgeB3.symm, ChainCogwheelPart.link 3,
      Sym2.mem_mk_right ChainCogwheelPart.cogB (ChainCogwheelPart.link 3),
      Sym2.mem_mk_left (ChainCogwheelPart.link 3) (ChainCogwheelPart.link 4)⟩

/-- The precedence digraph `chainCogwheelPrecedence` is acyclic. -/
theorem isAcyclic_chainCogwheelPrecedence : chainCogwheelPrecedence.IsAcyclic := by
  rw [Digraph.isAcyclic_iff]
  intro e hee
  obtain ⟨v, hev, _⟩ := TransGen.head'_iff.mp hee
  obtain ⟨u, _, hue⟩ := TransGen.tail'_iff.mp hee
  rw [chainCogwheelPrecedence_adj] at hev hue
  rcases hev.1 with rfl | rfl
  · exact chainEdge34_ne_chainEdgeA3 hue.2.symm
  · exact chainEdge34_ne_chainEdgeB3 hue.2.symm

/-- The chain LRU $Q = \{1, \dots, 12\}$ consisting of all 12 chain links. -/
def chainLRU : Finset ChainCogwheelPart :=
  (Finset.univ : Finset (Fin 12)).image ChainCogwheelPart.link

/-- Membership characterization for `chainLRU`. -/
@[simp, grind =]
lemma mem_chainLRU_iff {x : ChainCogwheelPart} : x ∈ chainLRU ↔ ∃ i : Fin 12, x = .link i := by
  simp only [chainLRU, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩, fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩⟩

private lemma boundaryEdges_chainLRU :
    boundaryEdges chainCogwheelGraph chainLRU = {chainEdgeA3, chainEdgeB3} := by
  ext e
  simp only [mem_boundaryEdges_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨u, v, heuv, hu, hv⟩
    have hadj : chainCogwheelGraph.Adj u v :=
      chainCogwheelGraph.mem_edgeSet.mp (heuv ▸ e.2)
    obtain ⟨i, rfl⟩ := mem_chainLRU_iff.mp hu
    cases v with
    | link j => exact False.elim (hv (mem_chainLRU_iff.mpr ⟨j, rfl⟩))
    | cogA =>
      have hi : i = 3 := (chainCogwheelGraph_adj (.link i) .cogA).mp hadj
      subst hi
      exact Or.inl (Subtype.ext (heuv.trans Sym2.eq_swap))
    | cogB =>
      have hi : i = 3 := (chainCogwheelGraph_adj (.link i) .cogB).mp hadj
      subst hi
      exact Or.inr (Subtype.ext (heuv.trans Sym2.eq_swap))
  · rintro (rfl | rfl)
    · exact ⟨.link 3, .cogA, Sym2.eq_swap, mem_chainLRU_iff.mpr ⟨3, rfl⟩,
        fun h ↦ by rcases mem_chainLRU_iff.mp h with ⟨_, hc⟩; cases hc⟩
    · exact ⟨.link 3, .cogB, Sym2.eq_swap, mem_chainLRU_iff.mpr ⟨3, rfl⟩,
        fun h ↦ by rcases mem_chainLRU_iff.mp h with ⟨_, hc⟩; cases hc⟩

private lemma mem_successorEdges_chainCogwheel_iff {e e' : chainCogwheelGraph.edgeSet} :
    e' ∈ successorEdges chainCogwheelPrecedence e ↔
      e' = e ∨ ((e = chainEdgeA3 ∨ e = chainEdgeB3) ∧ e' = chainEdge34) := by
  rw [mem_successorEdges_iff]
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl rfl
    | @tail b c hbc hadj ih =>
      rw [chainCogwheelPrecedence_adj] at hadj
      rcases ih with rfl | ⟨_, rfl⟩
      · exact Or.inr hadj
      · rcases hadj.1 with h1 | h2
        · exact False.elim (chainEdge34_ne_chainEdgeA3 h1)
        · exact False.elim (chainEdge34_ne_chainEdgeB3 h2)
  · rintro (rfl | ⟨hleft, rfl⟩)
    · exact .refl
    · exact .single ((chainCogwheelPrecedence_adj e chainEdge34).mpr ⟨hleft, rfl⟩)

/-- Exact disassembly edge set $\Gamma(\mathrm{chainLRU}) = \{\{A, 3\}, \{B, 3\}, \{3, 4\}\}$. -/
theorem disassemblyEdges_chainLRU :
    disassemblyEdges chainCogwheelGraph chainCogwheelPrecedence chainLRU =
      {chainEdgeA3, chainEdgeB3, chainEdge34} := by
  ext e
  rw [mem_disassemblyEdges_iff]
  simp only [boundaryEdges_chainLRU, mem_successorEdges_chainCogwheel_iff,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨b, rfl | rfl, rfl | ⟨_, rfl⟩⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact ⟨chainEdgeA3, Or.inl rfl, Or.inl rfl⟩
    · exact ⟨chainEdgeB3, Or.inr rfl, Or.inl rfl⟩
    · exact ⟨chainEdgeA3, Or.inl rfl, Or.inr ⟨Or.inl rfl, rfl⟩⟩

/-- The internal chain link `{3, 4}` has both endpoints inside `chainLRU` and therefore does not
cross `boundaryEdges`, yet it still belongs to `disassemblyEdges`. -/
theorem internal_edge_mem_disassemblyEdges_chainLRU :
    (∀ v ∈ (chainEdge34 : Sym2 ChainCogwheelPart), v ∈ chainLRU) ∧
      chainEdge34 ∉ boundaryEdges chainCogwheelGraph chainLRU ∧
        chainEdge34 ∈ disassemblyEdges chainCogwheelGraph chainCogwheelPrecedence chainLRU := by
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact mem_chainLRU_iff.mpr ⟨3, rfl⟩
    · exact mem_chainLRU_iff.mpr ⟨4, rfl⟩
  · rw [boundaryEdges_chainLRU]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨chainEdge34_ne_chainEdgeA3, chainEdge34_ne_chainEdgeB3⟩
  · rw [disassemblyEdges_chainLRU]
    simp

end ChainCogwheelExample

/-! ### Appendix C: `C-LRU Design` Without Partitioning Constraint -/

section CoverLRUDesign

/-- A covering LRU (`C-LRU`) $Q = (R_Q, F_Q)$ consisting of a replacement set $R_Q \subseteq V$
and a failure set $F_Q \subseteq R_Q$. -/
@[ext]
structure CoverLRU (V : Type*) where
  /-- The set of parts replaced when any part in `failureSet` fails ($R_Q \subseteq V$). -/
  replacementSet : Finset V
  /-- The set of parts whose failure triggers replacement of `replacementSet` ($F_Q \subseteq R_Q$).
  -/
  failureSet : Finset V
  /-- Every triggering part belongs to the replacement set ($F_Q \subseteq R_Q$). -/
  failureSet_subset : failureSet ⊆ replacementSet

instance instDecidableEqCoverLRU {V : Type*} [DecidableEq V] :
    DecidableEq (CoverLRU V) := fun a b ↦
  decidable_of_iff (a.replacementSet = b.replacementSet ∧ a.failureSet = b.failureSet)
    ⟨fun ⟨hr, hf⟩ ↦ CoverLRU.ext hr hf, fun h ↦ h ▸ ⟨rfl, rfl⟩⟩

instance instFiniteCoverLRU {V : Type*} [Finite V] : Finite (CoverLRU V) :=
  Finite.of_injective (fun Q : CoverLRU V ↦ (Q.replacementSet, Q.failureSet))
    fun _ _ h ↦ CoverLRU.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

section CoverCostAndDesign

variable {V : Type*} [Fintype V]

/-- Feasibility predicate for a `C-LRU` design `S_c : Finset (CoverLRU V)`: every `Q ∈ S_c` has
nonempty `failureSet` (and hence nonempty `replacementSet`), and the failure sets
`{Q.failureSet | Q ∈ S_c}` partition `V`. -/
def IsCoverLRUDesign [DecidableEq V] (S_c : Finset (CoverLRU V)) : Prop :=
  (∀ Q ∈ S_c, Q.failureSet.Nonempty) ∧
    (S_c : Set (CoverLRU V)).PairwiseDisjoint CoverLRU.failureSet ∧
      S_c.biUnion CoverLRU.failureSet = Finset.univ

/-- Definitional unfolding of `IsCoverLRUDesign`. -/
lemma isCoverLRUDesign_def [DecidableEq V] (S_c : Finset (CoverLRU V)) :
    IsCoverLRUDesign S_c =
      ((∀ Q ∈ S_c, Q.failureSet.Nonempty) ∧
        (S_c : Set (CoverLRU V)).PairwiseDisjoint CoverLRU.failureSet ∧
          S_c.biUnion CoverLRU.failureSet = Finset.univ) :=
  rfl

/-- Characterization of `IsCoverLRUDesign`. -/
@[simp, grind =]
lemma isCoverLRUDesign_iff [DecidableEq V] {S_c : Finset (CoverLRU V)} :
    IsCoverLRUDesign S_c ↔
      (∀ Q ∈ S_c, Q.failureSet.Nonempty) ∧
        (S_c : Set (CoverLRU V)).PairwiseDisjoint CoverLRU.failureSet ∧
          S_c.biUnion CoverLRU.failureSet = Finset.univ :=
  Iff.rfl

/-- Every part `v : V` in a `C-LRU` design belongs to at least one replacement set. -/
theorem IsCoverLRUDesign.exists_mem_replacementSet [DecidableEq V]
    {S_c : Finset (CoverLRU V)} (hS : IsCoverLRUDesign S_c) (v : V) :
    ∃ Q ∈ S_c, v ∈ Q.replacementSet := by
  have hv : v ∈ S_c.biUnion CoverLRU.failureSet := by
    rw [hS.2.2]
    exact Finset.mem_univ v
  obtain ⟨Q, hQ, hvF⟩ := Finset.mem_biUnion.mp hv
  exact ⟨Q, hQ, Q.failureSet_subset hvF⟩

/-- Every part `v : V` in a `C-LRU` design belongs to a unique failure set. -/
theorem IsCoverLRUDesign.existsUnique_mem_failureSet [DecidableEq V]
    {S_c : Finset (CoverLRU V)} (hS : IsCoverLRUDesign S_c) (v : V) :
    ∃! Q : CoverLRU V, Q ∈ S_c ∧ v ∈ Q.failureSet := by
  have hv : v ∈ S_c.biUnion CoverLRU.failureSet := by
    rw [hS.2.2]
    exact Finset.mem_univ v
  obtain ⟨Q, hQ, hvF⟩ := Finset.mem_biUnion.mp hv
  refine ⟨Q, ⟨hQ, hvF⟩, fun Q' ⟨hQ', hvF'⟩ ↦ ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (hS.2.1 hQ' hQ hne) hvF' hvF

/-- Average cost per time unit $\omega_c(Q)$ of a single covering LRU $Q = (R_Q, F_Q)$:
$\omega_c(Q) = (\sum_{v \in F_Q} \lambda(\{v\}))
(\sum_{e \in \Gamma(R_Q)} w(e) + \sum_{u \in R_Q} \ell(u))$. -/
noncomputable def coverLRUCost (G : SimpleGraph V) (D : Digraph G.edgeSet)
    (w : G.edgeSet → ℝ) (ell : V → ℝ) (lam : Finset V → ℝ) (Q : CoverLRU V) : ℝ :=
  (∑ v ∈ Q.failureSet, lam {v}) *
    (disassemblyCost G D w Q.replacementSet + ∑ u ∈ Q.replacementSet, ell u)

/-- Definitional unfolding of `coverLRUCost`. -/
lemma coverLRUCost_def (G : SimpleGraph V) (D : Digraph G.edgeSet)
    (w : G.edgeSet → ℝ) (ell : V → ℝ) (lam : Finset V → ℝ) (Q : CoverLRU V) :
    coverLRUCost G D w ell lam Q =
      (∑ v ∈ Q.failureSet, lam {v}) *
        (disassemblyCost G D w Q.replacementSet + ∑ u ∈ Q.replacementSet, ell u) :=
  rfl

/-- Expanded sum decomposition of `coverLRUCost` into disassembly and purchase terms. -/
theorem coverLRUCost_eq_sum (G : SimpleGraph V) (D : Digraph G.edgeSet)
    (w : G.edgeSet → ℝ) (ell : V → ℝ) (lam : Finset V → ℝ) (Q : CoverLRU V) :
    coverLRUCost G D w ell lam Q =
      (∑ e ∈ disassemblyEdges G D Q.replacementSet, w e) * (∑ v ∈ Q.failureSet, lam {v}) +
        (∑ u ∈ Q.replacementSet, ell u) * (∑ v ∈ Q.failureSet, lam {v}) := by
  rw [coverLRUCost_def, disassemblyCost_def]
  ring

/-- Total average cost per time unit $\pi_c(S_c) = \sum_{Q \in S_c} \omega_c(Q)$ of a `C-LRU`
design. -/
noncomputable def coverDesignCost (G : SimpleGraph V) (D : Digraph G.edgeSet)
    (w : G.edgeSet → ℝ) (ell : V → ℝ) (lam : Finset V → ℝ)
    (S_c : Finset (CoverLRU V)) : ℝ :=
  ∑ Q ∈ S_c, coverLRUCost G D w ell lam Q

/-- Definitional unfolding of `coverDesignCost`. -/
lemma coverDesignCost_def (G : SimpleGraph V) (D : Digraph G.edgeSet)
    (w : G.edgeSet → ℝ) (ell : V → ℝ) (lam : Finset V → ℝ)
    (S_c : Finset (CoverLRU V)) :
    coverDesignCost G D w ell lam S_c = ∑ Q ∈ S_c, coverLRUCost G D w ell lam Q :=
  rfl

/-- Expanded sum decomposition of `coverDesignCost` into total disassembly and purchase costs. -/
theorem coverDesignCost_eq_sum (G : SimpleGraph V) (D : Digraph G.edgeSet)
    (w : G.edgeSet → ℝ) (ell : V → ℝ) (lam : Finset V → ℝ)
    (S_c : Finset (CoverLRU V)) :
    coverDesignCost G D w ell lam S_c =
      (∑ Q ∈ S_c, (∑ b ∈ disassemblyEdges G D Q.replacementSet, w b) *
        ∑ v ∈ Q.failureSet, lam {v}) +
      (∑ Q ∈ S_c, (∑ u ∈ Q.replacementSet, ell u) * ∑ v ∈ Q.failureSet, lam {v}) := by
  rw [coverDesignCost_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun Q _ ↦ coverLRUCost_eq_sum G D w ell lam Q

section DecidableCoverDesign

variable [DecidableEq V]

/-- Optimality predicate for a covering LRU design `S_c`. -/
def IsOptimalCoverLRUDesign (G : SimpleGraph V) (D : Digraph G.edgeSet)
    (w : G.edgeSet → ℝ) (ell : V → ℝ) (lam : Finset V → ℝ)
    (S_c : Finset (CoverLRU V)) : Prop :=
  IsCoverLRUDesign S_c ∧
    ∀ S_c' : Finset (CoverLRU V), IsCoverLRUDesign S_c' →
      coverDesignCost G D w ell lam S_c ≤ coverDesignCost G D w ell lam S_c'

/-- Definitional unfolding of `IsOptimalCoverLRUDesign`. -/
lemma isOptimalCoverLRUDesign_def (G : SimpleGraph V) (D : Digraph G.edgeSet)
    (w : G.edgeSet → ℝ) (ell : V → ℝ) (lam : Finset V → ℝ)
    (S_c : Finset (CoverLRU V)) :
    IsOptimalCoverLRUDesign G D w ell lam S_c =
      (IsCoverLRUDesign S_c ∧
        ∀ S_c' : Finset (CoverLRU V), IsCoverLRUDesign S_c' →
          coverDesignCost G D w ell lam S_c ≤ coverDesignCost G D w ell lam S_c') :=
  rfl

/-- Characterization of `IsOptimalCoverLRUDesign`. -/
@[simp, grind =]
lemma isOptimalCoverLRUDesign_iff {G : SimpleGraph V} {D : Digraph G.edgeSet}
    {w : G.edgeSet → ℝ} {ell : V → ℝ} {lam : Finset V → ℝ}
    {S_c : Finset (CoverLRU V)} :
    IsOptimalCoverLRUDesign G D w ell lam S_c ↔
      IsCoverLRUDesign S_c ∧
        ∀ S_c' : Finset (CoverLRU V), IsCoverLRUDesign S_c' →
          coverDesignCost G D w ell lam S_c ≤ coverDesignCost G D w ell lam S_c' :=
  Iff.rfl

/-- Embeds any partition `S : Finpartition Finset.univ` into `Finset (CoverLRU V)` by taking
$R_Q = F_Q = Q$ for each $Q \in S$. -/
def finpartitionToCoverDesign (S : Finpartition (Finset.univ : Finset V)) : Finset (CoverLRU V) :=
  S.parts.image fun Q ↦ ⟨Q, Q, Subset.rfl⟩

/-- Definitional unfolding of `finpartitionToCoverDesign`. -/
lemma finpartitionToCoverDesign_def (S : Finpartition (Finset.univ : Finset V)) :
    finpartitionToCoverDesign S = S.parts.image fun Q ↦ ⟨Q, Q, Subset.rfl⟩ :=
  rfl

/-- Membership characterization for `finpartitionToCoverDesign`. -/
@[simp, grind =]
theorem mem_finpartitionToCoverDesign_iff {S : Finpartition (Finset.univ : Finset V)}
    {Q_c : CoverLRU V} :
    Q_c ∈ finpartitionToCoverDesign S ↔
      ∃ Q ∈ S.parts, (⟨Q, Q, Subset.rfl⟩ : CoverLRU V) = Q_c :=
  Finset.mem_image

/-- Every partition `S` defines a valid `C-LRU` design `finpartitionToCoverDesign S`. -/
theorem isCoverLRUDesign_finpartitionToCoverDesign
    (S : Finpartition (Finset.univ : Finset V)) :
    IsCoverLRUDesign (finpartitionToCoverDesign S) := by
  refine ⟨?_, ?_, ?_⟩
  · intro Q_c hQ_c
    obtain ⟨Q, hQ, rfl⟩ := mem_finpartitionToCoverDesign_iff.mp hQ_c
    exact Finset.nonempty_iff_ne_empty.mpr (S.ne_bot hQ)
  · intro Q₁ hQ₁ Q₂ hQ₂ hne
    obtain ⟨A, hA, rfl⟩ := mem_finpartitionToCoverDesign_iff.mp (Finset.mem_coe.mp hQ₁)
    obtain ⟨B, hB, rfl⟩ := mem_finpartitionToCoverDesign_iff.mp (Finset.mem_coe.mp hQ₂)
    exact S.disjoint hA hB (fun hAB ↦ hne (by subst hAB; rfl))
  · ext v
    simp only [Finset.mem_biUnion, mem_finpartitionToCoverDesign_iff, Finset.mem_univ, iff_true]
    obtain ⟨Q, hQ, hv⟩ := S.exists_mem (Finset.mem_univ v)
    exact ⟨⟨Q, Q, Subset.rfl⟩, ⟨Q, hQ, rfl⟩, hv⟩

/-- Under an additive failure rate function `lam`, `coverDesignCost (finpartitionToCoverDesign S)`
equals `partitionCost S`. -/
theorem coverDesignCost_finpartitionToCoverDesign_eq {G : SimpleGraph V} {D : Digraph G.edgeSet}
    {w : G.edgeSet → ℝ} {ell : V → ℝ} {lam : Finset V → ℝ} (hadd : IsAdditiveFailureRate lam)
    (S : Finpartition (Finset.univ : Finset V)) :
    coverDesignCost G D w ell lam (finpartitionToCoverDesign S) =
      partitionCost G D w ell lam S := by
  rw [coverDesignCost_def, partitionCost_def, finpartitionToCoverDesign_def, Finset.sum_image]
  · refine Finset.sum_congr rfl fun Q _ ↦ ?_
    rw [coverLRUCost_def, lruCost_def, ← hadd Q]
  · intro A _ B _ hAB
    exact congrArg CoverLRU.replacementSet hAB

/-- An optimal `C-LRU` design always exists on any finite system. -/
theorem exists_isOptimalCoverLRUDesign (G : SimpleGraph V) (D : Digraph G.edgeSet)
    (w : G.edgeSet → ℝ) (ell : V → ℝ) (lam : Finset V → ℝ) :
    ∃ S_c : Finset (CoverLRU V), IsOptimalCoverLRUDesign G D w ell lam S_c := by
  obtain ⟨S, -⟩ := exists_isOptimalLRUDesign G D w ell lam
  let _ : Fintype (Finset (CoverLRU V)) := Fintype.ofFinite _
  let designs : Finset (Finset (CoverLRU V)) :=
    @Finset.filter (Finset (CoverLRU V)) IsCoverLRUDesign (Classical.decPred _) Finset.univ
  have hne : designs.Nonempty := by
    refine ⟨finpartitionToCoverDesign S,
      (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
        ⟨Finset.mem_univ _, isCoverLRUDesign_finpartitionToCoverDesign S⟩⟩
  obtain ⟨S_c, hmem, hmin⟩ := Finset.exists_min_image designs (coverDesignCost G D w ell lam) hne
  have hfeas : IsCoverLRUDesign S_c :=
    ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hmem).2
  refine ⟨S_c, hfeas, fun S_c' hfeas' ↦ hmin S_c' ?_⟩
  exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ _, hfeas'⟩

/-- Every optimal `C-LRU` design has total cost at most the cost of every partition LRU design `S`
(when `lam` is additive). -/
theorem coverDesignCost_le_partitionCost_of_isOptimalCoverLRUDesign
    {G : SimpleGraph V} {D : Digraph G.edgeSet}
    {w : G.edgeSet → ℝ} {ell : V → ℝ} {lam : Finset V → ℝ}
    (hadd : IsAdditiveFailureRate lam) {S_c : Finset (CoverLRU V)}
    (hopt : IsOptimalCoverLRUDesign G D w ell lam S_c)
    (S : Finpartition (Finset.univ : Finset V)) :
    coverDesignCost G D w ell lam S_c ≤ partitionCost G D w ell lam S :=
  (hopt.2 (finpartitionToCoverDesign S) (isCoverLRUDesign_finpartitionToCoverDesign S)).trans_eq
    (coverDesignCost_finpartitionToCoverDesign_eq hadd S)

end DecidableCoverDesign

end CoverCostAndDesign

section CoverSeparationWitness

private def pathFourAdj (u v : Fin 4) : Prop :=
  u.1 + 1 = v.1 ∨ v.1 + 1 = u.1

private def pathFourGraph : SimpleGraph (Fin 4) where
  Adj := pathFourAdj
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by change _ ∨ _ at h; omega⟩

private lemma pathFourGraph_adj (u v : Fin 4) :
    pathFourGraph.Adj u v ↔ u.1 + 1 = v.1 ∨ v.1 + 1 = u.1 :=
  Iff.rfl

private def pathFourEdge01 : pathFourGraph.edgeSet :=
  ⟨s(0, 1), pathFourGraph.mem_edgeSet.mpr ((pathFourGraph_adj 0 1).mpr (Or.inl rfl))⟩

private def pathFourEdge12 : pathFourGraph.edgeSet :=
  ⟨s(1, 2), pathFourGraph.mem_edgeSet.mpr ((pathFourGraph_adj 1 2).mpr (Or.inl rfl))⟩

private def pathFourEdge23 : pathFourGraph.edgeSet :=
  ⟨s(2, 3), pathFourGraph.mem_edgeSet.mpr ((pathFourGraph_adj 2 3).mpr (Or.inl rfl))⟩

private def pathFourPrec : Digraph pathFourGraph.edgeSet where
  Adj e₁ e₂ := e₁ = pathFourEdge12 ∧ e₂ = pathFourEdge23

private lemma pathFour_isAdjacentEdgePrecedence :
    IsAdjacentEdgePrecedence pathFourGraph pathFourPrec := by
  rw [isAdjacentEdgePrecedence_iff]
  rintro e₁ e₂ ⟨rfl, rfl⟩
  refine ⟨?_, 2, Sym2.mem_mk_right 1 2, Sym2.mem_mk_left 2 3⟩
  intro h
  have hmem : (1 : Fin 4) ∈ (pathFourEdge23 : Sym2 (Fin 4)) := by
    rw [← h]
    exact Sym2.mem_mk_left 1 2
  rcases Sym2.mem_iff.mp hmem with h1 | h2 <;> omega

private lemma pathFourEdge12_ne_23 : pathFourEdge12 ≠ pathFourEdge23 := by
  intro h
  have hmem : (1 : Fin 4) ∈ (pathFourEdge23 : Sym2 (Fin 4)) := by
    rw [← h]; exact Sym2.mem_mk_left 1 2
  rcases Sym2.mem_iff.mp hmem with h1 | h2 <;> omega

private lemma pathFour_isAcyclic : pathFourPrec.IsAcyclic := by
  rw [Digraph.isAcyclic_iff]
  intro e hee
  obtain ⟨v, hev, _⟩ := TransGen.head'_iff.mp hee
  obtain ⟨u, _, hue⟩ := TransGen.tail'_iff.mp hee
  have h12 : e = pathFourEdge12 := hev.1
  have h23 : e = pathFourEdge23 := hue.2
  exact pathFourEdge12_ne_23 (h12.symm.trans h23)

private def pathFourWeight : pathFourGraph.edgeSet → ℝ := fun e ↦
  if e = pathFourEdge01 then 50 else if e = pathFourEdge12 then 20 else 1

private def pathFourEll : Fin 4 → ℝ
  | 0 => 1000
  | 1 => 40
  | 2 => 1
  | 3 => 1000

private lemma pathFourEdge01_ne_12 : pathFourEdge01 ≠ pathFourEdge12 := by
  intro h
  have hmem : (0 : Fin 4) ∈ (pathFourEdge12 : Sym2 (Fin 4)) := by
    rw [← h]; exact Sym2.mem_mk_left 0 1
  rcases Sym2.mem_iff.mp hmem with h1 | h2 <;> omega

private lemma pathFourEdge01_ne_23 : pathFourEdge01 ≠ pathFourEdge23 := by
  intro h
  have hmem : (0 : Fin 4) ∈ (pathFourEdge23 : Sym2 (Fin 4)) := by
    rw [← h]; exact Sym2.mem_mk_left 0 1
  rcases Sym2.mem_iff.mp hmem with h1 | h2 <;> omega

private lemma pathFour_disassemblyCost_ge (R : Finset (Fin 4)) :
    (if ((0 : Fin 4) ∈ R ∧ (1 : Fin 4) ∉ R) ∨ ((0 : Fin 4) ∉ R ∧ (1 : Fin 4) ∈ R)
        then (50 : ℝ) else 0) +
      (if ((1 : Fin 4) ∈ R ∧ (2 : Fin 4) ∉ R) ∨ ((1 : Fin 4) ∉ R ∧ (2 : Fin 4) ∈ R)
        then (20 : ℝ) else 0) +
      (if (((1 : Fin 4) ∈ R ∧ (2 : Fin 4) ∉ R) ∨ ((1 : Fin 4) ∉ R ∧ (2 : Fin 4) ∈ R)) ∨
          (((2 : Fin 4) ∈ R ∧ (3 : Fin 4) ∉ R) ∨ ((2 : Fin 4) ∉ R ∧ (3 : Fin 4) ∈ R))
        then (1 : ℝ) else 0) ≤
      disassemblyCost pathFourGraph pathFourPrec pathFourWeight R := by
  classical
  rw [disassemblyCost_def]
  have hpos : ∀ e, 0 ≤ pathFourWeight e := fun e ↦ by
    simp only [pathFourWeight]
    split_ifs <;> norm_num
  have hw01 : pathFourWeight pathFourEdge01 = 50 := by simp [pathFourWeight]
  have hw12 : pathFourWeight pathFourEdge12 = 20 := by
    simp [pathFourWeight, pathFourEdge01_ne_12.symm]
  have hw23 : pathFourWeight pathFourEdge23 = 1 := by
    simp [pathFourWeight, pathFourEdge01_ne_23.symm, pathFourEdge12_ne_23.symm]
  have h01_mem : ((0 : Fin 4) ∈ R ∧ (1 : Fin 4) ∉ R) ∨ ((0 : Fin 4) ∉ R ∧ (1 : Fin 4) ∈ R) →
      pathFourEdge01 ∈ disassemblyEdges pathFourGraph pathFourPrec R := by
    rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
    · exact boundaryEdges_subset_disassemblyEdges pathFourGraph pathFourPrec R
        (mem_boundaryEdges_iff.mpr ⟨0, 1, rfl, h0, h1⟩)
    · exact boundaryEdges_subset_disassemblyEdges pathFourGraph pathFourPrec R
        (mem_boundaryEdges_iff.mpr ⟨1, 0, Sym2.eq_swap, h1, h0⟩)
  have h12_mem : ((1 : Fin 4) ∈ R ∧ (2 : Fin 4) ∉ R) ∨ ((1 : Fin 4) ∉ R ∧ (2 : Fin 4) ∈ R) →
      pathFourEdge12 ∈ disassemblyEdges pathFourGraph pathFourPrec R := by
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact boundaryEdges_subset_disassemblyEdges pathFourGraph pathFourPrec R
        (mem_boundaryEdges_iff.mpr ⟨1, 2, rfl, h1, h2⟩)
    · exact boundaryEdges_subset_disassemblyEdges pathFourGraph pathFourPrec R
        (mem_boundaryEdges_iff.mpr ⟨2, 1, Sym2.eq_swap, h2, h1⟩)
  have h23_of_12 :
      ((1 : Fin 4) ∈ R ∧ (2 : Fin 4) ∉ R) ∨ ((1 : Fin 4) ∉ R ∧ (2 : Fin 4) ∈ R) →
      pathFourEdge23 ∈ disassemblyEdges pathFourGraph pathFourPrec R := by
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact mem_disassemblyEdges_iff.mpr
        ⟨pathFourEdge12, mem_boundaryEdges_iff.mpr ⟨1, 2, rfl, h1, h2⟩,
          mem_successorEdges_iff.mpr (.single ⟨rfl, rfl⟩)⟩
    · exact mem_disassemblyEdges_iff.mpr
        ⟨pathFourEdge12, mem_boundaryEdges_iff.mpr ⟨2, 1, Sym2.eq_swap, h2, h1⟩,
          mem_successorEdges_iff.mpr (.single ⟨rfl, rfl⟩)⟩
  have h23_mem : ((2 : Fin 4) ∈ R ∧ (3 : Fin 4) ∉ R) ∨ ((2 : Fin 4) ∉ R ∧ (3 : Fin 4) ∈ R) →
      pathFourEdge23 ∈ disassemblyEdges pathFourGraph pathFourPrec R := by
    rintro (⟨h2, h3⟩ | ⟨h2, h3⟩)
    · exact boundaryEdges_subset_disassemblyEdges pathFourGraph pathFourPrec R
        (mem_boundaryEdges_iff.mpr ⟨2, 3, rfl, h2, h3⟩)
    · exact boundaryEdges_subset_disassemblyEdges pathFourGraph pathFourPrec R
        (mem_boundaryEdges_iff.mpr ⟨3, 2, Sym2.eq_swap, h3, h2⟩)
  let Γ := disassemblyEdges pathFourGraph pathFourPrec R
  let E3 : Finset pathFourGraph.edgeSet := {pathFourEdge01, pathFourEdge12, pathFourEdge23}
  have hsub_le : ∑ e ∈ E3.filter (· ∈ Γ), pathFourWeight e ≤ ∑ e ∈ Γ, pathFourWeight e :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun _ he ↦ (Finset.mem_filter.mp he).2)
      fun e _ _ ↦ hpos e
  have hE3_eq :
      ∑ e ∈ E3.filter (· ∈ Γ), pathFourWeight e =
        (if pathFourEdge01 ∈ Γ then (50 : ℝ) else 0) +
          (if pathFourEdge12 ∈ Γ then (20 : ℝ) else 0) +
          (if pathFourEdge23 ∈ Γ then (1 : ℝ) else 0) := by
    rw [Finset.sum_filter]
    simp only [E3]
    rw [Finset.sum_insert (by simp [pathFourEdge01_ne_12, pathFourEdge01_ne_23]),
      Finset.sum_insert (by simp [pathFourEdge12_ne_23]), Finset.sum_singleton]
    simp only [hw01, hw12, hw23]
    ring
  have hc01 :
      (if ((0 : Fin 4) ∈ R ∧ (1 : Fin 4) ∉ R) ∨ ((0 : Fin 4) ∉ R ∧ (1 : Fin 4) ∈ R)
          then (50 : ℝ) else 0) ≤ if pathFourEdge01 ∈ Γ then 50 else 0 := by
    split_ifs with h1 h2
    · rfl
    · exact False.elim (h2 (h01_mem h1))
    · norm_num
    · rfl
  have hc12 :
      (if ((1 : Fin 4) ∈ R ∧ (2 : Fin 4) ∉ R) ∨ ((1 : Fin 4) ∉ R ∧ (2 : Fin 4) ∈ R)
          then (20 : ℝ) else 0) ≤ if pathFourEdge12 ∈ Γ then 20 else 0 := by
    split_ifs with h1 h2
    · rfl
    · exact False.elim (h2 (h12_mem h1))
    · norm_num
    · rfl
  have hc23 :
      (if (((1 : Fin 4) ∈ R ∧ (2 : Fin 4) ∉ R) ∨ ((1 : Fin 4) ∉ R ∧ (2 : Fin 4) ∈ R)) ∨
          (((2 : Fin 4) ∈ R ∧ (3 : Fin 4) ∉ R) ∨ ((2 : Fin 4) ∉ R ∧ (3 : Fin 4) ∈ R))
          then (1 : ℝ) else 0) ≤ if pathFourEdge23 ∈ Γ then 1 else 0 := by
    split_ifs with h1 h2
    · rfl
    · rcases h1 with ha | hb
      · exact False.elim (h2 (h23_of_12 ha))
      · exact False.elim (h2 (h23_mem hb))
    · norm_num
    · rfl
  linarith

private lemma pathFour_part_cost_bounds (R : Finset (Fin 4)) :
    ((0 : Fin 4) ∈ R → (1 : Fin 4) ∉ R →
        1050 ≤ disassemblyCost pathFourGraph pathFourPrec pathFourWeight R +
          ∑ u ∈ R, pathFourEll u) ∧
      ((0 : Fin 4) ∈ R → (1 : Fin 4) ∈ R →
        1042 ≤ disassemblyCost pathFourGraph pathFourPrec pathFourWeight R +
          ∑ u ∈ R, pathFourEll u) ∧
      ((0 : Fin 4) ∉ R → (1 : Fin 4) ∈ R → (2 : Fin 4) ∉ R →
        111 ≤ disassemblyCost pathFourGraph pathFourPrec pathFourWeight R +
          ∑ u ∈ R, pathFourEll u) ∧
      ((0 : Fin 4) ∉ R → (1 : Fin 4) ∈ R → (2 : Fin 4) ∈ R →
        92 ≤ disassemblyCost pathFourGraph pathFourPrec pathFourWeight R +
          ∑ u ∈ R, pathFourEll u) ∧
      ((2 : Fin 4) ∈ R →
        22 ≤ disassemblyCost pathFourGraph pathFourPrec pathFourWeight R +
          ∑ u ∈ R, pathFourEll u) ∧
      ((3 : Fin 4) ∈ R →
        1001 ≤ disassemblyCost pathFourGraph pathFourPrec pathFourWeight R +
          ∑ u ∈ R, pathFourEll u) := by
  have hg := pathFour_disassemblyCost_ge R
  have hsum :
      ∑ u ∈ R, pathFourEll u =
        (if (0 : Fin 4) ∈ R then (1000 : ℝ) else 0) +
          (if (1 : Fin 4) ∈ R then (40 : ℝ) else 0) +
          (if (2 : Fin 4) ∈ R then (1 : ℝ) else 0) +
          (if (3 : Fin 4) ∈ R then (1000 : ℝ) else 0) := by
    have huniv : ∑ u ∈ R, pathFourEll u =
        ∑ u ∈ (Finset.univ : Finset (Fin 4)), if u ∈ R then pathFourEll u else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext u; simp) fun _ _ ↦ rfl
    rw [huniv, Fin.sum_univ_four]
    simp only [pathFourEll]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0 h1
    by_cases h2 : (2 : Fin 4) ∈ R <;> by_cases h3 : (3 : Fin 4) ∈ R <;>
      simp [h0, h1, h2, h3] at hg hsum <;> linarith
  · intro h0 h1
    by_cases h2 : (2 : Fin 4) ∈ R <;> by_cases h3 : (3 : Fin 4) ∈ R <;>
      simp [h0, h1, h2, h3] at hg hsum <;> linarith
  · intro h0 h1 h2
    by_cases h3 : (3 : Fin 4) ∈ R <;>
      simp [h0, h1, h2, h3] at hg hsum <;> linarith
  · intro h0 h1 h2
    by_cases h3 : (3 : Fin 4) ∈ R <;>
      simp [h0, h1, h2, h3] at hg hsum <;> linarith
  · intro h2
    by_cases h0 : (0 : Fin 4) ∈ R <;> by_cases h1 : (1 : Fin 4) ∈ R <;>
      by_cases h3 : (3 : Fin 4) ∈ R <;>
      simp [h0, h1, h2, h3] at hg hsum <;> linarith
  · intro h3
    by_cases h0 : (0 : Fin 4) ∈ R <;> by_cases h1 : (1 : Fin 4) ∈ R <;>
      by_cases h2 : (2 : Fin 4) ∈ R <;>
      simp [h0, h1, h2, h3] at hg hsum <;> linarith

/-- There exists a finite connected system with an acyclic adjacent-edge precedence digraph,
positive edge weights and purchase costs, and an additive failure rate where an optimal `C-LRU`
design is strictly cheaper than every partition `LRU Design`. -/
theorem exists_coverDesignCost_lt_partitionCost :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V) (D : Digraph G.edgeSet)
      (w : G.edgeSet → ℝ) (ell : V → ℝ) (lam : Finset V → ℝ),
      G.Connected ∧
      IsAdjacentEdgePrecedence G D ∧
      D.IsAcyclic ∧
      (∀ e, 0 < w e) ∧
      (∀ v, 0 < ell v) ∧
      IsFailureRateFn lam ∧
      IsAdditiveFailureRate lam ∧
      ∃ S_c : Finset (CoverLRU V), IsOptimalCoverLRUDesign G D w ell lam S_c ∧
        ∀ S : Finpartition (Finset.univ : Finset V),
          coverDesignCost G D w ell lam S_c < partitionCost G D w ell lam S := by
  let lam : Finset (Fin 4) → ℝ := fun Q ↦ (Q.card : ℝ)
  have hadd : IsAdditiveFailureRate lam := fun Q ↦ by simp [lam]
  have hlam : IsFailureRateFn lam := hadd.isFailureRateFn fun v ↦ by simp [lam]
  have hconn : pathFourGraph.Connected := by
    have h01 : pathFourGraph.Reachable 0 1 :=
      SimpleGraph.Adj.reachable ((pathFourGraph_adj 0 1).mpr (Or.inl rfl))
    have h12 : pathFourGraph.Reachable 1 2 :=
      SimpleGraph.Adj.reachable ((pathFourGraph_adj 1 2).mpr (Or.inl rfl))
    have h23 : pathFourGraph.Reachable 2 3 :=
      SimpleGraph.Adj.reachable ((pathFourGraph_adj 2 3).mpr (Or.inl rfl))
    have hroot : ∀ v : Fin 4, pathFourGraph.Reachable 0 v := by
      intro v
      fin_cases v
      · exact .refl 0
      · exact h01
      · exact h01.trans h12
      · exact h01.trans (h12.trans h23)
    exact ⟨fun u v ↦ (hroot u).symm.trans (hroot v)⟩
  have hw : ∀ e, 0 < pathFourWeight e := fun e ↦ by
    simp only [pathFourWeight]
    split_ifs <;> norm_num
  have hell : ∀ v, 0 < pathFourEll v := fun v ↦ by
    fin_cases v <;> norm_num [pathFourEll]
  obtain ⟨S_opt, hS_opt⟩ :=
    exists_isOptimalCoverLRUDesign pathFourGraph pathFourPrec pathFourWeight pathFourEll lam
  let Q0 : CoverLRU (Fin 4) := ⟨{0}, {0}, Subset.rfl⟩
  let Q1 : CoverLRU (Fin 4) := ⟨{1, 2}, {1}, by simp⟩
  let Q2 : CoverLRU (Fin 4) := ⟨{2}, {2}, Subset.rfl⟩
  let Q3 : CoverLRU (Fin 4) := ⟨{3}, {3}, Subset.rfl⟩
  let S₀ : Finset (CoverLRU (Fin 4)) := {Q0, Q1, Q2, Q3}
  have hS₀_feas : IsCoverLRUDesign S₀ := by
    refine ⟨?_, ?_, ?_⟩
    · intro Q hQ
      simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hQ
      rcases hQ with rfl | rfl | rfl | rfl <;> simp [Q0, Q1, Q2, Q3]
    · intro A hA B hB hAB
      simp only [S₀, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hA hB
      rcases hA with rfl | rfl | rfl | rfl <;>
        rcases hB with rfl | rfl | rfl | rfl <;>
        first
        | exact False.elim (hAB rfl)
        | (simp only [Q0, Q1, Q2, Q3, Function.onFun]; decide)
    · ext v
      fin_cases v <;> simp [S₀, Q0, Q1, Q2, Q3]
  have hw01 : pathFourWeight pathFourEdge01 = 50 := by simp [pathFourWeight]
  have hw12 : pathFourWeight pathFourEdge12 = 20 := by
    simp [pathFourWeight, pathFourEdge01_ne_12.symm]
  have hw23 : pathFourWeight pathFourEdge23 = 1 := by
    simp [pathFourWeight, pathFourEdge01_ne_23.symm, pathFourEdge12_ne_23.symm]
  have hQ0_cost :
      coverLRUCost pathFourGraph pathFourPrec pathFourWeight pathFourEll lam Q0 = 1050 := by
    rw [coverLRUCost_def, disassemblyCost_def]
    have hG0 : disassemblyEdges pathFourGraph pathFourPrec {0} = {pathFourEdge01} := by
      ext e
      rw [mem_disassemblyEdges_iff]
      simp only [mem_boundaryEdges_iff, mem_successorEdges_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨b, ⟨u, v, hbuv, hu, hv⟩, hbc⟩
        obtain rfl : u = 0 := hu
        have hadj : pathFourGraph.Adj 0 v := pathFourGraph.mem_edgeSet.mp (hbuv ▸ b.2)
        rw [pathFourGraph_adj] at hadj
        have hv1 : v = 1 := by fin_cases v <;> simp at hadj ⊢
        subst hv1
        obtain rfl : b = pathFourEdge01 := Subtype.ext hbuv
        induction hbc with
        | refl => rfl
        | @tail x y _ hxy ih =>
          subst ih
          exact False.elim (pathFourEdge01_ne_12 hxy.1)
      · rintro rfl
        exact ⟨pathFourEdge01, ⟨0, 1, rfl, rfl, by decide⟩, .refl⟩
    rw [hG0, Finset.sum_singleton]
    simp only [Q0, lam, Finset.card_singleton, Nat.cast_one, one_mul, Finset.sum_singleton,
      hw01, pathFourEll]
    norm_num
  have hQ1_cost :
      coverLRUCost pathFourGraph pathFourPrec pathFourWeight pathFourEll lam Q1 = 92 := by
    rw [coverLRUCost_def, disassemblyCost_def]
    have hG1 : disassemblyEdges pathFourGraph pathFourPrec {1, 2} =
        {pathFourEdge01, pathFourEdge23} := by
      ext e
      rw [mem_disassemblyEdges_iff]
      simp only [mem_boundaryEdges_iff, mem_successorEdges_iff, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨b, ⟨u, v, hbuv, hu, hv⟩, hbc⟩
        have hadj : pathFourGraph.Adj u v := pathFourGraph.mem_edgeSet.mp (hbuv ▸ b.2)
        rw [pathFourGraph_adj] at hadj
        rcases hu with rfl | rfl
        · have hv0 : v = 0 := by fin_cases v <;> simp at hv hadj ⊢
          subst hv0
          obtain rfl : b = pathFourEdge01 := Subtype.ext (hbuv.trans Sym2.eq_swap)
          induction hbc with
          | refl => exact Or.inl rfl
          | @tail x y _ hxy ih =>
            rcases ih with rfl | rfl
            · exact False.elim (pathFourEdge01_ne_12 hxy.1)
            · exact Or.inr hxy.2
        · have hv3 : v = 3 := by fin_cases v <;> simp at hv hadj ⊢
          subst hv3
          obtain rfl : b = pathFourEdge23 := Subtype.ext hbuv
          induction hbc with
          | refl => exact Or.inr rfl
          | @tail x y _ hxy _ => exact Or.inr hxy.2
      · rintro (rfl | rfl)
        · exact ⟨pathFourEdge01, ⟨1, 0, Sym2.eq_swap, by simp, by simp⟩, .refl⟩
        · exact ⟨pathFourEdge23, ⟨2, 3, rfl, by simp, by simp⟩, .refl⟩
    rw [hG1, Finset.sum_pair pathFourEdge01_ne_23]
    have hell12 : ∑ u ∈ ({1, 2} : Finset (Fin 4)), pathFourEll u = 41 := by
      rw [Finset.sum_pair (by decide)]
      norm_num [pathFourEll]
    simp only [Q1, lam, Finset.card_singleton, Nat.cast_one, hw01, hw23, hell12]
    norm_num
  have hQ2_cost :
      coverLRUCost pathFourGraph pathFourPrec pathFourWeight pathFourEll lam Q2 = 22 := by
    rw [coverLRUCost_def, disassemblyCost_def]
    have hG2 : disassemblyEdges pathFourGraph pathFourPrec {2} =
        {pathFourEdge12, pathFourEdge23} := by
      ext e
      rw [mem_disassemblyEdges_iff]
      simp only [mem_boundaryEdges_iff, mem_successorEdges_iff, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨b, ⟨u, v, hbuv, hu, hv⟩, hbc⟩
        obtain rfl : u = 2 := hu
        have hadj : pathFourGraph.Adj 2 v := pathFourGraph.mem_edgeSet.mp (hbuv ▸ b.2)
        rw [pathFourGraph_adj] at hadj
        have hv13 : v = 1 ∨ v = 3 := by fin_cases v <;> simp at hadj ⊢
        rcases hv13 with rfl | rfl
        · obtain rfl : b = pathFourEdge12 := Subtype.ext (hbuv.trans Sym2.eq_swap)
          induction hbc with
          | refl => exact Or.inl rfl
          | @tail x y _ hxy _ => exact Or.inr hxy.2
        · obtain rfl : b = pathFourEdge23 := Subtype.ext hbuv
          induction hbc with
          | refl => exact Or.inr rfl
          | @tail x y _ hxy _ => exact Or.inr hxy.2
      · rintro (rfl | rfl)
        · exact ⟨pathFourEdge12, ⟨2, 1, Sym2.eq_swap, rfl, by decide⟩, .refl⟩
        · exact ⟨pathFourEdge23, ⟨2, 3, rfl, rfl, by decide⟩, .refl⟩
    rw [hG2, Finset.sum_pair pathFourEdge12_ne_23]
    simp only [Q2, lam, Finset.card_singleton, Nat.cast_one, one_mul, Finset.sum_singleton,
      hw12, hw23, pathFourEll]
    norm_num
  have hQ3_cost :
      coverLRUCost pathFourGraph pathFourPrec pathFourWeight pathFourEll lam Q3 = 1001 := by
    rw [coverLRUCost_def, disassemblyCost_def]
    have hG3 : disassemblyEdges pathFourGraph pathFourPrec {3} = {pathFourEdge23} := by
      ext e
      rw [mem_disassemblyEdges_iff]
      simp only [mem_boundaryEdges_iff, mem_successorEdges_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨b, ⟨u, v, hbuv, hu, hv⟩, hbc⟩
        obtain rfl : u = 3 := hu
        have hadj : pathFourGraph.Adj 3 v := pathFourGraph.mem_edgeSet.mp (hbuv ▸ b.2)
        rw [pathFourGraph_adj] at hadj
        have hv2 : v = 2 := by fin_cases v <;> simp at hadj ⊢
        subst hv2
        obtain rfl : b = pathFourEdge23 := Subtype.ext (hbuv.trans Sym2.eq_swap)
        induction hbc with
        | refl => rfl
        | @tail x y _ hxy _ => exact hxy.2
      · rintro rfl
        exact ⟨pathFourEdge23, ⟨3, 2, Sym2.eq_swap, rfl, by decide⟩, .refl⟩
    rw [hG3, Finset.sum_singleton]
    simp only [Q3, lam, Finset.card_singleton, Nat.cast_one, one_mul, Finset.sum_singleton,
      hw23, pathFourEll]
    norm_num
  have hQ0_ne_Q1 : Q0 ≠ Q1 := fun h ↦ by
    have := congrArg CoverLRU.failureSet h
    simp [Q0, Q1] at this
  have hQ0_ne_Q2 : Q0 ≠ Q2 := fun h ↦ by
    have := congrArg CoverLRU.failureSet h
    simp [Q0, Q2] at this
  have hQ0_ne_Q3 : Q0 ≠ Q3 := fun h ↦ by
    have := congrArg CoverLRU.failureSet h
    simp [Q0, Q3] at this
  have hQ1_ne_Q2 : Q1 ≠ Q2 := fun h ↦ by
    have := congrArg CoverLRU.failureSet h
    simp [Q1, Q2] at this
  have hQ1_ne_Q3 : Q1 ≠ Q3 := fun h ↦ by
    have := congrArg CoverLRU.failureSet h
    simp [Q1, Q3] at this
  have hQ2_ne_Q3 : Q2 ≠ Q3 := fun h ↦ by
    have := congrArg CoverLRU.failureSet h
    simp [Q2, Q3] at this
  have hS₀_cost :
      coverDesignCost pathFourGraph pathFourPrec pathFourWeight pathFourEll lam S₀ = 2165 := by
    rw [coverDesignCost_def]
    simp only [S₀]
    rw [Finset.sum_insert (by simp [hQ0_ne_Q1, hQ0_ne_Q2, hQ0_ne_Q3]),
      Finset.sum_insert (by simp [hQ1_ne_Q2, hQ1_ne_Q3]),
      Finset.sum_insert (by simp [hQ2_ne_Q3]),
      Finset.sum_singleton, hQ0_cost, hQ1_cost, hQ2_cost, hQ3_cost]
    norm_num
  refine ⟨Fin 4, inferInstance, inferInstance, pathFourGraph, pathFourPrec,
    pathFourWeight, pathFourEll, lam, hconn, pathFour_isAdjacentEdgePrecedence,
    pathFour_isAcyclic, hw, hell, hlam, hadd, S_opt, hS_opt, fun S ↦ ?_⟩
  have hS_opt_le : coverDesignCost pathFourGraph pathFourPrec pathFourWeight pathFourEll lam S_opt ≤
      2165 :=
    hS₀_cost ▸ hS_opt.2 S₀ hS₀_feas
  let c : Finset (Fin 4) → ℝ := fun R ↦
    disassemblyCost pathFourGraph pathFourPrec pathFourWeight R + ∑ u ∈ R, pathFourEll u
  have hpart_sum :
      partitionCost pathFourGraph pathFourPrec pathFourWeight pathFourEll lam S =
        ∑ v : Fin 4,
          c (Classical.choose (S.exists_mem (Finset.mem_univ v))) := by
    rw [partitionCost_def]
    have hsplit :
        ∀ P ∈ S.parts, lruCost pathFourGraph pathFourPrec pathFourWeight pathFourEll lam P =
          ∑ v ∈ P, c P := by
      intro P _
      rw [lruCost_def]
      simp only [lam, c, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hsplit]
    have hdisj : (S.parts : Set (Finset (Fin 4))).PairwiseDisjoint id := S.disjoint
    have hbi : S.parts.biUnion id = Finset.univ := by
      simpa [Finset.sup_eq_biUnion] using S.sup_parts
    have hfib :
        ∑ v ∈ S.parts.biUnion id,
            c (Classical.choose (S.exists_mem (Finset.mem_univ v))) =
          ∑ P ∈ S.parts, ∑ v ∈ P,
            c (Classical.choose (S.exists_mem (Finset.mem_univ v))) :=
      Finset.sum_biUnion hdisj
    rw [hbi] at hfib
    rw [hfib]
    refine Finset.sum_congr rfl fun P hP ↦ Finset.sum_congr rfl fun v hv ↦ ?_
    have hspec := Classical.choose_spec (S.exists_mem (Finset.mem_univ v))
    have hPeq : Classical.choose (S.exists_mem (Finset.mem_univ v)) = P := by
      by_contra hne
      exact Finset.disjoint_left.mp (S.disjoint hspec.1 hP hne) hspec.2 hv
    rw [hPeq]
  have h2165_lt :
      2165 < partitionCost pathFourGraph pathFourPrec pathFourWeight pathFourEll lam S := by
    rw [hpart_sum, Fin.sum_univ_four]
    let P0 := Classical.choose (S.exists_mem (Finset.mem_univ (0 : Fin 4)))
    let P1 := Classical.choose (S.exists_mem (Finset.mem_univ (1 : Fin 4)))
    let P2 := Classical.choose (S.exists_mem (Finset.mem_univ (2 : Fin 4)))
    let P3 := Classical.choose (S.exists_mem (Finset.mem_univ (3 : Fin 4)))
    have hP0_mem : P0 ∈ S.parts ∧ (0 : Fin 4) ∈ P0 :=
      Classical.choose_spec (S.exists_mem (Finset.mem_univ (0 : Fin 4)))
    have hP1_mem : P1 ∈ S.parts ∧ (1 : Fin 4) ∈ P1 :=
      Classical.choose_spec (S.exists_mem (Finset.mem_univ (1 : Fin 4)))
    have hP2_mem : P2 ∈ S.parts ∧ (2 : Fin 4) ∈ P2 :=
      Classical.choose_spec (S.exists_mem (Finset.mem_univ (2 : Fin 4)))
    have hP3_mem : P3 ∈ S.parts ∧ (3 : Fin 4) ∈ P3 :=
      Classical.choose_spec (S.exists_mem (Finset.mem_univ (3 : Fin 4)))
    have hc3 : 1001 ≤ c P3 := (pathFour_part_cost_bounds P3).2.2.2.2.2 hP3_mem.2
    have hc2 : 22 ≤ c P2 := (pathFour_part_cost_bounds P2).2.2.2.2.1 hP2_mem.2
    by_cases h01 : (1 : Fin 4) ∈ P0
    · have hc0 : 1042 ≤ c P0 := (pathFour_part_cost_bounds P0).2.1 hP0_mem.2 h01
      have hP1_eq : P1 = P0 := by
        by_contra hne
        exact Finset.disjoint_left.mp (S.disjoint hP1_mem.1 hP0_mem.1 hne) hP1_mem.2 h01
      change 2165 < c P0 + c P1 + c P2 + c P3
      rw [hP1_eq]
      linarith
    · have hc0 : 1050 ≤ c P0 := (pathFour_part_cost_bounds P0).1 hP0_mem.2 h01
      have h10 : (0 : Fin 4) ∉ P1 := fun h0_in_P1 ↦ by
        have hP0_eq : P0 = P1 := by
          by_contra hne
          exact Finset.disjoint_left.mp (S.disjoint hP0_mem.1 hP1_mem.1 hne) hP0_mem.2 h0_in_P1
        exact h01 (hP0_eq ▸ hP1_mem.2)
      change 2165 < c P0 + c P1 + c P2 + c P3
      by_cases h12 : (2 : Fin 4) ∈ P1
      · have hc1 : 92 ≤ c P1 := (pathFour_part_cost_bounds P1).2.2.2.1 h10 hP1_mem.2 h12
        have hP2_eq : P2 = P1 := by
          by_contra hne
          exact Finset.disjoint_left.mp (S.disjoint hP2_mem.1 hP1_mem.1 hne) hP2_mem.2 h12
        rw [hP2_eq]
        linarith
      · have hc1 : 111 ≤ c P1 := (pathFour_part_cost_bounds P1).2.2.1 h10 hP1_mem.2 h12
        linarith
  linarith

end CoverSeparationWitness

end CoverLRUDesign

end Papers.arxiv_2308_03388
