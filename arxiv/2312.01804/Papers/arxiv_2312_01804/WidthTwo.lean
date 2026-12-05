module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Chiarelli, Clément Dallard, Andreas
   Darmann, Stefan Lendl, Martin Milanič, Peter Muršič, Ulrich Pferschy, "Minimizing Maximum
   Dissatisfaction in the Allocation of Indivisible Items under a Common Preference Graph",
   arXiv:2312.01804, https://arxiv.org/abs/2312.01804. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.MaxFlow.BipartiteMatching
public import CslibFrontier.Computability.Complexity.Classes.P
public import Papers.arxiv_2312_01804.BottleneckMatching
import CslibFrontier.Computability.Complexity.Problems.BipartitePerfectMatching.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD

/-!
# Polynomial-Time Algorithm for Width-Two Preference Graphs (Theorem 6)

This module formalizes **Theorem 6 (`th:width-two-MINMAX-MINSUM`)** of arXiv:2312.01804:
`CG Min-Max Dissatisfaction` is solvable in polynomial time for any number `k` of agents whenever
the preference graph has width at most 2 (`MinMaxWidthTwo ∈ P encMinMax`), via Dilworth's theorem,
polynomial-time 2-coloring of the incomparability graph, and reduction to bottleneck `k`-cardinality
matching (`Papers.arxiv_2312_01804.BottleneckMatching`).

## Main definitions

* `Papers.arxiv_2312_01804.Incomp`, `Papers.arxiv_2312_01804.IsTwoColoringIncomp`:
  incomparability graph and proper 2-colorings.
* `Papers.arxiv_2312_01804.hatBipartite`, `Papers.arxiv_2312_01804.hatWeight`: the weighted
  bipartite graph `Ĝ` associated to a width-`≤ 2` DAG and a proper 2-coloring of `Incomp G`.
* `Papers.arxiv_2312_01804.twoColorIncomp`, `Papers.arxiv_2312_01804.widthTwoDecider`:
  polynomial-time 2-coloring and decision algorithm for `MinMaxWidthTwo`.

## Main results

* `Papers.arxiv_2312_01804.hasWidthLe_two_iff_exists_twoColoringIncomp`: Dilworth equivalence
  between width at most 2 and 2-colorability of the incomparability graph.
* `Papers.arxiv_2312_01804.minMaxFeasible_iff_bottleneckKMatching_of_widthLeTwo`: exact
  reduction from width-`≤ 2` `CG Min-Max Dissatisfaction` to bottleneck `k`-cardinality matching.
* `Papers.arxiv_2312_01804.minMaxWidthTwo_mem_P`: **Theorem 6 (`th:width-two-MINMAX-MINSUM`)** —
  `MinMaxWidthTwo ∈ P encMinMax`.
-/

public section

namespace Papers.arxiv_2312_01804

open Cslib.Complexity Cslib.Algorithms.Lean.MaxFlow Turing.MultiTapeTM ComputableInPolyTime

/-! ### Theorem 6 (`th:width-two-MINMAX-MINSUM`): Width-Two Graphs -/

section WidthTwoMath

variable {V : Type*}

/-- Two vertices are incomparable in `G` if they are distinct and mutually unreachable
(equivalently, `{u, v}` is a 2-element antichain). -/
def Incomp (G : Digraph V) (u v : V) : Prop :=
  u ≠ v ∧ ¬ Reaches G u v ∧ ¬ Reaches G v u

theorem incomp_iff {G : Digraph V} {u v : V} :
    Incomp G u v ↔ u ≠ v ∧ ¬ Reaches G u v ∧ ¬ Reaches G v u :=
  Iff.rfl

theorem Incomp.symm {G : Digraph V} {u v : V} (h : Incomp G u v) : Incomp G v u :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

/-- A proper 2-coloring of the incomparability graph of `G`. -/
def IsTwoColoringIncomp (G : Digraph V) (c : V → Bool) : Prop :=
  ∀ u v : V, Incomp G u v → c u ≠ c v

theorem isTwoColoringIncomp_iff {G : Digraph V} {c : V → Bool} :
    IsTwoColoringIncomp G c ↔ ∀ u v : V, Incomp G u v → c u ≠ c v :=
  Iff.rfl

/-- By Dilworth's theorem (`exists_chain_partition_iff_hasWidthLe`), a finite DAG has width at most
2 if and only if its incomparability graph is 2-colorable. -/
theorem hasWidthLe_two_iff_exists_twoColoringIncomp [Finite V]
    {G : Digraph V} (hG : IsDAG G) :
    HasWidthLe G 2 ↔ ∃ c : V → Bool, IsTwoColoringIncomp G c := by
  have : Fintype V := Fintype.ofFinite V
  classical
  rw [← exists_chain_partition_iff_hasWidthLe hG]
  constructor
  · rintro ⟨C, hC_chain⟩
    let c : V → Bool := fun v => decide (C v = 0)
    refine ⟨c, fun u v huv heq => ?_⟩
    dsimp only [c] at heq
    by_cases hu : C u = 0
    · have hv : C v = 0 := by simpa [hu] using heq.symm
      rcases (isChain_iff.mp (hC_chain 0)) u (by simp [hu]) v (by simp [hv]) with h | h
      · exact huv.2.1 h
      · exact huv.2.2 h
    · have hv : C v ≠ 0 := by simpa [hu] using heq.symm
      have hu1 : C u = 1 := by
        apply Fin.ext
        have hlt := (C u).isLt
        have hne : (C u).val ≠ 0 := fun h => hu (Fin.ext h)
        change (C u).val = 1
        omega
      have hv1 : C v = 1 := by
        apply Fin.ext
        have hlt := (C v).isLt
        have hne : (C v).val ≠ 0 := fun h => hv (Fin.ext h)
        change (C v).val = 1
        omega
      rcases (isChain_iff.mp (hC_chain 1)) u (by simp [hu1]) v (by simp [hv1]) with h | h
      · exact huv.2.1 h
      · exact huv.2.2 h
  · rintro ⟨c, hc⟩
    refine ⟨fun v => if c v = false then 0 else 1, fun i => ?_⟩
    rw [isChain_iff]
    intro u hu v hv
    by_contra hnot
    push Not at hnot
    have hne : u ≠ v := fun heq => hnot.1 (heq ▸ reaches_refl G u)
    have hcu : c u = c v := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      cases h1 : c u <;> cases h2 : c v
      · rfl
      · simp only [h1, h2, ↓reduceIte, Bool.true_eq_false] at hu hv
        exact absurd (hu.trans hv.symm) (by decide)
      · simp only [h1, h2, ↓reduceIte, Bool.true_eq_false] at hu hv
        exact absurd (hv.trans hu.symm) (by decide)
      · rfl
    exact hc u v ⟨hne, hnot.1, hnot.2⟩ hcu

/-- The bipartite graph `Ĝ` on `V × V` associated to `(G, c)`:
left `u` represents `u` if `c u = false` (`u ∈ P`) and `u'` if `c u = true` (`u ∈ Q`);
right `v` represents `v'` if `c v = false` (`v ∈ P`) and `v` if `c v = true` (`v ∈ Q`).
Edges are diagonal pairs `(v, v)` (encoding singleton `{v}`) and off-diagonal pairs `(u, v)` with
`c u = false`, `c v = true`, and `Incomp G u v` (encoding 2-antichain `{u, v}`). -/
noncomputable def hatBipartite [DecidableEq V] (G : Digraph V) (c : V → Bool) : V × V → Bool :=
  fun e => by
    classical exact decide (e.1 = e.2 ∨ (c e.1 = false ∧ c e.2 = true ∧ Incomp G e.1 e.2))

/-- The edge weight of `Ĝ`: for edge `(u, v)`, the dissatisfaction of an agent assigned `{u, v}`
(`= {u}` when `u = v`), i.e., `|V \ (succ[u] ∪ succ[v])|`. -/
noncomputable def hatWeight [Fintype V] [DecidableEq V] (G : Digraph V) : V × V → ℕ :=
  fun e => Fintype.card V - (succClosed G e.1 ∪ succClosed G e.2).card

/-- `Ĝ` always admits a perfect matching (the diagonal `{(v, v) | v ∈ V}`). -/
theorem hasPerfectMatching_hatBipartite [Finite V] [DecidableEq V]
    (G : Digraph V) (c : V → Bool) :
    Cslib.Circuits.BipartiteMatching.HasPerfectMatching (hatBipartite G c) := by
  have : Fintype V := Fintype.ofFinite V
  classical
  rw [hasPerfectMatching_iff_exists_matching_card]
  let diag : Finset (V × V) := Finset.univ.image fun v => (v, v)
  refine ⟨diag, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro e he
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp he
    simp [hatBipartite]
  · intro u v₁ v₂ h1 h2
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp h1
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp h2
    have h1' := Prod.mk.inj ha
    have h2' := Prod.mk.inj hb
    exact h1'.2.symm.trans (h1'.1.trans (h2'.1.symm.trans h2'.2))
  · intro u₁ u₂ v h1 h2
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp h1
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp h2
    have h1' := Prod.mk.inj ha
    have h2' := Prod.mk.inj hb
    exact h1'.1.symm.trans (h1'.2.trans (h2'.2.symm.trans h2'.1))
  · rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_univ]

/-- **Theorem 6 (exact reduction)**: for any finite DAG `G` with a proper 2-coloring `c` of its
incomparability graph (equivalently `HasWidthLe G 2`), `k ≤ |V|`, and threshold `d`,
`MinMaxFeasible G k d` holds if and only if `(hatBipartite G c, hatWeight G)` has a `k`-cardinality
matching of maximum edge weight at most `d`. -/
theorem minMaxFeasible_iff_bottleneckKMatching_of_widthLeTwo [Fintype V] [DecidableEq V]
    {G : Digraph V} (hG : IsDAG G) {c : V → Bool} (hc : IsTwoColoringIncomp G c)
    {k d : ℕ} (hk : k ≤ Fintype.card V) :
    MinMaxFeasible G k d ↔ HasKMatchingMaxWeightLe (hatBipartite G c) (hatWeight G) k d := by
  classical
  have hwidth : HasWidthLe G 2 :=
    (hasWidthLe_two_iff_exists_twoColoringIncomp hG).mpr ⟨c, hc⟩
  rw [minMaxFeasible_iff_nonemptyAntichain hG hk, hasKMatchingMaxWeightLe_iff_exists_matching_ge]
  constructor
  · -- (`→`) Convert a nonempty-antichain allocation into a `k`-cardinality matching in `Ĝ`.
    rintro ⟨π, hna, hπ⟩
    have hna' := fun i => (isNonemptyAntichainAlloc_iff.mp hna) i
    have hcard_le2 : ∀ i : Fin k, 1 ≤ (π.items i).card ∧ (π.items i).card ≤ 2 := fun i =>
      ⟨Finset.card_pos.mpr (hna' i).1, (hasWidthLe_iff.mp hwidth) (π.items i) (hna' i).2⟩
    -- Map each agent `i : Fin k` to its corresponding edge `edgeOf i` in `Ĝ`.
    have hedge_exists : ∀ i : Fin k,
        ∃ e : V × V, hatBipartite G c e = true ∧ ({e.1, e.2} : Finset V) = π.items i := by
      intro i
      by_cases h1 : (π.items i).card = 1
      · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
        refine ⟨(u, u), ?_, by rw [hu]; simp⟩
        dsimp only [hatBipartite]; rw [decide_eq_true_eq]; exact Or.inl rfl
      · have h2 : (π.items i).card = 2 := by have := hcard_le2 i; omega
        obtain ⟨a, b, hne, hpair⟩ := Finset.card_eq_two.mp h2
        have ha : a ∈ π.items i := by rw [hpair]; simp
        have hb : b ∈ π.items i := by rw [hpair]; simp
        have hinc : Incomp G a b :=
          ⟨hne, (isAntichain_iff.mp (hna' i).2) a ha b hb hne,
            (isAntichain_iff.mp (hna' i).2) b hb a ha hne.symm⟩
        have hcdiff : c a ≠ c b := hc a b hinc
        cases hca : c a <;> cases hcb : c b
        · exact absurd (hca.trans hcb.symm) hcdiff
        · refine ⟨(a, b), ?_, hpair.symm⟩
          dsimp only [hatBipartite]; rw [decide_eq_true_eq]; exact Or.inr ⟨hca, hcb, hinc⟩
        · refine ⟨(b, a), ?_, by rw [Finset.pair_comm]; exact hpair.symm⟩
          dsimp only [hatBipartite]; rw [decide_eq_true_eq]; exact Or.inr ⟨hcb, hca, hinc.symm⟩
        · exact absurd (hca.trans hcb.symm) hcdiff
    let edgeOf : Fin k → V × V := fun i => Classical.choose (hedge_exists i)
    have hedge_mem : ∀ i : Fin k, hatBipartite G c (edgeOf i) = true :=
      fun i => (Classical.choose_spec (hedge_exists i)).1
    have hedge_items : ∀ i : Fin k, ({(edgeOf i).1, (edgeOf i).2} : Finset V) = π.items i :=
      fun i => (Classical.choose_spec (hedge_exists i)).2
    have hedge_inj : Function.Injective edgeOf := by
      intro i j hij
      by_contra hne
      have hdisj := π.pairwiseDisjoint i j hne
      have h1 : (edgeOf i).1 ∈ π.items i := by rw [← hedge_items i]; simp
      have h2 : (edgeOf i).1 ∈ π.items j := by rw [hij, ← hedge_items j]; simp
      exact Finset.disjoint_left.mp hdisj h1 h2
    refine ⟨Finset.univ.image edgeOf, (isMatching_thresholdBipartite_iff _ _ _ _).mpr ⟨⟨?_, ?_, ?_⟩,
      ?_⟩, ?_⟩
    · intro e he
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
      exact hedge_mem i
    · intro u v₁ v₂ h1 h2
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h1
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h2
      have hij : i = j := by
        by_contra hne
        have hu1 : u ∈ π.items i := by rw [← hedge_items i, hi]; simp
        have hu2 : u ∈ π.items j := by rw [← hedge_items j, hj]; simp
        exact Finset.disjoint_left.mp (π.pairwiseDisjoint i j hne) hu1 hu2
      subst hij
      exact (Prod.mk.inj (hi.symm.trans hj)).2
    · intro u₁ u₂ v h1 h2
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h1
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h2
      have hij : i = j := by
        by_contra hne
        have hv1 : v ∈ π.items i := by rw [← hedge_items i, hi]; simp
        have hv2 : v ∈ π.items j := by rw [← hedge_items j, hj]; simp
        exact Finset.disjoint_left.mp (π.pairwiseDisjoint i j hne) hv1 hv2
      subst hij
      exact (Prod.mk.inj (hi.symm.trans hj)).1
    · intro e he
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
      have hdom : dominatedSet G (π.items i) =
          succClosed G (edgeOf i).1 ∪ succClosed G (edgeOf i).2 := by
        rw [dominatedSet_eq_biUnion, ← hedge_items i]
        ext x; simp
      have hadd := satisfaction_add_dissatisfaction G π i
      rw [satisfaction_eq_card_dominatedSet, hdom] at hadd
      have hwi : hatWeight G (edgeOf i) = dissatisfaction G π i := by
        dsimp only [hatWeight]; omega
      rw [hwi]
      exact hπ i
    · rw [Finset.card_image_of_injective _ hedge_inj, Finset.card_univ, Fintype.card_fin]
  · -- (`←`) Convert a `k`-cardinality matching `M` in `Ĝ` into a nonempty-antichain allocation.
    rintro ⟨M0, hM0, hkM0⟩
    obtain ⟨M, hsub, hMcard⟩ := Finset.exists_subset_card_eq hkM0
    obtain ⟨hM, hMw⟩ := (isMatching_thresholdBipartite_iff _ _ _ _).mp (isMatching_subset hM0 hsub)
    let eqv : Fin k ≃ M := (Fintype.equivFinOfCardEq (by simp [hMcard])).symm
    let π : Allocation V k :=
      { items := fun i => {(eqv i).val.1, (eqv i).val.2}
        pairwiseDisjoint := fun i j hij => by
          rw [Finset.disjoint_left]
          intro v hvi hvj
          set e1 := (eqv i).val
          set e2 := (eqv j).val
          have he1 : e1 ∈ M := (eqv i).property
          have he2 : e2 ∈ M := (eqv j).property
          have hne_e : e1 ≠ e2 := fun h => hij (eqv.injective (Subtype.ext h))
          have hE1 : e1.1 = e1.2 ∨ (c e1.1 = false ∧ c e1.2 = true ∧ Incomp G e1.1 e1.2) :=
            decide_eq_true_eq.mp (hM.1 e1 he1)
          have hE2 : e2.1 = e2.2 ∨ (c e2.1 = false ∧ c e2.2 = true ∧ Incomp G e2.1 e2.2) :=
            decide_eq_true_eq.mp (hM.1 e2 he2)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hvi hvj
          rcases hvi with rfl | rfl <;> rcases hvj with h | h
          · exact hne_e (Prod.ext h (hM.2.1 e1.1 e1.2 e2.2 he1 (h ▸ he2)))
          · rcases hE1 with h1eq | h1c <;> rcases hE2 with h2eq | h2c
            · exact hne_e (Prod.ext (h.trans h2eq.symm)
                (hM.2.1 e1.1 e1.2 e2.2 he1 ((h.trans h2eq.symm) ▸ he2)))
            · have : e1.2 = e2.2 := h1eq.symm.trans h
              exact hne_e (Prod.ext (hM.2.2 e1.1 e2.1 e2.2 (this ▸ he1) he2) this)
            · have : e1.1 = e2.1 := h.trans h2eq.symm
              exact hne_e (Prod.ext this (hM.2.1 e2.1 e1.2 e2.2 (this ▸ he1) he2))
            · rw [h] at h1c; exact Bool.false_ne_true (h1c.1.symm.trans h2c.2.1)
          · rcases hE1 with h1eq | h1c <;> rcases hE2 with h2eq | h2c
            · have : e1.1 = e2.1 := h1eq.trans h
              exact hne_e (Prod.ext this (hM.2.1 e2.1 e1.2 e2.2 (this ▸ he1) he2))
            · have : e1.1 = e2.1 := h1eq.trans h
              exact hne_e (Prod.ext this (hM.2.1 e2.1 e1.2 e2.2 (this ▸ he1) he2))
            · have : e1.2 = e2.2 := h.trans h2eq
              exact hne_e (Prod.ext (hM.2.2 e1.1 e2.1 e2.2 (this ▸ he1) he2) this)
            · rw [h] at h1c; exact Bool.false_ne_true (h2c.1.symm.trans h1c.2.1)
          · exact hne_e (Prod.ext (hM.2.2 e1.1 e2.1 e2.2 (h ▸ he1) he2) h) }
    refine ⟨π, isNonemptyAntichainAlloc_iff.mpr fun i => ⟨⟨(eqv i).val.1, by simp [π]⟩, ?_⟩,
      fun i => ?_⟩
    · have hE : (eqv i).val.1 = (eqv i).val.2 ∨
          (c (eqv i).val.1 = false ∧ c (eqv i).val.2 = true ∧
            Incomp G (eqv i).val.1 (eqv i).val.2) :=
        decide_eq_true_eq.mp (hM.1 (eqv i).val (eqv i).property)
      rw [isAntichain_iff]
      intro u hu v hv hne
      simp only [π, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hE with heq | ⟨_, _, hinc⟩
      · rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact absurd rfl hne
        · exact absurd heq hne
        · exact absurd heq.symm hne
        · exact absurd rfl hne
      · rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact absurd rfl hne
        · exact hinc.2.1
        · exact hinc.2.2
        · exact absurd rfl hne
    · have hdom : dominatedSet G (π.items i) =
          succClosed G (eqv i).val.1 ∪ succClosed G (eqv i).val.2 := by
        rw [dominatedSet_eq_biUnion]; ext x; simp [π]
      have hadd := satisfaction_add_dissatisfaction G π i
      rw [satisfaction_eq_card_dominatedSet, hdom] at hadd
      have hwi : dissatisfaction G π i = hatWeight G (eqv i).val := by
        dsimp only [hatWeight]; omega
      rw [hwi]
      exact hMw (eqv i).val (eqv i).property

end WidthTwoMath

/-! ### Polynomial-Time 2-Coloring of the Incomparability Graph and `MinMaxWidthTwo ∈ P` -/

/-- Executable incomparability test in `DigraphRep`: `u ≠ v` and mutually unreachable. -/
def DigraphRep.incompBool (G : DigraphRep) (u v : ℕ) : Bool :=
  !(u == v) && !(G.reachFrom u).getD v false && !(G.reachFrom v).getD u false

theorem DigraphRep.incompBool_eq_true_iff (G : DigraphRep) (u v : Fin G.numVertices) :
    G.incompBool u.val v.val = true ↔ Incomp G.toDigraph u v := by
  simp only [DigraphRep.incompBool, Bool.and_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff, beq_iff_eq, ne_eq, incomp_iff, Fin.ext_iff, G.reachFrom_getD_eq_true_iff]
  tauto

/-- One BFS-wave/seed step of the 2-coloring algorithm on the incomparability graph of `G`.
State `st : List Bool` has length `2 * n`: bits `0..n-1` track visited vertices, bits `n..2n-1`
track their assigned colors. -/
def twoColorStep (G : DigraphRep) (st : List Bool) : List Bool :=
  let n := G.numVertices
  let hasFrontier : Bool := (List.range n).any fun v =>
    !(st.getD v false) && (List.range n).any fun u => st.getD u false && G.incompBool u v
  let vis' := (List.range n).map fun v =>
    if st.getD v false then true
    else if hasFrontier then (List.range n).any fun u => st.getD u false && G.incompBool u v
    else !(st.getD v false) && (List.range v).all fun u => st.getD u false
  let col' := (List.range n).map fun v =>
    if st.getD v false then st.getD (n + v) false
    else if hasFrontier then
      (List.range n).any fun u => st.getD u false && G.incompBool u v && !(st.getD (n + u) false)
    else false
  vis' ++ col'

/-- Run `n` iterations of `twoColorStep` from the all-unvisited state
`List.replicate (2 * n) false`. Returns the length-`n` color bit-vector. -/
def twoColorIncomp (G : DigraphRep) : List Bool :=
  let st := (twoColorStep G)^[G.numVertices] (List.replicate (2 * G.numVertices) false)
  (List.range G.numVertices).map fun v => st.getD (G.numVertices + v) false

/-- Check whether `col : List Bool` is a proper 2-coloring of the incomparability graph of `G`. -/
def isProperTwoColoringIncompBool (G : DigraphRep) (col : List Bool) : Bool :=
  (List.range G.numVertices).all fun u =>
    (List.range G.numVertices).all fun v =>
      !(G.incompBool u v) || !(col.getD u false == col.getD v false)

private theorem length_twoColorStep (G : DigraphRep) (st : List Bool) :
    (twoColorStep G st).length = 2 * G.numVertices := by
  simp [twoColorStep]; omega

private theorem twoColorStep_vis_getD (G : DigraphRep) (st : List Bool) {v : ℕ}
    (hv : v < G.numVertices) :
    (twoColorStep G st).getD v false =
      if st.getD v false then true
      else if ((List.range G.numVertices).any fun x =>
          !(st.getD x false) &&
            (List.range G.numVertices).any fun u => st.getD u false && G.incompBool u x) then
        (List.range G.numVertices).any fun u => st.getD u false && G.incompBool u v
      else !(st.getD v false) && (List.range v).all fun u => st.getD u false := by
  unfold twoColorStep
  dsimp only
  have hlen1 : ((List.range G.numVertices).map fun v =>
      if st.getD v false then true
      else if ((List.range G.numVertices).any fun x =>
          !(st.getD x false) &&
            (List.range G.numVertices).any fun u => st.getD u false && G.incompBool u x) then
        (List.range G.numVertices).any fun u => st.getD u false && G.incompBool u v
      else !(st.getD v false) && (List.range v).all fun u => st.getD u false).length =
      G.numVertices := by simp
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by omega),
    List.getElem_map, List.getElem_range]

private theorem twoColorStep_col_getD (G : DigraphRep) (st : List Bool) {v : ℕ}
    (hv : v < G.numVertices) :
    (twoColorStep G st).getD (G.numVertices + v) false =
      if st.getD v false then st.getD (G.numVertices + v) false
      else if ((List.range G.numVertices).any fun x =>
          !(st.getD x false) &&
            (List.range G.numVertices).any fun u => st.getD u false && G.incompBool u x) then
        (List.range G.numVertices).any fun u =>
          st.getD u false && G.incompBool u v && !(st.getD (G.numVertices + u) false)
      else false := by
  unfold twoColorStep
  dsimp only
  have hlen : G.numVertices + v < (List.range G.numVertices).length +
      (List.range G.numVertices).length := by simp; omega
  rw [List.getD_eq_getElem _ _ (by simpa [List.length_append, List.length_map] using hlen),
    List.getElem_append_right (by simp)]
  simp

private theorem twoColorIncomp_spec (G : DigraphRep)
    (hex : ∃ h : Fin G.numVertices → Bool, IsTwoColoringIncomp G.toDigraph h) :
    IsTwoColoringIncomp G.toDigraph (fun v => (twoColorIncomp G).getD v.val false) := by
  classical
  set n := G.numVertices
  let visCount (st : List Bool) : ℕ :=
    (Finset.univ.filter fun v : Fin n => st.getD v.val false = true).card
  let Inv (t : ℕ) (st : List Bool) : Prop :=
    min n t ≤ visCount st ∧
      ∃ h : Fin n → Bool, IsTwoColoringIncomp G.toDigraph h ∧
        ∀ v : Fin n, st.getD v.val false = true → st.getD (n + v.val) false = h v
  have hinit : Inv 0 (List.replicate (2 * n) false) := by
    obtain ⟨h, hh⟩ := hex
    refine ⟨by simp, h, hh, fun v hv => ?_⟩
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate] at hv
    simp at hv
  have hstep : ∀ t st, Inv t st → Inv (t + 1) (twoColorStep G st) := by
    rintro t st ⟨hcnt, h, hh, hagree⟩
    set hf : Bool := (List.range n).any fun x =>
      !(st.getD x false) && (List.range n).any fun u => st.getD u false && G.incompBool u x
    have hmono : ∀ v : Fin n, st.getD v.val false = true →
        (twoColorStep G st).getD v.val false = true := fun v hv => by
      rw [twoColorStep_vis_getD G st v.isLt, ite_eq_left hv]
    -- Part 1: visited count grows by at least 1 whenever not all vertices are visited.
    have hcnt' : min n (t + 1) ≤ visCount (twoColorStep G st) := by
      by_cases hall : ∀ v : Fin n, st.getD v.val false = true
      · have hcard : visCount (twoColorStep G st) = n := by
          dsimp only [visCount]
          have : (Finset.univ.filter fun v : Fin n => (twoColorStep G st).getD v.val false = true) =
              Finset.univ := by
            ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            exact hmono v (hall v)
          rw [this, Finset.card_univ, Fintype.card_fin]
        omega
      · push Not at hall
        have hex_new : ∃ v : Fin n, st.getD v.val false ≠ true ∧
            (twoColorStep G st).getD v.val false = true := by
          cases hfb : hf
          · -- No frontier: the smallest unvisited vertex becomes visited.
            have hexU : ∃ x : ℕ, x < n ∧ st.getD x false ≠ true := by
              obtain ⟨v, hv⟩ := hall; exact ⟨v.val, v.isLt, hv⟩
            let v0 := Nat.find hexU
            have hv0_spec := Nat.find_spec hexU
            refine ⟨⟨v0, hv0_spec.1⟩, hv0_spec.2, ?_⟩
            rw [twoColorStep_vis_getD G st hv0_spec.1, ite_eq_right hv0_spec.2]
            change (if hf = true then _ else _) = true
            rw [hfb, ite_eq_right (by simp), Bool.and_eq_true, Bool.not_eq_true',
              List.all_eq_true]
            refine ⟨?_, fun u hu => ?_⟩
            · cases hs : st.getD v0 false
              · rfl
              · exact absurd hs hv0_spec.2
            · have hlt : u < v0 := List.mem_range.mp hu
              by_contra hnu
              exact Nat.find_min hexU hlt ⟨lt_trans hlt hv0_spec.1, hnu⟩
          · -- Frontier nonempty: some unvisited vertex has a visited incomparable neighbor.
            have hfb' := hfb
            dsimp only [hf] at hfb'
            rw [List.any_eq_true] at hfb'
            obtain ⟨v, hv_rng, hv_and⟩ := hfb'
            rw [Bool.and_eq_true, Bool.not_eq_true'] at hv_and
            have hv_lt : v < n := List.mem_range.mp hv_rng
            have hv_not : st.getD v false ≠ true := by rw [hv_and.1]; decide
            refine ⟨⟨v, hv_lt⟩, hv_not, ?_⟩
            rw [twoColorStep_vis_getD G st hv_lt, ite_eq_right hv_not]
            change (if hf = true then _ else _) = true
            rw [hfb, ite_eq_left rfl]
            exact hv_and.2
        obtain ⟨vNew, hvNew_old, hvNew_new⟩ := hex_new
        have hlt_card : visCount st < visCount (twoColorStep G st) := by
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
          · intro u hu
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
            exact hmono u hu
          · intro heq
            have hmem : vNew ∈ Finset.univ.filter
                (fun v : Fin n => (twoColorStep G st).getD v.val false = true) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvNew_new⟩
            rw [← heq] at hmem
            exact hvNew_old (Finset.mem_filter.mp hmem).2
        omega
    -- Part 2: construct proper 2-coloring agreeing with `twoColorStep G st`.
    refine ⟨hcnt', ?_⟩
    cases hfb : hf
    · -- `hf = false`: no edge crosses between visited and unvisited vertices.
      have hno_cross : ∀ u v : Fin n, Incomp G.toDigraph u v →
          st.getD u.val false = st.getD v.val false := by
        intro u v huv
        by_contra hne
        have haux : ∀ a b : Fin n, Incomp G.toDigraph a b →
            st.getD a.val false = true → st.getD b.val false = false → False := by
          intro a b hab ha hb
          have htrue : hf = true := by
            dsimp only [hf]
            rw [List.any_eq_true]
            refine ⟨b.val, List.mem_range.mpr b.isLt, ?_⟩
            rw [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true]
            refine ⟨hb, a.val, List.mem_range.mpr a.isLt, ?_⟩
            rw [Bool.and_eq_true]
            exact ⟨ha, (G.incompBool_eq_true_iff a b).mpr hab⟩
          rw [hfb] at htrue; exact Bool.false_ne_true htrue
        cases hu : st.getD u.val false <;> cases hv : st.getD v.val false
        · exact hne (hu.trans hv.symm)
        · exact haux v u huv.symm hv hu
        · exact haux u v huv hu hv
        · exact hne (hu.trans hv.symm)
      by_cases hall : ∀ v : Fin n, st.getD v.val false = true
      · refine ⟨h, hh, fun v _ => ?_⟩
        rw [twoColorStep_col_getD G st v.isLt, ite_eq_left (hall v)]
        exact hagree v (hall v)
      · push Not at hall
        have hexU : ∃ x : ℕ, x < n ∧ st.getD x false ≠ true := by
          obtain ⟨v, hv⟩ := hall; exact ⟨v.val, v.isLt, hv⟩
        let v0 : Fin n := ⟨Nat.find hexU, (Nat.find_spec hexU).1⟩
        let h' : Fin n → Bool := fun v =>
          if st.getD v.val false = true then h v
          else if h v0 = true then !(h v) else h v
        refine ⟨h', ?_, ?_⟩
        · intro u v huv
          have hsame := hno_cross u v huv
          have hdiff := hh u v huv
          dsimp only [h']
          rw [hsame]
          split_ifs with hv h0
          · exact hdiff
          · intro heq; exact hdiff (Bool.not_inj heq)
          · exact hdiff
        · intro v hv_vis
          rw [twoColorStep_col_getD G st v.isLt]
          by_cases hv_old : st.getD v.val false = true
          · rw [ite_eq_left hv_old]
            dsimp only [h']; rw [ite_eq_left hv_old]; exact hagree v hv_old
          · rw [ite_eq_right hv_old]
            change (if hf = true then _ else false) = h' v
            rw [hfb, ite_eq_right (by simp)]
            -- Since `v` became visited with `hf = false`, `v = v0`.
            rw [twoColorStep_vis_getD G st v.isLt, ite_eq_right hv_old] at hv_vis
            change (if hf = true then _ else _) = true at hv_vis
            rw [hfb, ite_eq_right (by simp), Bool.and_eq_true, List.all_eq_true] at hv_vis
            have hv_eq : v = v0 := by
              apply Fin.ext
              apply le_antisymm
              · by_contra hgt
                have hlt : v0.val < v.val := by omega
                have := hv_vis.2 v0.val (List.mem_range.mpr hlt)
                exact (Nat.find_spec hexU).2 this
              · exact Nat.find_min' hexU ⟨v.isLt, hv_old⟩
            subst hv_eq
            dsimp only [h']; rw [ite_eq_right hv_old]
            cases hv0c : h v0 <;> simp
    · -- `hf = true`: keep the exact same proper 2-coloring `h`!
      refine ⟨h, hh, fun v hv_vis => ?_⟩
      rw [twoColorStep_col_getD G st v.isLt]
      by_cases hv_old : st.getD v.val false = true
      · rw [ite_eq_left hv_old]; exact hagree v hv_old
      · rw [ite_eq_right hv_old]
        change (if hf = true then _ else false) = h v
        rw [hfb, ite_eq_left rfl]
        rw [twoColorStep_vis_getD G st v.isLt, ite_eq_right hv_old] at hv_vis
        change (if hf = true then _ else _) = true at hv_vis
        rw [hfb, ite_eq_left rfl, List.any_eq_true] at hv_vis
        obtain ⟨u0, hu0_rng, hu0_and⟩ := hv_vis
        rw [Bool.and_eq_true] at hu0_and
        have hu0_lt : u0 < n := List.mem_range.mp hu0_rng
        have hinc0 : Incomp G.toDigraph ⟨u0, hu0_lt⟩ v :=
          (G.incompBool_eq_true_iff ⟨u0, hu0_lt⟩ v).mp hu0_and.2
        have hcol0 : st.getD (n + u0) false = h ⟨u0, hu0_lt⟩ := hagree ⟨u0, hu0_lt⟩ hu0_and.1
        have hdiff0 : h ⟨u0, hu0_lt⟩ ≠ h v := hh ⟨u0, hu0_lt⟩ v hinc0
        cases hhv : h v
        · -- `h v = false`: every visited neighbor `u` has `h u = true`, hence `!(col[u]) = false`.
          rw [List.any_eq_false]
          intro u hu_rng
          have hu_lt : u < n := List.mem_range.mp hu_rng
          simp only [Bool.and_eq_true, Bool.not_eq_true', not_and]
          rintro ⟨hu_vis, hu_inc⟩
          have hinc : Incomp G.toDigraph ⟨u, hu_lt⟩ v :=
            (G.incompBool_eq_true_iff ⟨u, hu_lt⟩ v).mp hu_inc
          have hhu : h ⟨u, hu_lt⟩ = true := by
            have := hh ⟨u, hu_lt⟩ v hinc
            cases h' : h ⟨u, hu_lt⟩ <;> simp_all
          rw [hagree ⟨u, hu_lt⟩ hu_vis, hhu]
          simp
        · -- `h v = true`: witness `u0` has `h u0 = false`, so `!(col[u0]) = true`.
          rw [List.any_eq_true]
          refine ⟨u0, hu0_rng, ?_⟩
          have hhu0 : h ⟨u0, hu0_lt⟩ = false := by
            cases h' : h ⟨u0, hu0_lt⟩ <;> simp_all
          rw [Bool.and_eq_true, Bool.and_eq_true, hcol0, hhu0]
          exact ⟨hu0_and, rfl⟩
  have hfinal : Inv n ((twoColorStep G)^[n] (List.replicate (2 * n) false)) := by
    have aux : ∀ t, Inv t ((twoColorStep G)^[t] (List.replicate (2 * n) false)) := by
      intro t
      induction t with
      | zero => exact hinit
      | succ t ih => rw [Function.iterate_succ_apply']; exact hstep t _ ih
    exact aux n
  obtain ⟨hcnt_fin, h, hh, hagree⟩ := hfinal
  have hall_vis : ∀ v : Fin n,
      ((twoColorStep G)^[n] (List.replicate (2 * n) false)).getD v.val false = true := by
    have hcard_eq : visCount ((twoColorStep G)^[n] (List.replicate (2 * n) false)) =
        (Finset.univ : Finset (Fin n)).card :=
      le_antisymm (Finset.card_filter_le _ _) (by simpa [Fintype.card_fin] using hcnt_fin)
    have hfilt := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hcard_eq.ge
    intro v
    have hv : v ∈ Finset.univ.filter
        (fun x : Fin n =>
          ((twoColorStep G)^[n] (List.replicate (2 * n) false)).getD x.val false = true) :=
      hfilt.symm ▸ Finset.mem_univ v
    exact (Finset.mem_filter.mp hv).2
  intro u v huv
  have hget : ∀ x : Fin n, (twoColorIncomp G).getD x.val false = h x := fun x => by
    unfold twoColorIncomp
    have hx_lt : x.val < G.numVertices := x.isLt
    rw [List.getD_eq_getElem _ _ (by simp [hx_lt]), List.getElem_map, List.getElem_range]
    exact hagree x (hall_vis x)
  dsimp only
  rw [hget u, hget v]
  exact hh u v huv

theorem isProperTwoColoringIncompBool_eq_true_iff (G : DigraphRep) (col : List Bool) :
    isProperTwoColoringIncompBool G col = true ↔
      IsTwoColoringIncomp G.toDigraph (fun v => col.getD v.val false) := by
  simp only [isProperTwoColoringIncompBool, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', Bool.eq_false_iff, beq_iff_eq, ne_eq, isTwoColoringIncomp_iff]
  constructor
  · intro h u v huv
    have h' := h u.val u.isLt v.val v.isLt
    rcases h' with hfalse | hne
    · exact absurd ((G.incompBool_eq_true_iff u v).mpr huv) hfalse
    · exact hne
  · intro h u hu v hv
    by_cases hinc : G.incompBool u v = true
    · exact Or.inr (h ⟨u, hu⟩ ⟨v, hv⟩ ((G.incompBool_eq_true_iff ⟨u, hu⟩ ⟨v, hv⟩).mp hinc))
    · exact Or.inl hinc

/-- Row-major adjacency bit-string of the threshold subgraph `{e ∈ Ĝ : hatWeight(e) ≤ d}`. -/
def hatThresholdWord (G : DigraphRep) (col : List Bool) (d : ℕ) : List Bool :=
  let n := G.numVertices
  (List.range n).flatMap fun u =>
    (List.range n).map fun v =>
      let isEdge := (u == v) || (!(col.getD u false) && col.getD v false && G.incompBool u v)
      let sat := (List.range n).countP fun x =>
        (G.reachFrom u).getD x false || (G.reachFrom v).getD x false
      isEdge && decide (n - sat ≤ d)

private theorem getD_flatMap_range_map {n : ℕ} (f : ℕ → ℕ → Bool) {u v : ℕ}
    (hu : u < n) (hv : v < n) :
    ((List.range n).flatMap fun i => (List.range n).map fun j => f i j).getD (v + n * u) false =
      f u v := by
  have aux : ∀ (m : ℕ), u < m →
      ((List.range m).flatMap fun i => (List.range n).map fun j => f i j).getD (v + n * u) false =
        f u v := by
    intro m
    induction m with
    | zero => intro h; omega
    | succ m ih =>
      intro hum
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      have hlen1 : ((List.range m).flatMap fun i => (List.range n).map fun j => f i j).length =
          m * n := by
        simp [List.length_flatMap, List.sum_replicate]
      by_cases hlt : u < m
      · have hidx : v + n * u < m * n := by
          have h1 : (u + 1) * n ≤ m * n := Nat.mul_le_mul_right n hlt
          have h2 : (u + 1) * n = n * u + n := by ring
          omega
        rw [List.getD_eq_getElem _ _ (by simp [hlen1]; omega),
          List.getElem_append_left (by omega)]
        have hprev := ih hlt
        rwa [List.getD_eq_getElem _ _ (by rw [hlen1]; exact hidx)] at hprev
      · have hum_eq : u = m := by omega
        subst hum_eq
        have hidx : v + n * u = u * n + v := by ring
        rw [List.getD_eq_getElem _ _ (by simp [hlen1]; omega),
          List.getElem_append_right (by rw [hlen1]; omega)]
        simp [hlen1, Nat.mul_comm]
  exact aux n hu

private theorem graph_hatThresholdWord (G : DigraphRep) (col : List Bool) (d : ℕ) :
    BipartitePerfectMatching.graph (hatThresholdWord G col d) G.numVertices =
      thresholdBipartite (hatBipartite G.toDigraph (fun v => col.getD v.val false))
        (hatWeight G.toDigraph) d := by
  classical
  set n := G.numVertices
  funext ⟨u, v⟩
  have hsat : ((List.range n).countP fun x =>
      (G.reachFrom u.val).getD x false || (G.reachFrom v.val).getD x false) =
      (succClosed G.toDigraph u ∪ succClosed G.toDigraph v).card := by
    rw [List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    refine Finset.card_bij (fun x hx => (⟨x, ?_⟩ : Fin n)) ?_ ?_ ?_
    · simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hx; exact hx.1
    · intro x hx
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.or_eq_true] at hx
      simp only [Finset.mem_union, mem_succClosed]
      rcases hx.2 with h1 | h2
      · exact Or.inl ((G.reachFrom_getD_eq_true_iff u ⟨x, hx.1⟩).mp h1)
      · exact Or.inr ((G.reachFrom_getD_eq_true_iff v ⟨x, hx.1⟩).mp h2)
    · intro _ _ _ _ heq; exact congrArg Fin.val heq
    · intro x hx
      simp only [Finset.mem_union, mem_succClosed] at hx
      refine ⟨x.val, ?_, Fin.eta x x.isLt⟩
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.or_eq_true]
      refine ⟨x.isLt, ?_⟩
      rcases hx with h1 | h2
      · exact Or.inl ((G.reachFrom_getD_eq_true_iff u x).mpr h1)
      · exact Or.inr ((G.reachFrom_getD_eq_true_iff v x).mpr h2)
  apply Bool.eq_iff_iff.mpr
  rw [thresholdBipartite_eq_true_iff]
  simp only [BipartitePerfectMatching.graph, BipartitePerfectMatching.adj, hatThresholdWord,
    hatBipartite, hatWeight, Fintype.card_fin]
  rw [getD_flatMap_range_map _ u.isLt v.isLt, hsat]
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq,
    G.incompBool_eq_true_iff, Fin.ext_iff]
  tauto

/-- Polynomial-time decider for `MinMaxWidthTwo` (Theorem 6, `th:width-two-MINMAX-MINSUM`). -/
def widthTwoDecider (inst : MinMaxInstance) : Bool :=
  let G := inst.graph
  let n := G.numVertices
  let col := twoColorIncomp G
  G.isDAGBool && isProperTwoColoringIncompBool G col &&
    if decide (n < inst.numAgents) then
      decide (n ≤ inst.threshold)
    else
      let w := hatThresholdWord G col inst.threshold
      decide (inst.numAgents ≤ matchingCard n (BipartitePerfectMatching.maximumMatching w n))

/-- Exact correctness of `widthTwoDecider`: accepts iff `inst ∈ MinMaxWidthTwo`. -/
theorem widthTwoDecider_eq_true_iff (inst : MinMaxInstance) :
    widthTwoDecider inst = true ↔ inst ∈ MinMaxWidthTwo := by
  rw [mem_minMaxWidthTwo_iff, mem_minMaxProblem_iff]
  unfold widthTwoDecider
  dsimp only
  simp only [Bool.and_eq_true, DigraphRep.isDAGBool_eq_true_iff,
    isProperTwoColoringIncompBool_eq_true_iff]
  constructor
  · rintro ⟨⟨hDAG, hcol⟩, hrest⟩
    have hwidth : HasWidthLe inst.graph.toDigraph 2 :=
      (hasWidthLe_two_iff_exists_twoColoringIncomp hDAG).mpr ⟨_, hcol⟩
    refine ⟨hwidth, hDAG, ?_⟩
    by_cases hnk : inst.graph.numVertices < inst.numAgents
    · rw [ite_eq_left (decide_eq_true hnk)] at hrest
      exact (minMaxFeasible_iff_of_gt_card inst.graph.toDigraph
        (by simpa using hnk)).mpr (by simpa using decide_eq_true_eq.mp hrest)
    · rw [decide_eq_false hnk] at hrest
      simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, matchingCard_eq_card_edgeSet]
        at hrest
      have hkn : inst.numAgents ≤ Fintype.card (Fin inst.graph.numVertices) := by
        rw [Fintype.card_fin]; omega
      rw [minMaxFeasible_iff_bottleneckKMatching_of_widthLeTwo hDAG hcol hkn]
      have hmax := BipartitePerfectMatching.isMaxMatching_maximumMatching
        (hatThresholdWord inst.graph (twoColorIncomp inst.graph) inst.threshold)
        inst.graph.numVertices
      rw [graph_hatThresholdWord] at hmax
      exact (hasKMatchingMaxWeightLe_iff_le_card_maxMatching hmax).mpr hrest
  · rintro ⟨hwidth, hDAG, hfeas⟩
    have hex : ∃ c, IsTwoColoringIncomp inst.graph.toDigraph c :=
      (hasWidthLe_two_iff_exists_twoColoringIncomp hDAG).mp hwidth
    have hcol : IsTwoColoringIncomp inst.graph.toDigraph
        (fun v => (twoColorIncomp inst.graph).getD v.val false) :=
      twoColorIncomp_spec inst.graph hex
    refine ⟨⟨hDAG, hcol⟩, ?_⟩
    by_cases hnk : inst.graph.numVertices < inst.numAgents
    · rw [ite_eq_left (decide_eq_true hnk), decide_eq_true_eq]
      have hnd := (minMaxFeasible_iff_of_gt_card inst.graph.toDigraph
        (by simpa using hnk)).mp hfeas
      simpa using hnd
    · rw [decide_eq_false hnk]
      simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, matchingCard_eq_card_edgeSet]
      have hkn : inst.numAgents ≤ Fintype.card (Fin inst.graph.numVertices) := by
        rw [Fintype.card_fin]; omega
      have hbot := (minMaxFeasible_iff_bottleneckKMatching_of_widthLeTwo hDAG hcol hkn).mp hfeas
      have hmax := BipartitePerfectMatching.isMaxMatching_maximumMatching
        (hatThresholdWord inst.graph (twoColorIncomp inst.graph) inst.threshold)
        inst.graph.numVertices
      rw [graph_hatThresholdWord] at hmax
      exact (hasKMatchingMaxWeightLe_iff_le_card_maxMatching hmax).mp hbot

/-! #### Polynomial-Time Certificates for `widthTwoDecider` -/

private theorem computableInPolyTime_incompBool :
    ComputableInPolyTime (fun p : (DigraphRep × ℕ) × ℕ => p.1.1.incompBool p.1.2 p.2)
      (encPair (encPair encDigraphRep encUnary) encUnary) encBool := by
  let encP := encPair (encPair encDigraphRep encUnary) encUnary
  have hne : ComputableInPolyTime (fun p : (DigraphRep × ℕ) × ℕ => !(p.1.2 == p.2)) encP encBool :=
    bool_not.comp (unary_beq (by fun_prop) (by fun_prop))
  have hr1 : ComputableInPolyTime
      (fun p : (DigraphRep × ℕ) × ℕ => !((p.1.1.reachFrom p.1.2).getD p.2 false)) encP encBool :=
    bool_not.comp
      (bitsGetDWithInput (computableInPolyTime_reachFrom.comp (fst _ _)) (snd _ _) false)
  have hr2 : ComputableInPolyTime
      (fun p : (DigraphRep × ℕ) × ℕ => !((p.1.1.reachFrom p.2).getD p.1.2 false)) encP encBool :=
    bool_not.comp (bitsGetDWithInput
      (computableInPolyTime_reachFrom.comp (((fst _ _).comp (fst _ _)).prod (snd _ _)))
      ((snd _ _).comp (fst _ _)) false)
  exact bool_and' (bool_and' hne hr1) hr2

private theorem computableInPolyTime_twoColorStep :
    ComputableInPolyTime (fun p : DigraphRep × List Bool => twoColorStep p.1 p.2)
      (encPair encDigraphRep encBits) encBits := by
  let encP := encPair encDigraphRep encBits
  have hn : ComputableInPolyTime (fun p : DigraphRep × List Bool => p.1.numVertices)
      encP encUnary := by fun_prop
  have hr : ComputableInPolyTime (fun p : DigraphRep × List Bool => List.range p.1.numVertices)
      encP (encList encUnary) := range.comp hn
  have hhasNbr : ComputableInPolyTime
      (fun q : (DigraphRep × List Bool) × ℕ =>
        (List.range q.1.1.numVertices).any fun u =>
          q.1.2.getD u false && q.1.1.incompBool u q.2)
      (encPair encP encUnary) encBool := by
    let encR := encPair (encPair encP encUnary) encUnary
    have hr' : ComputableInPolyTime
        (fun q : (DigraphRep × List Bool) × ℕ => List.range q.1.1.numVertices)
        (encPair encP encUnary) (encList encUnary) := hr.comp (fst _ _)
    have hG : ComputableInPolyTime (fun r : ((DigraphRep × List Bool) × ℕ) × ℕ => r.1.1.1)
        encR encDigraphRep := by fun_prop
    have hst : ComputableInPolyTime (fun r : ((DigraphRep × List Bool) × ℕ) × ℕ => r.1.1.2)
        encR encBits := by fun_prop
    have hv : ComputableInPolyTime (fun r : ((DigraphRep × List Bool) × ℕ) × ℕ => r.1.2)
        encR encUnary := by fun_prop
    have hu : ComputableInPolyTime (fun r : ((DigraphRep × List Bool) × ℕ) × ℕ => r.2)
        encR encUnary := by fun_prop
    have hvis := bitsGetDWithInput hst hu false
    have hinc := computableInPolyTime_incompBool.comp ((hG.prod hu).prod hv)
    exact anyWithInput
      (test := fun (q : (DigraphRep × List Bool) × ℕ) (u : ℕ) =>
        q.1.2.getD u false && q.1.1.incompBool u q.2)
      hr' (bool_and' hvis hinc)
  have hhasFrontier : ComputableInPolyTime
      (fun p : DigraphRep × List Bool =>
        (List.range p.1.numVertices).any fun v =>
          !(p.2.getD v false) &&
            (List.range p.1.numVertices).any fun u => p.2.getD u false && p.1.incompBool u v)
      encP encBool := by
    have hstQ : ComputableInPolyTime (fun q : (DigraphRep × List Bool) × ℕ => q.1.2)
        (encPair encP encUnary) encBits := by fun_prop
    have hvQ : ComputableInPolyTime (fun q : (DigraphRep × List Bool) × ℕ => q.2)
        (encPair encP encUnary) encUnary := by fun_prop
    exact anyWithInput
      (test := fun (p : DigraphRep × List Bool) (v : ℕ) =>
        !(p.2.getD v false) &&
          (List.range p.1.numVertices).any fun u => p.2.getD u false && p.1.incompBool u v)
      hr (bool_and' (bool_not.comp (bitsGetDWithInput hstQ hvQ false)) hhasNbr)
  have hvis' : ComputableInPolyTime
      (fun p : DigraphRep × List Bool =>
        (List.range p.1.numVertices).map fun v =>
          if p.2.getD v false then true
          else if ((List.range p.1.numVertices).any fun x =>
              !(p.2.getD x false) &&
                (List.range p.1.numVertices).any fun u => p.2.getD u false && p.1.incompBool u x)
          then (List.range p.1.numVertices).any fun u => p.2.getD u false && p.1.incompBool u v
          else !(p.2.getD v false) && (List.range v).all fun u => p.2.getD u false)
      encP encBits := by
    have hv_vis := bitsGetDWithInput (encIn := encPair encP encUnary)
      (list := fun q => q.1.2) (index := fun q => q.2) (by fun_prop) (by fun_prop) false
    have hfirst : ComputableInPolyTime
        (fun q : (DigraphRep × List Bool) × ℕ =>
          !(q.1.2.getD q.2 false) && (List.range q.2).all fun u => q.1.2.getD u false)
        (encPair encP encUnary) encBool := by
      have hstR : ComputableInPolyTime (fun r : ((DigraphRep × List Bool) × ℕ) × ℕ => r.1.1.2)
          (encPair (encPair encP encUnary) encUnary) encBits := by fun_prop
      have huR : ComputableInPolyTime (fun r : ((DigraphRep × List Bool) × ℕ) × ℕ => r.2)
          (encPair (encPair encP encUnary) encUnary) encUnary := by fun_prop
      exact bool_and' (bool_not.comp hv_vis)
        (allWithInput (test := fun (q : (DigraphRep × List Bool) × ℕ) (u : ℕ) => q.1.2.getD u false)
          (range.comp (snd _ _)) (bitsGetDWithInput hstR huR false))
    exact mapToBitsWithInput
      (f := fun (p : DigraphRep × List Bool) (v : ℕ) =>
        if p.2.getD v false then true
        else if ((List.range p.1.numVertices).any fun x =>
            !(p.2.getD x false) &&
              (List.range p.1.numVertices).any fun u => p.2.getD u false && p.1.incompBool u x)
        then (List.range p.1.numVertices).any fun u => p.2.getD u false && p.1.incompBool u v
        else !(p.2.getD v false) && (List.range v).all fun u => p.2.getD u false)
      hr (hv_vis.ite (const true) ((hhasFrontier.comp (fst _ _)).ite hhasNbr hfirst))
  have hcol' : ComputableInPolyTime
      (fun p : DigraphRep × List Bool =>
        (List.range p.1.numVertices).map fun v =>
          if p.2.getD v false then p.2.getD (p.1.numVertices + v) false
          else if ((List.range p.1.numVertices).any fun x =>
              !(p.2.getD x false) &&
                (List.range p.1.numVertices).any fun u => p.2.getD u false && p.1.incompBool u x)
          then (List.range p.1.numVertices).any fun u =>
            p.2.getD u false && p.1.incompBool u v && !(p.2.getD (p.1.numVertices + u) false)
          else false)
      encP encBits := by
    have hv_vis := bitsGetDWithInput (encIn := encPair encP encUnary)
      (list := fun q => q.1.2) (index := fun q => q.2) (by fun_prop) (by fun_prop) false
    have hv_col := bitsGetDWithInput (encIn := encPair encP encUnary)
      (list := fun q => q.1.2) (index := fun q => q.1.1.numVertices + q.2)
      (by fun_prop) (unary_add' (hn.comp (fst _ _)) (snd _ _)) false
    have hnew_col : ComputableInPolyTime
        (fun q : (DigraphRep × List Bool) × ℕ =>
          (List.range q.1.1.numVertices).any fun u =>
            q.1.2.getD u false && q.1.1.incompBool u q.2 &&
              !(q.1.2.getD (q.1.1.numVertices + u) false))
        (encPair encP encUnary) encBool := by
      let encR := encPair (encPair encP encUnary) encUnary
      have hr' : ComputableInPolyTime
          (fun q : (DigraphRep × List Bool) × ℕ => List.range q.1.1.numVertices)
          (encPair encP encUnary) (encList encUnary) := hr.comp (fst _ _)
      have hG : ComputableInPolyTime (fun r : ((DigraphRep × List Bool) × ℕ) × ℕ => r.1.1.1)
          encR encDigraphRep := by fun_prop
      have hv : ComputableInPolyTime (fun r : ((DigraphRep × List Bool) × ℕ) × ℕ => r.1.2)
          encR encUnary := by fun_prop
      have hu : ComputableInPolyTime (fun r : ((DigraphRep × List Bool) × ℕ) × ℕ => r.2)
          encR encUnary := by fun_prop
      have hvis_u := bitsGetDWithInput (encIn := encR)
        (list := fun r => r.1.1.2) (index := fun r => r.2) (by fun_prop) hu false
      have hinc_u := computableInPolyTime_incompBool.comp ((hG.prod hu).prod hv)
      have hcol_u := bitsGetDWithInput (encIn := encR)
        (list := fun r => r.1.1.2) (index := fun r => r.1.1.1.numVertices + r.2)
        (by fun_prop) (unary_add' (hn.comp ((fst _ _).comp (fst _ _))) hu) false
      exact anyWithInput
        (test := fun (q : (DigraphRep × List Bool) × ℕ) (u : ℕ) =>
          q.1.2.getD u false && q.1.1.incompBool u q.2 &&
            !(q.1.2.getD (q.1.1.numVertices + u) false))
        hr' (bool_and' (bool_and' hvis_u hinc_u) (bool_not.comp hcol_u))
    exact mapToBitsWithInput
      (f := fun (p : DigraphRep × List Bool) (v : ℕ) =>
        if p.2.getD v false then p.2.getD (p.1.numVertices + v) false
        else if ((List.range p.1.numVertices).any fun x =>
            !(p.2.getD x false) &&
              (List.range p.1.numVertices).any fun u => p.2.getD u false && p.1.incompBool u x)
        then (List.range p.1.numVertices).any fun u =>
          p.2.getD u false && p.1.incompBool u v && !(p.2.getD (p.1.numVertices + u) false)
        else false)
      hr (hv_vis.ite hv_col ((hhasFrontier.comp (fst _ _)).ite hnew_col (const false)))
  exact bitsAppend hvis' hcol'

private theorem computableInPolyTime_twoColorIncomp :
    ComputableInPolyTime twoColorIncomp encDigraphRep encBits := by
  have hn : ComputableInPolyTime (fun G : DigraphRep => G.numVertices) encDigraphRep encUnary :=
    by fun_prop
  have hinit : ComputableInPolyTime
      (fun G : DigraphRep => List.replicate (2 * G.numVertices) false)
      encDigraphRep encBits := by
    have hr : ComputableInPolyTime (fun G : DigraphRep => List.range (2 * G.numVertices))
        encDigraphRep (encList encUnary) := range.comp (unary_mul' (const 2) hn)
    have hmap : ComputableInPolyTime
        (fun G : DigraphRep => (List.range (2 * G.numVertices)).map fun _ => false)
        encDigraphRep encBits :=
      mapToBitsWithInput (f := fun (_ : DigraphRep) (_ : ℕ) => false) hr (const false)
    have heq : (fun G : DigraphRep => (List.range (2 * G.numVertices)).map fun _ => false) =
        (fun G : DigraphRep => List.replicate (2 * G.numVertices) false) := by
      funext G; simp [List.map_const']
    rwa [heq] at hmap
  have hiter : ComputableInPolyTime
      (fun G : DigraphRep => (twoColorStep G)^[G.numVertices]
        (List.replicate (2 * G.numVertices) false))
      encDigraphRep encBits := by
    have h2n : ComputableInPolyTime (fun G : DigraphRep => 2 * G.numVertices)
        encDigraphRep encUnary := unary_mul' (const 2) hn
    refine iterateWithInput_of_bounded_growth hn hinit computableInPolyTime_twoColorStep
      (growth := fun G => 2 * G.numVertices) ⟨h2n.polyBounded, ?_⟩
    intro G st
    simp only [encBits_apply, length_twoColorStep]
    omega
  have hr : ComputableInPolyTime (fun G : DigraphRep => List.range G.numVertices)
      encDigraphRep (encList encUnary) := range.comp hn
  exact mapToBitsWithInput
    (f := fun (G : DigraphRep) (v : ℕ) =>
      ((twoColorStep G)^[G.numVertices]
        (List.replicate (2 * G.numVertices) false)).getD (G.numVertices + v) false)
    hr (bitsGetDWithInput (hiter.comp (fst _ _)) (unary_add' (hn.comp (fst _ _)) (snd _ _)) false)

private theorem computableInPolyTime_isProperTwoColoringIncompBool :
    ComputableInPolyTime (fun p : DigraphRep × List Bool => isProperTwoColoringIncompBool p.1 p.2)
      (encPair encDigraphRep encBits) encBool := by
  let encP := encPair encDigraphRep encBits
  let encQ := encPair encP encUnary
  let encR := encPair encQ encUnary
  have hr : ComputableInPolyTime (fun p : DigraphRep × List Bool => List.range p.1.numVertices)
      encP (encList encUnary) := range.comp (by fun_prop)
  have htest : ComputableInPolyTime
      (fun r : ((DigraphRep × List Bool) × ℕ) × ℕ =>
        !(r.1.1.1.incompBool r.1.2 r.2) ||
          !(r.1.1.2.getD r.1.2 false == r.1.1.2.getD r.2 false))
      encR encBool := by
    have hG : ComputableInPolyTime (fun r : ((DigraphRep × List Bool) × ℕ) × ℕ => r.1.1.1)
        encR encDigraphRep := by fun_prop
    have hcol : ComputableInPolyTime (fun r : ((DigraphRep × List Bool) × ℕ) × ℕ => r.1.1.2)
        encR encBits := by fun_prop
    have hu : ComputableInPolyTime (fun r : ((DigraphRep × List Bool) × ℕ) × ℕ => r.1.2)
        encR encUnary := by fun_prop
    have hv : ComputableInPolyTime (fun r : ((DigraphRep × List Bool) × ℕ) × ℕ => r.2)
        encR encUnary := by fun_prop
    have hinc := computableInPolyTime_incompBool.comp ((hG.prod hu).prod hv)
    have hc1 := bitsGetDWithInput hcol hu false
    have hc2 := bitsGetDWithInput hcol hv false
    have hbeq : ComputableInPolyTime
        (fun r : ((DigraphRep × List Bool) × ℕ) × ℕ =>
          r.1.1.2.getD r.1.2 false == r.1.1.2.getD r.2 false) encR encBool := by
      have hite : ComputableInPolyTime
          (fun r : ((DigraphRep × List Bool) × ℕ) × ℕ =>
            if r.1.1.2.getD r.1.2 false = true then r.1.1.2.getD r.2 false
            else !(r.1.1.2.getD r.2 false)) encR encBool :=
        hc1.ite hc2 (bool_not.comp hc2)
      have heq : (fun r : ((DigraphRep × List Bool) × ℕ) × ℕ =>
            if r.1.1.2.getD r.1.2 false = true then r.1.1.2.getD r.2 false
            else !(r.1.1.2.getD r.2 false)) =
          (fun r : ((DigraphRep × List Bool) × ℕ) × ℕ =>
            r.1.1.2.getD r.1.2 false == r.1.1.2.getD r.2 false) := by
        funext r
        cases r.1.1.2.getD r.1.2 false <;> cases r.1.1.2.getD r.2 false <;> rfl
      rwa [heq] at hite
    exact bool_or' (bool_not.comp hinc) (bool_not.comp hbeq)
  have hinner : ComputableInPolyTime
      (fun q : (DigraphRep × List Bool) × ℕ =>
        (List.range q.1.1.numVertices).all fun v =>
          !(q.1.1.incompBool q.2 v) || !(q.1.2.getD q.2 false == q.1.2.getD v false))
      encQ encBool :=
    allWithInput
      (test := fun (q : (DigraphRep × List Bool) × ℕ) (v : ℕ) =>
        !(q.1.1.incompBool q.2 v) || !(q.1.2.getD q.2 false == q.1.2.getD v false))
      (hr.comp (fst _ _)) htest
  exact allWithInput
    (test := fun (p : DigraphRep × List Bool) (u : ℕ) =>
      (List.range p.1.numVertices).all fun v =>
        !(p.1.incompBool u v) || !(p.2.getD u false == p.2.getD v false))
    hr hinner

private theorem computableInPolyTime_hatThresholdWord :
    ComputableInPolyTime
      (fun p : (DigraphRep × List Bool) × ℕ => hatThresholdWord p.1.1 p.1.2 p.2)
      (encPair (encPair encDigraphRep encBits) encNat) encBits := by
  let encP := encPair (encPair encDigraphRep encBits) encNat
  have hn : ComputableInPolyTime (fun p : (DigraphRep × List Bool) × ℕ => p.1.1.numVertices)
      encP encUnary := by fun_prop
  have hr : ComputableInPolyTime
      (fun p : (DigraphRep × List Bool) × ℕ => List.range p.1.1.numVertices)
      encP (encList encUnary) := range.comp hn
  have hentry : ComputableInPolyTime
      (fun r : (((DigraphRep × List Bool) × ℕ) × ℕ) × ℕ =>
        let G := r.1.1.1.1
        let col := r.1.1.1.2
        let d := r.1.1.2
        let u := r.1.2
        let v := r.2
        let isEdge := (u == v) || (!(col.getD u false) && col.getD v false && G.incompBool u v)
        let sat := (List.range G.numVertices).countP fun x =>
          (G.reachFrom u).getD x false || (G.reachFrom v).getD x false
        isEdge && decide (G.numVertices - sat ≤ d))
      (encPair (encPair encP encUnary) encUnary) encBool := by
    let encR := encPair (encPair encP encUnary) encUnary
    have hG : ComputableInPolyTime
        (fun r : (((DigraphRep × List Bool) × ℕ) × ℕ) × ℕ => r.1.1.1.1) encR encDigraphRep :=
      by fun_prop
    have hcol : ComputableInPolyTime
        (fun r : (((DigraphRep × List Bool) × ℕ) × ℕ) × ℕ => r.1.1.1.2) encR encBits :=
      by fun_prop
    have hd : ComputableInPolyTime
        (fun r : (((DigraphRep × List Bool) × ℕ) × ℕ) × ℕ => r.1.1.2) encR encNat :=
      by fun_prop
    have hu : ComputableInPolyTime
        (fun r : (((DigraphRep × List Bool) × ℕ) × ℕ) × ℕ => r.1.2) encR encUnary :=
      by fun_prop
    have hv : ComputableInPolyTime
        (fun r : (((DigraphRep × List Bool) × ℕ) × ℕ) × ℕ => r.2) encR encUnary :=
      by fun_prop
    have hnR : ComputableInPolyTime
        (fun r : (((DigraphRep × List Bool) × ℕ) × ℕ) × ℕ => r.1.1.1.1.numVertices) encR encUnary :=
      by fun_prop
    have hisEdge : ComputableInPolyTime
        (fun r : (((DigraphRep × List Bool) × ℕ) × ℕ) × ℕ =>
          (r.1.2 == r.2) ||
            (!(r.1.1.1.2.getD r.1.2 false) && r.1.1.1.2.getD r.2 false &&
              r.1.1.1.1.incompBool r.1.2 r.2)) encR encBool :=
      bool_or' (unary_beq hu hv)
        (bool_and'
          (bool_and' (bool_not.comp (bitsGetDWithInput hcol hu false))
            (bitsGetDWithInput hcol hv false))
          (computableInPolyTime_incompBool.comp ((hG.prod hu).prod hv)))
    have hsat : ComputableInPolyTime
        (fun r : (((DigraphRep × List Bool) × ℕ) × ℕ) × ℕ =>
          (List.range r.1.1.1.1.numVertices).countP fun x =>
            (r.1.1.1.1.reachFrom r.1.2).getD x false ||
              (r.1.1.1.1.reachFrom r.2).getD x false) encR encUnary := by
      have hru := computableInPolyTime_reachFrom.comp (hG.prod hu)
      have hrv := computableInPolyTime_reachFrom.comp (hG.prod hv)
      exact countPWithInput (range.comp hnR)
        (bool_or'
          (bitsGetDWithInput (hru.comp (fst _ _)) (snd _ _) false)
          (bitsGetDWithInput (hrv.comp (fst _ _)) (snd _ _) false))
    have hdiss : ComputableInPolyTime
        (fun r : (((DigraphRep × List Bool) × ℕ) × ℕ) × ℕ =>
          r.1.1.1.1.numVertices -
            ((List.range r.1.1.1.1.numVertices).countP fun x =>
              (r.1.1.1.1.reachFrom r.1.2).getD x false ||
                (r.1.1.1.1.reachFrom r.2).getD x false)) encR encNat :=
      unary_to_binary.comp (unary_sub' hnR hsat)
    exact bool_and' hisEdge (binary_le' hdiss hd)
  have hrow : ComputableInPolyTime
      (fun q : ((DigraphRep × List Bool) × ℕ) × ℕ =>
        (List.range q.1.1.1.numVertices).map fun v =>
          let G := q.1.1.1
          let col := q.1.1.2
          let d := q.1.2
          let u := q.2
          let isEdge := (u == v) || (!(col.getD u false) && col.getD v false && G.incompBool u v)
          let sat := (List.range G.numVertices).countP fun x =>
            (G.reachFrom u).getD x false || (G.reachFrom v).getD x false
          isEdge && decide (G.numVertices - sat ≤ d))
      (encPair encP encUnary) encBits :=
    mapToBitsWithInput
      (f := fun (q : ((DigraphRep × List Bool) × ℕ) × ℕ) (v : ℕ) =>
        let G := q.1.1.1
        let col := q.1.1.2
        let d := q.1.2
        let u := q.2
        let isEdge := (u == v) || (!(col.getD u false) && col.getD v false && G.incompBool u v)
        let sat := (List.range G.numVertices).countP fun x =>
          (G.reachFrom u).getD x false || (G.reachFrom v).getD x false
        isEdge && decide (G.numVertices - sat ≤ d))
      (hr.comp (fst _ _)) hentry
  exact flatMapToBitsWithInput hr hrow

/-- `widthTwoDecider` is computable in polynomial time. -/
theorem computableInPolyTime_widthTwoDecider :
    ComputableInPolyTime widthTwoDecider encMinMax encBool := by
  have hG : ComputableInPolyTime (fun inst : MinMaxInstance => inst.graph)
      encMinMax encDigraphRep := by fun_prop
  have hn_u : ComputableInPolyTime (fun inst : MinMaxInstance => inst.graph.numVertices)
      encMinMax encUnary := by fun_prop
  have hn_b : ComputableInPolyTime (fun inst : MinMaxInstance => inst.graph.numVertices)
      encMinMax encNat := unary_to_binary.comp hn_u
  have hk_b : ComputableInPolyTime (fun inst : MinMaxInstance => inst.numAgents)
      encMinMax encNat := by fun_prop
  have hd_b : ComputableInPolyTime (fun inst : MinMaxInstance => inst.threshold)
      encMinMax encNat := by fun_prop
  have hcol := computableInPolyTime_twoColorIncomp.comp hG
  have hdag := computableInPolyTime_isDAGBool.comp hG
  have hprop := computableInPolyTime_isProperTwoColoringIncompBool.comp (hG.prod hcol)
  have hcond := binary_lt' hn_b hk_b
  have hgt := binary_le' hn_b hd_b
  have hword := computableInPolyTime_hatThresholdWord.comp ((hG.prod hcol).prod hd_b)
  have hM := BipartitePerfectMatching.computableInPolyTime_maximumMatching.comp (hword.prod hn_u)
  have hcard := unary_to_binary.comp (computableInPolyTime_matchingCard.comp (hn_u.prod hM))
  have hle := binary_le' hk_b hcard
  exact bool_and' (bool_and' hdag hprop) (hcond.ite hgt hle)

/-- **Theorem 6 (`th:width-two-MINMAX-MINSUM`)**: `CG Min-Max Dissatisfaction` is solvable in
polynomial time for any number `k` of agents when the preference graph has width at most 2. -/
theorem minMaxWidthTwo_mem_P : MinMaxWidthTwo ∈ P encMinMax :=
  ⟨widthTwoDecider, computableInPolyTime_widthTwoDecider,
    fun inst => (widthTwoDecider_eq_true_iff inst).symm⟩

end Papers.arxiv_2312_01804
