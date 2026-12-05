module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vijay K. Garg, Robert P. Streit, "Parallel
   Algorithms for Equilevel Predicates", arXiv:2311.06206, https://arxiv.org/abs/2311.06206.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Boolean.Basic
public import Cslib.Computability.Circuit.Composition
public import CslibFrontier.Computability.Circuit.Boolean.DepthClasses
public import CslibFrontier.Computability.Circuit.CompositionDepth
public import CslibFrontier.Computability.Circuit.Pi
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2311_06206.Advancement
public import Papers.arxiv_2311_06206.IndepHelpfulNC
public import Papers.arxiv_2311_06206.Lattice
public import Papers.arxiv_2311_06206.NCCircuits

import Mathlib.Data.Nat.Log

/-!
# Section 7 (Part 1): `NC` Advancement, Antimonotone Advancement, and `Parallel-MST`

This module formalizes the first half of Section 7 (*Solitary Predicates with `NC` Advancement
Properties*) of Vijay K. Garg and Robert P. Streit, *Parallel Algorithms for Equilevel Predicates*
(`arXiv:2311.06206`, `main.tex:964-1050`):

* **Literal vs. Repaired Antimonotone Advancement (`main.tex:980-1003`)**:
  - `IsLiteralAntimonotone`: the literal formula of Definition 8 (`main.tex:980-990`).
  - `not_isLiteralAntimonotone_of_solitary_two_lt_top` & `mst_not_isLiteralAntimonotone`: proves
    that the literal formula fails on off-path states `H ≰ T*` for every solitary predicate whose
    unique solution `T*` has at least two non-maximal coordinates, including the paper's own
    unique-weight MST example on a 5-edge diamond graph on `Fin 4`.
  - `IsAntimonotone` & `IsAntimonotoneOracle`: the repaired antimonotone advancement property
    (restricting `H` to extensible states `∃ K ≥ H, B K`), satisfied by both semantic
    `IsForbidden` and computable sound oracles such as `mstOracle`.
* **Theorem 9 (`thm:antimono`, `main.tex:1008-1021`)**:
  - `solitaryDetect_antimonotone_correct`: proves Algorithm 3 (`solitaryDetect`) accurately detects
    `B` within `P.maxChainLen` parallel rounds for any `IsAntimonotoneOracle`.
  - `NCAdvancementFamily.language_mem_NC` & `NCAntimonotoneFamily.language_mem_NC`: proves genuine
    `Cslib.Circuits.Boolean.NC` circuit membership when `P.maxChainLen = O((log n)^k)` and each
    parallel advancement check is in `NC^j` (reusing `mem_NC_of_polylog_rounds`).
* **Algorithm 5 (`Parallel-MST`, `fig:alg-kruskal-llp`, `main.tex:1026-1050`)**:
  - `mem_mst_iff_noLighterPath`: cycle/cut characterization of the unique minimum spanning tree
    under injective edge weights (`e ∈ T* ↔ no lighter path between endpoints of e`).
  - `mstOracle`, `mstFullOracle_isAntimonotoneOracle`, and `parallelMST_correct`: proves Algorithm
    5 finds the unique MST in **1 parallel round** on the height-1 Boolean lattice `boolLattice m`.
  - `parallelMSTCircuit` (`eval_parallelMSTCircuit`, `size_parallelMSTCircuit_le`,
    `depth_parallelMSTCircuit_le`): explicit `NC 2` De Morgan Boolean circuit computing the exact
    `Parallel-MST` indicator vector from sorted edge adjacency matrices.
-/

public section

namespace Papers.arxiv_2311_06206

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

/-! ## Definition 8: Literal vs. Repaired Antimonotone Advancement (`main.tex:980-1003`) -/

/-- **Literal Antimonotone Advancement Property (`main.tex:980-990`)**: once index `i` is not
semantically forbidden in `G`, it stays not forbidden in every `H ≥ G` with `H[i] = G[i]`. -/
@[expose] def IsLiteralAntimonotone {n : ℕ} (P : ChainPoset n) (B : P.Ideal → Prop) : Prop :=
  ∀ (i : Fin n) (G : P.Ideal), ¬ IsForbidden P B i G →
    ∀ H : P.Ideal, G ≤ H → P.coord H i = P.coord G i → ¬ IsForbidden P B i H

/-- **Case-1 Source Discrepancy Witness (`main.tex:980-1003`)**: if `B` is a solitary predicate
whose unique solution `T` leaves at least two distinct chains `i ≠ j` strictly below their maximum
chain lengths, then `IsLiteralAntimonotone P B` is **false** (evaluated at `G = T` and
`H = P.advance T j hj`, which has `H ≰ T` and therefore makes `IsForbidden P B i H` vacuously
true). -/
theorem not_isLiteralAntimonotone_of_solitary_two_lt_top {n : ℕ} {P : ChainPoset n}
    {B : P.Ideal → Prop} {T : P.Ideal} (hsol : IsSolitary P B) (hBT : B T)
    {i j : Fin n} (hj : P.coord T j < P.chainLen j)
    (hno_causal : P.coord (P.advance T j hj) i = P.coord T i) :
    ¬ IsLiteralAntimonotone P B := by
  intro hlit
  have hnotForb_T : ¬ IsForbidden P B i T := fun hforb => hforb T le_rfl rfl hBT
  let H : P.Ideal := P.advance T j hj
  have hTH : T ≤ H := (P.lt_advance T j hj).le
  have hnotForb_H : ¬ IsForbidden P B i H := hlit i T hnotForb_T H hTH hno_causal
  apply hnotForb_H
  intro K hHK _ hBK
  have hKT : K = T := hsol K T hBK hBT
  rw [hKT] at hHK
  exact not_lt_of_ge hHK (P.lt_advance T j hj)

/-- On any product-of-chains poset (such as `boolLattice m`), advancing chain `j ≠ i` never alters
coordinate `i`. -/
theorem coord_productChains_advance_ne {n : ℕ} (len : Fin n → ℕ)
    (G : (ChainPoset.productChains len).Ideal)
    {i j : Fin n} (hij : i ≠ j) (hj : (ChainPoset.productChains len).coord G j <
      (ChainPoset.productChains len).chainLen j) :
    (ChainPoset.productChains len).coord ((ChainPoset.productChains len).advance G j hj) i =
      (ChainPoset.productChains len).coord G i := by
  classical
  let P := ChainPoset.productChains len
  rw [P.coord_eq_card_filter, P.coord_eq_card_filter]
  congr 1
  ext x
  simp only [Finset.mem_filter, P.mem_toFinset]
  constructor
  · rintro ⟨hxadv, hxi⟩
    refine ⟨?_, hxi⟩
    have hxmem : x ∈ G ∨ x ≤ P.nextElem G j hj := (P.mem_advance_iff hj).1 hxadv
    rcases hxmem with hxG | hxle
    · exact hxG
    · exfalso
      have hchain_eq : x.1 = (P.nextElem G j hj).1 := hxle.1
      have hnext_chain : P.chain (P.nextElem G j hj) = j := P.nextElem_chain hj
      exact hij (hxi.symm.trans (hchain_eq.trans hnext_chain))
  · rintro ⟨hxG, hxi⟩
    exact ⟨(P.lt_advance G j hj).le hxG, hxi⟩

/-- Concrete 5-edge diamond graph on `Fin 4` with strictly increasing unique weights `1..5`
(`e₀ = {0,1}`, `e₁ = {1,2}`, `e₂ = {2,3}`, `e₃ = {0,2}`, `e₄ = {1,3}`). -/
@[expose] def diamondEdge : Fin 5 → Sym2 (Fin 4)
  | 0 => s(0, 1)
  | 1 => s(1, 2)
  | 2 => s(2, 3)
  | 3 => s(0, 2)
  | 4 => s(1, 3)

/-- Unique edge weights `1, 2, 3, 4, 5` for the 5-edge diamond graph. -/
@[expose] def diamondWeight : Fin 5 → ℕ := fun e => e.val + 1

/-- **Concrete MST Counterexample to Literal Antimonotone Advancement (`main.tex:980-1003`)**:
the unique-weight minimum spanning tree predicate `minSpanningTreePred diamondEdge diamondWeight`
on the 5-edge diamond graph on `Fin 4` is solitary and detectable, yet violates
`IsLiteralAntimonotone` on the off-path state adding non-MST edge `e₄ = {1,3}` to the unique MST
`{e₀, e₁, e₂}`. -/
theorem mst_not_isLiteralAntimonotone :
    IsSolitary (ChainPoset.boolLattice 5) (minSpanningTreePred diamondEdge diamondWeight) ∧
    Detectable (ChainPoset.boolLattice 5) (minSpanningTreePred diamondEdge diamondWeight) ∧
    ¬ IsLiteralAntimonotone (ChainPoset.boolLattice 5)
        (minSpanningTreePred diamondEdge diamondWeight) := by
  classical
  have hnotDiag : ∀ e : Fin 5, ¬ (diamondEdge e).IsDiag := by
    intro e; fin_cases e <;> decide
  have hinj_edge : Function.Injective diamondEdge := by
    intro a b h; fin_cases a <;> fin_cases b <;> simp_all [diamondEdge]
  have hinj_wt : Function.Injective diamondWeight := by
    intro a b h; exact Fin.ext (by unfold diamondWeight at h; omega)
  have hconn : (edgeSubgraph diamondEdge Finset.univ).Connected := by
    have hadj01 : (edgeSubgraph diamondEdge Finset.univ).Adj 0 1 := by
      rw [edgeSubgraph_adj]
      exact ⟨⟨0, Finset.mem_univ _, rfl⟩, by decide⟩
    have hadj12 : (edgeSubgraph diamondEdge Finset.univ).Adj 1 2 := by
      rw [edgeSubgraph_adj]
      exact ⟨⟨1, Finset.mem_univ _, rfl⟩, by decide⟩
    have hadj23 : (edgeSubgraph diamondEdge Finset.univ).Adj 2 3 := by
      rw [edgeSubgraph_adj]
      exact ⟨⟨2, Finset.mem_univ _, rfl⟩, by decide⟩
    refine ⟨fun u v => ?_⟩
    have h0 : ∀ w : Fin 4, (edgeSubgraph diamondEdge Finset.univ).Reachable 0 w := by
      intro w
      fin_cases w
      · exact SimpleGraph.Reachable.refl 0
      · exact hadj01.reachable
      · exact hadj01.reachable.trans hadj12.reachable
      · exact (hadj01.reachable.trans hadj12.reachable).trans hadj23.reachable
    exact (h0 u).symm.trans (h0 v)
  have hsol : IsSolitary (ChainPoset.boolLattice 5)
      (minSpanningTreePred diamondEdge diamondWeight) :=
    isSolitary_minSpanningTree_of_injective_weight diamondEdge diamondWeight
      hnotDiag hinj_edge hinj_wt
  obtain ⟨T, hBT⟩ := exists_mst_of_connected diamondEdge diamondWeight hconn
  refine ⟨hsol, ⟨T, hBT⟩, ?_⟩
  -- The MST has exactly `|V| - 1 = 3` edges out of `5`, so at least `2` edges lie outside `T`.
  set S := ChainPoset.boolLatticeEquivFinset 5 T
  have hScard : S.card = 3 := by
    have htree := (spanningTreePred_iff diamondEdge T).1 hBT.1
    have hEcard := (SimpleGraph.isTree_iff_connected_and_card.1 htree).2
    have hEfin : Nat.card (edgeSubgraph diamondEdge S).edgeSet =
        (edgeSubgraph diamondEdge S).edgeFinset.card := by
      rw [← SimpleGraph.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    have hcard_eq : (edgeSubgraph diamondEdge S).edgeFinset.card = S.card := by
      rw [edgeSubgraph_edgeFinset diamondEdge hnotDiag S,
        Finset.card_image_of_injective _ hinj_edge]
    have hV4 : Nat.card (Fin 4) = 4 := by simp
    change Nat.card (edgeSubgraph diamondEdge S).edgeSet + 1 = Nat.card (Fin 4) at hEcard
    omega
  have hcompl_card : (Finset.univ \ S).card = 2 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.2 (Finset.subset_univ S), Finset.card_univ,
      Fintype.card_fin, hScard]
  obtain ⟨i, hi_mem, j, hj_mem, hij⟩ :=
    Finset.one_lt_card.1 (by omega : 1 < (Finset.univ \ S).card)
  have hj_notS : j ∉ S := (Finset.mem_sdiff.1 hj_mem).2
  have _ := hi_mem
  have hlt_of_notS : ∀ e : Fin 5, e ∉ S →
      (ChainPoset.boolLattice 5).coord T e < (ChainPoset.boolLattice 5).chainLen e := by
    intro e he
    have hne1 : (ChainPoset.boolLattice 5).coord T e ≠ 1 :=
      fun h => he ((ChainPoset.mem_boolLatticeEquivFinset_iff).2 h)
    have hle := (ChainPoset.boolLattice 5).coord_le_chainLen T e
    have hlen : (ChainPoset.boolLattice 5).chainLen e = 1 := ChainPoset.productChains_chainLen _ e
    omega
  exact not_isLiteralAntimonotone_of_solitary_two_lt_top hsol hBT
    (hlt_of_notS j hj_notS)
    (coord_productChains_advance_ne (fun _ => 1) T hij (hlt_of_notS j hj_notS))

/-- **Repaired Antimonotone Advancement Property (Definition 8, `main.tex:980-990`)**:
once index `i` is not forbidden in `G`, it remains not forbidden in every *extensible* state
`H ≥ G` (`∃ K ≥ H, B K`) with `H[i] = G[i]`. -/
@[expose] def IsAntimonotone {n : ℕ} (P : ChainPoset n) (B : P.Ideal → Prop) : Prop :=
  ∀ (i : Fin n) (G H : P.Ideal), ¬ IsForbidden P B i G → G ≤ H → P.coord H i = P.coord G i →
    (∃ K : P.Ideal, H ≤ K ∧ B K) → ¬ IsForbidden P B i H

/-- **Antimonotone Forbiddenness Oracle**: a predicate `F G i` identifying forbidden indices at
state `G` that is:
1. complete on unsatisfying states (`¬ B G → ∃ i, F G i`),
2. sound (`F G i → IsForbidden P B i G`),
3. causally closed under single-step advancement (`x ≤ nextElem G j → x ∉ G → F G j → F G i`),
   which holds automatically for semantic `IsForbidden` and on any `productChains` poset, and
4. antimonotone on extensible states (`¬ F G i → G ≤ H → H[i] = G[i] → (∃ K ≥ H, B K) → ¬ F H i`).
-/
structure IsAntimonotoneOracle {n : ℕ} (P : ChainPoset n) (B : P.Ideal → Prop)
    (F : P.Ideal → Fin n → Prop) : Prop where
  /-- Every unsatisfying ideal has at least one flagged index. -/
  progress : ∀ G : P.Ideal, ¬ B G → ∃ i : Fin n, F G i
  /-- Every flagged index is semantically forbidden. -/
  sound : ∀ (G : P.Ideal) (i : Fin n), F G i → IsForbidden P B i G
  /-- Causal closure: if advancing flagged chain `j` pulls in an element on chain `i`, then `i`
  is also flagged. -/
  causalClosed : ∀ (G : P.Ideal) (i j : Fin n) (hj : P.coord G j < P.chainLen j) (x : P.Elem),
    F G j → P.chain x = i → x ∉ G → x ≤ P.nextElem G j hj → F G i
  /-- Antimonotonicity on extensible states. -/
  antimonotone : ∀ (i : Fin n) (G H : P.Ideal), ¬ F G i → G ≤ H → P.coord H i = P.coord G i →
    (∃ K : P.Ideal, H ≤ K ∧ B K) → ¬ F H i

/-- Any lattice-linear predicate with repaired `IsAntimonotone P B` satisfies
`IsAntimonotoneOracle` with its exact semantic `IsForbidden` predicate (`main.tex:980-1021`). -/
theorem IsAntimonotone.isAntimonotoneOracle {n : ℕ} {P : ChainPoset n} {B : P.Ideal → Prop}
    (hll : ∀ G : P.Ideal, ¬ B G → ∃ i : Fin n, IsForbidden P B i G)
    (hanti : IsAntimonotone P B) :
    IsAntimonotoneOracle P B (fun G i => IsForbidden P B i G) where
  progress := hll
  sound _ _ h := h
  causalClosed _ _ _ hj _ hfj hchain hxG hxle :=
    hfj.of_le_nextElem hj hxG hchain hxle
  antimonotone := hanti

/-- On a `productChains` poset (including `boolLattice` and `gridLattice`), causal closure is
automatic because incomparable chains have no cross-chain order edges. -/
theorem isAntimonotoneOracle_productChains {n : ℕ} (len : Fin n → ℕ)
    (B : (ChainPoset.productChains len).Ideal → Prop)
    (F : (ChainPoset.productChains len).Ideal → Fin n → Prop)
    (hprog : ∀ G, ¬ B G → ∃ i, F G i)
    (hsound : ∀ G i, F G i → IsForbidden (ChainPoset.productChains len) B i G)
    (hanti : ∀ i G H, ¬ F G i → G ≤ H →
      (ChainPoset.productChains len).coord H i = (ChainPoset.productChains len).coord G i →
      (∃ K, H ≤ K ∧ B K) → ¬ F H i) :
    IsAntimonotoneOracle (ChainPoset.productChains len) B F where
  progress := hprog
  sound := hsound
  causalClosed G i j hj x hfj hchain _ hxle := by
    have hnext : (ChainPoset.productChains len).chain
        ((ChainPoset.productChains len).nextElem G j hj) = j :=
      (ChainPoset.productChains len).nextElem_chain hj
    have hij : i = j := hchain.symm.trans (hxle.1.trans hnext)
    exact hij ▸ hfj
  antimonotone := hanti

/-- Every `IsAntimonotoneOracle` induces a valid `HasEfficientAdvancement` operator
`A G = {i | F G i}`. -/
theorem IsAntimonotoneOracle.hasEfficientAdvancement {n : ℕ} {P : ChainPoset n}
    {B : P.Ideal → Prop} {F : P.Ideal → Fin n → Prop} (h : IsAntimonotoneOracle P B F)
    [∀ G, DecidablePred (F G)] :
    HasEfficientAdvancement P B (fun G => Finset.univ.filter (F G)) := by
  intro G hnotB
  obtain ⟨i, hi⟩ := h.progress G hnotB
  refine ⟨⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩, fun j hj => ?_⟩
  exact h.sound G j (Finset.mem_filter.1 hj).2

/-- If `i` is not flagged by an `IsAntimonotoneOracle` at `G`, advancing a subset of flagged
indices leaves `P.coord · i` unchanged. -/
theorem IsAntimonotoneOracle.coord_advanceSet_eq_of_not {n : ℕ} {P : ChainPoset n}
    {B : P.Ideal → Prop} {F : P.Ideal → Fin n → Prop} (h : IsAntimonotoneOracle P B F)
    {G : P.Ideal} {J : Finset (Fin n)} (hJ : ∀ j ∈ J, P.coord G j < P.chainLen j)
    (hforb : ∀ j ∈ J, F G j) {i : Fin n} (hnot : ¬ F G i) :
    P.coord (P.advanceSet G J hJ) i = P.coord G i := by
  classical
  rw [P.coord_eq_card_filter, P.coord_eq_card_filter]
  congr 1
  ext x
  simp only [Finset.mem_filter, P.mem_toFinset]
  constructor
  · rintro ⟨hxadv, hxi⟩
    refine ⟨?_, hxi⟩
    have hxmem : x ∈ G ∨ ∃ j, ∃ hj : j ∈ J, x ≤ P.nextElem G j (hJ j hj) :=
      (P.mem_advanceSet_iff hJ).1 hxadv
    rcases hxmem with hxG | ⟨j, hj, hxle⟩
    · exact hxG
    · by_contra hxnotG
      exact hnot (h.causalClosed G i j (hJ j hj) x (hforb j hj) hxi hxnotG hxle)
  · rintro ⟨hxG, hxi⟩
    exact ⟨(P.le_advanceSet G J hJ) hxG, hxi⟩

/-! ## Theorem 9 (`thm:antimono`): `maxChainLen` Rounds and `NC` (`main.tex:1008-1021`) -/

/-- **Round-Count Invariant for Antimonotone Advancement (`main.tex:1015-1020`)**:
when `B` is detectable (`B K`), after `r` rounds of Algorithm 3 (`solitaryStep`), every state is
`some G` with `G ≤ K`, and if `¬ B G`, then every flagged index `i` (`F G i`) has advanced in
all `r` rounds (`r ≤ P.coord G i`). -/
theorem solitaryStep_antimonotone_inv {n : ℕ} {P : ChainPoset n} {B : P.Ideal → Prop}
    {F : P.Ideal → Fin n → Prop} [∀ G, DecidablePred (F G)]
    (h : IsAntimonotoneOracle P B F) {K : P.Ideal} (hBK : B K) (r : ℕ) :
    let A : P.Ideal → Finset (Fin n) := fun G => Finset.univ.filter (F G)
    let step : Option P.Ideal → Option P.Ideal := fun o => o.bind (solitaryStep P B A)
    ∃ G : P.Ideal, step^[r] (some ⊥) = some G ∧ G ≤ K ∧
      (B G ∨ ∀ i : Fin n, F G i → r ≤ P.coord G i) := by
  classical
  let A : P.Ideal → Finset (Fin n) := fun G => Finset.univ.filter (F G)
  let step : Option P.Ideal → Option P.Ideal := fun o => o.bind (solitaryStep P B A)
  change ∃ G : P.Ideal, step^[r] (some ⊥) = some G ∧ G ≤ K ∧
    (B G ∨ ∀ i : Fin n, F G i → r ≤ P.coord G i)
  induction r with
  | zero =>
    exact ⟨⊥, rfl, bot_le, Or.inr fun _ _ => Nat.zero_le _⟩
  | succ r ih =>
    obtain ⟨G, hstep_r, hGK, hinv⟩ := ih
    rw [Function.iterate_succ_apply', hstep_r]
    dsimp only [step, Option.bind_some]
    by_cases hBG : B G
    · exact ⟨G, solitaryStep_of_pred hBG, hGK, Or.inl hBG⟩
    · have hltK : ∀ i ∈ A G, P.coord G i < P.chainLen i := fun i hi => by
        have hforb_i : IsForbidden P B i G := h.sound G i (Finset.mem_filter.1 hi).2
        have hlt := hforb_i.coord_lt_of_le hGK hBK
        exact lt_of_lt_of_le hlt (P.coord_le_chainLen K i)
      let G' : P.Ideal := P.advanceSet G (A G) hltK
      have hsol_eq : solitaryStep P B A G = some G' :=
        solitaryStep_of_not_pred_of_lt hBG hltK
      have hG'K : G' ≤ K :=
        P.advanceSet_le_of_le_of_forall_lt hltK hGK fun j hj =>
          (h.sound G j (Finset.mem_filter.1 hj).2).coord_lt_of_le hGK hBK
      refine ⟨G', hsol_eq, hG'K, ?_⟩
      by_cases hBG' : B G'
      · exact Or.inl hBG'
      · right
        intro i hFi'
        have hFi : F G i := by
          by_contra hnotFi
          have hcoord_eq : P.coord G' i = P.coord G i :=
            h.coord_advanceSet_eq_of_not hltK (fun j hj => (Finset.mem_filter.1 hj).2) hnotFi
          exact h.antimonotone i G G' hnotFi (P.le_advanceSet G (A G) hltK) hcoord_eq
            ⟨K, hG'K, hBK⟩ hFi'
        have hr_le : r ≤ P.coord G i := hinv.resolve_left hBG i hFi
        have hiA : i ∈ A G := Finset.mem_filter.2 ⟨Finset.mem_univ _, hFi⟩
        have hlt_coord : P.coord G i < P.coord G' i := by
          have hnext_notG : P.nextElem G i (hltK i hiA) ∉ G := P.nextElem_not_mem (hltK i hiA)
          have hnext_G' : P.nextElem G i (hltK i hiA) ∈ G' :=
            (P.mem_advanceSet_iff hltK).2 (Or.inr ⟨i, hiA, le_rfl⟩)
          have hsub : (P.toFinset G).filter (fun x => P.chain x = i) ⊂
              (P.toFinset G').filter (fun x => P.chain x = i) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun x hx => ?_, fun heq => ?_⟩
            · simp only [Finset.mem_filter, P.mem_toFinset] at hx ⊢
              exact ⟨(P.le_advanceSet G (A G) hltK) hx.1, hx.2⟩
            · have hm : P.nextElem G i (hltK i hiA) ∈
                  (P.toFinset G').filter (fun x => P.chain x = i) := by
                simp [hnext_G', P.nextElem_chain]
              rw [← heq] at hm
              simp only [Finset.mem_filter, P.mem_toFinset] at hm
              exact hnext_notG hm.1
          rw [P.coord_eq_card_filter, P.coord_eq_card_filter]
          exact Finset.card_lt_card hsub
        omega

/-- **Combinatorial Theorem 9 (`thm:antimono`, `main.tex:1008-1021`)**: for any poset `P` and
antimonotone forbiddenness oracle `F`, Algorithm 3 (`solitaryDetect`) accurately detects `B` in
at most `P.maxChainLen` parallel rounds! -/
theorem solitaryDetect_antimonotone_correct {n : ℕ} {P : ChainPoset n} {B : P.Ideal → Prop}
    {F : P.Ideal → Fin n → Prop} [∀ G, DecidablePred (F G)]
    (h : IsAntimonotoneOracle P B F) :
    let A : P.Ideal → Finset (Fin n) := fun G => Finset.univ.filter (F G)
    (∀ r G, solitaryDetect P B A r = some G → B G) ∧
    (∀ r, P.maxChainLen ≤ r → ((solitaryDetect P B A r).isSome ↔ Detectable P B)) := by
  classical
  let A : P.Ideal → Finset (Fin n) := fun G => Finset.univ.filter (F G)
  have hsound : ∀ r G, solitaryDetect P B A r = some G → B G :=
    fun r G hEq => (solitaryDetect_eq_some_iff.1 hEq).2
  refine ⟨hsound, fun r hr => ?_⟩
  constructor
  · intro hsome
    obtain ⟨G, hG⟩ := Option.isSome_iff_exists.1 hsome
    exact ⟨G, hsound r G hG⟩
  · rintro ⟨K, hBK⟩
    obtain ⟨G, hstep_r, hGK, hinv⟩ := solitaryStep_antimonotone_inv h hBK r
    have hBG : B G := by
      rcases hinv with hBG | hall
      · exact hBG
      · by_contra hnotB
        obtain ⟨i, hFi⟩ := h.progress G hnotB
        have hr_le : r ≤ P.coord G i := hall i hFi
        have hlt_K : P.coord G i < P.coord K i :=
          (h.sound G i hFi).coord_lt_of_le hGK hBK
        have hle_max : P.coord K i ≤ P.maxChainLen :=
          (P.coord_le_chainLen K i).trans (P.chainLen_le_maxChainLen i)
        omega
    exact solitaryDetect_isSome_iff.2 ⟨G, hstep_r, hBG⟩

/-! ## `NC` Advancement & Theorem 9 Circuit Membership (`main.tex:966-973, 1008-1021`) -/

/-- **General `NC` Advancement Family (`main.tex:966-973`)**: a uniform family of predicate
detection problems equipped with `NC^j` circuits implementing Algorithm 3 (`solitaryStep`) that
terminate within `O((log n)^k)` parallel rounds. -/
structure NCAdvancementFamily where
  /-- Number of chains for input `x : Fin n → Bool`. -/
  numChains : ∀ {n : ℕ}, (Fin n → Bool) → ℕ
  /-- Chain-decomposed poset `P(x)` for input `x`. -/
  poset : ∀ {n : ℕ} (x : Fin n → Bool), ChainPoset (numChains x)
  /-- Predicate `B_x` on `L(x)`. -/
  pred : ∀ {n : ℕ} (x : Fin n → Bool), (poset x).Ideal → Prop
  /-- Forbidden-index advancement operator `A_x`. -/
  op : ∀ {n : ℕ} (x : Fin n → Bool), (poset x).Ideal → Finset (Fin (numChains x))
  /-- `op x` satisfies the efficient advancement property for `pred x`. -/
  hasAdvancement : ∀ {n : ℕ} (x : Fin n → Bool),
    HasEfficientAdvancement (poset x) (pred x) (op x)
  /-- Bit-width `w n` of the state register encoding `Option (poset x).Ideal`. -/
  stateWidth : ℕ → ℕ
  /-- Encoding of `Option (poset x).Ideal` into bitstrings of length `stateWidth n`. -/
  encodeState : ∀ {n : ℕ} (x : Fin n → Bool), Option (poset x).Ideal → (Fin (stateWidth n) → Bool)
  /-- Circuit initializing the state register to `encodeState x (some ⊥)`. -/
  initC : ∀ n, Circuit signature n (stateWidth n)
  /-- Circuit performing one parallel step of Algorithm 3 (`Option.bind · (solitaryStep ...)`). -/
  stepC : ∀ n, Circuit signature (n + stateWidth n) (stateWidth n)
  /-- Circuit deciding `∃ G, o = some G ∧ pred x G`. -/
  outC : ∀ n, Circuit signature (n + stateWidth n) 1
  /-- Depth exponent `j` of the `initC`/`stepC`/`outC` circuits (`O((log n)^j)`). -/
  stepDepthExp : ℕ
  /-- Depth exponent `k` of the parallel round count (`O((log n)^k)`). -/
  roundExp : ℕ
  /-- Number of parallel rounds executed at input length `n`. -/
  rounds : ℕ → ℕ
  /-- Polynomial size bound on `initC`. -/
  sInit : ℕ → ℕ
  /-- Polynomial size bound on `stepC`. -/
  sStep : ℕ → ℕ
  /-- Polynomial size bound on `outC`. -/
  sOut : ℕ → ℕ
  /-- `sInit` is polynomially bounded. -/
  hsInit : PolynomiallyBounded sInit
  /-- `sStep` is polynomially bounded. -/
  hsStep : PolynomiallyBounded sStep
  /-- `sOut` is polynomially bounded. -/
  hsOut : PolynomiallyBounded sOut
  /-- Constant factor for `initC` depth. -/
  dInit : ℕ
  /-- Constant factor for `stepC` depth. -/
  dStep : ℕ
  /-- Constant factor for `outC` depth. -/
  dOut : ℕ
  /-- Constant factor for `rounds`. -/
  cRounds : ℕ
  /-- `initC` size bound. -/
  hsizeInit : ∀ n, (initC n).size ≤ sInit n
  /-- `stepC` size bound. -/
  hsizeStep : ∀ n, (stepC n).size ≤ sStep n
  /-- `outC` size bound. -/
  hsizeOut : ∀ n, (outC n).size ≤ sOut n
  /-- `initC` polylog depth bound. -/
  hdepthInit : ∀ n, (initC n).depth ≤ dInit * (Nat.log 2 n + 1) ^ stepDepthExp
  /-- `stepC` polylog depth bound. -/
  hdepthStep : ∀ n, (stepC n).depth ≤ dStep * (Nat.log 2 n + 1) ^ stepDepthExp
  /-- `outC` polylog depth bound. -/
  hdepthOut : ∀ n, (outC n).depth ≤ dOut * (Nat.log 2 n + 1) ^ stepDepthExp
  /-- Polylog round count bound. -/
  hrounds : ∀ n, rounds n ≤ cRounds * (Nat.log 2 n + 1) ^ roundExp
  /-- `initC` computes `encodeState x (some ⊥)`. -/
  hinit_eval : ∀ {n : ℕ} (x : Fin n → Bool),
    (initC n).eval interpretation x = encodeState x (some ⊥)
  /-- `stepC` simulates one round of Algorithm 3 on encoded states. -/
  hstep_eval : ∀ {n : ℕ} (x : Fin n → Bool) (o : Option (poset x).Ideal),
    (stepC n).eval interpretation (Fin.append x (encodeState x o)) =
      encodeState x (o.bind (solitaryStep (poset x) (pred x) (op x)))
  /-- `outC` decides whether the encoded state is `some G` with `pred x G`. -/
  hout_eval : ∀ {n : ℕ} (x : Fin n → Bool) (o : Option (poset x).Ideal),
    (outC n).eval interpretation (Fin.append x (encodeState x o)) 0 = true ↔
      ∃ G : (poset x).Ideal, o = some G ∧ pred x G
  /-- Polylogarithmic termination guarantee (`main.tex:969-971`). -/
  hterm : ∀ {n : ℕ} (x : Fin n → Bool),
    (solitaryDetect (poset x) (pred x) (op x) (rounds n)).isSome ↔ Detectable (poset x) (pred x)

namespace NCAdvancementFamily

/-- The Boolean language decided by an `NCAdvancementFamily`. -/
@[expose] noncomputable def language (F : NCAdvancementFamily) : Language Bool :=
  Language.ofSlices fun n x =>
    by classical exact decide (Detectable (F.poset x) (F.pred x))

/-- **Section 7 Opening Proposition (`main.tex:966-973`)**: every predicate family with the `NC`
advancement property is decidable in `Cslib.Circuits.Boolean.NC`. -/
theorem language_mem_NC (F : NCAdvancementFamily) :
    F.language ∈ NC (F.stepDepthExp + F.roundExp) := by
  refine mem_NC_of_polylog_rounds F.stateWidth F.initC F.stepC F.outC F.rounds
    F.sInit F.sStep F.sOut F.hsInit F.hsStep F.hsOut
    F.dInit F.dStep F.dOut F.cRounds
    F.hsizeInit F.hsizeStep F.hsizeOut
    F.hdepthInit F.hdepthStep F.hdepthOut F.hrounds fun n x => ?_
  classical
  dsimp only
  let stepFn : (Fin (n + F.stateWidth n) → Bool) → (Fin (n + F.stateWidth n) → Bool) := fun y =>
    Fin.append (y ∘ Fin.castAdd (F.stateWidth n)) ((F.stepC n).eval interpretation y)
  let algStep : Option (F.poset x).Ideal → Option (F.poset x).Ideal :=
    fun o => o.bind (solitaryStep (F.poset x) (F.pred x) (F.op x))
  have hiter_eq : ∀ r : ℕ,
      stepFn^[r] (Fin.append x ((F.initC n).eval interpretation x)) =
        Fin.append x (F.encodeState x (algStep^[r] (some ⊥))) := by
    intro r
    induction r with
    | zero =>
      simp only [Function.iterate_zero, id_eq, F.hinit_eval]
    | succ r ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      dsimp only [stepFn]
      have hleft : (Fin.append x (F.encodeState x (algStep^[r] (some ⊥)))) ∘
          Fin.castAdd (F.stateWidth n) = x := by
        funext i; exact Fin.append_left _ _ i
      rw [hleft, F.hstep_eval]
  rw [hiter_eq]
  apply Bool.eq_iff_iff.2
  rw [F.hout_eval]
  have hslice : F.language.slice n x = true ↔ Detectable (F.poset x) (F.pred x) := by
    unfold language
    rw [Language.slice_ofSlices]
    simp
  rw [hslice, ← F.hterm x, solitaryDetect_isSome_iff]

end NCAdvancementFamily

/-- **Antimonotone `NC` Advancement Family (Theorem 9, `main.tex:1008-1021`)**: unlike the general
`NCAdvancementFamily`, this structure assumes **no** external termination hypothesis `hterm` —
termination in `O((log n)^k)` parallel rounds is derived directly from `IsAntimonotoneOracle` and
the polylogarithmic poset height bound `maxChainLen (poset x) ≤ heightBound n`! -/
structure NCAntimonotoneFamily where
  /-- Number of chains for input `x : Fin n → Bool`. -/
  numChains : ∀ {n : ℕ}, (Fin n → Bool) → ℕ
  /-- Chain-decomposed poset `P(x)` for input `x`. -/
  poset : ∀ {n : ℕ} (x : Fin n → Bool), ChainPoset (numChains x)
  /-- Predicate `B_x` on `L(x)`. -/
  pred : ∀ {n : ℕ} (x : Fin n → Bool), (poset x).Ideal → Prop
  /-- Antimonotone forbiddenness oracle `F_x`. -/
  oracle : ∀ {n : ℕ} (x : Fin n → Bool), (poset x).Ideal → Fin (numChains x) → Prop
  /-- Decidability of the oracle. -/
  decOracle : ∀ {n : ℕ} (x : Fin n → Bool) (G : (poset x).Ideal), DecidablePred (oracle x G)
  /-- `oracle x` satisfies `IsAntimonotoneOracle` for `pred x`. -/
  isAntimonotone : ∀ {n : ℕ} (x : Fin n → Bool),
    IsAntimonotoneOracle (poset x) (pred x) (oracle x)
  /-- Bit-width `w n` of the state register encoding `Option (poset x).Ideal`. -/
  stateWidth : ℕ → ℕ
  /-- Encoding of `Option (poset x).Ideal` into bitstrings of length `stateWidth n`. -/
  encodeState : ∀ {n : ℕ} (x : Fin n → Bool), Option (poset x).Ideal → (Fin (stateWidth n) → Bool)
  /-- Circuit initializing the state register to `encodeState x (some ⊥)`. -/
  initC : ∀ n, Circuit signature n (stateWidth n)
  /-- Circuit performing one parallel step of Algorithm 3 using `oracle x`. -/
  stepC : ∀ n, Circuit signature (n + stateWidth n) (stateWidth n)
  /-- Circuit deciding `∃ G, o = some G ∧ pred x G`. -/
  outC : ∀ n, Circuit signature (n + stateWidth n) 1
  /-- Depth exponent `j` of the `initC`/`stepC`/`outC` circuits (`O((log n)^j)`). -/
  stepDepthExp : ℕ
  /-- Height exponent `k`: `maxChainLen (poset x) ≤ heightBound n ≤ cHeight * (log₂ n + 1)^k`. -/
  heightExp : ℕ
  /-- Upper bound on `maxChainLen (poset x)` as a function of input length `n`. -/
  heightBound : ℕ → ℕ
  /-- Polynomial size bound on `initC`. -/
  sInit : ℕ → ℕ
  /-- Polynomial size bound on `stepC`. -/
  sStep : ℕ → ℕ
  /-- Polynomial size bound on `outC`. -/
  sOut : ℕ → ℕ
  /-- `sInit` is polynomially bounded. -/
  hsInit : PolynomiallyBounded sInit
  /-- `sStep` is polynomially bounded. -/
  hsStep : PolynomiallyBounded sStep
  /-- `sOut` is polynomially bounded. -/
  hsOut : PolynomiallyBounded sOut
  /-- Constant factor for `initC` depth. -/
  dInit : ℕ
  /-- Constant factor for `stepC` depth. -/
  dStep : ℕ
  /-- Constant factor for `outC` depth. -/
  dOut : ℕ
  /-- Constant factor for `heightBound`. -/
  cHeight : ℕ
  /-- `initC` size bound. -/
  hsizeInit : ∀ n, (initC n).size ≤ sInit n
  /-- `stepC` size bound. -/
  hsizeStep : ∀ n, (stepC n).size ≤ sStep n
  /-- `outC` size bound. -/
  hsizeOut : ∀ n, (outC n).size ≤ sOut n
  /-- `initC` polylog depth bound. -/
  hdepthInit : ∀ n, (initC n).depth ≤ dInit * (Nat.log 2 n + 1) ^ stepDepthExp
  /-- `stepC` polylog depth bound. -/
  hdepthStep : ∀ n, (stepC n).depth ≤ dStep * (Nat.log 2 n + 1) ^ stepDepthExp
  /-- `outC` polylog depth bound. -/
  hdepthOut : ∀ n, (outC n).depth ≤ dOut * (Nat.log 2 n + 1) ^ stepDepthExp
  /-- Polylogarithmic poset height bound (`main.tex:1012`). -/
  hheight : ∀ n, heightBound n ≤ cHeight * (Nat.log 2 n + 1) ^ heightExp
  /-- Every poset at input length `n` has chain height at most `heightBound n`. -/
  hmaxChainLen : ∀ {n : ℕ} (x : Fin n → Bool), (poset x).maxChainLen ≤ heightBound n
  /-- `initC` computes `encodeState x (some ⊥)`. -/
  hinit_eval : ∀ {n : ℕ} (x : Fin n → Bool),
    (initC n).eval interpretation x = encodeState x (some ⊥)
  /-- `stepC` simulates one round of Algorithm 3 with `Finset.univ.filter (oracle x G)`. -/
  hstep_eval : ∀ {n : ℕ} (x : Fin n → Bool) (o : Option (poset x).Ideal),
    (stepC n).eval interpretation (Fin.append x (encodeState x o)) =
      encodeState x (o.bind (solitaryStep (poset x) (pred x)
        (fun G => @Finset.filter _ (oracle x G) (decOracle x G) Finset.univ)))
  /-- `outC` decides whether the encoded state is `some G` with `pred x G`. -/
  hout_eval : ∀ {n : ℕ} (x : Fin n → Bool) (o : Option (poset x).Ideal),
    (outC n).eval interpretation (Fin.append x (encodeState x o)) 0 = true ↔
      ∃ G : (poset x).Ideal, o = some G ∧ pred x G

namespace NCAntimonotoneFamily

/-- The Boolean language decided by an `NCAntimonotoneFamily`. -/
@[expose] noncomputable def language (F : NCAntimonotoneFamily) : Language Bool :=
  Language.ofSlices fun n x =>
    by classical exact decide (Detectable (F.poset x) (F.pred x))

/-- Membership characterization for `NCAntimonotoneFamily.language`. -/
theorem mem_language_iff (F : NCAntimonotoneFamily) (w : List Bool) :
    w ∈ F.language ↔
      Detectable (F.poset fun i : Fin w.length => w[i]) (F.pred fun i : Fin w.length => w[i]) := by
  classical
  rw [language, Language.mem_ofSlices, decide_eq_true_eq]

/-- Convert an `NCAntimonotoneFamily` to an `NCAdvancementFamily` using
`solitaryDetect_antimonotone_correct` to supply `hterm` automatically. -/
def toNCAdvancementFamily (F : NCAntimonotoneFamily) : NCAdvancementFamily where
  numChains := F.numChains
  poset := F.poset
  pred := F.pred
  op := fun x G => @Finset.filter _ (F.oracle x G) (F.decOracle x G) Finset.univ
  hasAdvancement := fun x =>
    @IsAntimonotoneOracle.hasEfficientAdvancement _ _ _ _ (F.isAntimonotone x) (F.decOracle x)
  stateWidth := F.stateWidth
  encodeState := F.encodeState
  initC := F.initC
  stepC := F.stepC
  outC := F.outC
  stepDepthExp := F.stepDepthExp
  roundExp := F.heightExp
  rounds := F.heightBound
  sInit := F.sInit
  sStep := F.sStep
  sOut := F.sOut
  hsInit := F.hsInit
  hsStep := F.hsStep
  hsOut := F.hsOut
  dInit := F.dInit
  dStep := F.dStep
  dOut := F.dOut
  cRounds := F.cHeight
  hsizeInit := F.hsizeInit
  hsizeStep := F.hsizeStep
  hsizeOut := F.hsizeOut
  hdepthInit := F.hdepthInit
  hdepthStep := F.hdepthStep
  hdepthOut := F.hdepthOut
  hrounds := F.hheight
  hinit_eval := F.hinit_eval
  hstep_eval := F.hstep_eval
  hout_eval := F.hout_eval
  hterm := fun x =>
    (@solitaryDetect_antimonotone_correct _ _ _ _ (F.decOracle x) (F.isAntimonotone x)).2
      (F.heightBound _) (F.hmaxChainLen x)

/-- Converting an `NCAntimonotoneFamily` to `NCAdvancementFamily` preserves its decision
language. -/
theorem language_toNCAdvancementFamily (F : NCAntimonotoneFamily) :
    F.toNCAdvancementFamily.language = F.language := by
  rfl

/-- **Theorem 9 (`thm:antimono`, `main.tex:1008-1021`)**: any predicate with an `NC` antimonotone
advancement oracle on a poset of polylogarithmic height `O((log n)^k)` is decidable in
`Cslib.Circuits.Boolean.NC`. -/
theorem language_mem_NC (F : NCAntimonotoneFamily) :
    F.language ∈ NC (F.stepDepthExp + F.heightExp) :=
  F.toNCAdvancementFamily.language_mem_NC

end NCAntimonotoneFamily

/-! ## Algorithm 5 (`Parallel-MST`, `fig:alg-kruskal-llp`, `main.tex:1026-1050`) -/

section ParallelMST

variable {V : Type*} [Finite V] {m : ℕ} {W : Type*} [LinearOrder W]
  [AddCommMonoid W] [IsOrderedCancelAddMonoid W]
  (edge : Fin m → Sym2 V) (weight : Fin m → W)

/-- The set of edges strictly lighter than edge `e`. -/
@[expose] noncomputable def lighterEdges (e : Fin m) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun e' => weight e' < weight e

/-- **`Parallel-MST` forbiddenness test (`main.tex:1032, 1039-1040`)**: there is no path between
the endpoints of edge `e` using only strictly lighter edges. -/
@[expose] def noLighterPath (e : Fin m) : Prop :=
  ∀ u v : V, edge e = s(u, v) → ¬ (edgeSubgraph edge (lighterEdges weight e)).Reachable u v

omit [Finite V] in
private theorem exists_walk_cut_step {G : SimpleGraph V} {U : Set V} {a b : V}
    (p : G.Walk a b) (ha : a ∈ U) (hb : b ∉ U) :
    ∃ u v : V, G.Adj u v ∧ u ∈ U ∧ v ∉ U := by
  induction p with
  | nil => exact absurd ha hb
  | @cons x y z hxy q ih =>
    by_cases hy : y ∈ U
    · exact ih hy hb
    · exact ⟨x, y, hxy, ha, hy⟩

/-- **Cycle/Cut Characterization of the Unique MST (`main.tex:1039-1041`)**: in a finite graph with
injective edge weights, an edge `e` belongs to the unique minimum spanning tree `T` if and only if
there is no path between its endpoints using strictly lighter edges. -/
theorem mem_mst_iff_noLighterPath (hnotDiag : ∀ e, ¬ (edge e).IsDiag)
    (hinj_edge : Function.Injective edge) (hinj_wt : Function.Injective weight)
    {T : (ChainPoset.boolLattice m).Ideal} (hT : minSpanningTreePred edge weight T) (e : Fin m) :
    e ∈ ChainPoset.boolLatticeEquivFinset m T ↔ noLighterPath edge weight e := by
  classical
  let a : V := (edge e).out.1
  let b : V := (edge e).out.2
  have he_eq : edge e = s(a, b) := (Quot.out_eq (edge e)).symm
  have hab_ne : a ≠ b := fun heq => hnotDiag e (he_eq ▸ by simp [heq])
  constructor
  · intro heT u v huv hreach
    set S := ChainPoset.boolLatticeEquivFinset m T
    set H := edgeSubgraph edge S
    have huv_ne : u ≠ v := fun heq => hnotDiag e (huv ▸ by simp [heq])
    have huv_H : H.Adj u v := by
      change (edgeSubgraph edge S).Adj u v
      rw [edgeSubgraph_adj]
      exact ⟨⟨e, heT, huv⟩, huv_ne⟩
    have hbr : H.IsBridge s(u, v) :=
      SimpleGraph.isAcyclic_iff_forall_isBridge.1 hT.1.isAcyclic huv_H
    let U : Set V := {x | (H.deleteEdges {s(u, v)}).Reachable u x}
    have huU : u ∈ U := SimpleGraph.Reachable.refl u
    have hvU : v ∉ U := SimpleGraph.isBridge_iff.1 hbr
    obtain ⟨p⟩ := hreach
    obtain ⟨x, y, hxy_lt, hxU, hyU⟩ := exists_walk_cut_step p huU hvU
    rw [edgeSubgraph_adj] at hxy_lt
    obtain ⟨⟨f, hf_lt, hf_eq⟩, _⟩ := hxy_lt
    have hf_wt : weight f < weight e := by
      unfold lighterEdges at hf_lt
      exact (Finset.mem_filter.1 hf_lt).2
    let crossSet : Finset (Fin m) := Finset.univ.filter (CrossesCut edge U)
    have hf_cross : f ∈ crossSet :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨x, y, hf_eq, hxU, hyU⟩⟩
    obtain ⟨e₀, he₀_mem, he₀_min⟩ := Finset.exists_min_image crossSet weight ⟨f, hf_cross⟩
    have he₀_cross : CrossesCut edge U e₀ := (Finset.mem_filter.1 he₀_mem).2
    have hmin_all : ∀ e', CrossesCut edge U e' → weight e₀ ≤ weight e' :=
      fun e' he' => he₀_min e' (Finset.mem_filter.2 ⟨Finset.mem_univ _, he'⟩)
    have he₀_wt : weight e₀ < weight e := lt_of_le_of_lt (hmin_all f ⟨x, y, hf_eq, hxU, hyU⟩) hf_wt
    have he₀_ne_e : e₀ ≠ e := fun heq => (ne_of_lt he₀_wt) (congrArg weight heq)
    have he₀_S : e₀ ∈ S :=
      mem_mst_of_min_cut_edge edge weight hnotDiag hinj_edge hinj_wt he₀_cross hmin_all hT
    obtain ⟨p₁, p₂, he₀_eq, hp₁U, hp₂U⟩ := he₀_cross
    have hp_ne : p₁ ≠ p₂ := fun h => hp₂U (h ▸ hp₁U)
    have hp_H : H.Adj p₁ p₂ := by
      change (edgeSubgraph edge S).Adj p₁ p₂
      rw [edgeSubgraph_adj]
      exact ⟨⟨e₀, he₀_S, he₀_eq⟩, hp_ne⟩
    have hne_s : s(p₁, p₂) ≠ s(u, v) :=
      fun heq => he₀_ne_e (hinj_edge (he₀_eq.trans (heq.trans huv.symm)))
    have hp_del : (H.deleteEdges {s(u, v)}).Adj p₁ p₂ := by
      rw [SimpleGraph.deleteEdges_adj]
      exact ⟨hp_H, fun h => hne_s (Set.mem_singleton_iff.1 h)⟩
    exact hp₂U (hp₁U.trans hp_del.reachable)
  · intro hno
    let H_lt := edgeSubgraph edge (lighterEdges weight e)
    let U : Set V := {x | H_lt.Reachable a x}
    have haU : a ∈ U := SimpleGraph.Reachable.refl a
    have hbU : b ∉ U := hno a b he_eq
    have he_cross : CrossesCut edge U e := ⟨a, b, he_eq, haU, hbU⟩
    have hmin : ∀ e', CrossesCut edge U e' → weight e ≤ weight e' := by
      intro e' ⟨u, v, he'_eq, huU, hvU⟩
      by_contra hnotle
      have hlt : weight e' < weight e := lt_of_not_ge hnotle
      have huv_ne : u ≠ v := fun h => hvU (h ▸ huU)
      have he'_lt : e' ∈ lighterEdges weight e := by
        unfold lighterEdges
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩
      have huv_Hlt : H_lt.Adj u v := by
        change (edgeSubgraph edge (lighterEdges weight e)).Adj u v
        rw [edgeSubgraph_adj]
        exact ⟨⟨e', he'_lt, he'_eq⟩, huv_ne⟩
      exact hvU (huU.trans huv_Hlt.reachable)
    exact mem_mst_of_min_cut_edge edge weight hnotDiag hinj_edge hinj_wt he_cross hmin hT

/-- **Algorithm 5 (`Parallel-MST`) Forbiddenness Oracle (`main.tex:1038-1044`)**:
on extensible states `I ≤ T*`, edge `e` is forbidden iff `I[e] = 0` and there is no lighter path
between its endpoints; off-path (`¬ ∃ T, I ≤ T ∧ B T`), every index is vacuously forbidden. -/
@[expose] def mstOracle (I : (ChainPoset.boolLattice m).Ideal) (e : Fin m) : Prop :=
  (ChainPoset.boolLattice m).coord I e = 0 ∧ noLighterPath edge weight e

/-- Totalized antimonotone oracle extending `mstOracle` to off-path states so
`IsAntimonotoneOracle` holds globally on `boolLattice m` (for `0 < m`). -/
@[expose] def mstFullOracle (I : (ChainPoset.boolLattice m).Ideal) (e : Fin m) : Prop :=
  mstOracle edge weight I e ∨
    ¬ ∃ T : (ChainPoset.boolLattice m).Ideal, I ≤ T ∧ minSpanningTreePred edge weight T

/-- **`mstFullOracle` satisfies `IsAntimonotoneOracle` on `boolLattice m` (`main.tex:1038-1045`)**.
-/
theorem mstFullOracle_isAntimonotoneOracle (hm : 0 < m)
    (hnotDiag : ∀ e, ¬ (edge e).IsDiag)
    (hinj_edge : Function.Injective edge) (hinj_wt : Function.Injective weight) :
    IsAntimonotoneOracle (ChainPoset.boolLattice m) (minSpanningTreePred edge weight)
      (mstFullOracle edge weight) := by
  classical
  refine isAntimonotoneOracle_productChains (fun _ : Fin m => 1)
    (minSpanningTreePred edge weight) (mstFullOracle edge weight) ?_ ?_ ?_
  · intro I hnotB
    by_cases hext : ∃ T : (ChainPoset.boolLattice m).Ideal,
        I ≤ T ∧ minSpanningTreePred edge weight T
    · obtain ⟨T, hIT, hT⟩ := hext
      have hlt : I < T := lt_of_le_of_ne hIT fun heq => hnotB (heq ▸ hT)
      obtain ⟨_, e, hlt_e⟩ := (ChainPoset.boolLattice m).lt_iff_coord.1 hlt
      have hlen : (ChainPoset.boolLattice m).chainLen e = 1 :=
        ChainPoset.productChains_chainLen _ e
      have hT_le := (ChainPoset.boolLattice m).coord_le_chainLen T e
      have hI0 : (ChainPoset.boolLattice m).coord I e = 0 := by omega
      have hT1 : (ChainPoset.boolLattice m).coord T e = 1 := by omega
      have heT : e ∈ ChainPoset.boolLatticeEquivFinset m T :=
        (ChainPoset.mem_boolLatticeEquivFinset_iff).2 hT1
      have hno : noLighterPath edge weight e :=
        (mem_mst_iff_noLighterPath edge weight hnotDiag hinj_edge hinj_wt hT e).1 heT
      exact ⟨e, Or.inl ⟨hI0, hno⟩⟩
    · exact ⟨⟨0, hm⟩, Or.inr hext⟩
  · intro I e hforb H hIH hcoord hBH
    rcases hforb with ⟨hI0, hno⟩ | hnoext
    · have heH : e ∈ ChainPoset.boolLatticeEquivFinset m H :=
        (mem_mst_iff_noLighterPath edge weight hnotDiag hinj_edge hinj_wt hBH e).2 hno
      have hH1 : (ChainPoset.boolLattice m).coord H e = 1 :=
        (ChainPoset.mem_boolLatticeEquivFinset_iff).1 heH
      have hH0 : (ChainPoset.boolLattice m).coord H e = 0 := hcoord.trans hI0
      omega
    · exact hnoext ⟨H, hIH, hBH⟩
  · intro e I H hnotI _ hcoord ⟨K, hHK, hBK⟩ hH
    rcases hH with ⟨hH0, hno⟩ | hnoext
    · exact hnotI (Or.inl ⟨hcoord.symm.trans hH0, hno⟩)
    · exact hnoext ⟨K, hHK, hBK⟩

/-- **Algorithm 5 (`Parallel-MST`, `fig:alg-kruskal-llp`, `main.tex:1026-1035`)**:
in a single parallel step from `⊥`, select every edge `e` that has no path between its endpoints
using strictly lighter edges. -/
noncomputable def parallelMST : (ChainPoset.boolLattice m).Ideal := by
  classical
  exact (ChainPoset.boolLatticeEquivFinset m).symm
    (Finset.univ.filter (noLighterPath edge weight))

/-- **Correctness & 1-Round Optimality of Algorithm 5 (`Parallel-MST`, `main.tex:1026-1050`)**:
1. Whenever `edgeSubgraph edge Finset.univ` is connected and weights are unique, `parallelMST`
   produces the unique minimum spanning tree `T*`.
2. Moreover, `solitaryDetect` with `mstFullOracle` detects `minSpanningTreePred edge weight` in
   **1 parallel round** (`maxChainLen (boolLattice m) ≤ 1`), returning `some (parallelMST ...)` iff
   the graph is connected. -/
theorem parallelMST_correct (hm : 0 < m)
    (hnotDiag : ∀ e, ¬ (edge e).IsDiag)
    (hinj_edge : Function.Injective edge) (hinj_wt : Function.Injective weight) :
    (∀ T : (ChainPoset.boolLattice m).Ideal, minSpanningTreePred edge weight T →
      parallelMST edge weight = T) ∧
    ((edgeSubgraph edge Finset.univ).Connected →
      minSpanningTreePred edge weight (parallelMST edge weight)) ∧
    let A : (ChainPoset.boolLattice m).Ideal → Finset (Fin m) := by
      classical exact fun I => Finset.univ.filter (mstFullOracle edge weight I)
    ((solitaryDetect (ChainPoset.boolLattice m) (minSpanningTreePred edge weight) A 1).isSome ↔
      Detectable (ChainPoset.boolLattice m) (minSpanningTreePred edge weight)) := by
  classical
  have hEqT : ∀ T, minSpanningTreePred edge weight T → parallelMST edge weight = T := by
    intro T hT
    apply (ChainPoset.boolLatticeEquivFinset m).injective
    unfold parallelMST
    rw [OrderIso.apply_symm_apply]
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (mem_mst_iff_noLighterPath edge weight hnotDiag hinj_edge hinj_wt hT e).symm
  refine ⟨hEqT, fun hconn => ?_, ?_⟩
  · obtain ⟨T, hT⟩ := exists_mst_of_connected edge weight hconn
    rw [hEqT T hT]
    exact hT
  · have hmax : (ChainPoset.boolLattice m).maxChainLen ≤ 1 := by
      rw [ChainPoset.maxChainLen_le_iff]
      intro i
      have hlen : (ChainPoset.boolLattice m).chainLen i = 1 :=
        ChainPoset.productChains_chainLen _ i
      omega
    exact (solitaryDetect_antimonotone_correct
      (mstFullOracle_isAntimonotoneOracle edge weight hm hnotDiag hinj_edge hinj_wt)).2 1 hmax

end ParallelMST

/-! ## Explicit `NC 2` Boolean Circuit for Algorithm 5 (`Parallel-MST`, `main.tex:1026-1047`) -/

section ParallelMSTCircuit

/-- Flat index `(k, u, v) ↦ k * (n * n) + (u * n + v)` for a sequence of `m` Boolean `n × n`
edge adjacency matrices presented in increasing weight order. -/
@[expose] def edgeMatIdx {m n : ℕ} (k : Fin m) (u v : Fin n) : Fin (m * (n * n)) :=
  ⟨k.val * (n * n) + (matIdx u v).val, by
    calc k.val * (n * n) + (matIdx u v).val
        < k.val * (n * n) + (n * n) := Nat.add_lt_add_left (matIdx u v).isLt _
      _ = (k.val + 1) * (n * n) := by ring
      _ ≤ m * (n * n) := Nat.mul_le_mul_right (n * n) k.isLt⟩

/-- Prefix union circuit computing the `n × n` adjacency matrix of all edges strictly lighter than
index `k` (`⋁_{j < k} A_j`) in depth `O(log m)` and size `O(k * n^2)`. -/
def prefixAdjCircuit (m n : ℕ) (k : Fin m) : Circuit signature (m * (n * n)) (n * n) :=
  Circuit.pi fun idx =>
    let p := matUnidx idx
    orTree k.val fun j =>
      Circuit.wiring signature (fun _ : Fin 1 =>
        edgeMatIdx ⟨j.val, lt_trans j.isLt k.isLt⟩ p.1 p.2)

theorem eval_prefixAdjCircuit (m n : ℕ) (k : Fin m) (A : Fin (m * (n * n)) → Bool) (u v : Fin n) :
    (prefixAdjCircuit m n k).eval interpretation A (matIdx u v) = true ↔
      ∃ j : Fin m, j < k ∧ A (edgeMatIdx j u v) = true := by
  unfold prefixAdjCircuit
  rw [Circuit.eval_pi]
  dsimp only
  rw [matUnidx_matIdx, eval_orTree]
  constructor
  · rintro ⟨j, hj⟩
    rw [Circuit.wiring_computes] at hj
    exact ⟨⟨j.val, lt_trans j.isLt k.isLt⟩, j.isLt, hj⟩
  · rintro ⟨j, hjk, hjA⟩
    refine ⟨⟨j.val, hjk⟩, ?_⟩
    rw [Circuit.wiring_computes]
    exact hjA

theorem size_prefixAdjCircuit_le (m n : ℕ) (k : Fin m) :
    (prefixAdjCircuit m n k).size ≤ n * n * (2 * (2 * m + 1)) := by
  unfold prefixAdjCircuit
  rw [Circuit.size_pi]
  have hcell : ∀ idx : Fin (n * n),
      (orTree k.val fun j : Fin k.val =>
        Circuit.wiring signature (fun _ : Fin 1 =>
          edgeMatIdx ⟨j.val, lt_trans j.isLt k.isLt⟩ (matUnidx idx).1 (matUnidx idx).2)).size ≤
        2 * (2 * m + 1) := by
    intro idx
    have h1 := size_orTree_le k.val (S := 0) (fun j : Fin k.val =>
      Circuit.wiring signature (fun _ : Fin 1 =>
        edgeMatIdx ⟨j.val, lt_trans j.isLt k.isLt⟩ (matUnidx idx).1 (matUnidx idx).2))
      (fun _ => by simp [Circuit.wiring])
    have hk : k.val ≤ m := k.isLt.le
    nlinarith
  calc ∑ idx : Fin (n * n), _ ≤ ∑ _idx : Fin (n * n), (2 * (2 * m + 1)) :=
        Finset.sum_le_sum fun idx _ => hcell idx
    _ = n * n * (2 * (2 * m + 1)) := by simp

theorem depth_prefixAdjCircuit_le (m n : ℕ) (k : Fin m) :
    (prefixAdjCircuit m n k).depth ≤ 1 + Nat.clog 2 m := by
  unfold prefixAdjCircuit
  refine Circuit.depth_pi_le _ fun idx => ?_
  dsimp only
  have h1 := depth_orTree_le k.val (D := 0) (fun j : Fin k.val =>
    Circuit.wiring signature (fun _ : Fin 1 =>
      edgeMatIdx ⟨j.val, lt_trans j.isLt k.isLt⟩ (matUnidx idx).1 (matUnidx idx).2))
    (fun _ => by rw [depth_wiring_eq_zero])
  have hclog : Nat.clog 2 k.val ≤ Nat.clog 2 m := Nat.clog_mono_right 2 k.isLt.le
  simp only [Nat.zero_max] at h1
  omega

/-- **Explicit `NC 2` De Morgan Boolean Circuit for Algorithm 5 (`Parallel-MST`)**
(`main.tex:1026-1047`): given `m` edge adjacency matrices `A_0, ..., A_{m-1}` in increasing weight
order on `n` vertices, outputs in parallel `G[k] = 1` iff edge `k` connects some pair `(u, v)` not
connected in `⋁_{j < k} A_j` (depth `O((log n)² + log m)`, size `O(m · (n³ log n + m n²))`). -/
def parallelMSTCircuit (m n : ℕ) : Circuit signature (m * (n * n)) m :=
  Circuit.pi fun k =>
    let reachC : Circuit signature (m * (n * n)) (n * n) :=
      (boolMatReflTransClosureCircuit n).comp (prefixAdjCircuit m n k)
    let bothC : Circuit signature (m * (n * n)) (m * (n * n) + n * n) :=
      (Circuit.wiring signature id).append reachC
    let checkPair : Fin (n * n) → Circuit signature (m * (n * n) + n * n) 1 := fun idx =>
      let p := matUnidx idx
      let aWire : Circuit signature (m * (n * n) + n * n) 1 :=
        Circuit.wiring signature (fun _ : Fin 1 => Fin.castAdd (n * n) (edgeMatIdx k p.1 p.2))
      let notReach : Circuit signature (m * (n * n) + n * n) 1 :=
        Circuit.oneGate (σ := signature) .not (fun _ : Fin 1 => Fin.natAdd (m * (n * n)) idx)
      (Circuit.oneGate (σ := signature) .and id).comp (aWire.append notReach)
    (orTree (n * n) checkPair).comp bothC

/-- Exact functional correctness of `parallelMSTCircuit`: bit `k` is `true` iff some edge `(u, v)`
in `A_k` has no path between `u` and `v` in the strictly lighter edges `A_0, ..., A_{k-1}`. -/
theorem eval_parallelMSTCircuit (m n : ℕ) (A : Fin (m * (n * n)) → Bool) (k : Fin m) :
    (parallelMSTCircuit m n).eval interpretation A k = true ↔
      ∃ u v : Fin n, A (edgeMatIdx k u v) = true ∧
        ¬ Relation.ReflTransGen
            (fun a b : Fin n => ∃ j : Fin m, j < k ∧ A (edgeMatIdx j a b) = true) u v := by
  unfold parallelMSTCircuit
  rw [Circuit.eval_pi]
  dsimp only
  rw [Circuit.eval_comp, eval_orTree]
  set reachVec := ((boolMatReflTransClosureCircuit n).comp (prefixAdjCircuit m n k)).eval
    interpretation A
  have hboth : ((Circuit.wiring signature id).append
      ((boolMatReflTransClosureCircuit n).comp (prefixAdjCircuit m n k))).eval interpretation A =
      Fin.append A reachVec := by
    rw [Circuit.eval_append, Circuit.wiring_computes]
    rfl
  rw [hboth]
  have hreach_iff : ∀ u v : Fin n, reachVec (matIdx u v) = true ↔
      Relation.ReflTransGen
        (fun a b : Fin n => ∃ j : Fin m, j < k ∧ A (edgeMatIdx j a b) = true) u v := by
    intro u v
    dsimp only [reachVec]
    rw [Circuit.eval_comp, eval_boolMatReflTransClosureCircuit]
    simp only [eval_prefixAdjCircuit]
  constructor
  · rintro ⟨idx, hidx⟩
    rw [Circuit.eval_comp, Circuit.eval_oneGate] at hidx
    change ((((Circuit.wiring signature _).append
        (Circuit.oneGate (σ := signature) .not _)).eval interpretation (Fin.append A reachVec) 0) &&
      (((Circuit.wiring signature _).append
        (Circuit.oneGate (σ := signature) .not _)).eval interpretation (Fin.append A reachVec) 1)) =
        true at hidx
    rw [Circuit.eval_append] at hidx
    have h0 : Fin.append ((Circuit.wiring signature
        (fun _ : Fin 1 => Fin.castAdd (n * n)
          (edgeMatIdx k (matUnidx idx).1 (matUnidx idx).2))).eval interpretation
        (Fin.append A reachVec))
        ((Circuit.oneGate (σ := signature) .not
          (fun _ : Fin 1 => Fin.natAdd (m * (n * n)) idx)).eval interpretation
        (Fin.append A reachVec)) (0 : Fin 2) =
        A (edgeMatIdx k (matUnidx idx).1 (matUnidx idx).2) :=
      (Fin.append_left _ _ (0 : Fin 1)).trans <| by
        rw [Circuit.wiring_computes]
        exact Fin.append_left A reachVec _
    have h1 : Fin.append ((Circuit.wiring signature
        (fun _ : Fin 1 => Fin.castAdd (n * n)
          (edgeMatIdx k (matUnidx idx).1 (matUnidx idx).2))).eval interpretation
        (Fin.append A reachVec))
        ((Circuit.oneGate (σ := signature) .not
          (fun _ : Fin 1 => Fin.natAdd (m * (n * n)) idx)).eval interpretation
        (Fin.append A reachVec)) (1 : Fin 2) = !(reachVec idx) :=
      (Fin.append_right _ _ (0 : Fin 1)).trans <| by
        rw [eval_oneGate_not, Fin.append_right]
    rw [h0, h1, Bool.and_eq_true, Bool.not_eq_true'] at hidx
    refine ⟨(matUnidx idx).1, (matUnidx idx).2, hidx.1, fun hr => ?_⟩
    have htrue := (hreach_iff (matUnidx idx).1 (matUnidx idx).2).2 hr
    rw [matIdx_matUnidx] at htrue
    rw [hidx.2] at htrue
    cases htrue
  · rintro ⟨u, v, huvA, hnoReach⟩
    refine ⟨matIdx u v, ?_⟩
    rw [Circuit.eval_comp, Circuit.eval_oneGate]
    change ((((Circuit.wiring signature _).append
        (Circuit.oneGate (σ := signature) .not _)).eval interpretation (Fin.append A reachVec) 0) &&
      (((Circuit.wiring signature _).append
        (Circuit.oneGate (σ := signature) .not _)).eval interpretation (Fin.append A reachVec) 1)) =
        true
    rw [Circuit.eval_append]
    have h0 : Fin.append ((Circuit.wiring signature
        (fun _ : Fin 1 => Fin.castAdd (n * n)
          (edgeMatIdx k (matUnidx (matIdx u v)).1 (matUnidx (matIdx u v)).2))).eval interpretation
        (Fin.append A reachVec))
        ((Circuit.oneGate (σ := signature) .not
          (fun _ : Fin 1 => Fin.natAdd (m * (n * n)) (matIdx u v))).eval interpretation
        (Fin.append A reachVec)) (0 : Fin 2) = A (edgeMatIdx k u v) :=
      (Fin.append_left _ _ (0 : Fin 1)).trans <| by
        rw [Circuit.wiring_computes, matUnidx_matIdx]
        exact Fin.append_left A reachVec _
    have h1 : Fin.append ((Circuit.wiring signature
        (fun _ : Fin 1 => Fin.castAdd (n * n)
          (edgeMatIdx k (matUnidx (matIdx u v)).1 (matUnidx (matIdx u v)).2))).eval interpretation
        (Fin.append A reachVec))
        ((Circuit.oneGate (σ := signature) .not
          (fun _ : Fin 1 => Fin.natAdd (m * (n * n)) (matIdx u v))).eval interpretation
        (Fin.append A reachVec)) (1 : Fin 2) = !(reachVec (matIdx u v)) :=
      (Fin.append_right _ _ (0 : Fin 1)).trans <| by
        rw [eval_oneGate_not, Fin.append_right]
    rw [h0, h1, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨huvA, ?_⟩
    cases hrv : reachVec (matIdx u v) with
    | false => rfl
    | true => exact absurd ((hreach_iff u v).1 hrv) hnoReach

/-- Polynomial size upper bound for `parallelMSTCircuit`. -/
theorem size_parallelMSTCircuit_le (m n : ℕ) :
    (parallelMSTCircuit m n).size ≤
      m * (n * n * (2 * (2 * m + 1)) +
        (n * n + Nat.clog 2 n * (n * n * (3 * (2 * n + 1) + 1))) +
        (2 * (n * n) + 1) * 4) := by
  unfold parallelMSTCircuit
  rw [Circuit.size_pi]
  have hcell : ∀ k : Fin m,
      ((orTree (n * n) fun idx =>
        (Circuit.oneGate (σ := signature) .and id).comp
          ((Circuit.wiring signature (fun _ : Fin 1 =>
              Fin.castAdd (n * n) (edgeMatIdx k (matUnidx idx).1 (matUnidx idx).2))).append
            (Circuit.oneGate (σ := signature) .not
              (fun _ : Fin 1 => Fin.natAdd (m * (n * n)) idx)))).comp
        ((Circuit.wiring signature id).append
          ((boolMatReflTransClosureCircuit n).comp (prefixAdjCircuit m n k)))).size ≤
        n * n * (2 * (2 * m + 1)) +
          (n * n + Nat.clog 2 n * (n * n * (3 * (2 * n + 1) + 1))) +
          (2 * (n * n) + 1) * 4 := by
    intro k
    rw [Circuit.size_comp, Circuit.size_append, Circuit.size_comp]
    have hw : (Circuit.wiring signature (id : Fin (m * (n * n)) → _)).size = 0 := rfl
    have hor : (orTree (n * n) fun idx =>
        (Circuit.oneGate (σ := signature) .and id).comp
          ((Circuit.wiring signature (fun _ : Fin 1 =>
              Fin.castAdd (n * n) (edgeMatIdx k (matUnidx idx).1 (matUnidx idx).2))).append
            (Circuit.oneGate (σ := signature) .not
              (fun _ : Fin 1 => Fin.natAdd (m * (n * n)) idx)))).size ≤
        (2 * (n * n) + 1) * (2 + 2) :=
      size_orTree_le (n * n) (S := 2) _ fun _ => by simp [Circuit.wiring]
    have hpre := size_prefixAdjCircuit_le m n k
    have htc := size_boolMatReflTransClosureCircuit_le n
    omega
  calc ∑ k : Fin m, _ ≤ ∑ _k : Fin m, _ := Finset.sum_le_sum fun k _ => hcell k
    _ = _ := by simp

/-- Polylogarithmic (`NC 2`) depth upper bound for `parallelMSTCircuit`:
`depth ≤ Nat.clog 2 (n * n) + Nat.clog 2 n * (Nat.clog 2 n + 2) + Nat.clog 2 m + 4`. -/
theorem depth_parallelMSTCircuit_le (m n : ℕ) :
    (parallelMSTCircuit m n).depth ≤
      Nat.clog 2 (n * n) + Nat.clog 2 n * (Nat.clog 2 n + 2) + Nat.clog 2 m + 4 := by
  unfold parallelMSTCircuit
  refine Circuit.depth_pi_le _ fun k => ?_
  have hor : (orTree (n * n) fun idx =>
      (Circuit.oneGate (σ := signature) .and id).comp
        ((Circuit.wiring signature (fun _ : Fin 1 =>
            Fin.castAdd (n * n) (edgeMatIdx k (matUnidx idx).1 (matUnidx idx).2))).append
          (Circuit.oneGate (σ := signature) .not
            (fun _ : Fin 1 => Fin.natAdd (m * (n * n)) idx)))).depth ≤
      2 + Nat.clog 2 (n * n) := by
    have hpair : ∀ idx : Fin (n * n),
        ((Circuit.oneGate (σ := signature) .and id).comp
          ((Circuit.wiring signature (fun _ : Fin 1 =>
              Fin.castAdd (n * n) (edgeMatIdx k (matUnidx idx).1 (matUnidx idx).2))).append
            (Circuit.oneGate (σ := signature) .not
              (fun _ : Fin 1 => Fin.natAdd (m * (n * n)) idx)))).depth ≤ 2 := by
      intro idx
      calc _ ≤ (Circuit.oneGate (σ := signature) .and id).depth +
              ((Circuit.wiring signature _).append
                (Circuit.oneGate (σ := signature) .not _)).depth := Circuit.depth_comp_le _ _
        _ ≤ 1 + max (Circuit.wiring signature _).depth
              (Circuit.oneGate (σ := signature) .not _).depth := by
            rw [Circuit.depth_oneGate]
            exact Nat.add_le_add_left (Circuit.depth_append_le _ _) 1
        _ ≤ 2 := by
            rw [depth_wiring_eq_zero, Circuit.depth_oneGate]
            omega
    have h1 := depth_orTree_le (n * n) (D := 2) _ hpair
    simpa using h1
  have hboth : ((Circuit.wiring signature id).append
      ((boolMatReflTransClosureCircuit n).comp (prefixAdjCircuit m n k))).depth ≤
      (Nat.clog 2 n * (Nat.clog 2 n + 2) + 1) + (1 + Nat.clog 2 m) := by
    calc _ ≤ max (Circuit.wiring signature id).depth
            ((boolMatReflTransClosureCircuit n).comp (prefixAdjCircuit m n k)).depth :=
          Circuit.depth_append_le _ _
      _ = ((boolMatReflTransClosureCircuit n).comp (prefixAdjCircuit m n k)).depth := by
          rw [depth_wiring_eq_zero, Nat.zero_max]
      _ ≤ (boolMatReflTransClosureCircuit n).depth + (prefixAdjCircuit m n k).depth :=
          Circuit.depth_comp_le _ _
      _ ≤ (Nat.clog 2 n * (Nat.clog 2 n + 2) + 1) + (1 + Nat.clog 2 m) :=
          Nat.add_le_add (depth_boolMatReflTransClosureCircuit_le n)
            (depth_prefixAdjCircuit_le m n k)
  calc _ ≤ _ + _ := Circuit.depth_comp_le _ _
    _ ≤ (2 + Nat.clog 2 (n * n)) + ((Nat.clog 2 n * (Nat.clog 2 n + 2) + 1) + (1 + Nat.clog 2 m)) :=
        Nat.add_le_add hor hboth
    _ = Nat.clog 2 (n * n) + Nat.clog 2 n * (Nat.clog 2 n + 2) + Nat.clog 2 m + 4 := by omega

end ParallelMSTCircuit

end Papers.arxiv_2311_06206
