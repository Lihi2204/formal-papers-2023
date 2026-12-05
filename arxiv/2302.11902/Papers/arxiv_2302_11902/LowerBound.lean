module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Dürr, Mathieu Mari, Ulrike
   Schmidt-Kraepelin, "On price-induced minmax matchings", arXiv:2302.11902,
   https://arxiv.org/abs/2302.11902. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_11902.Refinement
public import Papers.arxiv_2302_11902.UpperBound

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Lower Bound via Iterative Refinement (Section 4)

Formalization of Section 4 (`sec:P3`, Proposition 2, `main.tex:579-678`) of
*On price-induced minmax matchings* (Christoph Dürr, Mathieu Mari, Ulrike Schmidt-Kraepelin,
`arXiv:2302.11902`).

## Main results

- `exists_refinement_minmaxMatchingSize_ge_div_two_add_one`: for every finite graph `G` with
  `0 < matchingNumber G`, the iterative refinement algorithm produces a keepable edge subset
  `keptEdges G Bs` (never definitely keeping any edge, terminating in at most
  `G.edgeSet.ncard / (matchingNumber G / 2)` iterations) whose minmax matching size is at least
  `matchingNumber G / 2 + 1`.
- `exists_prices_minmaxMatchingSize_ge_div_two_add_one`: pricing corollary yielding
  `p : V → [0, 1]` with `matchingNumber G / 2 + 1 ≤ minmaxMatchingSize (priceSubgraph G p)`.
- `exists_prices_minmaxMatchingSize_ge_half_add_two_div_card_of_even` (repaired Proposition 2):
  when `matchingNumber G` is even and `0 < Fintype.card V`, there exist vertex prices
  `p : V → [0, 1]` achieving minmax matching size at least `(1 / 2 + 2 / n) * matchingNumber G`.
- `exists_prices_minmaxMatchingSize_ge_half_add_one_div_card`: unconditional bound valid for all
  parities of `matchingNumber G`, achieving at least `(1 / 2 + 1 / n) * matchingNumber G`.
- `petersenGraph_refutes_literal_prop2`, `figOneGraph_refutes_literal_prop2`,
  `completeGraph_fin2_refutes_literal_prop2`, and `not_forall_half_add_two_div_card`:
  counterexamples showing that the literal unrestricted `(1 / 2 + 2 / n) * |M*|` bound of
  Proposition 2 fails for odd `matchingNumber G` (including on the Petersen graph from
  Proposition 1 and on Figure 1).
- `pathThreeGraph`: the path of length `3` (`main.tex:582`), showing tightness of `|M*| / 2` and
  witnessing the hypotheses of repaired Proposition 2.
- `figSevenGraph` (`fig:refine_too_much`, `main.tex:645-678`): the 24-vertex example showing that
  continuing the extended refinement algorithm after exceeding `|M*| / 2` can drop the minmax
  matching size from `7` down to `6 = |M*| / 2`.
-/

public section

namespace Papers.arxiv_2302_11902

open SimpleGraph

/-! ### 1. Refinement Algorithm and Universal Integer Lower Bound -/

section RefinementAlgorithm

variable {V : Type*}

/-- If `Mstar` is a matching in `G` whose edges lie in `H ≤ G`, and `M` is a maximal matching in
`H` with `2 * |M| = |Mstar|`, then every edge of `Mstar` has exact one endpoint in `M.verts`. -/
private lemma exact_one_endpoint_of_two_mul_eq [Finite V] {G H : SimpleGraph V}
    {Mstar : G.Subgraph} (hMstar : Mstar.IsMatching) (hsub : Mstar.edgeSet ⊆ H.edgeSet)
    {M : H.Subgraph} (hM : IsMaximalMatching M)
    (heq : 2 * M.edgeSet.ncard = Mstar.edgeSet.ncard) :
    ∀ ⦃u v : V⦄, Mstar.Adj u v →
      (u ∈ M.verts ∧ v ∉ M.verts) ∨ (u ∉ M.verts ∧ v ∈ M.verts) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  intro u v huv
  have huvH : H.Adj u v := H.mem_edgeSet.mp (hsub huv)
  have hcov : u ∈ M.verts ∨ v ∈ M.verts := (isMaximalMatching_iff.mp hM).2 huvH
  suffices hnotBoth : ¬ (u ∈ M.verts ∧ v ∈ M.verts) by tauto
  rintro ⟨huM, hvM⟩
  let E : Finset (Sym2 V) := Mstar.edgeSet.toFinset
  let f : Sym2 V → Finset V := fun e ↦ Finset.univ.filter fun w ↦ w ∈ e ∧ w ∈ M.verts
  have hdisj : Set.PairwiseDisjoint (E : Set (Sym2 V)) f := by
    intro e₁ he₁ e₂ he₂ hne
    rw [Finset.mem_coe, Set.mem_toFinset] at he₁ he₂
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    simp only [f, Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
    induction e₁ using Sym2.ind with
    | _ a b =>
      induction e₂ using Sym2.ind with
      | _ c d =>
        have hab : Mstar.Adj a b := he₁
        have hcd : Mstar.Adj c d := he₂
        rcases Sym2.mem_iff.mp hw₁.1 with rfl | rfl <;>
          rcases Sym2.mem_iff.mp hw₂.1 with rfl | rfl
        · exact hne (by rw [hMstar.eq_of_adj_left hab hcd])
        · exact hne (by rw [hMstar.eq_of_adj_left hab hcd.symm, Sym2.eq_swap])
        · exact hne (by rw [hMstar.eq_of_adj_left hab.symm hcd, Sym2.eq_swap])
        · exact hne (by rw [hMstar.eq_of_adj_left hab.symm hcd.symm])
  have hbiSub : E.biUnion f ⊆ M.verts.toFinset := by
    intro w hw
    simp only [Finset.mem_biUnion, f, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    rcases hw with ⟨_, _, _, hwM⟩
    exact Set.mem_toFinset.mpr hwM
  have hsum_le : ∑ e ∈ E, (f e).card ≤ E.card := by
    calc ∑ e ∈ E, (f e).card
        = (E.biUnion f).card := (Finset.card_biUnion hdisj).symm
      _ ≤ M.verts.toFinset.card := Finset.card_le_card hbiSub
      _ = M.verts.ncard := (Set.ncard_eq_toFinset_card' M.verts).symm
      _ = 2 * M.edgeSet.ncard := (two_mul_ncard_edgeSet_eq_ncard_verts hM.isMatching).symm
      _ = Mstar.edgeSet.ncard := heq
      _ = E.card := Set.ncard_eq_toFinset_card' Mstar.edgeSet
  have hge1 : ∀ e ∈ E, 1 ≤ (f e).card := by
    intro e he
    rw [Set.mem_toFinset] at he
    induction e using Sym2.ind with
    | _ a b =>
      have habH : H.Adj a b := H.mem_edgeSet.mp (hsub he)
      rcases (isMaximalMatching_iff.mp hM).2 habH with ha | hb
      · exact Finset.card_pos.mpr ⟨a, by simp [f, ha]⟩
      · exact Finset.card_pos.mpr ⟨b, by simp [f, hb]⟩
  have he0 : s(u, v) ∈ E := Set.mem_toFinset.mpr huv
  have hge2 : 2 ≤ (f s(u, v)).card := by
    have hpairSub : ({u, v} : Finset V) ⊆ f s(u, v) := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> simp [f, huM, hvM]
    calc 2 = ({u, v} : Finset V).card := (Finset.card_pair (Mstar.adj_sub huv).ne).symm
      _ ≤ (f s(u, v)).card := Finset.card_le_card hpairSub
  have hsum_ge : E.card + 1 ≤ ∑ e ∈ E, (f e).card := by
    have hsplit : (f s(u, v)).card + ∑ e ∈ E.erase s(u, v), (f e).card = ∑ e ∈ E, (f e).card :=
      Finset.add_sum_erase E (fun e ↦ (f e).card) he0
    have hrest : (E.erase s(u, v)).card ≤ ∑ e ∈ E.erase s(u, v), (f e).card := by
      calc (E.erase s(u, v)).card = ∑ _e ∈ E.erase s(u, v), 1 := by simp
        _ ≤ ∑ e ∈ E.erase s(u, v), (f e).card :=
          Finset.sum_le_sum fun e he ↦ hge1 e (Finset.mem_of_mem_erase he)
    have herase : (E.erase s(u, v)).card + 1 = E.card := Finset.card_erase_add_one he0
    omega
  omega

/-- Lifting a matching `Mstar` of `G` whose edges lie in `H` to a matching of `H` with identical
edge set. -/
private lemma lift_matching_to_subgraph {G H : SimpleGraph V} {Mstar : G.Subgraph}
    (hMstar : Mstar.IsMatching) (hsub : Mstar.edgeSet ⊆ H.edgeSet) :
    ∃ MstarH : H.Subgraph, MstarH.IsMatching ∧ MstarH.edgeSet = Mstar.edgeSet := by
  let MstarH : H.Subgraph :=
    { verts := Mstar.verts
      Adj := Mstar.Adj
      adj_sub := fun h ↦ H.mem_edgeSet.mp (hsub h)
      edge_vert := fun h ↦ Mstar.edge_vert h
      symm.symm := fun _ _ h ↦ h.symm }
  refine ⟨MstarH, fun v hv ↦ hMstar hv, ?_⟩
  ext e
  induction e using Sym2.ind with
  | _ u v => rfl

/-- Strong-induction engine for the refinement algorithm of Section 4 (`main.tex:626-642`). -/
private lemma refinement_algo_aux [Finite V] {G : SimpleGraph V}
    {Mstar : G.Subgraph} (hMstar : IsMaximumMatching Mstar)
    (hcard : Mstar.edgeSet.ncard = matchingNumber G) (hpos : 0 < matchingNumber G) :
    ∀ (k : ℕ) (Bs : List (Set V)),
      (keptEdges G Bs).ncard = k →
      Mstar.edgeSet ⊆ keptEdges G Bs →
      (∀ e ∈ G.edgeSet, refineSeq Bs e ≠ .defKept) →
      Bs.length * (matchingNumber G / 2) + (keptEdges G Bs).ncard ≤ G.edgeSet.ncard →
      ∃ Bs' : List (Set V),
        Mstar.edgeSet ⊆ keptEdges G Bs' ∧
        matchingNumber G / 2 + 1 ≤ minmaxMatchingSize (edgeSubgraph G (keptEdges G Bs')) ∧
        (∀ e ∈ G.edgeSet, refineSeq Bs' e ≠ .defKept) ∧
        Bs'.length * (matchingNumber G / 2) ≤ G.edgeSet.ncard := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro Bs hk hMsub hnoDef hiter
    let H := edgeSubgraph G (keptEdges G Bs)
    have hHedge : H.edgeSet = keptEdges G Bs := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        rw [mem_edgeSet, edgeSubgraph_adj]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨G.mem_edgeSet.mp (keptEdges_subset_edgeSet G Bs h), h⟩⟩
    obtain ⟨M, hM, hMcard⟩ := exists_isMinmaxMatching H
    obtain ⟨MstarH, hMstarH, hMstarH_edge⟩ :=
      lift_matching_to_subgraph hMstar.isMatching (hHedge.symm ▸ hMsub)
    have hle_two : matchingNumber G ≤ 2 * M.edgeSet.ncard := by
      rw [← hcard, ← hMstarH_edge]
      exact ncard_edgeSet_le_two_mul_of_isMaximalMatching hM.isMaximalMatching hMstarH
    by_cases hdone : matchingNumber G / 2 + 1 ≤ M.edgeSet.ncard
    · exact ⟨Bs, hMsub, hMcard ▸ hdone, hnoDef, by omega⟩
    · have h2eq : 2 * M.edgeSet.ncard = Mstar.edgeSet.ncard := by omega
      have hMdiv : M.edgeSet.ncard = matchingNumber G / 2 := by omega
      have hMpos : 0 < M.edgeSet.ncard := by omega
      let B : Set V := M.verts
      let Bs₁ : List (Set V) := Bs ++ [B]
      have hnoDef₁ : ∀ e ∈ G.edgeSet, refineSeq Bs₁ e ≠ .defKept := by
        intro e he
        rw [refineSeq_append_singleton]
        cases hL : refineSeq Bs e with
        | evicted => simp [refineStep_of_evicted hL]
        | defKept => exact absurd hL (hnoDef e he)
        | tempKept =>
          have heK : e ∈ keptEdges G Bs := (mem_keptEdges).mpr ⟨he, by rw [hL]; decide⟩
          induction e using Sym2.ind with
          | _ u v =>
            have huvH : H.Adj u v := H.mem_edgeSet.mp (hHedge.symm ▸ heK)
            rcases (isMaximalMatching_iff.mp hM.isMaximalMatching).2 huvH with hu | hv
            · by_cases hv' : v ∈ B
              · rw [refineStep_mk_of_mem_mem hL hu hv']; decide
              · rw [refineStep_mk_of_mem_notMem hL hu hv']; decide
            · by_cases hu' : u ∈ B
              · rw [refineStep_mk_of_mem_mem hL hu' hv]; decide
              · rw [refineStep_mk_of_notMem_mem hL hu' hv]; decide
      have hMsub₁ : Mstar.edgeSet ⊆ keptEdges G Bs₁ := by
        intro e he
        have heG : e ∈ G.edgeSet := (keptEdges_subset_edgeSet G Bs) (hMsub he)
        have hnotEv : refineSeq Bs e ≠ .evicted := (mem_keptEdges.mp (hMsub he)).2
        have hnotDf : refineSeq Bs e ≠ .defKept := hnoDef e heG
        have hL : refineSeq Bs e = .tempKept := by
          cases h : refineSeq Bs e with
          | evicted => exact absurd h hnotEv
          | defKept => exact absurd h hnotDf
          | tempKept => rfl
        rw [mem_keptEdges, refineSeq_append_singleton]
        refine ⟨heG, ?_⟩
        induction e using Sym2.ind with
        | _ u v =>
          rcases exact_one_endpoint_of_two_mul_eq hMstar.isMatching (hHedge.symm ▸ hMsub)
              hM.isMaximalMatching h2eq he with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · rw [refineStep_mk_of_mem_notMem hL hu hv]; decide
          · rw [refineStep_mk_of_notMem_mem hL hu hv]; decide
      have hM_edge_sub : M.edgeSet ⊆ keptEdges G Bs := by
        intro e he
        rw [← hHedge]
        induction e using Sym2.ind with
        | _ u v => exact M.adj_sub he
      have hK1_sub : keptEdges G Bs₁ ⊆ keptEdges G Bs \ M.edgeSet := by
        intro e he
        rw [mem_keptEdges, refineSeq_append_singleton] at he
        refine ⟨mem_keptEdges.mpr ⟨he.1, fun hev ↦ he.2 (refineStep_of_evicted hev)⟩, fun heM ↦ ?_⟩
        have hnotEv : refineSeq Bs e ≠ .evicted := fun hev ↦ he.2 (refineStep_of_evicted hev)
        have hnotDf : refineSeq Bs e ≠ .defKept := hnoDef e he.1
        have hL : refineSeq Bs e = .tempKept := by
          cases h : refineSeq Bs e with
          | evicted => exact absurd h hnotEv
          | defKept => exact absurd h hnotDf
          | tempKept => rfl
        induction e using Sym2.ind with
        | _ u v =>
          have huvM : M.Adj u v := heM
          exact he.2 (refineStep_mk_of_mem_mem hL huvM.fst_mem huvM.snd_mem)
      have hcard_drop : (keptEdges G Bs₁).ncard + M.edgeSet.ncard ≤ (keptEdges G Bs).ncard := by
        have h1 : (keptEdges G Bs₁).ncard ≤ (keptEdges G Bs \ M.edgeSet).ncard :=
          Set.ncard_le_ncard hK1_sub (Set.toFinite _)
        have h2 := Set.ncard_sdiff hM_edge_sub (Set.toFinite _)
        have h3 : M.edgeSet.ncard ≤ (keptEdges G Bs).ncard :=
          Set.ncard_le_ncard hM_edge_sub (Set.toFinite _)
        omega
      have hlt : (keptEdges G Bs₁).ncard < k := by omega
      have hiter₁ :
          Bs₁.length * (matchingNumber G / 2) + (keptEdges G Bs₁).ncard ≤ G.edgeSet.ncard := by
        have hlen : Bs₁.length = Bs.length + 1 := by simp [Bs₁]
        rw [hlen, Nat.add_mul, Nat.one_mul]
        omega
      exact ih (keptEdges G Bs₁).ncard hlt Bs₁ rfl hMsub₁ hnoDef₁ hiter₁

/-- **Refinement Algorithm Theorem** (Section 4 proof of Proposition 2, `main.tex:626-642`):
for every finite graph `G` with positive matching number, there exists a refinement sequence `Bs`
producing a keepable edge subset `keptEdges G Bs` such that no edge is ever definitely kept, the
minmax matching size of `edgeSubgraph G (keptEdges G Bs)` is at least `matchingNumber G / 2 + 1`,
and `Bs.length * (matchingNumber G / 2) ≤ G.edgeSet.ncard`. -/
theorem exists_refinement_minmaxMatchingSize_ge_div_two_add_one [Finite V] (G : SimpleGraph V)
    (hpos : 0 < matchingNumber G) :
    ∃ Bs : List (Set V),
      IsKeepable G (keptEdges G Bs) ∧
      matchingNumber G / 2 + 1 ≤ minmaxMatchingSize (edgeSubgraph G (keptEdges G Bs)) ∧
      (∀ e ∈ G.edgeSet, refineSeq Bs e ≠ .defKept) ∧
      Bs.length * (matchingNumber G / 2) ≤ G.edgeSet.ncard := by
  obtain ⟨Mstar, hMstar, hcard⟩ := exists_isMaximumMatching G
  have hMsub0 : Mstar.edgeSet ⊆ keptEdges G [] := by
    rw [keptEdges_nil]
    intro e he
    induction e using Sym2.ind with
    | _ u v => exact Mstar.adj_sub he
  have hnoDef0 : ∀ e ∈ G.edgeSet, refineSeq ([] : List (Set V)) e ≠ .defKept := by
    intro e _
    simp
  have hiter0 : ([] : List (Set V)).length * (matchingNumber G / 2) +
      (keptEdges G []).ncard ≤ G.edgeSet.ncard := by
    simp
  obtain ⟨Bs, -, hmin, hnoDef, hiter⟩ :=
    refinement_algo_aux hMstar hcard hpos (keptEdges G []).ncard [] rfl hMsub0 hnoDef0 hiter0
  have hkeep : IsKeepable G (keptEdges G Bs) :=
    (isKeepable_iff_exists_refinement (keptEdges_subset_edgeSet G Bs)).mpr ⟨Bs, rfl⟩
  exact ⟨Bs, hkeep, hmin, hnoDef, hiter⟩

end RefinementAlgorithm

/-! ### 2. Pricing Lower Bounds (Repaired Proposition 2 and Universal Bound) -/

section PricingLowerBounds

variable {V : Type*}

/-- Universal integer pricing lower bound (Section 4, `main.tex:626-642`): for every finite graph
`G` with `0 < matchingNumber G`, there exist vertex prices `p : V → [0, 1]` such that the minmax
matching size of `priceSubgraph G p` is at least `matchingNumber G / 2 + 1`. -/
theorem exists_prices_minmaxMatchingSize_ge_div_two_add_one [Finite V] (G : SimpleGraph V)
    (hpos : 0 < matchingNumber G) :
    ∃ p : V → ℝ, (∀ v, p v ∈ Set.Icc (0 : ℝ) 1) ∧
      matchingNumber G / 2 + 1 ≤ minmaxMatchingSize (priceSubgraph G p) := by
  obtain ⟨Bs, hkeep, hmin, -, -⟩ :=
    exists_refinement_minmaxMatchingSize_ge_div_two_add_one G hpos
  obtain ⟨hsub, p, hp, hiff⟩ := isKeepable_iff.mp hkeep
  refine ⟨p, hp, ?_⟩
  have hEq : priceSubgraph G p = edgeSubgraph G (keptEdges G Bs) := by
    ext u v
    rw [priceSubgraph_adj, edgeSubgraph_adj]
    constructor
    · rintro ⟨huv, hle⟩
      exact ⟨huv, (hiff huv).mpr hle⟩
    · rintro ⟨huv, hmem⟩
      exact ⟨huv, (hiff huv).mp hmem⟩
  rw [hEq]
  exact hmin

/-- **Proposition 2 (repaired for even matching number)** (Section 4, `main.tex:585-588`):
for every finite nonempty graph `G` whose maximum matching size `matchingNumber G` is even, there
exist vertex prices `p : V → [0, 1]` such that the minmax matching size of `priceSubgraph G p` is
at least `(1 / 2 + 2 / n) * matchingNumber G`. -/
theorem exists_prices_minmaxMatchingSize_ge_half_add_two_div_card_of_even [Fintype V]
    (G : SimpleGraph V) (hn : 0 < Fintype.card V) (heven : Even (matchingNumber G)) :
    ∃ p : V → ℝ, (∀ v, p v ∈ Set.Icc (0 : ℝ) 1) ∧
      ((1 / 2 : ℝ) + 2 / (Fintype.card V : ℝ)) * (matchingNumber G : ℝ) ≤
        (minmaxMatchingSize (priceSubgraph G p) : ℝ) := by
  by_cases h0 : matchingNumber G = 0
  · refine ⟨fun _ ↦ 0, fun _ ↦ ⟨le_rfl, zero_le_one⟩, ?_⟩
    simp [h0]
  · have hpos : 0 < matchingNumber G := Nat.pos_of_ne_zero h0
    obtain ⟨p, hp, hmin⟩ := exists_prices_minmaxMatchingSize_ge_div_two_add_one G hpos
    refine ⟨p, hp, ?_⟩
    rcases heven with ⟨k, hk⟩
    have hdiv : matchingNumber G / 2 = k := by omega
    have hminR : (k : ℝ) + 1 ≤ (minmaxMatchingSize (priceSubgraph G p) : ℝ) := by
      have hmin' : k + 1 ≤ minmaxMatchingSize (priceSubgraph G p) := hdiv ▸ hmin
      exact_mod_cast hmin'
    have hcard : 2 * (matchingNumber G : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast two_mul_matchingNumber_le_card G
    have hnR : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hn
    have h2div : 2 / (Fintype.card V : ℝ) * (matchingNumber G : ℝ) ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one hnR]
      exact hcard
    have hmEq : (matchingNumber G : ℝ) = 2 * (k : ℝ) := by
      have : matchingNumber G = 2 * k := by omega
      exact_mod_cast this
    have hbound :
        ((1 / 2 : ℝ) + 2 / (Fintype.card V : ℝ)) * (matchingNumber G : ℝ) ≤ (k : ℝ) + 1 := by
      calc ((1 / 2 : ℝ) + 2 / (Fintype.card V : ℝ)) * (matchingNumber G : ℝ)
          = (1 / 2 : ℝ) * (matchingNumber G : ℝ) +
              2 / (Fintype.card V : ℝ) * (matchingNumber G : ℝ) := by ring
        _ ≤ (1 / 2 : ℝ) * (matchingNumber G : ℝ) + 1 := by linarith [h2div]
        _ = (k : ℝ) + 1 := by rw [hmEq]; ring
    exact hbound.trans hminR

/-- Competitive-ratio corollary of repaired Proposition 2 for graphs with positive even matching
number (`main.tex:585-588`, `main.tex:682`). -/
theorem half_add_two_div_card_le_competitiveRatio_of_even [Fintype V] (G : SimpleGraph V)
    (hpos : 0 < matchingNumber G) (heven : Even (matchingNumber G)) :
    (1 / 2 : ℝ) + 2 / (Fintype.card V : ℝ) ≤ competitiveRatio G := by
  have hn : 0 < Fintype.card V := by
    have := two_mul_matchingNumber_le_card G
    omega
  obtain ⟨p, hp, hbound⟩ :=
    exists_prices_minmaxMatchingSize_ge_half_add_two_div_card_of_even G hn heven
  have hmpos : (0 : ℝ) < (matchingNumber G : ℝ) := Nat.cast_pos.mpr hpos
  calc (1 / 2 : ℝ) + 2 / (Fintype.card V : ℝ)
      ≤ (minmaxMatchingSize (priceSubgraph G p) : ℝ) / (matchingNumber G : ℝ) := by
        rw [le_div_iff₀ hmpos]
        exact hbound
    _ ≤ competitiveRatio G := le_competitiveRatio_of_prices hp

/-- **Unconditional universal lower bound (all parities)** (sharp repair of Proposition 2 without
parity restriction): for every finite nonempty graph `G`, there exist vertex prices
`p : V → [0, 1]` such that the minmax matching size of `priceSubgraph G p` is at least
`(1 / 2 + 1 / n) * matchingNumber G`. This bound is tight on `K_2`, Figure 1, and the Petersen
graph. -/
theorem exists_prices_minmaxMatchingSize_ge_half_add_one_div_card [Fintype V]
    (G : SimpleGraph V) (hn : 0 < Fintype.card V) :
    ∃ p : V → ℝ, (∀ v, p v ∈ Set.Icc (0 : ℝ) 1) ∧
      ((1 / 2 : ℝ) + 1 / (Fintype.card V : ℝ)) * (matchingNumber G : ℝ) ≤
        (minmaxMatchingSize (priceSubgraph G p) : ℝ) := by
  by_cases h0 : matchingNumber G = 0
  · refine ⟨fun _ ↦ 0, fun _ ↦ ⟨le_rfl, zero_le_one⟩, ?_⟩
    simp [h0]
  · have hpos : 0 < matchingNumber G := Nat.pos_of_ne_zero h0
    obtain ⟨p, hp, hmin⟩ := exists_prices_minmaxMatchingSize_ge_div_two_add_one G hpos
    refine ⟨p, hp, ?_⟩
    have hdiv_ge : (matchingNumber G : ℝ) / 2 + 1 / 2 ≤ ((matchingNumber G / 2 + 1 : ℕ) : ℝ) := by
      have hnat : matchingNumber G + 1 ≤ 2 * (matchingNumber G / 2 + 1) := by omega
      have hnatR : (matchingNumber G : ℝ) + 1 ≤ 2 * ((matchingNumber G / 2 + 1 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      linarith
    have hminR : ((matchingNumber G / 2 + 1 : ℕ) : ℝ) ≤
        (minmaxMatchingSize (priceSubgraph G p) : ℝ) := by
      exact_mod_cast hmin
    have hcard : 2 * (matchingNumber G : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast two_mul_matchingNumber_le_card G
    have hnR : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hn
    have h1div : 1 / (Fintype.card V : ℝ) * (matchingNumber G : ℝ) ≤ 1 / 2 := by
      rw [one_div_mul_eq_div, div_le_div_iff₀ hnR (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hbound :
        ((1 / 2 : ℝ) + 1 / (Fintype.card V : ℝ)) * (matchingNumber G : ℝ) ≤
          (matchingNumber G : ℝ) / 2 + 1 / 2 := by
      calc ((1 / 2 : ℝ) + 1 / (Fintype.card V : ℝ)) * (matchingNumber G : ℝ)
          = (matchingNumber G : ℝ) / 2 + 1 / (Fintype.card V : ℝ) * (matchingNumber G : ℝ) := by
              ring
        _ ≤ (matchingNumber G : ℝ) / 2 + 1 / 2 := by linarith
    exact (hbound.trans hdiv_ge).trans hminR

/-- Unconditional competitive-ratio lower bound valid for every finite graph with positive matching
number (regardless of parity). -/
theorem half_add_one_div_card_le_competitiveRatio [Fintype V] (G : SimpleGraph V)
    (hpos : 0 < matchingNumber G) :
    (1 / 2 : ℝ) + 1 / (Fintype.card V : ℝ) ≤ competitiveRatio G := by
  have hn : 0 < Fintype.card V := by
    have := two_mul_matchingNumber_le_card G
    omega
  obtain ⟨p, hp, hbound⟩ := exists_prices_minmaxMatchingSize_ge_half_add_one_div_card G hn
  have hmpos : (0 : ℝ) < (matchingNumber G : ℝ) := Nat.cast_pos.mpr hpos
  calc (1 / 2 : ℝ) + 1 / (Fintype.card V : ℝ)
      ≤ (minmaxMatchingSize (priceSubgraph G p) : ℝ) / (matchingNumber G : ℝ) := by
        rw [le_div_iff₀ hmpos]
        exact hbound
    _ ≤ competitiveRatio G := le_competitiveRatio_of_prices hp

end PricingLowerBounds

/-! ### 3. Refutation of the Literal Unrestricted Statement of Proposition 2 -/

section Prop2Counterexamples

/-- Counterexample 1 to the literal unrestricted `(1 / 2 + 2 / n) * |M*|` statement of
Proposition 2 (`main.tex:585-588`): on the Petersen graph (`n = 10`, `matchingNumber = 5`, odd),
every pricing yields minmax matching size at most `3 < 7 / 2 = (1 / 2 + 2 / 10) * 5`. -/
theorem petersenGraph_refutes_literal_prop2 :
    ¬ ∃ p : (Fin 5 × Bool) → ℝ, (∀ v, p v ∈ Set.Icc (0 : ℝ) 1) ∧
      ((1 / 2 : ℝ) + 2 / (Fintype.card (Fin 5 × Bool) : ℝ)) *
          (matchingNumber petersenGraph : ℝ) ≤
        (minmaxMatchingSize (priceSubgraph petersenGraph p) : ℝ) := by
  rintro ⟨p, -, hbound⟩
  have hle : (minmaxMatchingSize (priceSubgraph petersenGraph p) : ℝ) ≤ 3 := by
    exact_mod_cast petersenGraph_minmax_le_three p
  rw [matchingNumber_petersenGraph] at hbound
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hbound
  norm_num at hbound
  linarith

/-- Counterexample 2 to the literal unrestricted `(1 / 2 + 2 / n) * |M*|` statement of
Proposition 2 (`main.tex:585-588`): on Figure 1 (`figOneGraph`, `n = 6`, `matchingNumber = 3`,
odd), every pricing yields minmax matching size at most `2 < 5 / 2 = (1 / 2 + 2 / 6) * 3`. -/
theorem figOneGraph_refutes_literal_prop2 :
    ¬ ∃ p : Fin 6 → ℝ, (∀ v, p v ∈ Set.Icc (0 : ℝ) 1) ∧
      ((1 / 2 : ℝ) + 2 / (Fintype.card (Fin 6) : ℝ)) * (matchingNumber figOneGraph : ℝ) ≤
        (minmaxMatchingSize (priceSubgraph figOneGraph p) : ℝ) := by
  rintro ⟨p, -, hbound⟩
  have hle : (minmaxMatchingSize (priceSubgraph figOneGraph p) : ℝ) ≤ 2 := by
    exact_mod_cast figOneGraph_minmax_le_two p
  rw [matchingNumber_figOneGraph] at hbound
  simp only [Fintype.card_fin] at hbound
  norm_num at hbound
  linarith

/-- Counterexample 3 to the literal unrestricted `(1 / 2 + 2 / n) * |M*|` statement of
Proposition 2 (`main.tex:585-588`): on the single-edge graph `⊤ : SimpleGraph (Fin 2)` (`n = 2`,
`matchingNumber = 1`, odd), every pricing yields minmax matching size at most
`1 < 3 / 2 = (1 / 2 + 2 / 2) * 1`. -/
theorem completeGraph_fin2_refutes_literal_prop2 :
    ¬ ∃ p : Fin 2 → ℝ, (∀ v, p v ∈ Set.Icc (0 : ℝ) 1) ∧
      ((1 / 2 : ℝ) + 2 / (Fintype.card (Fin 2) : ℝ)) *
          (matchingNumber (⊤ : SimpleGraph (Fin 2)) : ℝ) ≤
        (minmaxMatchingSize (priceSubgraph (⊤ : SimpleGraph (Fin 2)) p) : ℝ) := by
  have hm1 : matchingNumber (⊤ : SimpleGraph (Fin 2)) = 1 := by
    apply le_antisymm
    · have h := two_mul_matchingNumber_le_card (⊤ : SimpleGraph (Fin 2))
      simp only [Fintype.card_fin] at h
      omega
    · let M : (⊤ : SimpleGraph (Fin 2)).Subgraph :=
        { verts := Set.univ
          Adj := fun x y ↦ x ≠ y
          adj_sub := fun h ↦ h
          edge_vert := fun _ ↦ Set.mem_univ _
          symm.symm := fun _ _ h ↦ h.symm }
      have hM : M.IsMatching := by
        intro x _
        fin_cases x
        · refine ⟨1, by decide, fun y hy ↦ ?_⟩
          fin_cases y
          · exact absurd rfl hy
          · rfl
        · refine ⟨0, by decide, fun y hy ↦ ?_⟩
          fin_cases y
          · rfl
          · exact absurd rfl hy
      have hcard : M.edgeSet.ncard = 1 := by
        have h2 := two_mul_ncard_edgeSet_eq_ncard_verts hM
        have hv : M.verts.ncard = 2 := by simp [M]
        omega
      have hle := ncard_edgeSet_le_matchingNumber hM
      omega
  rintro ⟨p, -, hbound⟩
  have hle1 : minmaxMatchingSize (priceSubgraph (⊤ : SimpleGraph (Fin 2)) p) ≤ 1 := by
    calc minmaxMatchingSize (priceSubgraph (⊤ : SimpleGraph (Fin 2)) p)
        ≤ matchingNumber (priceSubgraph (⊤ : SimpleGraph (Fin 2)) p) :=
          minmaxMatchingSize_le_matchingNumber _
      _ ≤ matchingNumber (⊤ : SimpleGraph (Fin 2)) :=
          matchingNumber_mono (priceSubgraph_le _ p)
      _ = 1 := hm1
  have hle1R : (minmaxMatchingSize (priceSubgraph (⊤ : SimpleGraph (Fin 2)) p) : ℝ) ≤ 1 := by
    exact_mod_cast hle1
  rw [hm1] at hbound
  simp only [Fintype.card_fin] at hbound
  norm_num at hbound
  linarith

/-- Explicit universal negation of the literal unrestricted `(1 / 2 + 2 / n) * |M*|` bound of
Proposition 2 (`main.tex:585-588`) over all finite nonempty graphs. -/
theorem not_forall_half_add_two_div_card :
    ¬ ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 0 < n →
      ∃ p : Fin n → ℝ, (∀ v, p v ∈ Set.Icc (0 : ℝ) 1) ∧
        ((1 / 2 : ℝ) + 2 / (n : ℝ)) * (matchingNumber G : ℝ) ≤
          (minmaxMatchingSize (priceSubgraph G p) : ℝ) := by
  intro hall
  exact figOneGraph_refutes_literal_prop2 (by
    simpa [Fintype.card_fin] using hall 6 figOneGraph (by decide))

end Prop2Counterexamples

/-! ### 4. Tightness (`P_4`, `main.tex:582`) and Extended Refinement (`fig:refine_too_much`) -/

section Section4Examples

/-- The path graph of length `3` on `4` vertices (`0 - 1 - 2 - 3`, `main.tex:582`), where
`minmaxMatchingSize = 1 = matchingNumber / 2` is tight before pricing and jumps to `2` under
pricing. -/
@[expose]
def pathThreeGraph : SimpleGraph (Fin 4) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
  symm.symm := fun _ _ h ↦ by tauto
  loopless.irrefl := fun x h ↦ by fin_cases x <;> simp at h

/-- Decidable adjacency for `pathThreeGraph`. -/
instance instDecidableRelPathThreeGraphAdj : DecidableRel pathThreeGraph.Adj := fun u v ↦ by
  change Decidable ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2))
  infer_instance

/-- The path of length `3` has maximum matching size `2` (even and positive). -/
theorem matchingNumber_pathThreeGraph : matchingNumber pathThreeGraph = 2 := by
  apply le_antisymm
  · have h := two_mul_matchingNumber_le_card pathThreeGraph
    simp only [Fintype.card_fin] at h
    omega
  · let M : pathThreeGraph.Subgraph :=
      { verts := Set.univ
        Adj := fun x y ↦
          (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2)
        adj_sub := fun h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          decide
        edge_vert := fun _ ↦ Set.mem_univ _
        symm.symm := fun _ _ h ↦ by tauto }
    have hM : M.IsMatching := by
      intro x _
      fin_cases x
      · refine ⟨1, Or.inl ⟨rfl, rfl⟩, fun y hy ↦ ?_⟩
        rcases hy with ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
        · rfl
        all_goals exact absurd h (by decide)
      · refine ⟨0, Or.inr (Or.inl ⟨rfl, rfl⟩), fun y hy ↦ ?_⟩
        rcases hy with ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩
        · exact absurd h (by decide)
        · rfl
        all_goals exact absurd h (by decide)
      · refine ⟨3, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), fun y hy ↦ ?_⟩
        rcases hy with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨h, -⟩
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · rfl
        · exact absurd h (by decide)
      · refine ⟨2, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), fun y hy ↦ ?_⟩
        rcases hy with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl⟩
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · rfl
    have hcard : M.edgeSet.ncard = 2 := by
      have h2 := two_mul_ncard_edgeSet_eq_ncard_verts hM
      have hv : M.verts.ncard = 4 := by simp [M]
      omega
    have hle := ncard_edgeSet_le_matchingNumber hM
    omega

/-- The path of length `3` has minmax matching size `1 = matchingNumber / 2` (`main.tex:582`). -/
theorem minmaxMatchingSize_pathThreeGraph : minmaxMatchingSize pathThreeGraph = 1 := by
  apply le_antisymm
  · let M : pathThreeGraph.Subgraph :=
      { verts := {1, 2}
        Adj := fun x y ↦ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)
        adj_sub := fun h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
        edge_vert := fun h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
        symm.symm := fun _ _ h ↦ by tauto }
    have hM : M.IsMatching := by
      intro x hx
      simp only [M, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · refine ⟨2, Or.inl ⟨rfl, rfl⟩, fun y hy ↦ ?_⟩
        rcases hy with ⟨-, rfl⟩ | ⟨h, -⟩
        · rfl
        · exact absurd h (by decide)
      · refine ⟨1, Or.inr ⟨rfl, rfl⟩, fun y hy ↦ ?_⟩
        rcases hy with ⟨h, -⟩ | ⟨-, rfl⟩
        · exact absurd h (by decide)
        · rfl
    have hMax : IsMaximalMatching M := by
      rw [isMaximalMatching_iff]
      refine ⟨hM, fun u v huv ↦ ?_⟩
      exact (by decide : ∀ a b : Fin 4, pathThreeGraph.Adj a b →
        (a = 1 ∨ a = 2) ∨ (b = 1 ∨ b = 2)) u v huv
    have hcard : M.edgeSet.ncard = 1 := by
      have h2 := two_mul_ncard_edgeSet_eq_ncard_verts hM
      have hv : M.verts.ncard = 2 := Set.ncard_pair (by decide : (1 : Fin 4) ≠ 2)
      omega
    have hle := minmaxMatchingSize_le_ncard_edgeSet hMax
    omega
  · have h := matchingNumber_le_two_mul_minmaxMatchingSize pathThreeGraph
    rw [matchingNumber_pathThreeGraph] at h
    omega

/-- Pricing the middle vertices of `pathThreeGraph` at `1` and the leaves at `0` achieves minmax
matching size `2`, hence `competitiveRatio pathThreeGraph = 1`. This also witnesses the joint
hypotheses (`0 < Fintype.card V`, `0 < matchingNumber G`, `Even (matchingNumber G)`) of repaired
Proposition 2 on a non-degenerate graph. -/
theorem competitiveRatio_pathThreeGraph : competitiveRatio pathThreeGraph = 1 := by
  rw [competitiveRatio_eq_iff, matchingNumber_pathThreeGraph]
  refine ⟨⟨fun v ↦ if v = 1 ∨ v = 2 then 1 else 0,
    fun v ↦ by dsimp only; split_ifs <;> norm_num, ?_⟩, fun p _ ↦ ?_⟩
  · set p : Fin 4 → ℝ := fun v ↦ if v = 1 ∨ v = 2 then 1 else 0
    have hmin : minmaxMatchingSize (priceSubgraph pathThreeGraph p) = 2 := by
      apply le_antisymm
      · calc minmaxMatchingSize (priceSubgraph pathThreeGraph p)
            ≤ matchingNumber (priceSubgraph pathThreeGraph p) :=
              minmaxMatchingSize_le_matchingNumber _
          _ ≤ matchingNumber pathThreeGraph := matchingNumber_mono (priceSubgraph_le _ p)
          _ = 2 := matchingNumber_pathThreeGraph
      · rw [le_minmaxMatchingSize_iff]
        intro M hM
        have h01 : (priceSubgraph pathThreeGraph p).Adj 0 1 := by
          rw [priceSubgraph_adj]
          refine ⟨by decide, ?_⟩
          simp [p]
        have h23 : (priceSubgraph pathThreeGraph p).Adj 2 3 := by
          rw [priceSubgraph_adj]
          refine ⟨by decide, ?_⟩
          simp [p]
        have hno12 : ¬ (priceSubgraph pathThreeGraph p).Adj 1 2 := by
          rw [priceSubgraph_adj]
          rintro ⟨-, hle⟩
          simp [p] at hle
          linarith
        have hc01 := (isMaximalMatching_iff.mp hM).2 h01
        have hc23 := (isMaximalMatching_iff.mp hM).2 h23
        have hsub01 : M.Adj 0 1 := by
          rcases hc01 with h0 | h1
          · obtain ⟨y, hy⟩ := exists_adj_of_isMatching hM.isMatching h0
            have hy1 : y = 1 := (by decide : ∀ w : Fin 4, pathThreeGraph.Adj 0 w → w = 1) y
              (priceSubgraph_adj.mp (M.adj_sub hy)).1
            exact hy1 ▸ hy
          · obtain ⟨y, hy⟩ := exists_adj_of_isMatching hM.isMatching h1
            have hy_cases : y = 0 ∨ y = 2 :=
              (by decide : ∀ w : Fin 4, pathThreeGraph.Adj 1 w → w = 0 ∨ w = 2) y
                (priceSubgraph_adj.mp (M.adj_sub hy)).1
            rcases hy_cases with rfl | rfl
            · exact hy.symm
            · exact absurd (M.adj_sub hy) hno12
        have hsub23 : M.Adj 2 3 := by
          rcases hc23 with h2 | h3
          · obtain ⟨y, hy⟩ := exists_adj_of_isMatching hM.isMatching h2
            have hy_cases : y = 1 ∨ y = 3 :=
              (by decide : ∀ w : Fin 4, pathThreeGraph.Adj 2 w → w = 1 ∨ w = 3) y
                (priceSubgraph_adj.mp (M.adj_sub hy)).1
            rcases hy_cases with rfl | rfl
            · exact absurd (M.adj_sub hy).symm hno12
            · exact hy
          · obtain ⟨y, hy⟩ := exists_adj_of_isMatching hM.isMatching h3
            have hy2 : y = 2 := (by decide : ∀ w : Fin 4, pathThreeGraph.Adj 3 w → w = 2) y
              (priceSubgraph_adj.mp (M.adj_sub hy)).1
            exact (hy2 ▸ hy).symm
        have hpairSub : ({s(0, 1), s(2, 3)} : Set (Sym2 (Fin 4))) ⊆ M.edgeSet := by
          intro e he
          rcases he with rfl | rfl
          · exact hsub01
          · exact hsub23
        calc 2 = ({s(0, 1), s(2, 3)} : Set (Sym2 (Fin 4))).ncard :=
              (Set.ncard_pair (by decide : s((0 : Fin 4), 1) ≠ s(2, 3))).symm
          _ ≤ M.edgeSet.ncard := Set.ncard_le_ncard hpairSub (Set.toFinite _)
    simp [hmin]
  · have hle : minmaxMatchingSize (priceSubgraph pathThreeGraph p) ≤ 2 := by
      calc minmaxMatchingSize (priceSubgraph pathThreeGraph p)
          ≤ matchingNumber (priceSubgraph pathThreeGraph p) :=
            minmaxMatchingSize_le_matchingNumber _
        _ ≤ matchingNumber pathThreeGraph := matchingNumber_mono (priceSubgraph_le _ p)
        _ = 2 := matchingNumber_pathThreeGraph
    have hleR : (minmaxMatchingSize (priceSubgraph pathThreeGraph p) : ℝ) ≤ 2 := by
      exact_mod_cast hle
    linarith

/-- Edge list of Figure 7 (`fig:refine_too_much`, `main.tex:645-669`) on `Fin 24`.
Vertices `0..11` correspond to `a, b, c, d, e, f, g, h, i, j, k, l` (upper half) and
`12..23` correspond to `A, B, C, D, E, F, G, H, I, J, K, L` (lower half). -/
private def figSevenEdges : List (Fin 24 × Fin 24) :=
  -- 12 double edges (maximum matching M*): a-d, b-e, c-f, g-h, i-j, k-l and bottom copies
  [(0, 3), (1, 4), (2, 5), (6, 7), (8, 9), (10, 11),
   (12, 15), (13, 16), (14, 17), (18, 19), (20, 21), (22, 23),
   -- 3 dotted edges: a-A, b-B, c-C
   (0, 12), (1, 13), (2, 14),
   -- 4 waved edges: h-i, j-k, H-I, J-K
   (7, 8), (9, 10), (19, 20), (21, 22),
   -- 6 solid edges: d-h, e-i, f-k, D-H, E-I, F-K
   (3, 7), (4, 8), (5, 10), (15, 19), (16, 20), (17, 22)]

private def figSevenAdjB (u v : Fin 24) : Bool :=
  figSevenEdges.any fun p ↦ (p.1 == u && p.2 == v) || (p.1 == v && p.2 == u)

private lemma figSevenAdjB_symm (u v : Fin 24) : figSevenAdjB u v = figSevenAdjB v u := by
  revert u v; decide

private lemma figSevenAdjB_irrefl (u : Fin 24) : figSevenAdjB u u = false := by
  revert u; decide

/-- The 24-vertex graph from Figure 7 (`fig:refine_too_much`, `main.tex:645-678`). -/
def figSevenGraph : SimpleGraph (Fin 24) where
  Adj u v := figSevenAdjB u v = true
  symm.symm := fun u v h ↦ by rw [figSevenAdjB_symm]; exact h
  loopless.irrefl := fun u h ↦ by rw [figSevenAdjB_irrefl] at h; exact Bool.false_ne_true h

private instance instDecidableRelFigSevenGraphAdj : DecidableRel figSevenGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (figSevenAdjB u v = true))

private lemma figSevenGraph_adj_imp {P : Fin 24 → Fin 24 → Prop} [∀ u v, Decidable (P u v)]
    (h : figSevenEdges.all (fun p ↦ decide (P p.1 p.2) && decide (P p.2 p.1)) = true)
    {u v : Fin 24} (huv : figSevenGraph.Adj u v) : P u v := by
  simp only [figSevenGraph, figSevenAdjB, List.any_eq_true, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq] at huv
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases huv with ⟨p, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact (h p hp).1
  · exact (h p hp).2

/-- Refinement set `B = {a, b, c, A, B, C}` used in the first step of Figure 7
(`main.tex:667`). -/
def figSevenRefineSet : Set (Fin 24) := {0, 1, 2, 12, 13, 14}

/-- Figure 7 has a perfect matching of size `12` (`main.tex:667`). -/
theorem matchingNumber_figSevenGraph : matchingNumber figSevenGraph = 12 := by
  apply le_antisymm
  · have h := two_mul_matchingNumber_le_card figSevenGraph
    simp only [Fintype.card_fin] at h
    omega
  · let partner : Fin 24 → Fin 24 := fun x ↦
      match x.val with
      | 0 => 3 | 3 => 0 | 1 => 4 | 4 => 1 | 2 => 5 | 5 => 2
      | 6 => 7 | 7 => 6 | 8 => 9 | 9 => 8 | 10 => 11 | 11 => 10
      | 12 => 15 | 15 => 12 | 13 => 16 | 16 => 13 | 14 => 17 | 17 => 14
      | 18 => 19 | 19 => 18 | 20 => 21 | 21 => 20 | 22 => 23 | _ => 22
    have hinv : ∀ x : Fin 24, partner (partner x) = x := by decide
    have hadj : ∀ x : Fin 24, figSevenGraph.Adj x (partner x) := by decide
    let M : figSevenGraph.Subgraph :=
      { verts := Set.univ
        Adj := fun x y ↦ y = partner x
        adj_sub := fun {x y} h ↦ h ▸ hadj x
        edge_vert := fun _ ↦ Set.mem_univ _
        symm.symm := fun x y h ↦ by rw [h, hinv] }
    have hM : M.IsMatching := fun x _ ↦ ⟨partner x, rfl, fun _ hy ↦ hy⟩
    have hcard : M.edgeSet.ncard = 12 := by
      have h2 := two_mul_ncard_edgeSet_eq_ncard_verts hM
      have hv : M.verts.ncard = 24 := by simp [M]
      omega
    have hle := ncard_edgeSet_le_matchingNumber hM
    omega

/-- Before refining, Figure 7 has minmax matching size `7` (`main.tex:667`): the `3` dotted edges
and `4` waved edges form a maximal matching of size `7`, and every maximal matching has at least
`7` edges (`≥ 3` covering `a-A, b-B, c-C`, `≥ 2` covering `g-h, i-j, k-l`, and `≥ 2` covering
`G-H, I-J, K-L`). -/
theorem minmaxMatchingSize_figSevenGraph : minmaxMatchingSize figSevenGraph = 7 := by
  apply le_antisymm
  · let V14 : Finset (Fin 24) := {0, 12, 1, 13, 2, 14, 7, 8, 9, 10, 19, 20, 21, 22}
    let partner : Fin 24 → Fin 24 := fun x ↦
      match x.val with
      | 0 => 12 | 12 => 0 | 1 => 13 | 13 => 1 | 2 => 14 | 14 => 2
      | 7 => 8 | 8 => 7 | 9 => 10 | 10 => 9
      | 19 => 20 | 20 => 19 | 21 => 22 | 22 => 21
      | _ => x
    have hinv : ∀ x : Fin 24, x ∈ V14 → partner x ∈ V14 ∧ partner (partner x) = x ∧
        figSevenGraph.Adj x (partner x) := by decide
    let M : figSevenGraph.Subgraph :=
      { verts := (V14 : Set (Fin 24))
        Adj := fun x y ↦ x ∈ V14 ∧ y = partner x
        adj_sub := fun {x y} ⟨hx, hy⟩ ↦ hy ▸ (hinv x hx).2.2
        edge_vert := fun ⟨hx, _⟩ ↦ hx
        symm.symm := fun x y ⟨hx, hy⟩ ↦ ⟨hy ▸ (hinv x hx).1, by rw [hy, (hinv x hx).2.1]⟩ }
    have hM : M.IsMatching := fun x hx ↦
      ⟨partner x, ⟨hx, rfl⟩, fun _ ⟨_, hy⟩ ↦ hy⟩
    have hMax : IsMaximalMatching M := by
      rw [isMaximalMatching_iff]
      refine ⟨hM, fun u v huv ↦ ?_⟩
      exact figSevenGraph_adj_imp (P := fun a b ↦ a ∈ V14 ∨ b ∈ V14) (by decide) huv
    have hcard : M.edgeSet.ncard = 7 := by
      have h2 := two_mul_ncard_edgeSet_eq_ncard_verts hM
      have hV14 : V14.card = 14 := by decide
      have hv : M.verts.ncard = 14 := by
        change (V14 : Set (Fin 24)).ncard = 14
        rw [Set.ncard_coe_finset, hV14]
      omega
    have hle := minmaxMatchingSize_le_ncard_edgeSet hMax
    omega
  · rw [le_minmaxMatchingSize_iff]
    intro M hM
    classical
    -- Partition matched edges into three disjoint buckets:
    -- E_mid: edges touching {0, 1, 2, 12, 13, 14} (must cover a-A, b-B, c-C → ≥ 3)
    -- E_top: edges touching {6, 7, 8, 9, 10, 11} (must cover g-h, i-j, k-l → ≥ 2)
    -- E_bot: edges touching {18, 19, 20, 21, 22, 23} (must cover G-H, I-J, K-L → ≥ 2)
    let Smid : Finset (Fin 24) := {0, 1, 2, 12, 13, 14}
    let Stop : Finset (Fin 24) := {6, 7, 8, 9, 10, 11}
    let Sbot : Finset (Fin 24) := {18, 19, 20, 21, 22, 23}
    let Em : Finset (Sym2 (Fin 24)) := M.edgeSet.toFinset
    let Emid := Em.filter fun e ↦ ∃ v ∈ Smid, v ∈ e
    let Etop := Em.filter fun e ↦ ∃ v ∈ Stop, v ∈ e
    let Ebot := Em.filter fun e ↦ ∃ v ∈ Sbot, v ∈ e
    have hno_cross_mt : ∀ u v : Fin 24, figSevenGraph.Adj u v → u ∈ Smid → v ∉ Stop :=
      fun _ _ huv ↦ figSevenGraph_adj_imp (P := fun u v ↦ u ∈ Smid → v ∉ Stop) (by decide) huv
    have hno_cross_mb : ∀ u v : Fin 24, figSevenGraph.Adj u v → u ∈ Smid → v ∉ Sbot :=
      fun _ _ huv ↦ figSevenGraph_adj_imp (P := fun u v ↦ u ∈ Smid → v ∉ Sbot) (by decide) huv
    have hno_cross_tb : ∀ u v : Fin 24, figSevenGraph.Adj u v → u ∈ Stop → v ∉ Sbot :=
      fun _ _ huv ↦ figSevenGraph_adj_imp (P := fun u v ↦ u ∈ Stop → v ∉ Sbot) (by decide) huv
    have hdisj_mt : Disjoint Emid Etop := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      simp only [Emid, Etop, Finset.mem_filter] at h1 h2
      rcases h1 with ⟨he, u, hu, hue⟩
      rcases h2 with ⟨-, v, hv, hve⟩
      induction e using Sym2.ind with
      | _ a b =>
        have hab : figSevenGraph.Adj a b := M.adj_sub (Set.mem_toFinset.mp he)
        rcases Sym2.mem_iff.mp hue with rfl | rfl <;> rcases Sym2.mem_iff.mp hve with h2' | h2'
        · exact (by decide : ∀ x : Fin 24, x ∈ Smid → x ∉ Stop) u hu (h2' ▸ hv)
        · exact hno_cross_mt u b hab hu (h2' ▸ hv)
        · exact hno_cross_mt u a hab.symm hu (h2' ▸ hv)
        · exact (by decide : ∀ x : Fin 24, x ∈ Smid → x ∉ Stop) u hu (h2' ▸ hv)
    have hdisj_mb : Disjoint Emid Ebot := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      simp only [Emid, Ebot, Finset.mem_filter] at h1 h2
      rcases h1 with ⟨he, u, hu, hue⟩
      rcases h2 with ⟨-, v, hv, hve⟩
      induction e using Sym2.ind with
      | _ a b =>
        have hab : figSevenGraph.Adj a b := M.adj_sub (Set.mem_toFinset.mp he)
        rcases Sym2.mem_iff.mp hue with rfl | rfl <;> rcases Sym2.mem_iff.mp hve with h2' | h2'
        · exact (by decide : ∀ x : Fin 24, x ∈ Smid → x ∉ Sbot) u hu (h2' ▸ hv)
        · exact hno_cross_mb u b hab hu (h2' ▸ hv)
        · exact hno_cross_mb u a hab.symm hu (h2' ▸ hv)
        · exact (by decide : ∀ x : Fin 24, x ∈ Smid → x ∉ Sbot) u hu (h2' ▸ hv)
    have hdisj_tb : Disjoint Etop Ebot := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      simp only [Etop, Ebot, Finset.mem_filter] at h1 h2
      rcases h1 with ⟨he, u, hu, hue⟩
      rcases h2 with ⟨-, v, hv, hve⟩
      induction e using Sym2.ind with
      | _ a b =>
        have hab : figSevenGraph.Adj a b := M.adj_sub (Set.mem_toFinset.mp he)
        rcases Sym2.mem_iff.mp hue with rfl | rfl <;> rcases Sym2.mem_iff.mp hve with h2' | h2'
        · exact (by decide : ∀ x : Fin 24, x ∈ Stop → x ∉ Sbot) u hu (h2' ▸ hv)
        · exact hno_cross_tb u b hab hu (h2' ▸ hv)
        · exact hno_cross_tb u a hab.symm hu (h2' ▸ hv)
        · exact (by decide : ∀ x : Fin 24, x ∈ Stop → x ∉ Sbot) u hu (h2' ▸ hv)
    have hcoverEdge : ∀ a b : Fin 24, figSevenGraph.Adj a b →
        ∃ e ∈ Em, a ∈ e ∨ b ∈ e := by
      intro a b hab
      rcases (isMaximalMatching_iff.mp hM).2 hab with ha | hb
      · obtain ⟨w, hw⟩ := exists_adj_of_isMatching hM.isMatching ha
        exact ⟨s(a, w), Set.mem_toFinset.mpr hw, Or.inl (Sym2.mem_mk_left a w)⟩
      · obtain ⟨w, hw⟩ := exists_adj_of_isMatching hM.isMatching hb
        exact ⟨s(b, w), Set.mem_toFinset.mpr hw, Or.inr (Sym2.mem_mk_left b w)⟩
    -- 1) Emid has ≥ 3 edges (one covering {0,12}, one covering {1,13}, one covering {2,14})
    have hmid3 : 3 ≤ Emid.card := by
      obtain ⟨e0, he0, hc0⟩ := hcoverEdge 0 12 (by decide)
      obtain ⟨e1, he1, hc1⟩ := hcoverEdge 1 13 (by decide)
      obtain ⟨e2, he2, hc2⟩ := hcoverEdge 2 14 (by decide)
      have he0m : e0 ∈ Emid := Finset.mem_filter.mpr ⟨he0, by
        rcases hc0 with h | h
        · exact ⟨0, by decide, h⟩
        · exact ⟨12, by decide, h⟩⟩
      have he1m : e1 ∈ Emid := Finset.mem_filter.mpr ⟨he1, by
        rcases hc1 with h | h
        · exact ⟨1, by decide, h⟩
        · exact ⟨13, by decide, h⟩⟩
      have he2m : e2 ∈ Emid := Finset.mem_filter.mpr ⟨he2, by
        rcases hc2 with h | h
        · exact ⟨2, by decide, h⟩
        · exact ⟨14, by decide, h⟩⟩
      have hdisj_pair : ∀ (x y z w : Fin 24),
          (∀ u v : Fin 24, figSevenGraph.Adj u v → (u = x ∨ u = y) → v ≠ z ∧ v ≠ w) →
          x ≠ z → x ≠ w → y ≠ z → y ≠ w →
          ∀ {ea eb : Sym2 (Fin 24)}, ea ∈ Em → (x ∈ ea ∨ y ∈ ea) → (z ∈ eb ∨ w ∈ eb) → ea ≠ eb := by
        intro x y z w hna hxz hxw hyz hyw ea eb hea hxy hzw hEq
        subst hEq
        induction ea using Sym2.ind with
        | _ a b =>
          have hab : figSevenGraph.Adj a b := M.adj_sub (Set.mem_toFinset.mp hea)
          have ha := hna a b hab
          have hb := hna b a hab.symm
          simp only [Sym2.mem_iff] at hxy hzw
          rcases hxy with (rfl | rfl) | (rfl | rfl) <;>
            rcases hzw with (h | h) | (h | h) <;> subst h
          all_goals first
            | exact hxz rfl | exact hxw rfl | exact hyz rfl | exact hyw rfl
            | exact (ha (Or.inl rfl)).1 rfl | exact (ha (Or.inl rfl)).2 rfl
            | exact (ha (Or.inr rfl)).1 rfl | exact (ha (Or.inr rfl)).2 rfl
            | exact (hb (Or.inl rfl)).1 rfl | exact (hb (Or.inl rfl)).2 rfl
            | exact (hb (Or.inr rfl)).1 rfl | exact (hb (Or.inr rfl)).2 rfl
      have h01 : e0 ≠ e1 := hdisj_pair 0 12 1 13
        (fun _ _ huv ↦ figSevenGraph_adj_imp
          (P := fun u v ↦ (u = 0 ∨ u = 12) → v ≠ 1 ∧ v ≠ 13) (by decide) huv)
        (by decide) (by decide) (by decide) (by decide) he0 hc0 hc1
      have h02 : e0 ≠ e2 := hdisj_pair 0 12 2 14
        (fun _ _ huv ↦ figSevenGraph_adj_imp
          (P := fun u v ↦ (u = 0 ∨ u = 12) → v ≠ 2 ∧ v ≠ 14) (by decide) huv)
        (by decide) (by decide) (by decide) (by decide) he0 hc0 hc2
      have h12 : e1 ≠ e2 := hdisj_pair 1 13 2 14
        (fun _ _ huv ↦ figSevenGraph_adj_imp
          (P := fun u v ↦ (u = 1 ∨ u = 13) → v ≠ 2 ∧ v ≠ 14) (by decide) huv)
        (by decide) (by decide) (by decide) (by decide) he1 hc1 hc2
      have hsub : ({e0, e1, e2} : Finset (Sym2 (Fin 24))) ⊆ Emid := by
        intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl <;> assumption
      calc 3 = ({e0, e1, e2} : Finset (Sym2 (Fin 24))).card := by
            rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
              Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
        _ ≤ Emid.card := Finset.card_le_card hsub
    -- 2) Etop has ≥ 2 edges (no single edge can cover both g-h = (6,7) and k-l = (10,11))
    have htop2 : 2 ≤ Etop.card := by
      obtain ⟨e1, he1, hc1⟩ := hcoverEdge 6 7 (by decide)
      obtain ⟨e2, he2, hc2⟩ := hcoverEdge 10 11 (by decide)
      have he1t : e1 ∈ Etop := Finset.mem_filter.mpr ⟨he1, by
        rcases hc1 with h | h
        · exact ⟨6, by decide, h⟩
        · exact ⟨7, by decide, h⟩⟩
      have he2t : e2 ∈ Etop := Finset.mem_filter.mpr ⟨he2, by
        rcases hc2 with h | h
        · exact ⟨10, by decide, h⟩
        · exact ⟨11, by decide, h⟩⟩
      have hne : e1 ≠ e2 := by
        intro hEq
        subst hEq
        induction e1 using Sym2.ind with
        | _ a b =>
          have hab : figSevenGraph.Adj a b := M.adj_sub (Set.mem_toFinset.mp he1)
          have hchk : ((6 = a ∨ 6 = b) ∨ (7 = a ∨ 7 = b)) →
              ¬ ((10 = a ∨ 10 = b) ∨ (11 = a ∨ 11 = b)) :=
            figSevenGraph_adj_imp (P := fun u v ↦ ((6 = u ∨ 6 = v) ∨ (7 = u ∨ 7 = v)) →
              ¬ ((10 = u ∨ 10 = v) ∨ (11 = u ∨ 11 = v))) (by decide) hab
          simp only [Sym2.mem_iff] at hc1 hc2
          exact hchk hc1 hc2
      have hsub : ({e1, e2} : Finset (Sym2 (Fin 24))) ⊆ Etop := by
        intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl <;> assumption
      calc 2 = ({e1, e2} : Finset (Sym2 (Fin 24))).card := (Finset.card_pair hne).symm
        _ ≤ Etop.card := Finset.card_le_card hsub
    -- 3) Ebot has ≥ 2 edges (no single edge can cover both G-H = (18,19) and K-L = (22,23))
    have hbot2 : 2 ≤ Ebot.card := by
      obtain ⟨e1, he1, hc1⟩ := hcoverEdge 18 19 (by decide)
      obtain ⟨e2, he2, hc2⟩ := hcoverEdge 22 23 (by decide)
      have he1b : e1 ∈ Ebot := Finset.mem_filter.mpr ⟨he1, by
        rcases hc1 with h | h
        · exact ⟨18, by decide, h⟩
        · exact ⟨19, by decide, h⟩⟩
      have he2b : e2 ∈ Ebot := Finset.mem_filter.mpr ⟨he2, by
        rcases hc2 with h | h
        · exact ⟨22, by decide, h⟩
        · exact ⟨23, by decide, h⟩⟩
      have hne : e1 ≠ e2 := by
        intro hEq
        subst hEq
        induction e1 using Sym2.ind with
        | _ a b =>
          have hab : figSevenGraph.Adj a b := M.adj_sub (Set.mem_toFinset.mp he1)
          have hchk : ((18 = a ∨ 18 = b) ∨ (19 = a ∨ 19 = b)) →
              ¬ ((22 = a ∨ 22 = b) ∨ (23 = a ∨ 23 = b)) :=
            figSevenGraph_adj_imp (P := fun u v ↦ ((18 = u ∨ 18 = v) ∨ (19 = u ∨ 19 = v)) →
              ¬ ((22 = u ∨ 22 = v) ∨ (23 = u ∨ 23 = v))) (by decide) hab
          simp only [Sym2.mem_iff] at hc1 hc2
          exact hchk hc1 hc2
      have hsub : ({e1, e2} : Finset (Sym2 (Fin 24))) ⊆ Ebot := by
        intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl <;> assumption
      calc 2 = ({e1, e2} : Finset (Sym2 (Fin 24))).card := (Finset.card_pair hne).symm
        _ ≤ Ebot.card := Finset.card_le_card hsub
    have hunion_sub : Emid ∪ Etop ∪ Ebot ⊆ Em := by
      intro e he
      simp only [Finset.mem_union] at he
      rcases he with (h | h) | h
      · exact (Finset.mem_filter.mp h).1
      · exact (Finset.mem_filter.mp h).1
      · exact (Finset.mem_filter.mp h).1
    have hcard_union : (Emid ∪ Etop ∪ Ebot).card = Emid.card + Etop.card + Ebot.card := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_mb, hdisj_tb⟩),
        Finset.card_union_of_disjoint hdisj_mt]
    have hEm_card : M.edgeSet.ncard = Em.card := Set.ncard_eq_toFinset_card' M.edgeSet
    have hle := Finset.card_le_card hunion_sub
    omega

/-- After one refinement step by `B = {a, b, c, A, B, C}` on Figure 7 (`fig:refine_too_much`,
`main.tex:667-677`), the `6` solid edges `{d-h, e-i, f-k, D-H, E-I, F-K}` are all definitely kept
and form a maximal matching of size `6 = matchingNumber figSevenGraph / 2`, dropping the minmax
matching size from `7` to `6`. -/
theorem minmaxMatchingSize_figSevenGraph_refined :
    minmaxMatchingSize
      (edgeSubgraph figSevenGraph (keptEdges figSevenGraph [figSevenRefineSet])) = 6 ∧
    (∀ e ∈ ({s(3, 7), s(4, 8), s(5, 10), s(15, 19), s(16, 20), s(17, 22)} : Set (Sym2 (Fin 24))),
      refineSeq [figSevenRefineSet] e = .defKept) := by
  let H := edgeSubgraph figSevenGraph (keptEdges figSevenGraph [figSevenRefineSet])
  have hdef : ∀ u v : Fin 24, u ∉ figSevenRefineSet → v ∉ figSevenRefineSet →
      refineSeq [figSevenRefineSet] s(u, v) = .defKept := by
    intro u v hu hv
    rw [refineSeq_singleton]
    exact refineStep_mk_of_notMem_notMem (initLabel_apply _) hu hv
  have hev : ∀ u v : Fin 24, u ∈ figSevenRefineSet → v ∈ figSevenRefineSet →
      refineSeq [figSevenRefineSet] s(u, v) = .evicted := by
    intro u v hu hv
    rw [refineSeq_singleton]
    exact refineStep_mk_of_mem_mem (initLabel_apply _) hu hv
  have hdefSix :
      ∀ e ∈ ({s(3, 7), s(4, 8), s(5, 10), s(15, 19), s(16, 20), s(17, 22)} :
          Set (Sym2 (Fin 24))),
        refineSeq [figSevenRefineSet] e = .defKept := by
    intro e he
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact hdef _ _ (by simp [figSevenRefineSet]) (by simp [figSevenRefineSet])
  refine ⟨le_antisymm ?_ ?_, hdefSix⟩
  · let V12 : Finset (Fin 24) := {3, 7, 4, 8, 5, 10, 15, 19, 16, 20, 17, 22}
    let partner : Fin 24 → Fin 24 := fun x ↦
      match x.val with
      | 3 => 7 | 7 => 3 | 4 => 8 | 8 => 4 | 5 => 10 | 10 => 5
      | 15 => 19 | 19 => 15 | 16 => 20 | 20 => 16 | 17 => 22 | 22 => 17
      | _ => x
    have hinv : ∀ x : Fin 24, x ∈ V12 → partner x ∈ V12 ∧ partner (partner x) = x ∧
        figSevenGraph.Adj x (partner x) ∧ x ∉ ({0, 1, 2, 12, 13, 14} : Finset (Fin 24)) ∧
        partner x ∉ ({0, 1, 2, 12, 13, 14} : Finset (Fin 24)) := by decide
    let M : H.Subgraph :=
      { verts := (V12 : Set (Fin 24))
        Adj := fun x y ↦ x ∈ V12 ∧ y = partner x
        adj_sub := fun {x y} ⟨hx, hy⟩ ↦ by
          subst hy
          rw [edgeSubgraph_adj, mem_keptEdges]
          refine ⟨(hinv x hx).2.2.1, (hinv x hx).2.2.1, ?_⟩
          have hxB : x ∉ figSevenRefineSet := by
            simpa [figSevenRefineSet] using (hinv x hx).2.2.2.1
          have hyB : partner x ∉ figSevenRefineSet := by
            simpa [figSevenRefineSet] using (hinv x hx).2.2.2.2
          rw [hdef x (partner x) hxB hyB]
          decide
        edge_vert := fun ⟨hx, _⟩ ↦ hx
        symm.symm := fun x y ⟨hx, hy⟩ ↦ ⟨hy ▸ (hinv x hx).1, by rw [hy, (hinv x hx).2.1]⟩ }
    have hM : M.IsMatching := fun x hx ↦ ⟨partner x, ⟨hx, rfl⟩, fun _ ⟨_, hy⟩ ↦ hy⟩
    have hMax : IsMaximalMatching M := by
      rw [isMaximalMatching_iff]
      refine ⟨hM, fun u v huv ↦ ?_⟩
      rw [edgeSubgraph_adj, mem_keptEdges] at huv
      by_contra hcov
      push Not at hcov
      have hbothB : u ∈ ({0, 1, 2, 12, 13, 14} : Finset (Fin 24)) ∧
          v ∈ ({0, 1, 2, 12, 13, 14} : Finset (Fin 24)) :=
        figSevenGraph_adj_imp (P := fun a b ↦ a ∉ V12 → b ∉ V12 →
          a ∈ ({0, 1, 2, 12, 13, 14} : Finset (Fin 24)) ∧
          b ∈ ({0, 1, 2, 12, 13, 14} : Finset (Fin 24))) (by decide) huv.1 hcov.1 hcov.2
      have huB : u ∈ figSevenRefineSet := by simpa [figSevenRefineSet] using hbothB.1
      have hvB : v ∈ figSevenRefineSet := by simpa [figSevenRefineSet] using hbothB.2
      exact huv.2.2 (hev u v huB hvB)
    have hcard : M.edgeSet.ncard = 6 := by
      have h2 := two_mul_ncard_edgeSet_eq_ncard_verts hM
      have hV12 : V12.card = 12 := by decide
      have hv : M.verts.ncard = 12 := by
        change (V12 : Set (Fin 24)).ncard = 12
        rw [Set.ncard_coe_finset, hV12]
      omega
    have hle := minmaxMatchingSize_le_ncard_edgeSet hMax
    change minmaxMatchingSize H ≤ 6
    omega
  · -- The original perfect matching M* of size 12 survives refinement by B, so minmaxSize H ≥ 6.
    have h12 : 12 ≤ matchingNumber H := by
      let partner : Fin 24 → Fin 24 := fun x ↦
        match x.val with
        | 0 => 3 | 3 => 0 | 1 => 4 | 4 => 1 | 2 => 5 | 5 => 2
        | 6 => 7 | 7 => 6 | 8 => 9 | 9 => 8 | 10 => 11 | 11 => 10
        | 12 => 15 | 15 => 12 | 13 => 16 | 16 => 13 | 14 => 17 | 17 => 14
        | 18 => 19 | 19 => 18 | 20 => 21 | 21 => 20 | 22 => 23 | _ => 22
      have hinv : ∀ x : Fin 24, partner (partner x) = x := by decide
      have hadj : ∀ x : Fin 24, figSevenGraph.Adj x (partner x) := by decide
      have hnotBothB : ∀ x : Fin 24,
          ¬ (x ∈ ({0, 1, 2, 12, 13, 14} : Finset (Fin 24)) ∧
             partner x ∈ ({0, 1, 2, 12, 13, 14} : Finset (Fin 24))) := by decide
      let Mstar : H.Subgraph :=
        { verts := Set.univ
          Adj := fun x y ↦ y = partner x
          adj_sub := fun {x y} h ↦ by
            subst h
            rw [edgeSubgraph_adj, mem_keptEdges, refineSeq_singleton]
            refine ⟨hadj x, hadj x, ?_⟩
            by_cases hx : x ∈ figSevenRefineSet
            · have hy : partner x ∉ figSevenRefineSet := fun hy ↦
                hnotBothB x ⟨by simpa [figSevenRefineSet] using hx,
                  by simpa [figSevenRefineSet] using hy⟩
              rw [refineStep_mk_of_mem_notMem (initLabel_apply _) hx hy]
              decide
            · by_cases hy : partner x ∈ figSevenRefineSet
              · rw [refineStep_mk_of_notMem_mem (initLabel_apply _) hx hy]
                decide
              · rw [refineStep_mk_of_notMem_notMem (initLabel_apply _) hx hy]
                decide
          edge_vert := fun _ ↦ Set.mem_univ _
          symm.symm := fun x y h ↦ by rw [h, hinv] }
      have hM : Mstar.IsMatching := fun x _ ↦ ⟨partner x, rfl, fun _ hy ↦ hy⟩
      have hcard : Mstar.edgeSet.ncard = 12 := by
        have h2 := two_mul_ncard_edgeSet_eq_ncard_verts hM
        have hv : Mstar.verts.ncard = 24 := by simp [Mstar]
        omega
      have hle := ncard_edgeSet_le_matchingNumber hM
      omega
    have h2 := matchingNumber_le_two_mul_minmaxMatchingSize H
    change 6 ≤ minmaxMatchingSize H
    omega

end Section4Examples

end Papers.arxiv_2302_11902
