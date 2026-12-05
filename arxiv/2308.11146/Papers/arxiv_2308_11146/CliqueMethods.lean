module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ke Chen, Adrian Dumitrescu, Andrzej Lingas,
   "Finding Small Complete Subgraphs Efficiently", arXiv:2308.11146,
   https://arxiv.org/abs/2308.11146. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.Computability.Circuit.Arithmetic
public import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.Exponent
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_2308_11146.Defs
public import Papers.arxiv_2308_11146.HybridTriangles
public import Papers.arxiv_2308_11146.RectMatMul

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combinatorial Clique-Counting Reductions and Tripartite Matrix Identities

This module formalizes the exact combinatorial counting identities and circuit-backed matrix
reductions underlying Section 4 (`main.tex:593–646, 845–944`) of Chen, Dumitrescu, and Lingas,
*"Finding Small Complete Subgraphs Efficiently"* (`arXiv:2308.11146`).

## Main definitions

* `Papers.arxiv_2308_11146.commonNeighbors`,
  `Papers.arxiv_2308_11146.commonNeighborhoodSubgraph`: common-neighborhood subgraph `G_2`
  used in the extension method (`main.tex:599–600`).
* `Papers.arxiv_2308_11146.cliqueAuxGraph`: the auxiliary graph `H` whose vertices are
  `j`-cliques of `G`, adjacent when they are disjoint and all cross-edges exist
  (`main.tex:619–623, 927–928`).
* `Papers.arxiv_2308_11146.cliqueCompatMat`, `Papers.arxiv_2308_11146.adjMatReal`,
  `Papers.arxiv_2308_11146.padRectMat`: `0/1` compatibility matrices, real adjacency matrices,
  and zero-padded matrices for fast matrix-multiplication clique counting (`main.tex:642–646`).

## Main results

* `Papers.arxiv_2308_11146.sum_card_cliqueFinset_commonNeighbors`: exact extension identity
  `∑ C₁ ∈ K_{ℓ₁}, #K_{ℓ₂}(G[N(C₁)]) = (ℓ₁ + ℓ₂).choose ℓ₁ * #K_{ℓ₁ + ℓ₂}` (`main.tex:611–612`).
* `Papers.arxiv_2308_11146.factorial_mul_card_cliqueFinset_cliqueAuxGraph`,
  `Papers.arxiv_2308_11146.two_mul_card_edgeFinset_cliqueAuxGraph`,
  `Papers.arxiv_2308_11146.six_mul_card_cliqueFinset_three_cliqueAuxGraph`,
  `Papers.arxiv_2308_11146.twentyfour_mul_card_cliqueFinset_four_cliqueAuxGraph`:
  exact `k`-clique, edge, triangle, and `K_4` identities for `cliqueAuxGraph G j`
  (`main.tex:624–630, 926–930`).
* `Papers.arxiv_2308_11146.trace_cliqueCompatMat_mul_eq`,
  `Papers.arxiv_2308_11146.tripartiteCircuit_count_spec`,
  `Papers.arxiv_2308_11146.squareCircuit_triangle_count_spec`: exact tripartite and Itai–Rodeh
  matrix-product trace identities and verified circuit evaluation (`main.tex:642–646, 845`).
-/

namespace Papers.arxiv_2308_11146

open scoped Finset
open Cslib.Algorithms.Lean Cslib.Circuits Cslib.Circuits.Arithmetic.MatrixMultiplication

public section

/-! ### 1. The Extension Method (`main.tex:593–612`) -/

section ExtensionMethod

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Vertices outside `C` adjacent to every vertex of `C` (`main.tex:599–600`). -/
def commonNeighbors (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) : Finset V :=
  Finset.univ.filter fun v ↦ v ∉ C ∧ ∀ u ∈ C, G.Adj u v

/-- Membership characterization for `commonNeighbors`. -/
theorem mem_commonNeighbors (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) (v : V) :
    v ∈ commonNeighbors G C ↔ v ∉ C ∧ ∀ u ∈ C, G.Adj u v := by
  simp [commonNeighbors]

/-- The induced subgraph `G_2` on `commonNeighbors G C` (`main.tex:599–600`). -/
@[expose] def commonNeighborhoodSubgraph (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) :
    SimpleGraph (commonNeighbors G C : Set V) :=
  G.induce (commonNeighbors G C : Set V)

instance instDecidableRelCommonNeighborhoodSubgraphAdj (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) : DecidableRel (commonNeighborhoodSubgraph G C).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (G.Adj u.1 v.1))

private lemma mem_cliqueFinset_commonNeighborhood_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    {C₁ : Finset V} (hC₁ : G.IsClique (C₁ : Set V)) (ℓ₂ : ℕ)
    (D : Finset (commonNeighbors G C₁ : Set V)) :
    D ∈ (commonNeighborhoodSubgraph G C₁).cliqueFinset ℓ₂ ↔
      Disjoint C₁ (D.map (Function.Embedding.subtype _)) ∧
      G.IsClique ((C₁ ∪ D.map (Function.Embedding.subtype _) : Finset V) : Set V) ∧
      D.card = ℓ₂ := by
  rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff]
  constructor
  · rintro ⟨hDclq, hDcard⟩
    refine ⟨?_, ?_, hDcard⟩
    · rw [Finset.disjoint_left]
      intro u huC huD
      obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp huD
      exact (Finset.mem_filter.mp v.2).2.1 huC
    · intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_union] at hx hy
      rcases hx with hxC | hxD <;> rcases hy with hyC | hyD
      · exact hC₁ hxC hyC hxy
      · obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hyD
        exact (Finset.mem_filter.mp v.2).2.2 x hxC
      · obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hxD
        exact ((Finset.mem_filter.mp u.2).2.2 y hyC).symm
      · obtain ⟨u, huD, rfl⟩ := Finset.mem_map.mp hxD
        obtain ⟨v, hvD, rfl⟩ := Finset.mem_map.mp hyD
        exact hDclq huD hvD fun h ↦ hxy (congrArg Subtype.val h)
  · rintro ⟨_, hUclq, hDcard⟩
    refine ⟨?_, hDcard⟩
    intro u hu v hv huv
    exact hUclq (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨u, hu, rfl⟩))
      (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨v, hv, rfl⟩))
      (fun h ↦ huv (Subtype.ext h))

/-- **Exact extension counting identity (`main.tex:611–612`)**:
summing the number of `K_{ℓ₂}` extensions over all `K_{ℓ₁}` subgraphs counts every `K_{ℓ₁ + ℓ₂}`
exactly `Nat.choose (ℓ₁ + ℓ₂) ℓ₁` times. -/
theorem sum_card_cliqueFinset_commonNeighbors (G : SimpleGraph V) [DecidableRel G.Adj]
    (ℓ₁ ℓ₂ : ℕ) :
    ∑ C₁ ∈ G.cliqueFinset ℓ₁, #((commonNeighborhoodSubgraph G C₁).cliqueFinset ℓ₂) =
      (ℓ₁ + ℓ₂).choose ℓ₁ * #(G.cliqueFinset (ℓ₁ + ℓ₂)) := by
  classical
  let pairs : Finset (Finset V × Finset V) :=
    (G.cliqueFinset (ℓ₁ + ℓ₂)).biUnion fun C ↦ (C.powersetCard ℓ₁).image fun C₁ ↦ (C₁, C)
  have hRHS : #pairs = (ℓ₁ + ℓ₂).choose ℓ₁ * #(G.cliqueFinset (ℓ₁ + ℓ₂)) := by
    rw [Finset.card_biUnion]
    · trans ∑ C ∈ G.cliqueFinset (ℓ₁ + ℓ₂), (ℓ₁ + ℓ₂).choose ℓ₁
      · refine Finset.sum_congr rfl fun C hC ↦ ?_
        have hinj : Function.Injective (fun C₁ : Finset V ↦ (C₁, C)) :=
          fun _ _ h ↦ congrArg Prod.fst h
        rw [Finset.card_image_of_injective _ hinj, Finset.card_powersetCard,
          (SimpleGraph.mem_cliqueFinset_iff.mp hC).2]
      · simp [mul_comm]
    · intro C₁ _ C₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp hp2
      exact hne (congrArg Prod.snd h).symm
  rw [← hRHS]
  have hLHS : ∑ C₁ ∈ G.cliqueFinset ℓ₁, #((commonNeighborhoodSubgraph G C₁).cliqueFinset ℓ₂) =
      ∑ C₁ ∈ G.cliqueFinset ℓ₁, #(pairs.filter fun p ↦ p.1 = C₁) := by
    refine Finset.sum_congr rfl fun C₁ hC₁ ↦ ?_
    have hC₁' := SimpleGraph.mem_cliqueFinset_iff.mp hC₁
    refine Finset.card_bij (fun D _ ↦ (C₁, C₁ ∪ D.map (Function.Embedding.subtype _))) ?_ ?_ ?_
    · intro D hD
      obtain ⟨hdisj, hUclq, hDcard⟩ :=
        (mem_cliqueFinset_commonNeighborhood_iff G hC₁'.1 ℓ₂ D).mp hD
      refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
        ⟨C₁ ∪ D.map (Function.Embedding.subtype _),
        SimpleGraph.mem_cliqueFinset_iff.mpr ⟨hUclq, ?_⟩,
        Finset.mem_image.mpr ⟨C₁, Finset.mem_powersetCard.mpr ⟨Finset.subset_union_left, hC₁'.2⟩,
          rfl⟩⟩, rfl⟩
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, hC₁'.2, hDcard]
    · intro D₁ hD₁ D₂ hD₂ heq
      obtain ⟨hdisj₁, -, -⟩ := (mem_cliqueFinset_commonNeighborhood_iff G hC₁'.1 ℓ₂ D₁).mp hD₁
      obtain ⟨hdisj₂, -, -⟩ := (mem_cliqueFinset_commonNeighborhood_iff G hC₁'.1 ℓ₂ D₂).mp hD₂
      have hu : C₁ ∪ D₁.map (Function.Embedding.subtype _) =
          C₁ ∪ D₂.map (Function.Embedding.subtype _) := congrArg Prod.snd heq
      have hmap : D₁.map (Function.Embedding.subtype _) =
          D₂.map (Function.Embedding.subtype _) := by
        ext x
        have hx : x ∈ C₁ ∪ D₁.map (Function.Embedding.subtype _) ↔
            x ∈ C₁ ∪ D₂.map (Function.Embedding.subtype _) := by rw [hu]
        simp only [Finset.mem_union] at hx
        constructor
        · intro h1
          exact (hx.mp (Or.inr h1)).resolve_left (Finset.disjoint_right.mp hdisj₁ h1)
        · intro h2
          exact (hx.mpr (Or.inr h2)).resolve_left (Finset.disjoint_right.mp hdisj₂ h2)
      exact Finset.map_injective (Function.Embedding.subtype _) hmap
    · intro p hp
      obtain ⟨hpP, hp1⟩ := Finset.mem_filter.mp hp
      obtain ⟨C, hC, hCimg⟩ := Finset.mem_biUnion.mp hpP
      obtain ⟨C₁', hC₁'sub, rfl⟩ := Finset.mem_image.mp hCimg
      dsimp only at hp1
      subst C₁'
      obtain ⟨hCsub, hC₁card⟩ := Finset.mem_powersetCard.mp hC₁'sub
      have hCclq := SimpleGraph.mem_cliqueFinset_iff.mp hC
      let diff : Finset V := C \ C₁
      have hdiff_sub : ∀ v ∈ diff, v ∈ commonNeighbors G C₁ := by
        intro v hv
        obtain ⟨hvC, hvnot⟩ := Finset.mem_sdiff.mp hv
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvnot, fun u hu ↦ ?_⟩
        exact hCclq.1 (hCsub hu) hvC fun heq ↦ hvnot (heq ▸ hu)
      let D : Finset (commonNeighbors G C₁ : Set V) :=
        diff.attach.image fun v ↦ ⟨v.1, hdiff_sub v.1 v.2⟩
      have hDmap : D.map (Function.Embedding.subtype _) = diff := by
        ext x
        simp only [D, Finset.mem_map, Finset.mem_image, Finset.mem_attach, true_and,
          Subtype.exists, Function.Embedding.coe_subtype]
        constructor
        · rintro ⟨a, _, ⟨y, hy, h⟩, hax⟩
          have hyx : y = x := (congrArg Subtype.val h).trans hax
          rwa [← hyx]
        · intro hx
          exact ⟨x, hdiff_sub x hx, ⟨x, hx, rfl⟩, rfl⟩
      have hU : C₁ ∪ diff = C := Finset.union_sdiff_of_subset hCsub
      refine ⟨D, (mem_cliqueFinset_commonNeighborhood_iff G hC₁'.1 ℓ₂ D).mpr ⟨?_, ?_, ?_⟩, ?_⟩
      · rw [hDmap]; exact Finset.disjoint_sdiff
      · rw [hDmap, hU]; exact hCclq.1
      · have hcardD : D.card = diff.card := by
          rw [← Finset.card_map (Function.Embedding.subtype _), hDmap]
        rw [hcardD, Finset.card_sdiff_of_subset hCsub, hCclq.2, hC₁card]
        omega
      · rw [hDmap, hU]
  rw [hLHS, ← Finset.card_biUnion]
  · congr 1
    ext ⟨C₁, C⟩
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, hp, rfl⟩; exact hp
    · intro hp
      obtain ⟨C', hC', hCimg⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨C₁', hC₁'sub, heq⟩ := Finset.mem_image.mp hCimg
      have h1 : C₁' = C₁ := congrArg Prod.fst heq
      have h2 : C' = C := congrArg Prod.snd heq
      subst C₁'; subst C'
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hC₁'sub
      have hCclq := SimpleGraph.mem_cliqueFinset_iff.mp hC'
      exact ⟨C₁, SimpleGraph.mem_cliqueFinset_iff.mpr ⟨hCclq.1.subset hsub, hcard⟩, hp, rfl⟩
  · intro C₁ _ C₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

/-- **Extension detection equivalence (`main.tex:601–603`)**: `G` contains a `K_{ℓ₁ + ℓ₂}` iff some
`K_{ℓ₁}` in `G` has a `K_{ℓ₂}` in its common neighborhood. -/
theorem exists_clique_iff_exists_extension (G : SimpleGraph V) [DecidableRel G.Adj]
    (ℓ₁ ℓ₂ : ℕ) :
    (G.cliqueFinset (ℓ₁ + ℓ₂)).Nonempty ↔
      ∃ C₁ ∈ G.cliqueFinset ℓ₁, ((commonNeighborhoodSubgraph G C₁).cliqueFinset ℓ₂).Nonempty := by
  have hsum := sum_card_cliqueFinset_commonNeighbors G ℓ₁ ℓ₂
  have hch_pos : 0 < (ℓ₁ + ℓ₂).choose ℓ₁ := Nat.choose_pos (Nat.le_add_right ℓ₁ ℓ₂)
  constructor
  · intro hne
    have hpos : 0 < ∑ C₁ ∈ G.cliqueFinset ℓ₁,
        #((commonNeighborhoodSubgraph G C₁).cliqueFinset ℓ₂) := by
      rw [hsum]
      exact Nat.mul_pos hch_pos (Finset.card_pos.mpr hne)
    obtain ⟨C₁, hC₁, hposC₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
    exact ⟨C₁, hC₁, Finset.card_pos.mp (Nat.pos_of_ne_zero hposC₁)⟩
  · rintro ⟨C₁, hC₁, hne₂⟩
    have hpos : 0 < ∑ C ∈ G.cliqueFinset ℓ₁, #((commonNeighborhoodSubgraph G C).cliqueFinset ℓ₂) :=
      lt_of_lt_of_le (Finset.card_pos.mpr hne₂)
        (Finset.single_le_sum
          (f := fun C ↦ #((commonNeighborhoodSubgraph G C).cliqueFinset ℓ₂))
          (fun _ _ ↦ Nat.zero_le _) hC₁)
    rw [hsum] at hpos
    exact Finset.card_pos.mp (Nat.pos_of_mul_pos_left hpos)

/-- **Extension method `TimeM` recurrence (`main.tex:606–612`)**: given a degeneracy ordering of
`G` and a verified `K_{ℓ₂}`-counting procedure on subgraphs running in time `≤ T_sub`, the
extension procedure returns the exact count `#(G.cliqueFinset (ℓ₁ + ℓ₂))` in time at most
`(d^{ℓ₁ - 2} + 1) * m + #K_{ℓ₁} * T_sub`. -/
def extensionCountCliquesM {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ord : Fin n ≃ Fin n) (ℓ₁ ℓ₂ : ℕ)
    (subCount : Finset (Fin n) → TimeM ℕ ℕ) : TimeM ℕ ℕ :=
  let listRes := degeneracyListCliquesM G ord ℓ₁
  let total := ∑ C₁ ∈ listRes.ret, (subCount C₁).ret
  let subTime := ∑ C₁ ∈ listRes.ret, (subCount C₁).time
  ⟨total / (ℓ₁ + ℓ₂).choose ℓ₁, listRes.time + subTime⟩

theorem extensionCountCliquesM_spec {n d ℓ₁ ℓ₂ : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {ord : Fin n ≃ Fin n} (hord : G.IsDegeneracyOrdering d ord) (hℓ₁ : 2 ≤ ℓ₁)
    (subCount : Finset (Fin n) → TimeM ℕ ℕ) (T_sub : ℕ)
    (hret : ∀ C₁ ∈ G.cliqueFinset ℓ₁,
      (subCount C₁).ret = #((commonNeighborhoodSubgraph G C₁).cliqueFinset ℓ₂))
    (htime : ∀ C₁ ∈ G.cliqueFinset ℓ₁, (subCount C₁).time ≤ T_sub) :
    (extensionCountCliquesM G ord ℓ₁ ℓ₂ subCount).ret = #(G.cliqueFinset (ℓ₁ + ℓ₂)) ∧
    (extensionCountCliquesM G ord ℓ₁ ℓ₂ subCount).time ≤
      (d ^ (ℓ₁ - 2) + 1) * #G.edgeFinset + #(G.cliqueFinset ℓ₁) * T_sub := by
  have hlist := degeneracyListCliquesM_ret G ord hℓ₁
  have hlist_time : (degeneracyListCliquesM G ord ℓ₁).time ≤
      (d ^ (ℓ₁ - 2) + 1) * #G.edgeFinset :=
    (degeneracyListCliquesM_time_le G hord (ℓ := ℓ₁)).trans
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.choose_le_pow _ _) 1))
  constructor
  · simp only [extensionCountCliquesM, hlist]
    have hsum : ∑ C₁ ∈ G.cliqueFinset ℓ₁, (subCount C₁).ret =
        (ℓ₁ + ℓ₂).choose ℓ₁ * #(G.cliqueFinset (ℓ₁ + ℓ₂)) := by
      rw [Finset.sum_congr rfl hret, sum_card_cliqueFinset_commonNeighbors]
    rw [hsum, Nat.mul_div_right _ (Nat.choose_pos (Nat.le_add_right ℓ₁ ℓ₂))]
  · simp only [extensionCountCliquesM, hlist]
    have hsub : ∑ C₁ ∈ G.cliqueFinset ℓ₁, (subCount C₁).time ≤ #(G.cliqueFinset ℓ₁) * T_sub := by
      calc ∑ C₁ ∈ G.cliqueFinset ℓ₁, (subCount C₁).time
          ≤ ∑ _C₁ ∈ G.cliqueFinset ℓ₁, T_sub := Finset.sum_le_sum htime
        _ = #(G.cliqueFinset ℓ₁) * T_sub := by simp
    exact Nat.add_le_add hlist_time hsub

end ExtensionMethod

/-- **Side note on `ℓ = 5` extension (`main.tex:864–867`)**: `α^3 * m ≤ 2 * α * m^2` since
`α^2 ≤ 2 * m`, so `O(α^3 * m)` is at least as good as the extension bound `O(α * m^2)`. -/
theorem extension_k5_note {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (arboricity G : ℝ) ^ 3 * (#G.edgeFinset : ℝ) ≤
      2 * (arboricity G : ℝ) * (#G.edgeFinset : ℝ) ^ 2 := by
  have hα : (arboricity G : ℝ) ≤ Real.sqrt (2 * (#G.edgeFinset : ℝ)) :=
    (Nat.cast_le.mpr (arboricity_le_degeneracy G)).trans (degeneracy_le_sqrt_two_mul_edges G)
  have hsq : (arboricity G : ℝ) ^ 2 ≤ 2 * (#G.edgeFinset : ℝ) := by
    have := mul_self_le_mul_self (Nat.cast_nonneg _) hα
    rw [Real.mul_self_sqrt (by positivity)] at this
    linarith
  have hnonneg : 0 ≤ (arboricity G : ℝ) * (#G.edgeFinset : ℝ) := by positivity
  nlinarith

/-! ### 2. Auxiliary Clique Graph `H` and Tripartite Compatibility Matrices -/

section CliqueAuxAndTripartite

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Auxiliary `K_j`-clique graph `H`** (`main.tex:619–623, 927–928`):
vertices are `j`-cliques of `G`, and two distinct `j`-cliques `C₁, C₂` are adjacent in `H` iff
they are disjoint and every vertex in `C₁` is adjacent in `G` to every vertex in `C₂`. -/
def cliqueAuxGraph (G : SimpleGraph V) [DecidableRel G.Adj] (j : ℕ) :
    SimpleGraph (G.cliqueFinset j : Set (Finset V)) where
  Adj u v := u ≠ v ∧ Disjoint u.1 v.1 ∧ ∀ x ∈ u.1, ∀ y ∈ v.1, G.Adj x y
  symm := ⟨fun _ _ ⟨hne, hd, hadj⟩ ↦
    ⟨hne.symm, hd.symm, fun x hx y hy ↦ (hadj y hy x hx).symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _, _⟩ ↦ hne rfl⟩

instance instDecidableRelCliqueAuxGraphAdj (G : SimpleGraph V) [DecidableRel G.Adj] (j : ℕ) :
    DecidableRel (cliqueAuxGraph G j).Adj :=
  fun u v ↦ inferInstanceAs (Decidable
    (u ≠ v ∧ Disjoint u.1 v.1 ∧ ∀ x ∈ u.1, ∀ y ∈ v.1, G.Adj x y))

/-- Equivalence with the union-is-a-clique description (`main.tex:622–623`) for `j ≥ 1`. -/
theorem cliqueAuxGraph_adj_iff_isClique (G : SimpleGraph V) [DecidableRel G.Adj] {j : ℕ}
    (hj : 1 ≤ j) (u v : (G.cliqueFinset j : Set (Finset V))) :
    (cliqueAuxGraph G j).Adj u v ↔
      Disjoint u.1 v.1 ∧ G.IsClique ((u.1 ∪ v.1 : Finset V) : Set V) := by
  have hu := SimpleGraph.mem_cliqueFinset_iff.mp u.2
  have hv := SimpleGraph.mem_cliqueFinset_iff.mp v.2
  constructor
  · rintro ⟨_, hdisj, hcross⟩
    refine ⟨hdisj, ?_⟩
    intro x hx y hy hxy
    rw [Finset.mem_coe, Finset.mem_union] at hx hy
    rcases hx with hxu | hxv <;> rcases hy with hyu | hyv
    · exact hu.1 hxu hyu hxy
    · exact hcross x hxu y hyv
    · exact (hcross y hyu x hxv).symm
    · exact hv.1 hxv hyv hxy
  · rintro ⟨hdisj, hclq⟩
    have hne : u ≠ v := by
      intro heq
      have h0 : u.1 = ∅ := disjoint_self.mp (heq ▸ hdisj)
      have := hu.2
      simp [h0] at this
      omega
    refine ⟨hne, hdisj, fun x hxu y hyv ↦ ?_⟩
    exact hclq (Finset.mem_union_left _ hxu) (Finset.mem_union_right _ hyv)
      (fun h ↦ Finset.disjoint_left.mp hdisj hxu (h ▸ hyv))

/-- Number of ordered partitions of a `(k * j)`-element set into `k` blocks of size `j`:
`∏_{i=1}^{k} (i * j).choose j = (k * j)! / (j!)^k`. -/
def multinomialBlocks : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, j => ((k + 1) * j).choose j * multinomialBlocks k j

theorem multinomialBlocks_pos (k j : ℕ) : 0 < multinomialBlocks k j := by
  induction k with
  | zero => exact Nat.one_pos
  | succ k ih =>
    simp only [multinomialBlocks]
    exact Nat.mul_pos (Nat.choose_pos (by nlinarith)) ih

private def orderedBlockPartitions {W : Type*} [DecidableEq W] (C : Finset W) (k j : ℕ) :
    Finset (Fin k → Finset W) :=
  (Fintype.piFinset fun _ : Fin k ↦ C.powersetCard j).filter fun f ↦
    (∀ a b : Fin k, a ≠ b → Disjoint (f a) (f b)) ∧ Finset.univ.biUnion f = C

private lemma card_orderedBlockPartitions {W : Type*} [DecidableEq W] (C : Finset W) (k j : ℕ)
    (hC : C.card = k * j) : #(orderedBlockPartitions C k j) = multinomialBlocks k j := by
  induction k generalizing C with
  | zero =>
    have hC0 : C = ∅ := Finset.card_eq_zero.mp (by simpa using hC)
    subst hC0
    have huniv : orderedBlockPartitions (∅ : Finset W) 0 j = {Fin.elim0} := by
      ext f
      simp only [orderedBlockPartitions, Finset.mem_filter, Fintype.mem_piFinset,
        Finset.mem_singleton]
      constructor
      · intro _; funext i; exact Fin.elim0 i
      · rintro rfl
        exact ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, by simp⟩
    rw [huniv, Finset.card_singleton, multinomialBlocks]
  | succ k ih =>
    let target : Finset (Σ _ : Finset W, Fin k → Finset W) :=
      (C.powersetCard j).sigma fun A ↦ orderedBlockPartitions (C \ A) k j
    have hcard_target : #target = multinomialBlocks (k + 1) j := by
      rw [Finset.card_sigma]
      have hsum : ∑ A ∈ C.powersetCard j, #(orderedBlockPartitions (C \ A) k j) =
          ∑ _A ∈ C.powersetCard j, multinomialBlocks k j := by
        refine Finset.sum_congr rfl fun A hA ↦ ?_
        obtain ⟨hsub, hAcard⟩ := Finset.mem_powersetCard.mp hA
        refine ih (C \ A) ?_
        rw [Finset.card_sdiff_of_subset hsub, hC, hAcard]
        have : (k + 1) * j = k * j + j := by ring
        omega
      rw [hsum, Finset.sum_const, Finset.card_powersetCard, hC, smul_eq_mul, multinomialBlocks]
    rw [← hcard_target]
    refine Finset.card_bij (fun f _ ↦ ⟨f 0, fun i ↦ f i.succ⟩) ?_ ?_ ?_
    · intro f hf
      obtain ⟨hpi, hdisj, hunion⟩ := Finset.mem_filter.mp hf
      rw [Fintype.mem_piFinset] at hpi
      refine Finset.mem_sigma.mpr ⟨hpi 0, Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩⟩
      · rw [Fintype.mem_piFinset]
        intro i
        obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp (hpi i.succ)
        refine Finset.mem_powersetCard.mpr ⟨Finset.subset_sdiff.mpr ⟨hsub, ?_⟩, hcard⟩
        exact (hdisj 0 i.succ (Fin.succ_ne_zero i).symm).symm
      · intro a b hab
        exact hdisj a.succ b.succ ((Fin.succ_injective _).ne hab)
      · ext x
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_sdiff]
        constructor
        · rintro ⟨i, hxi⟩
          refine ⟨?_, fun hx0 ↦
            Finset.disjoint_left.mp (hdisj 0 i.succ (Fin.succ_ne_zero i).symm) hx0 hxi⟩
          rw [← hunion]
          exact Finset.mem_biUnion.mpr ⟨i.succ, Finset.mem_univ _, hxi⟩
        · rintro ⟨hxC, hx0⟩
          rw [← hunion] at hxC
          obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hxC
          refine Fin.cases (fun h ↦ (hx0 h).elim) (fun i' h ↦ ⟨i', h⟩) i hxi
    · intro f₁ _ f₂ _ heq
      have h0 : f₁ 0 = f₂ 0 := congrArg Sigma.fst heq
      have hsucc : (fun i : Fin k ↦ f₁ i.succ) = (fun i : Fin k ↦ f₂ i.succ) :=
        eq_of_heq (Sigma.mk.inj_iff.mp heq).2
      funext i
      exact Fin.cases h0 (fun i' ↦ congrFun hsucc i') i
    · intro p hp
      obtain ⟨hA, hg⟩ := Finset.mem_sigma.mp hp
      obtain ⟨hAsub, hAcard⟩ := Finset.mem_powersetCard.mp hA
      obtain ⟨hgpi, hgdisj, hgunion⟩ := Finset.mem_filter.mp hg
      rw [Fintype.mem_piFinset] at hgpi
      let f : Fin (k + 1) → Finset W := Fin.cons p.1 p.2
      refine ⟨f, Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩, ?_⟩
      · rw [Fintype.mem_piFinset]
        intro i
        refine Fin.cases ?_ (fun i' ↦ ?_) i
        · exact hA
        · obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp (hgpi i')
          exact Finset.mem_powersetCard.mpr ⟨hsub.trans Finset.sdiff_subset, hcard⟩
      · intro a b hab
        revert hab
        refine Fin.cases ?_ (fun a' ↦ ?_) a <;> refine Fin.cases ?_ (fun b' ↦ ?_) b <;> intro hab
        · exact (hab rfl).elim
        · have hsub := (Finset.mem_powersetCard.mp (hgpi b')).1
          exact (Finset.subset_sdiff.mp hsub).2.symm
        · have hsub := (Finset.mem_powersetCard.mp (hgpi a')).1
          exact (Finset.subset_sdiff.mp hsub).2
        · exact hgdisj a' b' (fun h ↦ hab (congrArg Fin.succ h))
      · ext x
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, f]
        constructor
        · rintro ⟨i, hxi⟩
          refine Fin.cases (fun h ↦ hAsub h) (fun i' h ↦ ?_) i hxi
          exact Finset.sdiff_subset ((Finset.mem_powersetCard.mp (hgpi i')).1 h)
        · intro hxC
          by_cases hxA : x ∈ p.1
          · exact ⟨0, hxA⟩
          · have hxs : x ∈ C \ p.1 := Finset.mem_sdiff.mpr ⟨hxC, hxA⟩
            rw [← hgunion] at hxs
            obtain ⟨i', _, hxi'⟩ := Finset.mem_biUnion.mp hxs
            exact ⟨i'.succ, hxi'⟩
      · exact Sigma.ext (by simp [f]) (heq_of_eq (by funext i; simp [f]))

/-- **General `k`-clique counting identity for `cliqueAuxGraph G j`** (`main.tex:624–630, 926–930`):
for every `j ≥ 1` and every `k : ℕ`,
`k! * #((cliqueAuxGraph G j).cliqueFinset k) =
  multinomialBlocks k j * #(G.cliqueFinset (k * j))`. -/
theorem factorial_mul_card_cliqueFinset_cliqueAuxGraph (G : SimpleGraph V) [DecidableRel G.Adj]
    {j : ℕ} (hj : 1 ≤ j) (k : ℕ) :
    k.factorial * #((cliqueAuxGraph G j).cliqueFinset k) =
      multinomialBlocks k j * #(G.cliqueFinset (k * j)) := by
  classical
  let H := cliqueAuxGraph G j
  let W := (G.cliqueFinset j : Set (Finset V))
  let tuples : Finset (Fin k → W) :=
    Finset.univ.filter fun f ↦ Pairwise fun a b ↦ H.Adj (f a) (f b)
  have hLHS : #tuples = k.factorial * #(H.cliqueFinset k) := by
    let target := (H.cliqueFinset k).sigma fun S ↦
      (Finset.univ.filter fun f : Fin k → W ↦ Function.Injective f ∧ Finset.univ.image f = S)
    have hcard_target : #target = k.factorial * #(H.cliqueFinset k) := by
      rw [Finset.card_sigma]
      have hsum : ∑ S ∈ H.cliqueFinset k,
          #(Finset.univ.filter fun f : Fin k → W ↦ Function.Injective f ∧ Finset.univ.image f = S) =
          ∑ _S ∈ H.cliqueFinset k, k.factorial := by
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        have hScard : S.card = k := (SimpleGraph.mem_cliqueFinset_iff.mp hS).2
        have heq : Fintype.card (Fin k ≃ S) = k.factorial := by
          have e0 : Fin k ≃ S := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
          simpa using Fintype.card_equiv e0
        rw [← heq, ← Finset.card_univ]
        refine Finset.card_bij (fun f hf ↦ ?_) ?_ ?_ ?_
        · have hmem := (Finset.mem_filter.mp hf).2
          have hsub : ∀ i, f i ∈ S := fun i ↦
            hmem.2 ▸ Finset.mem_image_of_mem f (Finset.mem_univ i)
          exact Equiv.ofBijective (fun i ↦ ⟨f i, hsub i⟩)
            ⟨fun a b h ↦ hmem.1 (congrArg Subtype.val h), fun ⟨w, hw⟩ ↦ by
              rw [← hmem.2] at hw
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
              exact ⟨i, rfl⟩⟩
        · intro _ _; exact Finset.mem_univ _
        · intro f₁ _ f₂ _ h
          funext i
          exact congrArg (fun (e : Fin k ≃ S) ↦ (e i).1) h
        · intro e _
          refine ⟨fun i ↦ (e i).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
          · intro a b h
            exact e.injective (Subtype.ext h)
          · ext w
            simp only [Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨i, rfl⟩; exact (e i).2
            · intro hw; exact ⟨e.symm ⟨w, hw⟩, by simp⟩
          · ext i; rfl
      rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [← hcard_target]
    refine Finset.card_bij (fun f _ ↦ ⟨Finset.univ.image f, f⟩) ?_ ?_ ?_
    · intro f hf
      have hpw := (Finset.mem_filter.mp hf).2
      have hinj : Function.Injective f := fun a b h ↦ by
        by_contra hne
        exact (hpw hne).ne h
      refine Finset.mem_sigma.mpr ⟨SimpleGraph.mem_cliqueFinset_iff.mpr ⟨?_, ?_⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj, rfl⟩⟩
      · intro x hx y hy hxy
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hy
        exact hpw (fun h ↦ hxy (h ▸ rfl))
      · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    · intro _ _ _ _ h; exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
    · rintro ⟨S, f⟩ hp
      obtain ⟨hS, hf⟩ := Finset.mem_sigma.mp hp
      obtain ⟨_, hinj, himg⟩ := Finset.mem_filter.mp hf
      have hSclq := (SimpleGraph.mem_cliqueFinset_iff.mp hS).1
      refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a b hab ↦ ?_⟩, ?_⟩
      · exact hSclq (himg ▸ Finset.mem_image_of_mem f (Finset.mem_univ a))
          (himg ▸ Finset.mem_image_of_mem f (Finset.mem_univ b)) (hinj.ne hab)
      · exact Sigma.ext himg (by simp)
  have hRHS : #tuples = multinomialBlocks k j * #(G.cliqueFinset (k * j)) := by
    let target := (G.cliqueFinset (k * j)).sigma fun C ↦ orderedBlockPartitions C k j
    have hcard_target : #target = multinomialBlocks k j * #(G.cliqueFinset (k * j)) := by
      rw [Finset.card_sigma]
      have hsum : ∑ C ∈ G.cliqueFinset (k * j), #(orderedBlockPartitions C k j) =
          ∑ _C ∈ G.cliqueFinset (k * j), multinomialBlocks k j :=
        Finset.sum_congr rfl fun C hC ↦
          card_orderedBlockPartitions C k j (SimpleGraph.mem_cliqueFinset_iff.mp hC).2
      rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [← hcard_target]
    refine Finset.card_bij
      (fun f _ ↦ ⟨Finset.univ.biUnion fun i ↦ (f i).1, fun i ↦ (f i).1⟩) ?_ ?_ ?_
    · intro f hf
      have hpw := (Finset.mem_filter.mp hf).2
      have hdisj : ∀ a b : Fin k, a ≠ b → Disjoint (f a).1 (f b).1 :=
        fun a b hab ↦ (hpw hab).2.1
      set C : Finset V := Finset.univ.biUnion fun i ↦ (f i).1
      have hCclq : G.IsClique (C : Set V) := by
        intro x hx y hy hxy
        obtain ⟨a, _, hxa⟩ := Finset.mem_biUnion.mp hx
        obtain ⟨b, _, hyb⟩ := Finset.mem_biUnion.mp hy
        by_cases hab : a = b
        · subst hab
          exact (SimpleGraph.mem_cliqueFinset_iff.mp (f a).2).1 hxa hyb hxy
        · exact (hpw hab).2.2 x hxa y hyb
      have hCcard : C.card = k * j := by
        rw [Finset.card_biUnion (fun a _ b _ hab ↦ hdisj a b hab)]
        trans ∑ _i : Fin k, j
        · exact Finset.sum_congr rfl fun i _ ↦ (SimpleGraph.mem_cliqueFinset_iff.mp (f i).2).2
        · simp
      refine Finset.mem_sigma.mpr ⟨SimpleGraph.mem_cliqueFinset_iff.mpr ⟨hCclq, hCcard⟩,
        Finset.mem_filter.mpr ⟨?_, hdisj, rfl⟩⟩
      rw [Fintype.mem_piFinset]
      intro i
      refine Finset.mem_powersetCard.mpr ⟨?_, (SimpleGraph.mem_cliqueFinset_iff.mp (f i).2).2⟩
      exact Finset.subset_biUnion_of_mem (u := fun i ↦ (f i).1) (Finset.mem_univ i)
    · intro f₁ _ f₂ _ heq
      have hfun : (fun i ↦ (f₁ i).1) = (fun i ↦ (f₂ i).1) :=
        eq_of_heq (Sigma.mk.inj_iff.mp heq).2
      funext i
      exact Subtype.ext (congrFun hfun i)
    · rintro ⟨C, g⟩ hp
      obtain ⟨hC, hg⟩ := Finset.mem_sigma.mp hp
      have hCclq := (SimpleGraph.mem_cliqueFinset_iff.mp hC).1
      obtain ⟨hgpi, hgdisj, hgunion⟩ := Finset.mem_filter.mp hg
      rw [Fintype.mem_piFinset] at hgpi
      have hgmem : ∀ i, g i ∈ G.cliqueFinset j := fun i ↦ by
        obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp (hgpi i)
        exact SimpleGraph.mem_cliqueFinset_iff.mpr ⟨hCclq.subset hsub, hcard⟩
      let f : Fin k → W := fun i ↦ ⟨g i, hgmem i⟩
      refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a b hab ↦ ?_⟩, ?_⟩
      · have hne : f a ≠ f b := by
          intro h
          have hgab : g a = g b := congrArg Subtype.val h
          have hdisj : Disjoint (g a) (g b) := hgdisj a b hab
          rw [hgab] at hdisj
          have h0 : g b = ∅ := disjoint_self.mp hdisj
          have hcard := (Finset.mem_powersetCard.mp (hgpi b)).2
          simp [h0] at hcard
          omega
        refine ⟨hne, hgdisj a b hab, fun x hxa y hyb ↦ ?_⟩
        have hsubA := (Finset.mem_powersetCard.mp (hgpi a)).1
        have hsubB := (Finset.mem_powersetCard.mp (hgpi b)).1
        exact hCclq (hsubA hxa) (hsubB hyb)
          (fun h ↦ Finset.disjoint_left.mp (hgdisj a b hab) hxa (h ▸ hyb))
      · exact Sigma.ext hgunion (by simp [f])
  rw [← hLHS, hRHS]

/-- **Exact edge count of `cliqueAuxGraph G j`** (`main.tex:928`):
`2 * |E(H)| = (2j).choose j * #K_{2j}(G)`. -/
theorem two_mul_card_edgeFinset_cliqueAuxGraph (G : SimpleGraph V) [DecidableRel G.Adj]
    {j : ℕ} (hj : 1 ≤ j) :
    2 * #(cliqueAuxGraph G j).edgeFinset = (2 * j).choose j * #(G.cliqueFinset (2 * j)) := by
  have h := factorial_mul_card_cliqueFinset_cliqueAuxGraph G hj 2
  rw [card_cliqueFinset_two_eq_card_edgeFinset] at h
  simpa [multinomialBlocks, Nat.factorial] using h

/-- **Exact triangle count of `cliqueAuxGraph G j`** (`main.tex:624–625`):
`6 * #K_3(H) = (3j).choose j * (2j).choose j * #K_{3j}(G)`. -/
theorem six_mul_card_cliqueFinset_three_cliqueAuxGraph (G : SimpleGraph V) [DecidableRel G.Adj]
    {j : ℕ} (hj : 1 ≤ j) :
    6 * #((cliqueAuxGraph G j).cliqueFinset 3) =
      (3 * j).choose j * (2 * j).choose j * #(G.cliqueFinset (3 * j)) := by
  have h := factorial_mul_card_cliqueFinset_cliqueAuxGraph G hj 3
  simpa [multinomialBlocks, Nat.factorial, mul_assoc] using h

/-- **Exact `K_4` count of `cliqueAuxGraph G j`** (`main.tex:926–930`):
`24 * #K_4(H) = (4j).choose j * (3j).choose j * (2j).choose j * #K_{4j}(G)`. -/
theorem twentyfour_mul_card_cliqueFinset_four_cliqueAuxGraph (G : SimpleGraph V)
    [DecidableRel G.Adj] {j : ℕ} (hj : 1 ≤ j) :
    24 * #((cliqueAuxGraph G j).cliqueFinset 4) =
      (4 * j).choose j * (3 * j).choose j * (2 * j).choose j * #(G.cliqueFinset (4 * j)) := by
  have h := factorial_mul_card_cliqueFinset_cliqueAuxGraph G hj 4
  simpa [multinomialBlocks, Nat.factorial, mul_assoc] using h

/-- **General `K_k` detection equivalence for `cliqueAuxGraph G j`** (`main.tex:629–630`):
for every `j ≥ 1` and `k : ℕ`, `H` contains a `K_k` iff `G` contains a `K_{k * j}`. -/
theorem cliqueFinset_cliqueAuxGraph_nonempty_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    {j : ℕ} (hj : 1 ≤ j) (k : ℕ) :
    ((cliqueAuxGraph G j).cliqueFinset k).Nonempty ↔ (G.cliqueFinset (k * j)).Nonempty := by
  have h := factorial_mul_card_cliqueFinset_cliqueAuxGraph G hj k
  have hf := Nat.factorial_pos k
  have hm := multinomialBlocks_pos k j
  simp only [← Finset.card_pos]
  constructor <;> intro hpos
  · exact Nat.pos_of_mul_pos_left (h ▸ Nat.mul_pos hf hpos)
  · exact Nat.pos_of_mul_pos_left (h.symm ▸ Nat.mul_pos hm hpos)

/-- **Tripartite `0/1` compatibility matrix** (`main.tex:642–646`): entry `(C₁, C₂)` is `1` if the
`ℓ₁`-clique `C₁` and `ℓ₂`-clique `C₂` are disjoint and all edges between them are present in `G`,
and `0` otherwise. -/
def cliqueCompatMat (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ₁ ℓ₂ : ℕ) :
    Matrix (G.cliqueFinset ℓ₁ : Set (Finset V)) (G.cliqueFinset ℓ₂ : Set (Finset V)) ℝ :=
  Matrix.of fun C₁ C₂ ↦
    if Disjoint C₁.1 C₂.1 ∧ ∀ x ∈ C₁.1, ∀ y ∈ C₂.1, G.Adj x y then 1 else 0

/-- **Exact tripartite matrix-product trace identity** (`main.tex:642–646`):
multiplying `cliqueCompatMat G ℓ₁ ℓ₂` by `cliqueCompatMat G ℓ₂ ℓ₃` and contracting against
`cliqueCompatMat G ℓ₃ ℓ₁` counts every `(ℓ₁ + ℓ₂ + ℓ₃)`-clique of `G` exactly
`(ℓ₁ + ℓ₂ + ℓ₃).choose ℓ₁ * (ℓ₂ + ℓ₃).choose ℓ₂` times. -/
theorem trace_cliqueCompatMat_mul_eq (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ₁ ℓ₂ ℓ₃ : ℕ) :
    ∑ C₁ : (G.cliqueFinset ℓ₁ : Set (Finset V)),
      ∑ C₃ : (G.cliqueFinset ℓ₃ : Set (Finset V)),
        (cliqueCompatMat G ℓ₁ ℓ₂ * cliqueCompatMat G ℓ₂ ℓ₃) C₁ C₃ *
          cliqueCompatMat G ℓ₃ ℓ₁ C₃ C₁ =
      (((ℓ₁ + ℓ₂ + ℓ₃).choose ℓ₁ * (ℓ₂ + ℓ₃).choose ℓ₂ *
        #(G.cliqueFinset (ℓ₁ + ℓ₂ + ℓ₃)) : ℕ) : ℝ) := by
  classical
  let W₁ := (G.cliqueFinset ℓ₁ : Set (Finset V))
  let W₂ := (G.cliqueFinset ℓ₂ : Set (Finset V))
  let W₃ := (G.cliqueFinset ℓ₃ : Set (Finset V))
  let compat (A B : Finset V) : Prop := Disjoint A B ∧ ∀ x ∈ A, ∀ y ∈ B, G.Adj x y
  let triples : Finset (W₁ × W₂ × W₃) :=
    Finset.univ.filter fun t ↦ compat t.1.1 t.2.1.1 ∧ compat t.2.1.1 t.2.2.1 ∧ compat t.2.2.1 t.1.1
  have hsum_eq : ∑ C₁ : W₁, ∑ C₃ : W₃,
      (cliqueCompatMat G ℓ₁ ℓ₂ * cliqueCompatMat G ℓ₂ ℓ₃) C₁ C₃ *
        cliqueCompatMat G ℓ₃ ℓ₁ C₃ C₁ = (#triples : ℝ) := by
    have h1 : ∑ C₁ : W₁, ∑ C₃ : W₃,
        (cliqueCompatMat G ℓ₁ ℓ₂ * cliqueCompatMat G ℓ₂ ℓ₃) C₁ C₃ *
          cliqueCompatMat G ℓ₃ ℓ₁ C₃ C₁ =
        ∑ C₁ : W₁, ∑ C₂ : W₂, ∑ C₃ : W₃,
          (if compat C₁.1 C₂.1 ∧ compat C₂.1 C₃.1 ∧ compat C₃.1 C₁.1 then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun C₁ _ ↦ ?_
      trans ∑ C₃ : W₃, ∑ C₂ : W₂,
          (if compat C₁.1 C₂.1 ∧ compat C₂.1 C₃.1 ∧ compat C₃.1 C₁.1 then (1 : ℝ) else 0)
      · refine Finset.sum_congr rfl fun C₃ _ ↦ ?_
        rw [Matrix.mul_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun C₂ _ ↦ ?_
        simp only [cliqueCompatMat, Matrix.of_apply, compat]
        split_ifs <;> simp_all
      · exact Finset.sum_comm
    rw [h1]
    simp only [triples, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun C₁ _ ↦ ?_
    rw [Fintype.sum_prod_type]
  rw [hsum_eq]
  congr 1
  let target : Finset (Σ _ : Finset V, Σ _ : Finset V, Finset V) :=
    (G.cliqueFinset (ℓ₁ + ℓ₂ + ℓ₃)).sigma fun C ↦
      (C.powersetCard ℓ₁).sigma fun C₁ ↦ (C \ C₁).powersetCard ℓ₂
  have hcard_target : #target =
      (ℓ₁ + ℓ₂ + ℓ₃).choose ℓ₁ * (ℓ₂ + ℓ₃).choose ℓ₂ * #(G.cliqueFinset (ℓ₁ + ℓ₂ + ℓ₃)) := by
    rw [Finset.card_sigma]
    have hsum : ∑ C ∈ G.cliqueFinset (ℓ₁ + ℓ₂ + ℓ₃),
        #((C.powersetCard ℓ₁).sigma fun C₁ ↦ (C \ C₁).powersetCard ℓ₂) =
        ∑ _C ∈ G.cliqueFinset (ℓ₁ + ℓ₂ + ℓ₃),
          (ℓ₁ + ℓ₂ + ℓ₃).choose ℓ₁ * (ℓ₂ + ℓ₃).choose ℓ₂ := by
      refine Finset.sum_congr rfl fun C hC ↦ ?_
      have hCcard := (SimpleGraph.mem_cliqueFinset_iff.mp hC).2
      rw [Finset.card_sigma]
      have hinner : ∑ C₁ ∈ C.powersetCard ℓ₁, #((C \ C₁).powersetCard ℓ₂) =
          ∑ _C₁ ∈ C.powersetCard ℓ₁, (ℓ₂ + ℓ₃).choose ℓ₂ := by
        refine Finset.sum_congr rfl fun C₁ hC₁ ↦ ?_
        obtain ⟨hsub, hc1⟩ := Finset.mem_powersetCard.mp hC₁
        rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hsub, hCcard, hc1]
        congr 1
        omega
      rw [hinner, Finset.sum_const, Finset.card_powersetCard, hCcard, smul_eq_mul]
    rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [← hcard_target]
  refine Finset.card_bij (fun t _ ↦ ⟨t.1.1 ∪ t.2.1.1 ∪ t.2.2.1, ⟨t.1.1, t.2.1.1⟩⟩) ?_ ?_ ?_
  · intro ⟨C₁, C₂, C₃⟩ ht
    obtain ⟨⟨hd12, ha12⟩, ⟨hd23, ha23⟩, ⟨hd31, ha31⟩⟩ := (Finset.mem_filter.mp ht).2
    have hc1 := SimpleGraph.mem_cliqueFinset_iff.mp C₁.2
    have hc2 := SimpleGraph.mem_cliqueFinset_iff.mp C₂.2
    have hc3 := SimpleGraph.mem_cliqueFinset_iff.mp C₃.2
    have hd12_3 : Disjoint (C₁.1 ∪ C₂.1) C₃.1 := Finset.disjoint_union_left.mpr ⟨hd31.symm, hd23⟩
    have hclq : G.IsClique ((C₁.1 ∪ C₂.1 ∪ C₃.1 : Finset V) : Set V) := by
      intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_union, Finset.mem_union] at hx hy
      rcases hx with (hx1 | hx2) | hx3 <;> rcases hy with (hy1 | hy2) | hy3
      · exact hc1.1 hx1 hy1 hxy
      · exact ha12 x hx1 y hy2
      · exact (ha31 y hy3 x hx1).symm
      · exact (ha12 y hy1 x hx2).symm
      · exact hc2.1 hx2 hy2 hxy
      · exact ha23 x hx2 y hy3
      · exact ha31 x hx3 y hy1
      · exact (ha23 y hy2 x hx3).symm
      · exact hc3.1 hx3 hy3 hxy
    have hcard : (C₁.1 ∪ C₂.1 ∪ C₃.1).card = ℓ₁ + ℓ₂ + ℓ₃ := by
      rw [Finset.card_union_of_disjoint hd12_3, Finset.card_union_of_disjoint hd12,
        hc1.2, hc2.2, hc3.2]
    refine Finset.mem_sigma.mpr ⟨SimpleGraph.mem_cliqueFinset_iff.mpr ⟨hclq, hcard⟩,
      Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, hc1.2⟩,
        Finset.mem_powersetCard.mpr ⟨?_, hc2.2⟩⟩⟩
    · exact Finset.subset_union_left.trans Finset.subset_union_left
    · refine Finset.subset_sdiff.mpr ⟨Finset.subset_union_right.trans Finset.subset_union_left,
        hd12.symm⟩
  · intro ⟨A₁, A₂, A₃⟩ hA ⟨B₁, B₂, B₃⟩ hB heq
    obtain ⟨⟨hdA12, _⟩, ⟨hdA23, _⟩, ⟨hdA31, _⟩⟩ := (Finset.mem_filter.mp hA).2
    obtain ⟨⟨hdB12, _⟩, ⟨hdB23, _⟩, ⟨hdB31, _⟩⟩ := (Finset.mem_filter.mp hB).2
    have hU : A₁.1 ∪ A₂.1 ∪ A₃.1 = B₁.1 ∪ B₂.1 ∪ B₃.1 := congrArg Sigma.fst heq
    have h12 : (⟨A₁.1, A₂.1⟩ : Σ _ : Finset V, Finset V) = ⟨B₁.1, B₂.1⟩ :=
      eq_of_heq (Sigma.mk.inj_iff.mp heq).2
    have h1 : A₁.1 = B₁.1 := congrArg Sigma.fst h12
    have h2 : A₂.1 = B₂.1 := eq_of_heq (Sigma.mk.inj_iff.mp h12).2
    have h3 : A₃.1 = B₃.1 := by
      have hdA : Disjoint (A₁.1 ∪ A₂.1) A₃.1 := Finset.disjoint_union_left.mpr ⟨hdA31.symm, hdA23⟩
      have hdB : Disjoint (B₁.1 ∪ B₂.1) B₃.1 := Finset.disjoint_union_left.mpr ⟨hdB31.symm, hdB23⟩
      ext x
      have hx : x ∈ A₁.1 ∪ A₂.1 ∪ A₃.1 ↔ x ∈ B₁.1 ∪ B₂.1 ∪ B₃.1 := by rw [hU]
      simp only [Finset.mem_union] at hx
      constructor
      · intro hA3
        have hnot : x ∉ A₁.1 ∪ A₂.1 := Finset.disjoint_right.mp hdA hA3
        rw [h1, h2] at hnot
        have : x ∈ B₁.1 ∪ B₂.1 ∨ x ∈ B₃.1 := by
          simpa [Finset.mem_union] using hx.mp (Or.inr hA3)
        exact this.resolve_left hnot
      · intro hB3
        have hnot : x ∉ B₁.1 ∪ B₂.1 := Finset.disjoint_right.mp hdB hB3
        rw [← h1, ← h2] at hnot
        have : x ∈ A₁.1 ∪ A₂.1 ∨ x ∈ A₃.1 := by
          simpa [Finset.mem_union] using hx.mpr (Or.inr hB3)
        exact this.resolve_left hnot
    exact Prod.ext (Subtype.ext h1) (Prod.ext (Subtype.ext h2) (Subtype.ext h3))
  · rintro ⟨C, ⟨C₁, C₂⟩⟩ hp
    obtain ⟨hC, hp2⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hC₁, hC₂⟩ := Finset.mem_sigma.mp hp2
    have hCclq := SimpleGraph.mem_cliqueFinset_iff.mp hC
    obtain ⟨hsub1, hcard1⟩ := Finset.mem_powersetCard.mp hC₁
    obtain ⟨hsub2, hcard2⟩ := Finset.mem_powersetCard.mp hC₂
    have hsub2C : C₂ ⊆ C := hsub2.trans Finset.sdiff_subset
    have hd12 : Disjoint C₁ C₂ := (Finset.subset_sdiff.mp hsub2).2.symm
    let C₃ : Finset V := (C \ C₁) \ C₂
    have hsub3C : C₃ ⊆ C := Finset.sdiff_subset.trans Finset.sdiff_subset
    have hcard3 : C₃.card = ℓ₃ := by
      rw [Finset.card_sdiff_of_subset hsub2, Finset.card_sdiff_of_subset hsub1,
        hCclq.2, hcard1, hcard2]
      omega
    have hd23 : Disjoint C₂ C₃ := Finset.disjoint_sdiff
    have hd31 : Disjoint C₃ C₁ :=
      (Finset.disjoint_sdiff (s := C₁) (t := C)).symm.mono_left Finset.sdiff_subset
    have hU : C₁ ∪ C₂ ∪ C₃ = C := by
      rw [Finset.union_assoc, Finset.union_sdiff_of_subset hsub2,
        Finset.union_sdiff_of_subset hsub1]
    have hm1 : C₁ ∈ G.cliqueFinset ℓ₁ :=
      SimpleGraph.mem_cliqueFinset_iff.mpr ⟨hCclq.1.subset hsub1, hcard1⟩
    have hm2 : C₂ ∈ G.cliqueFinset ℓ₂ :=
      SimpleGraph.mem_cliqueFinset_iff.mpr ⟨hCclq.1.subset hsub2C, hcard2⟩
    have hm3 : C₃ ∈ G.cliqueFinset ℓ₃ :=
      SimpleGraph.mem_cliqueFinset_iff.mpr ⟨hCclq.1.subset hsub3C, hcard3⟩
    refine ⟨(⟨C₁, hm1⟩, ⟨C₂, hm2⟩, ⟨C₃, hm3⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨hd12, fun x hx y hy ↦ hCclq.1 (hsub1 hx) (hsub2C hy)
        (fun h ↦ Finset.disjoint_left.mp hd12 hx (h ▸ hy))⟩,
      ⟨hd23, fun x hx y hy ↦ hCclq.1 (hsub2C hx) (hsub3C hy)
        (fun h ↦ Finset.disjoint_left.mp hd23 hx (h ▸ hy))⟩,
      ⟨hd31, fun x hx y hy ↦ hCclq.1 (hsub3C hx) (hsub1 hy)
        (fun h ↦ Finset.disjoint_left.mp hd31 hx (h ▸ hy))⟩⟩, ?_⟩
    exact Sigma.ext hU (by simp)

/-- Real `0/1` adjacency matrix of a decidable finite simple graph. -/
def adjMatReal (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  Matrix.of fun u v ↦ if G.Adj u v then 1 else 0

/-- **Itai–Rodeh trace identity (`main.tex:845`)**: `tr(A^3) = 6 * #K_3(G)`. -/
theorem itaiRodeh_trace_eq (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ u : V, ∑ v : V, (adjMatReal G * adjMatReal G) u v * adjMatReal G v u =
      6 * (#(G.cliqueFinset 3) : ℝ) := by
  classical
  let e : V ≃ (G.cliqueFinset 1 : Set (Finset V)) :=
    { toFun := fun v ↦ ⟨{v}, SimpleGraph.mem_cliqueFinset_iff.mpr
        ⟨by simp [SimpleGraph.IsClique], Finset.card_singleton v⟩⟩
      invFun := fun C ↦
        (Finset.card_eq_one.mp (SimpleGraph.mem_cliqueFinset_iff.mp C.2).2).choose
      left_inv := fun v ↦ by
        have h := (Finset.card_eq_one.mp (Finset.card_singleton v)).choose_spec
        exact Finset.singleton_injective h.symm
      right_inv := fun C ↦ by
        apply Subtype.ext
        exact (Finset.card_eq_one.mp (SimpleGraph.mem_cliqueFinset_iff.mp C.2).2).choose_spec.symm }
  have hcompat : ∀ u v : V, cliqueCompatMat G 1 1 (e u) (e v) = adjMatReal G u v := by
    intro u v
    simp only [cliqueCompatMat, adjMatReal, Matrix.of_apply, e, Equiv.coe_fn_mk,
      Finset.disjoint_singleton, Finset.mem_singleton, forall_eq]
    by_cases huv : G.Adj u v
    · simp [huv, huv.ne]
    · simp [huv]
  have htrace := trace_cliqueCompatMat_mul_eq G 1 1 1
  have hch : ((1 + 1 + 1).choose 1 * (1 + 1).choose 1 : ℕ) = 6 := by decide
  rw [hch] at htrace
  rw [← show ((6 * #(G.cliqueFinset 3) : ℕ) : ℝ) = 6 * (#(G.cliqueFinset 3) : ℝ) by push_cast; rfl]
  rw [← htrace]
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Matrix.mul_apply, Matrix.mul_apply, ← e.sum_comp, hcompat]
  congr 1
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [hcompat, hcompat]

/-- Zero-padding of a rectangular real matrix indexed by `α × β` into `Fin P × Fin Q` via
enumerations `eα : Fin m ≃ α`, `eβ : Fin k ≃ β`. -/
@[expose] def padRectMat {α β : Type*} {m k : ℕ} (P Q : ℕ) (eα : Fin m ≃ α) (eβ : Fin k ≃ β)
    (A : Matrix α β ℝ) : Matrix (Fin P) (Fin Q) ℝ :=
  Matrix.of fun i j ↦
    if h : i.1 < m ∧ j.1 < k then A (eα ⟨i.1, h.1⟩) (eβ ⟨j.1, h.2⟩) else 0

/-- Indexing `padRectMat` on the active `Fin m × Fin k` block recovers the original matrix. -/
theorem padRectMat_castLE {α β : Type*} {m k P Q : ℕ} (eα : Fin m ≃ α) (eβ : Fin k ≃ β)
    (hm : m ≤ P) (hk : k ≤ Q) (A : Matrix α β ℝ) (i : Fin m) (j : Fin k) :
    padRectMat P Q eα eβ A (Fin.castLE hm i) (Fin.castLE hk j) = A (eα i) (eβ j) := by
  simp [padRectMat, i.isLt, j.isLt]

/-- Entries of `padRectMat` in rows `i ≥ m` vanish. -/
theorem padRectMat_eq_zero_of_row_ge {α β : Type*} {m k P Q : ℕ} (eα : Fin m ≃ α) (eβ : Fin k ≃ β)
    (A : Matrix α β ℝ) {i : Fin P} (hi : ¬ i.1 < m) (j : Fin Q) :
    padRectMat P Q eα eβ A i j = 0 := by
  simp [padRectMat, hi]

/-- Entries of `padRectMat` in columns `j ≥ k` vanish. -/
theorem padRectMat_eq_zero_of_col_ge {α β : Type*} {m k P Q : ℕ} (eα : Fin m ≃ α) (eβ : Fin k ≃ β)
    (A : Matrix α β ℝ) (i : Fin P) {j : Fin Q} (hj : ¬ j.1 < k) :
    padRectMat P Q eα eβ A i j = 0 := by
  simp [padRectMat, hj]

/-- Tripartite compatibility trace evaluated by a rectangular matrix-multiplication circuit `C`
on the zero-padded `ℓ₁, ℓ₂, ℓ₃`-clique compatibility matrices of `G`. -/
@[expose] noncomputable def tripartiteCliqueTrace (G : SimpleGraph V) [DecidableRel G.Adj]
    {ℓ₁ ℓ₂ ℓ₃ P Q R : ℕ}
    (e₁ : Fin #(G.cliqueFinset ℓ₁) ≃ (G.cliqueFinset ℓ₁ : Set (Finset V)))
    (e₂ : Fin #(G.cliqueFinset ℓ₂) ≃ (G.cliqueFinset ℓ₂ : Set (Finset V)))
    (e₃ : Fin #(G.cliqueFinset ℓ₃) ≃ (G.cliqueFinset ℓ₃ : Set (Finset V)))
    (C : Circuit (arithSignature ℝ) (P * Q + Q * R) (P * R)) : ℝ :=
  let A := padRectMat P Q e₁ e₂ (cliqueCompatMat G ℓ₁ ℓ₂)
  let B := padRectMat Q R e₂ e₃ (cliqueCompatMat G ℓ₂ ℓ₃)
  let D := padRectMat R P e₃ e₁ (cliqueCompatMat G ℓ₃ ℓ₁)
  ∑ i : Fin P, ∑ l : Fin R,
    C.eval (arithInterpretation ℝ) (rectMatrixInputs ℝ A B) (finProdFinEquiv (i, l)) * D l i

theorem padRectMat_mul_castLE {α β γ : Type*} [Fintype β] {m k r P Q R : ℕ}
    (eα : Fin m ≃ α) (eβ : Fin k ≃ β) (eγ : Fin r ≃ γ)
    (hm : m ≤ P) (hk : k ≤ Q) (hr : r ≤ R)
    (A : Matrix α β ℝ) (B : Matrix β γ ℝ) (i : Fin m) (l : Fin r) :
    (padRectMat P Q eα eβ A * padRectMat Q R eβ eγ B) (Fin.castLE hm i) (Fin.castLE hr l) =
      (A * B) (eα i) (eγ l) := by
  rw [Matrix.mul_apply, Matrix.mul_apply, ← eβ.sum_comp]
  have hsub : (Finset.univ : Finset (Fin k)).map (Fin.castLEEmb hk) ⊆ Finset.univ :=
    Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [padRectMat, Fin.castLEEmb, i.isLt, j.isLt, l.isLt]
  · intro q _ hq
    have hge : ¬ q.1 < k := by
      intro hlt
      exact hq (Finset.mem_map.mpr ⟨⟨q.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [padRectMat, hge]

/-- **Verified rectangular-circuit tripartite clique counting** (`main.tex:642–646`):
evaluating any arithmetic circuit `C` satisfying `ComputesRectMatMul ℝ C` on the zero-padded
compatibility matrices `cliqueCompatMat G ℓ₁ ℓ₂` and `cliqueCompatMat G ℓ₂ ℓ₃` and contracting
against `cliqueCompatMat G ℓ₃ ℓ₁` recovers `(ℓ₁+ℓ₂+ℓ₃).choose ℓ₁ * (ℓ₂+ℓ₃).choose ℓ₂ * #K_ℓ`
exactly. -/
theorem tripartiteCircuit_count_spec (G : SimpleGraph V) [DecidableRel G.Adj]
    {ℓ₁ ℓ₂ ℓ₃ P Q R : ℕ}
    (e₁ : Fin #(G.cliqueFinset ℓ₁) ≃ (G.cliqueFinset ℓ₁ : Set (Finset V)))
    (e₂ : Fin #(G.cliqueFinset ℓ₂) ≃ (G.cliqueFinset ℓ₂ : Set (Finset V)))
    (e₃ : Fin #(G.cliqueFinset ℓ₃) ≃ (G.cliqueFinset ℓ₃ : Set (Finset V)))
    (hP : #(G.cliqueFinset ℓ₁) ≤ P) (hQ : #(G.cliqueFinset ℓ₂) ≤ Q)
    (hR : #(G.cliqueFinset ℓ₃) ≤ R)
    {C : Circuit (arithSignature ℝ) (P * Q + Q * R) (P * R)}
    (hC : ComputesRectMatMul ℝ C) :
    tripartiteCliqueTrace G e₁ e₂ e₃ C =
      (((ℓ₁ + ℓ₂ + ℓ₃).choose ℓ₁ * (ℓ₂ + ℓ₃).choose ℓ₂ *
        #(G.cliqueFinset (ℓ₁ + ℓ₂ + ℓ₃)) : ℕ) : ℝ) := by
  dsimp only [tripartiteCliqueTrace]
  set A := padRectMat P Q e₁ e₂ (cliqueCompatMat G ℓ₁ ℓ₂)
  set B := padRectMat Q R e₂ e₃ (cliqueCompatMat G ℓ₂ ℓ₃)
  set D := padRectMat R P e₃ e₁ (cliqueCompatMat G ℓ₃ ℓ₁)
  have heval : ∀ i l,
      C.eval (arithInterpretation ℝ) (rectMatrixInputs ℝ A B) (finProdFinEquiv (i, l)) =
        (A * B) i l := fun i l ↦ by
    rw [congrFun (hC A B) (finProdFinEquiv (i, l)), rectEntry_finProdFinEquiv]
  simp_rw [heval]
  rw [← trace_cliqueCompatMat_mul_eq G ℓ₁ ℓ₂ ℓ₃]
  rw [← e₁.sum_comp]
  have hsubP : (Finset.univ : Finset (Fin #(G.cliqueFinset ℓ₁))).map (Fin.castLEEmb hP) ⊆
      Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsubP]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← e₃.sum_comp]
    have hsubR : (Finset.univ : Finset (Fin #(G.cliqueFinset ℓ₃))).map (Fin.castLEEmb hR) ⊆
        Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsubR]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      change (A * B) (Fin.castLE hP i) (Fin.castLE hR l) *
          D (Fin.castLE hR l) (Fin.castLE hP i) = _
      rw [padRectMat_mul_castLE e₁ e₂ e₃ hP hQ hR]
      simp [D, padRectMat, i.isLt, l.isLt]
    · intro l _ hl
      have hge : ¬ l.1 < #(G.cliqueFinset ℓ₃) := fun hlt ↦
        hl (Finset.mem_map.mpr ⟨⟨l.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [D, padRectMat, hge]
  · intro i _ hi
    have hge : ¬ i.1 < #(G.cliqueFinset ℓ₁) := fun hlt ↦
      hi (Finset.mem_map.mpr ⟨⟨i.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    simp [D, padRectMat, hge]

/-- **Verified square-circuit triangle counting** (`main.tex:845`):
evaluating any `ComputesMatMul ℝ` circuit on `adjMatReal (G.comap e)` recovers `6 * #K_3(G)`. -/
theorem squareCircuit_triangle_count_spec (G : SimpleGraph V) [DecidableRel G.Adj]
    {N : ℕ} (e : Fin N ≃ V)
    {C : Circuit (arithSignature ℝ) (N * N + N * N) (N * N)}
    (hC : ComputesMatMul ℝ C) :
    let A := adjMatReal (G.comap e)
    ∑ i : Fin N, ∑ j : Fin N,
        C.eval (arithInterpretation ℝ) (matrixInputs ℝ A A)
          (finProdFinEquiv (i, j)) * A j i =
      6 * (#(G.cliqueFinset 3) : ℝ) := by
  intro A
  have heval : ∀ i j,
      C.eval (arithInterpretation ℝ) (matrixInputs ℝ A A) (finProdFinEquiv (i, j)) =
        (A * A) i j := fun i j ↦ by
    rw [congrFun (hC A A) (finProdFinEquiv (i, j))]
    simp [entry]
  simp_rw [heval]
  rw [itaiRodeh_trace_eq (G.comap e)]
  congr 1
  have hcard : #((G.comap e).cliqueFinset 3) = #(G.cliqueFinset 3) := by
    refine Finset.card_bij (fun (S : Finset (Fin N)) _ ↦ S.image e) ?_ ?_ ?_
    · intro S hS
      have hS' := SimpleGraph.mem_cliqueFinset_iff.mp hS
      refine SimpleGraph.mem_cliqueFinset_iff.mpr ⟨?_, ?_⟩
      · intro x hx y hy hxy
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
        exact hS'.1 ha hb (fun h ↦ hxy (h ▸ rfl))
      · rw [Finset.card_image_of_injective _ e.injective, hS'.2]
    · intro _ _ _ _ h; exact Finset.image_injective e.injective h
    · intro T hT
      have hT' := SimpleGraph.mem_cliqueFinset_iff.mp hT
      refine ⟨T.image e.symm, SimpleGraph.mem_cliqueFinset_iff.mpr ⟨?_, ?_⟩, ?_⟩
      · intro a ha b hb hab
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
        change G.Adj (e (e.symm x)) (e (e.symm y))
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact hT'.1 hx hy (fun h ↦ hab (h ▸ rfl))
      · rw [Finset.card_image_of_injective _ e.symm.injective, hT'.2]
      · ext x; simp
  exact_mod_cast hcard

end CliqueAuxAndTripartite

end

end Papers.arxiv_2308_11146
