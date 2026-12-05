module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Lower Bounds for
   Non-Adaptive Shortest Path Relaxation", arXiv:2305.09230, https://arxiv.org/abs/2305.09230.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_09230.NetworkBounds
public import Papers.arxiv_2305_09230.YaoMinimax

import Cslib.Probability.PMF
import CslibFrontier.Probability.Minimax
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Lower Bound Reduction from Rearrangeable Non-Blocking Networks (Section 4)

This module formalizes the graph-and-distribution construction in the proof of Theorem 3
(`main.tex:232-240`) of David Eppstein's *Lower Bounds for Non-Adaptive Shortest Path Relaxation*
(`arXiv:2305.09230`):

* `network_graph_lower_bound`: given any rearrangeable non-blocking network `N` of capacity
  `c ≥ 4` (`v ≤ n` vertices, `NoEdgeOutToIn`) and degree `1 ≤ d ≤ c` with
  `edgeCount N.graph + c * d ≤ m ≤ 2 * Nat.choose n 2`, constructs a loopless `n`-vertex, `m`-edge
  digraph `G` with source `s` and hard weight distribution `D` forcing expected reduced cost and
  deterministic relaxation length at least `((c / 4) * (c * d)) / 4`, and forcing every randomized
  algorithm with failure probability `≤ δ < 1 / 4` to use at least `(1 / 4 - δ) * ((c / 4) * c * d)`
  steps.
* `exists_small_graph_lower_bound`: base-case `1`-step lower bound on loopless `n`-vertex,
  `m`-edge digraphs for all `2 ≤ n` and `n ≤ m ≤ 2 * Nat.choose n 2`.
-/

public section

namespace Papers.arxiv_2305_09230

open scoped ENNReal
open Cslib.Probability

/-! ### Helper Lemmas on `PMF` Expectations and Binomial Identity -/

/-- Exact identity `2 * Nat.choose n 2 = n * (n - 1)`. -/
theorem two_mul_choose_two (n : ℕ) : 2 * Nat.choose n 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]
  have heven : Even (n * (n - 1)) := Nat.even_mul_pred_self n
  obtain ⟨q, hq⟩ := heven
  omega

/-- Change of variables for expectations along `PMF.bind` in `ℝ≥0∞`. -/
private theorem pmf_tsum_bind_mul {α β : Type*} (μ : PMF α) (f : α → PMF β) (g : β → ℝ≥0∞) :
    ∑' b, (μ.bind f) b * g b = ∑' a, μ a * ∑' b, f a b * g b := by
  have h1 : ∀ b, (μ.bind f) b * g b = ∑' a, μ a * (f a b * g b) := by
    intro b
    rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun a ↦ ?_
    ring
  simp_rw [h1]
  rw [tsum_comm]
  refine tsum_congr fun a ↦ ?_
  rw [ENNReal.tsum_mul_left]

/-- Expectation of a function under `Cslib.Probability.PMF.uniformOfFinset`. -/
private theorem tsum_uniformOfFinset_mul {α : Type*}
    (S : Finset α) (hS : S.Nonempty) (g : α → ℝ≥0∞) :
    ∑' a, Cslib.Probability.PMF.uniformOfFinset S hS a * g a =
      (S.card : ℝ≥0∞)⁻¹ * ∑ a ∈ S, g a := by
  classical
  rw [tsum_eq_sum (s := S) (fun a ha ↦ by
    rw [Cslib.Probability.PMF.uniformOfFinset_apply, ite_eq_right ha, zero_mul])]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [Cslib.Probability.PMF.uniformOfFinset_apply, ite_eq_left ha]

/-! ### Part 1: Augmented Graph Construction (`N` + Circulant Biregular `B` + Padding) -/

/-- Output vertex index `j : Fin c` of a circulant bipartite edge `(j, r) : Fin c × Fin d`. -/
private def bOutIdx {c d : ℕ} (e : Fin c × Fin d) : Fin c := e.1

/-- Input vertex index `(j + r) % c : Fin c` of a circulant bipartite edge `(j, r)`. -/
private def bInIdx {c d : ℕ} (hc : 0 < c) (e : Fin c × Fin d) : Fin c :=
  ⟨(e.1.1 + e.2.1) % c, Nat.mod_lt _ hc⟩

/-- Distinct pairs `(j, r) : Fin c × Fin d` (`d ≤ c`) produce distinct endpoint pairs
`(bOutIdx e, bInIdx hc e)`. -/
private theorem bEdge_endpoints_injective {c d : ℕ} (hc : 0 < c) (hdc : d ≤ c)
    {e₁ e₂ : Fin c × Fin d}
    (h1 : bOutIdx e₁ = bOutIdx e₂) (h2 : bInIdx hc e₁ = bInIdx hc e₂) :
    e₁ = e₂ := by
  have hj : e₁.1 = e₂.1 := h1
  have hmod : (e₁.1.1 + e₁.2.1) % c = (e₂.1.1 + e₂.2.1) % c := congrArg Fin.val h2
  rw [hj] at hmod
  have hr1 : e₁.2.1 < c := lt_of_lt_of_le e₁.2.2 hdc
  have hr2 : e₂.2.1 < c := lt_of_lt_of_le e₂.2.2 hdc
  have hr : e₁.2.1 = e₂.2.1 := by
    by_cases hA : e₂.1.1 + e₁.2.1 < c <;> by_cases hB : e₂.1.1 + e₂.2.1 < c
    · rw [Nat.mod_eq_of_lt hA, Nat.mod_eq_of_lt hB] at hmod; omega
    · rw [Nat.mod_eq_of_lt hA, Nat.mod_eq_sub_mod (by omega),
        Nat.mod_eq_of_lt (by omega)] at hmod
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt hB] at hmod
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
      omega
  exact Prod.ext hj (Fin.ext hr)

/-- Given a directed network `N : DirectedNetwork (Fin v) c` with `NoEdgeOutToIn`, embed `N` into
`Fin n` (`v ≤ n`), add the `c * d` edges of the `d`-regular circulant bipartite digraph `B` from
outputs to inputs (`d ≤ c`), and pad with additional loopless edges to reach exact edge count `m`
(`edgeCount N.graph + c * d ≤ m ≤ 2 * Nat.choose n 2`). -/
private theorem exists_augmented_graph {v c d n m : ℕ}
    (N : DirectedNetwork (Fin v) c) (hout : N.NoEdgeOutToIn)
    (hv : v ≤ n) (hc : 0 < c) (hdc : d ≤ c)
    (hm_lo : edgeCount N.graph + c * d ≤ m) (hm_hi : m ≤ 2 * Nat.choose n 2) :
    ∃ G : Digraph (Fin n),
      (∀ u, ¬ G.Adj u u) ∧
      edgeCount G = m ∧
      (∀ x y : Fin v, N.graph.Adj x y → G.Adj (Fin.castLE hv x) (Fin.castLE hv y)) ∧
      (∀ e : Fin c × Fin d,
        G.Adj (Fin.castLE hv (N.outputs (bOutIdx e)))
          (Fin.castLE hv (N.inputs (bInIdx hc e)))) := by
  classical
  let emb : Fin v ↪ Fin n := Fin.castLEEmb hv
  let fN : DirEdge N.graph → Fin n × Fin n := fun e ↦ (emb e.src, emb e.dst)
  have hfN_inj : Function.Injective fN := by
    intro e₁ e₂ h
    simp only [fN, Prod.mk.injEq] at h
    exact DirEdge.ext (emb.injective h.1) (emb.injective h.2)
  let fB : Fin c × Fin d → Fin n × Fin n :=
    fun e ↦ (emb (N.outputs (bOutIdx e)), emb (N.inputs (bInIdx hc e)))
  have hfB_inj : Function.Injective fB := by
    intro e₁ e₂ h
    simp only [fB, Prod.mk.injEq] at h
    exact bEdge_endpoints_injective hc hdc
      (N.outputs.injective (emb.injective h.1))
      (N.inputs.injective (emb.injective h.2))
  have : Fintype (DirEdge N.graph) := Fintype.ofFinite _
  let EN : Finset (Fin n × Fin n) := Finset.univ.image fN
  let EB : Finset (Fin n × Fin n) := Finset.univ.image fB
  have hEN_card : EN.card = edgeCount N.graph := by
    rw [Finset.card_image_of_injective _ hfN_inj, Finset.card_univ, edgeCount_eq_card]
  have hEB_card : EB.card = c * d := by
    rw [Finset.card_image_of_injective _ hfB_inj, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hdisj_NB : Disjoint EN EB := by
    rw [Finset.disjoint_left]
    intro p hpN hpB
    obtain ⟨eN, _, rfl⟩ := Finset.mem_image.1 hpN
    obtain ⟨eB, _, hEq⟩ := Finset.mem_image.1 hpB
    simp only [fN, fB, Prod.mk.injEq] at hEq
    have h1 : N.outputs (bOutIdx eB) = eN.src := emb.injective hEq.1
    have h2 : N.inputs (bInIdx hc eB) = eN.dst := emb.injective hEq.2
    have hadj : N.graph.Adj (N.outputs (bOutIdx eB)) (N.inputs (bInIdx hc eB)) := by
      rw [h1, h2]; exact eN.adj
    exact hout.not_adj (bInIdx hc eB) (bOutIdx eB) hadj
  let BaseE : Finset (Fin n × Fin n) := EN ∪ EB
  have hBase_card : BaseE.card = edgeCount N.graph + c * d := by
    rw [Finset.card_union_of_disjoint hdisj_NB, hEN_card, hEB_card]
  let AllE : Finset (Fin n × Fin n) := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2)
  have hBase_sub : BaseE ⊆ AllE := by
    intro p hp
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ p, ?_⟩
    rcases Finset.mem_union.1 hp with hpN | hpB
    · obtain ⟨eN, _, rfl⟩ := Finset.mem_image.1 hpN
      intro hEq
      have hs := emb.injective hEq
      exact N.loopless eN.src (hs ▸ eN.adj)
    · obtain ⟨eB, _, rfl⟩ := Finset.mem_image.1 hpB
      intro hEq
      exact N.disjoint_io (bInIdx hc eB) (bOutIdx eB) (emb.injective hEq).symm
  have hAll_card : AllE.card = 2 * Nat.choose n 2 := by
    have hcomp := edgeCount_looplessCompleteDigraph (V := Fin n)
    rw [Fintype.card_fin, ← two_mul_choose_two n] at hcomp
    rw [← hcomp, edgeCount_eq_card,
      Fintype.card_congr (dirEdgeEquivSubtype (looplessCompleteDigraph (Fin n)))]
    simpa [AllE, looplessCompleteDigraph_adj] using
      (Fintype.card_subtype
        (fun p : Fin n × Fin n ↦ (looplessCompleteDigraph (Fin n)).Adj p.1 p.2)).symm
  have hrem : m - BaseE.card ≤ (AllE \ BaseE).card := by
    rw [Finset.card_sdiff_of_subset hBase_sub, hAll_card]
    omega
  obtain ⟨PadE, hPad_sub, hPad_card⟩ := Finset.exists_subset_card_eq hrem
  have hdisj_BP : Disjoint BaseE PadE :=
    Disjoint.mono_right hPad_sub disjoint_sdiff_self_right
  let E : Finset (Fin n × Fin n) := BaseE ∪ PadE
  have hE_card : E.card = m := by
    rw [Finset.card_union_of_disjoint hdisj_BP, hPad_card]
    omega
  have hE_sub : E ⊆ AllE := Finset.union_subset hBase_sub (hPad_sub.trans Finset.sdiff_subset)
  let G : Digraph (Fin n) := ⟨fun u w ↦ (u, w) ∈ E⟩
  refine ⟨G, ?_, ?_, ?_, ?_⟩
  · intro u hu
    have hmem := hE_sub hu
    exact (Finset.mem_filter.1 hmem).2 rfl
  · have : Fintype (DirEdge G) := Fintype.ofFinite _
    rw [edgeCount_eq_card, Fintype.card_congr (dirEdgeEquivSubtype G),
      ← hE_card, ← Fintype.card_coe]
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Iff.rfl)
  · intro x y hxy
    exact Finset.mem_union_left PadE
      (Finset.mem_union_left EB (Finset.mem_image.2 ⟨⟨x, y, hxy⟩, Finset.mem_univ _, rfl⟩))
  · intro e
    exact Finset.mem_union_left PadE
      (Finset.mem_union_right EN (Finset.mem_image.2 ⟨e, Finset.mem_univ _, rfl⟩))

/-! ### Part 2: Disjoint `B`-Edge Sequences, Path Stitching, and Sequential Random Process -/

/-- A list of circulant `B`-edges is valid if all output endpoints are distinct, all input
endpoints are distinct, and no edge enters input index `0` (the designated source vertex `s₀`). -/
private def IsValidBSeq {c d : ℕ} (hc : 0 < c) (L : List (Fin c × Fin d)) : Prop :=
  (L.map bOutIdx).Nodup ∧
  (L.map (bInIdx hc)).Nodup ∧
  (∀ e ∈ L, bInIdx hc e ≠ ⟨0, hc⟩)

/-- The finite set of circulant `B`-edges available to extend a sequence `L` while remaining
vertex-disjoint from previous `B`-edges and avoiding the source index `0`. -/
private def availBEdges {c d : ℕ} (hc : 0 < c) (L : List (Fin c × Fin d)) :
    Finset (Fin c × Fin d) :=
  Finset.univ.filter fun e : Fin c × Fin d ↦
    bOutIdx e ∉ L.map bOutIdx ∧
    bInIdx hc e ∉ L.map (bInIdx hc) ∧
    bInIdx hc e ≠ ⟨0, hc⟩

/-- Extending a valid `B`-edge sequence by an element of `availBEdges hc L` preserves validity. -/
private theorem isValidBSeq_append_singleton {c d : ℕ} (hc : 0 < c)
    {L : List (Fin c × Fin d)} {e : Fin c × Fin d}
    (hL : IsValidBSeq hc L) (he : e ∈ availBEdges hc L) :
    IsValidBSeq hc (L ++ [e]) := by
  simp only [availBEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
  refine ⟨?_, ?_, ?_⟩
  · rw [List.map_append, List.map_singleton, List.nodup_append]
    refine ⟨hL.1, List.nodup_singleton _, ?_⟩
    intro x hx y hy hxy
    simp only [List.mem_singleton] at hy
    subst hy; subst hxy
    exact he.1 hx
  · rw [List.map_append, List.map_singleton, List.nodup_append]
    refine ⟨hL.2.1, List.nodup_singleton _, ?_⟩
    intro x hx y hy hxy
    simp only [List.mem_singleton] at hy
    subst hy; subst hxy
    exact he.2.1 hx
  · intro x hx
    rw [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hL.2.2 x hx
    · exact he.2.2

/-- For each fixed input index `i : Fin c`, exactly `d` circulant `B`-edges satisfy
`bInIdx hc e = i`. -/
private theorem card_filter_bInIdx_eq {c d : ℕ} (hc : 0 < c) (i : Fin c) :
    (Finset.univ.filter (fun e : Fin c × Fin d ↦ bInIdx hc e = i)).card = d := by
  let g : Fin d → Fin c × Fin d :=
    fun r ↦ (⟨(i.1 + c - r.1 % c) % c, Nat.mod_lt _ hc⟩, r)
  have hEq : Finset.univ.filter (fun e : Fin c × Fin d ↦ bInIdx hc e = i) =
      Finset.univ.image g := by
    ext ⟨j, r⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, g]
    constructor
    · intro h
      refine ⟨r, ?_⟩
      have hmod : (j.1 + r.1) % c = i.1 := congrArg Fin.val h
      refine Prod.ext (Fin.ext ?_) rfl
      dsimp only
      have hrc : r.1 % c < c := Nat.mod_lt _ hc
      have hjmod : (j.1 + r.1 % c) % c = i.1 := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hmod]
      have h1 : (i.1 + c - r.1 % c) % c = (j.1 + r.1 % c + c - r.1 % c) % c := by
        rw [← hjmod]
        have hstep : (j.1 + r.1 % c) % c + c - r.1 % c =
            ((j.1 + r.1 % c) % c + (c - r.1 % c)) := by omega
        have hstep2 : j.1 + r.1 % c + c - r.1 % c = (j.1 + r.1 % c) + (c - r.1 % c) := by omega
        rw [hstep, hstep2, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h2 : j.1 + r.1 % c + c - r.1 % c = j.1 + c := by omega
      rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
    · rintro ⟨r', h⟩
      injection h with hj hr
      subst hr
      apply Fin.ext
      change (j.1 + r'.1) % c = i.1
      have hval : j.1 = (i.1 + c - r'.1 % c) % c := (congrArg Fin.val hj).symm
      rw [hval]
      have hrc : r'.1 % c < c := Nat.mod_lt _ hc
      calc ((i.1 + c - r'.1 % c) % c + r'.1) % c
          = ((i.1 + c - r'.1 % c) % c % c + r'.1 % c) % c := by rw [Nat.add_mod]
        _ = ((i.1 + c - r'.1 % c) % c + r'.1 % c % c) % c := by rw [Nat.mod_mod, Nat.mod_mod]
        _ = (i.1 + c - r'.1 % c + r'.1 % c) % c := by rw [← Nat.add_mod]
        _ = (i.1 + c) % c := by rw [Nat.sub_add_cancel (by omega)]
        _ = i.1 := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
  rw [hEq, Finset.card_image_of_injective _ (fun r₁ r₂ h ↦ congrArg Prod.snd h),
    Finset.card_univ, Fintype.card_fin]

/-- For each fixed output index `j : Fin c`, exactly `d` circulant `B`-edges satisfy
`bOutIdx e = j`. -/
private theorem card_filter_bOutIdx_eq {c d : ℕ} (j : Fin c) :
    (Finset.univ.filter (fun e : Fin c × Fin d ↦ bOutIdx e = j)).card = d := by
  have hEq : Finset.univ.filter (fun e : Fin c × Fin d ↦ bOutIdx e = j) =
      Finset.univ.image (fun r : Fin d ↦ (j, r)) := by
    ext ⟨j', r⟩
    simp [bOutIdx, eq_comm]
  rw [hEq, Finset.card_image_of_injective _ (fun r₁ r₂ h ↦ congrArg Prod.snd h),
    Finset.card_univ, Fintype.card_fin]

/-- Throughout the first `c / 4` steps (`L.length < c / 4`, `4 ≤ c`), at least `c * d / 2` edges
remain available in `availBEdges hc L` (exact form: `c * d ≤ 2 * (availBEdges hc L).card`). -/
private theorem card_availBEdges_ge {c d : ℕ} (hc4 : 4 ≤ c)
    (L : List (Fin c × Fin d)) (hL : L.length < c / 4) :
    c * d ≤ 2 * (availBEdges (by omega : 0 < c) L).card := by
  classical
  have hc : 0 < c := by omega
  let S₁ : Finset (Fin c × Fin d) := Finset.univ.filter (fun e ↦ bOutIdx e ∈ L.map bOutIdx)
  let S₂ : Finset (Fin c × Fin d) := Finset.univ.filter (fun e ↦ bInIdx hc e ∈ L.map (bInIdx hc))
  let S₃ : Finset (Fin c × Fin d) := Finset.univ.filter (fun e ↦ bInIdx hc e = ⟨0, hc⟩)
  have hS₁ : S₁.card ≤ L.length * d := by
    have hsub : S₁ ⊆ (L.map bOutIdx).toFinset.biUnion
        (fun j ↦ Finset.univ.filter (fun e : Fin c × Fin d ↦ bOutIdx e = j)) := by
      intro e he
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at he
      exact Finset.mem_biUnion.2 ⟨bOutIdx e, List.mem_toFinset.2 he,
        Finset.mem_filter.2 ⟨Finset.mem_univ e, rfl⟩⟩
    calc S₁.card
        ≤ ((L.map bOutIdx).toFinset.biUnion
            (fun j ↦ Finset.univ.filter (fun e : Fin c × Fin d ↦ bOutIdx e = j))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ j ∈ (L.map bOutIdx).toFinset,
            (Finset.univ.filter (fun e : Fin c × Fin d ↦ bOutIdx e = j)).card :=
          Finset.card_biUnion_le
      _ = (L.map bOutIdx).toFinset.card * d := by
          simp [card_filter_bOutIdx_eq]
      _ ≤ (L.map bOutIdx).length * d := Nat.mul_le_mul_right d (List.toFinset_card_le _)
      _ = L.length * d := by simp
  have hS₂ : S₂.card ≤ L.length * d := by
    have hsub : S₂ ⊆ (L.map (bInIdx hc)).toFinset.biUnion
        (fun i ↦ Finset.univ.filter (fun e : Fin c × Fin d ↦ bInIdx hc e = i)) := by
      intro e he
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at he
      exact Finset.mem_biUnion.2 ⟨bInIdx hc e, List.mem_toFinset.2 he,
        Finset.mem_filter.2 ⟨Finset.mem_univ e, rfl⟩⟩
    calc S₂.card
        ≤ ((L.map (bInIdx hc)).toFinset.biUnion
            (fun i ↦ Finset.univ.filter (fun e : Fin c × Fin d ↦ bInIdx hc e = i))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ i ∈ (L.map (bInIdx hc)).toFinset,
            (Finset.univ.filter (fun e : Fin c × Fin d ↦ bInIdx hc e = i)).card :=
          Finset.card_biUnion_le
      _ = (L.map (bInIdx hc)).toFinset.card * d := by
          simp [card_filter_bInIdx_eq hc]
      _ ≤ (L.map (bInIdx hc)).length * d := Nat.mul_le_mul_right d (List.toFinset_card_le _)
      _ = L.length * d := by simp
  have hS₃ : S₃.card = d := card_filter_bInIdx_eq hc ⟨0, hc⟩
  have hcover : (Finset.univ : Finset (Fin c × Fin d)) ⊆ availBEdges hc L ∪ (S₁ ∪ S₂ ∪ S₃) := by
    intro e _
    by_cases h1 : bOutIdx e ∈ L.map bOutIdx
    · exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ e, h1⟩)))
    · by_cases h2 : bInIdx hc e ∈ L.map (bInIdx hc)
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ e, h2⟩)))
      · by_cases h3 : bInIdx hc e = ⟨0, hc⟩
        · exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_filter.2 ⟨Finset.mem_univ e, h3⟩))
        · exact Finset.mem_union_left _
            (Finset.mem_filter.2 ⟨Finset.mem_univ e, h1, h2, h3⟩)
  have htot : c * d ≤ (availBEdges hc L).card + S₁.card + S₂.card + S₃.card := by
    have hcard := Finset.card_le_card hcover
    have hu1 : (availBEdges hc L ∪ (S₁ ∪ S₂ ∪ S₃)).card ≤
        (availBEdges hc L).card + (S₁ ∪ S₂ ∪ S₃).card := Finset.card_union_le _ _
    have hu2 : (S₁ ∪ S₂ ∪ S₃).card ≤ (S₁ ∪ S₂).card + S₃.card := Finset.card_union_le _ _
    have hu3 : (S₁ ∪ S₂).card ≤ S₁.card + S₂.card := Finset.card_union_le _ _
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hcard
    omega
  have hbound : 2 * (2 * L.length + 1) ≤ c := by omega
  have hmul : (2 * (2 * L.length + 1)) * d ≤ c * d := Nat.mul_le_mul_right d hbound
  nlinarith

/-- Stitching lemma: given a rearrangeable non-blocking network `N` embedded in `G` and any valid
sequence `L` of circulant `B`-edges avoiding `s₀`, there exists a simple directed walk `p` in `G`
starting at `s₀` whose edge list contains `L.map toBEdge` as a `List.Sublist`. -/
private theorem exists_stitched_simple_walk {v c d n : ℕ}
    (N : DirectedNetwork (Fin v) c) (hnb : N.IsRearrangeableNonBlocking)
    (G : Digraph (Fin n)) (hv : v ≤ n) (hc : 0 < c)
    (hN_sub : ∀ x y : Fin v, N.graph.Adj x y → G.Adj (Fin.castLE hv x) (Fin.castLE hv y))
    (hB_sub : ∀ e : Fin c × Fin d,
      G.Adj (Fin.castLE hv (N.outputs (bOutIdx e)))
        (Fin.castLE hv (N.inputs (bInIdx hc e))))
    (L : List (Fin c × Fin d)) (hL : IsValidBSeq hc L) :
    ∃ (t : Fin n) (p : DirWalk G (Fin.castLE hv (N.inputs ⟨0, hc⟩)) t),
      p.support.Nodup ∧
      List.Sublist
        (L.map fun e ↦
          (⟨Fin.castLE hv (N.outputs (bOutIdx e)),
            Fin.castLE hv (N.inputs (bInIdx hc e)),
            hB_sub e⟩ : DirEdge G))
        p.edges := by
  classical
  let toBEdge : Fin c × Fin d → DirEdge G := fun e ↦
    ⟨Fin.castLE hv (N.outputs (bOutIdx e)), Fin.castLE hv (N.inputs (bInIdx hc e)), hB_sub e⟩
  let S_idx : Fin c → Fin n := fun i ↦ Fin.castLE hv (N.inputs i)
  let T_idx : Fin c → Fin n := fun j ↦ Fin.castLE hv (N.outputs j)
  let srcIdx : ∀ r : ℕ, r ≤ L.length → Fin c := fun r hr ↦
    match r with
    | 0 => ⟨0, hc⟩
    | r' + 1 => bInIdx hc (L[r']'(by omega))
  have hsrcIdx_inj : ∀ r₁ r₂ (h₁ : r₁ ≤ L.length) (h₂ : r₂ ≤ L.length),
      srcIdx r₁ h₁ = srcIdx r₂ h₂ → r₁ = r₂ := by
    intro r₁ r₂ h₁ h₂ hEq
    cases r₁ with
    | zero =>
      cases r₂ with
      | zero => rfl
      | succ r₂' =>
        exact (hL.2.2 (L[r₂']'(by omega)) (List.getElem_mem _) hEq.symm).elim
    | succ r₁' =>
      cases r₂ with
      | zero =>
        exact (hL.2.2 (L[r₁']'(by omega)) (List.getElem_mem _) hEq).elim
      | succ r₂' =>
        dsimp only [srcIdx] at hEq
        have hnd := List.nodup_iff_injective_getElem.1 hL.2.1
        have h1 : (L.map (bInIdx hc))[r₁']'(by simp; omega) =
            (L.map (bInIdx hc))[r₂']'(by simp; omega) := by
          simpa using hEq
        have hfin : (⟨r₁', by simp; omega⟩ : Fin (L.map (bInIdx hc)).length) =
            ⟨r₂', by simp; omega⟩ := hnd h1
        have hr : r₁' = r₂' := congrArg Fin.val hfin
        omega
  let dstIdx : Fin L.length → Fin c := fun m ↦ bOutIdx (L[m.1]'m.2)
  have hdstIdx_inj : Function.Injective dstIdx := by
    intro m₁ m₂ hEq
    have hnd := List.nodup_iff_injective_getElem.1 hL.1
    have h1 : (L.map bOutIdx)[m₁.1]'(by simp) = (L.map bOutIdx)[m₂.1]'(by simp) := by
      simpa [dstIdx] using hEq
    have hfin : (⟨m₁.1, by simp⟩ : Fin (L.map bOutIdx).length) = ⟨m₂.1, by simp⟩ := hnd h1
    exact Fin.ext (congrArg (fun x : Fin (L.map bOutIdx).length ↦ x.1) hfin)
  let P : Finset (Fin c × Fin c) :=
    Finset.univ.image (fun m : Fin L.length ↦ (srcIdx m.1 (le_of_lt m.2), dstIdx m))
  have hP : IsPartialMatching P := by
    rw [isPartialMatching_iff]
    constructor
    · intro p hp q hq h1
      obtain ⟨m₁, _, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨m₂, _, rfl⟩ := Finset.mem_image.1 hq
      have hm : m₁.1 = m₂.1 := hsrcIdx_inj m₁.1 m₂.1 (le_of_lt m₁.2) (le_of_lt m₂.2) h1
      have hfin : m₁ = m₂ := Fin.ext hm
      subst hfin; rfl
    · intro p hp q hq h2
      obtain ⟨m₁, _, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨m₂, _, rfl⟩ := Finset.mem_image.1 hq
      have hfin : m₁ = m₂ := hdstIdx_inj h2
      subst hfin; rfl
  obtain ⟨π, hπ⟩ := hP.exists_perm
  have hπ_apply : ∀ (m : Fin L.length), π (srcIdx m.1 (le_of_lt m.2)) = dstIdx m :=
    fun m ↦ hπ _ (Finset.mem_image.2 ⟨m, Finset.mem_univ m, rfl⟩)
  obtain ⟨path, hnodup, hdisj⟩ := (N.isRearrangeableNonBlocking_iff_perm.1 hnb) π
  let liftPath : ∀ i : Fin c, DirWalk G (S_idx i) (T_idx (π i)) :=
    fun i ↦ (path i).map (Fin.castLE hv) hN_sub
  have hlift_nodup : ∀ i, (liftPath i).support.Nodup := fun i ↦ by
    dsimp only [liftPath]
    rw [DirWalk.support_map]
    exact (hnodup i).map (Fin.castLE_injective hv)
  have hlift_disj : ∀ i j, i ≠ j → List.Disjoint (liftPath i).support (liftPath j).support := by
    intro i j hij x hx₁ hx₂
    dsimp only [liftPath] at hx₁ hx₂
    rw [DirWalk.support_map, List.mem_map] at hx₁ hx₂
    obtain ⟨u₁, hu₁, rfl⟩ := hx₁
    obtain ⟨u₂, hu₂, hEq⟩ := hx₂
    have hu : u₁ = u₂ := Fin.castLE_injective hv hEq.symm
    subst hu
    exact hdisj i j hij hu₁ hu₂
  have hstitch : ∀ (r : ℕ) (hr : r ≤ L.length),
      ∃ p : DirWalk G (S_idx ⟨0, hc⟩) (S_idx (srcIdx r hr)),
        p.support.Nodup ∧
        (∀ x ∈ p.support.dropLast, ∃ (m : ℕ) (hm : m < r),
          x ∈ (liftPath (srcIdx m (by omega))).support) ∧
        List.Sublist ((L.take r).map toBEdge) p.edges := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨.nil, by simp, ?_, by simp⟩
      intro x hx
      simp at hx
    | succ r ih =>
      intro hr
      obtain ⟨W, hW_nodup, hW_drop, hW_sub⟩ := ih (by omega)
      let e_r : Fin c × Fin d := L[r]'(by omega)
      have hEnd : T_idx (π (srcIdx r (by omega))) = T_idx (bOutIdx e_r) :=
        congrArg T_idx (hπ_apply ⟨r, by omega⟩)
      let seg : DirWalk G (S_idx (srcIdx r (by omega))) (S_idx (srcIdx (r + 1) hr)) :=
        ((liftPath (srcIdx r (by omega))).copy rfl hEnd).snoc (hB_sub e_r)
      refine ⟨W.append seg, ?_, ?_, ?_⟩
      · have hsupp : (W.append seg).support =
            W.support.dropLast ++ (liftPath (srcIdx r (by omega))).support ++
              [S_idx (srcIdx (r + 1) hr)] := by
          rw [DirWalk.support_append_dropLast]
          dsimp only [seg]
          rw [DirWalk.support_snoc, DirWalk.support_copy, List.append_assoc]
        rw [hsupp, List.nodup_append, List.nodup_append]
        have hWdl_nd : W.support.dropLast.Nodup := by
          have := hW_nodup
          rw [W.support_eq_dropLast_append_end, List.nodup_append] at this
          exact this.1
        refine ⟨⟨hWdl_nd, hlift_nodup _, ?_⟩, List.nodup_singleton _, ?_⟩
        · intro x hx y hy hxy
          subst hxy
          obtain ⟨m, hm, hxm⟩ := hW_drop x hx
          have hne : srcIdx m (by omega) ≠ srcIdx r (by omega) := fun h ↦ by
            have := hsrcIdx_inj m r (by omega) (by omega) h
            omega
          exact hlift_disj _ _ hne hxm hy
        · intro x hx y hy hxy
          simp only [List.mem_singleton] at hy
          subst hy; subst hxy
          have hy_mem : S_idx (srcIdx (r + 1) hr) ∈ (liftPath (srcIdx (r + 1) hr)).support :=
            (liftPath (srcIdx (r + 1) hr)).start_mem_support
          rw [List.mem_append] at hx
          rcases hx with hx | hx
          · obtain ⟨m, hm, hxm⟩ := hW_drop _ hx
            have hne : srcIdx m (by omega) ≠ srcIdx (r + 1) hr := fun h ↦ by
              have := hsrcIdx_inj m (r + 1) (by omega) hr h
              omega
            exact hlift_disj _ _ hne hxm hy_mem
          · have hne : srcIdx r (by omega) ≠ srcIdx (r + 1) hr := fun h ↦ by
              have := hsrcIdx_inj r (r + 1) (by omega) hr h
              omega
            exact hlift_disj _ _ hne hx hy_mem
      · intro x hx
        have hsupp : (W.append seg).support =
            (W.support.dropLast ++ (liftPath (srcIdx r (by omega))).support) ++
              [S_idx (srcIdx (r + 1) hr)] := by
          rw [DirWalk.support_append_dropLast]
          dsimp only [seg]
          rw [DirWalk.support_snoc, DirWalk.support_copy, List.append_assoc]
        rw [hsupp, List.dropLast_concat, List.mem_append] at hx
        rcases hx with hx | hx
        · obtain ⟨m, hm, hxm⟩ := hW_drop x hx
          exact ⟨m, by omega, hxm⟩
        · exact ⟨r, by omega, hx⟩
      · have htake : L.take (r + 1) = L.take r ++ [e_r] :=
          List.take_succ_eq_append_getElem (by omega)
        rw [htake, List.map_append, List.map_singleton, DirWalk.edges_append]
        refine hW_sub.append ?_
        dsimp only [seg]
        rw [DirWalk.edges_snoc, DirWalk.edges_copy]
        exact List.sublist_append_right _ _
  obtain ⟨p, hnd, _, hsub⟩ := hstitch L.length le_rfl
  rw [List.take_length] at hsub
  exact ⟨S_idx (srcIdx L.length le_rfl), p, hnd, hsub⟩

/-- Sequential uniform distribution on length-`t` disjoint `B`-edge sequences avoiding `s₀`. -/
private noncomputable def seqBEdgePMF {c d : ℕ} (hc : 0 < c) :
    ℕ → PMF (List (Fin c × Fin d))
  | 0 => PMF.pure []
  | t + 1 =>
    (seqBEdgePMF hc t).bind fun L ↦
      if h : (availBEdges hc L).Nonempty then
        (Cslib.Probability.PMF.uniformOfFinset (availBEdges hc L) h).map (fun e ↦ L ++ [e])
      else
        PMF.pure L

/-- Every list in the support of `seqBEdgePMF hc t` (`t ≤ c / 4`, `4 ≤ c`, `1 ≤ d`) is a valid
disjoint `B`-edge sequence of exact length `t`. -/
private theorem seqBEdgePMF_support {c d : ℕ} (hc4 : 4 ≤ c) (hd1 : 1 ≤ d) :
    ∀ t ≤ c / 4, ∀ (L : List (Fin c × Fin d)),
      L ∈ (seqBEdgePMF (d := d) (by omega : 0 < c) t).support →
      IsValidBSeq (by omega : 0 < c) L ∧ L.length = t := by
  have hc : 0 < c := by omega
  intro t
  induction t with
  | zero =>
    intro _ L hL
    simp only [seqBEdgePMF, PMF.support_pure, Set.mem_singleton_iff] at hL
    subst hL
    exact ⟨⟨by simp, by simp, by simp⟩, rfl⟩
  | succ t ih =>
    intro ht L hL
    simp only [seqBEdgePMF, PMF.mem_support_bind_iff] at hL
    obtain ⟨L₀, hL₀_supp, hstep⟩ := hL
    obtain ⟨hL₀_val, hL₀_len⟩ := ih (by omega) L₀ hL₀_supp
    have hcard : c * d ≤ 2 * (availBEdges hc L₀).card :=
      card_availBEdges_ge hc4 L₀ (by omega)
    have hne : (availBEdges hc L₀).Nonempty := Finset.card_pos.1 (by nlinarith)
    rw [dite_eq_left hne, PMF.mem_support_map_iff] at hstep
    obtain ⟨e, he_supp, rfl⟩ := hstep
    rw [Cslib.Probability.PMF.mem_support_uniformOfFinset_iff] at he_supp
    exact ⟨isValidBSeq_append_singleton hc hL₀_val he_supp, by simp [hL₀_len]⟩

/-- Core hitting-time lower bound for the sequential disjoint `B`-edge process: if `τ` contains
`L.map toBEdge` as a `List.Sublist` for every valid length-`t` sequence `L` (with `t ≤ c / 4`),
then `t * (c * d) ≤ 4 * 𝔼_{L ~ seqBEdgePMF t}[hitTime τ (L.map toBEdge)]`. -/
private theorem expected_hitTime_seqBEdgePMF_ge {c d : ℕ} {α : Type*} [DecidableEq α]
    (hc4 : 4 ≤ c) (hd1 : 1 ≤ d) (toBEdge : Fin c × Fin d → α)
    (hinj : Function.Injective toBEdge) (τ : List α) :
    ∀ t ≤ c / 4,
      (∀ L : List (Fin c × Fin d), IsValidBSeq (by omega : 0 < c) L → L.length = t →
        List.Sublist (L.map toBEdge) τ) →
      ((t * (c * d) : ℕ) : ℝ≥0∞) ≤
        4 * ∑' L, seqBEdgePMF (by omega : 0 < c) t L * (hitTime τ (L.map toBEdge) : ℝ≥0∞) := by
  have hc : 0 < c := by omega
  intro t
  induction t with
  | zero =>
    intro _ _
    simp
  | succ t ih =>
    intro ht hsub_succ
    have hsub_t : ∀ L : List (Fin c × Fin d), IsValidBSeq hc L → L.length = t →
        List.Sublist (L.map toBEdge) τ := by
      intro L hL hlen
      have hcard := card_availBEdges_ge hc4 L (by omega)
      have hne : (availBEdges hc L).Nonempty := Finset.card_pos.1 (by nlinarith)
      obtain ⟨e, he⟩ := hne
      have hsub1 := hsub_succ (L ++ [e]) (isValidBSeq_append_singleton hc hL he) (by simp [hlen])
      rw [List.map_append] at hsub1
      exact (List.sublist_append_left _ _).trans hsub1
    have hih := ih (by omega) hsub_t
    have hstep_exp :
        ∑' L, seqBEdgePMF hc (t + 1) L * (hitTime τ (L.map toBEdge) : ℝ≥0∞) =
          ∑' L₀, seqBEdgePMF hc t L₀ *
            ∑' L, (if h : (availBEdges hc L₀).Nonempty then
                (Cslib.Probability.PMF.uniformOfFinset (availBEdges hc L₀) h).map
                  (fun e ↦ L₀ ++ [e])
              else PMF.pure L₀) L * (hitTime τ (L.map toBEdge) : ℝ≥0∞) := by
      simpa [seqBEdgePMF] using
        pmf_tsum_bind_mul (seqBEdgePMF hc t)
          (fun L₀ ↦ if h : (availBEdges hc L₀).Nonempty then
              (Cslib.Probability.PMF.uniformOfFinset (availBEdges hc L₀) h).map
                (fun e ↦ L₀ ++ [e])
            else PMF.pure L₀)
          (fun L ↦ (hitTime τ (L.map toBEdge) : ℝ≥0∞))
    have hpoint : ∀ L₀ : List (Fin c × Fin d),
        seqBEdgePMF hc t L₀ *
          (4 * (hitTime τ (L₀.map toBEdge) : ℝ≥0∞) + ((c * d : ℕ) : ℝ≥0∞)) ≤
        4 * (seqBEdgePMF hc t L₀ *
          ∑' L, (if h : (availBEdges hc L₀).Nonempty then
              (Cslib.Probability.PMF.uniformOfFinset (availBEdges hc L₀) h).map
                (fun e ↦ L₀ ++ [e])
            else PMF.pure L₀) L * (hitTime τ (L.map toBEdge) : ℝ≥0∞)) := by
      intro L₀
      by_cases hsupp : L₀ ∈ (seqBEdgePMF hc t).support
      · obtain ⟨hL₀_val, hL₀_len⟩ := seqBEdgePMF_support hc4 hd1 t (by omega) L₀ hsupp
        have hcard : c * d ≤ 2 * (availBEdges hc L₀).card :=
          card_availBEdges_ge hc4 L₀ (by omega)
        have hne : (availBEdges hc L₀).Nonempty := Finset.card_pos.1 (by nlinarith)
        rw [dite_eq_left hne, pmf_tsum_map_mul, tsum_uniformOfFinset_mul]
        set S := availBEdges hc L₀
        set s := hitTime τ (L₀.map toBEdge)
        have hmem_drop : ∀ e ∈ S, toBEdge e ∈ τ.drop s := by
          intro e he
          have hsub1 := hsub_succ (L₀ ++ [e]) (isValidBSeq_append_singleton hc hL₀_val he)
            (by simp [hL₀_len])
          rw [List.map_append, List.map_singleton] at hsub1
          exact mem_drop_hitTime_of_sublist_append_singleton hsub1
        have hoff_inj : Set.InjOn (fun e ↦ firstPosAfter τ s (toBEdge e) - s) S := by
          intro e₁ he₁ e₂ he₂ hEq
          exact hinj (firstPosAfter_sub_injOn τ s (hmem_drop e₁ he₁) (hmem_drop e₂ he₂) hEq)
        have hoff_pos : ∀ e ∈ S, 1 ≤ firstPosAfter τ s (toBEdge e) - s := by
          intro e he
          have hlt := (firstPosAfter_spec (hmem_drop e he)).1
          omega
        have hsum_off : S.card * (S.card + 1) ≤
            2 * ∑ e ∈ S, (firstPosAfter τ s (toBEdge e) - s) :=
          card_mul_add_one_le_two_mul_sum S _ hoff_inj hoff_pos
        have hsum_split : ∑ e ∈ S, hitTime τ ((L₀ ++ [e]).map toBEdge) =
            S.card * s + ∑ e ∈ S, (firstPosAfter τ s (toBEdge e) - s) := by
          have hterm : ∀ e ∈ S,
              hitTime τ ((L₀ ++ [e]).map toBEdge) = s + (firstPosAfter τ s (toBEdge e) - s) := by
            intro e he
            rw [List.map_append, List.map_singleton, hitTime_append, hitTimeFrom_cons,
              hitTimeFrom_nil]
            change firstPosAfter τ s (toBEdge e) = s + (firstPosAfter τ s (toBEdge e) - s)
            have hlt := (firstPosAfter_spec (hmem_drop e he)).1
            omega
          rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
        have hnat_bound : S.card * (4 * s + c * d) ≤
            4 * ∑ e ∈ S, hitTime τ ((L₀ ++ [e]).map toBEdge) := by
          rw [hsum_split]
          nlinarith
        have hSpos : (S.card : ℝ≥0∞) ≠ 0 := by
          exact_mod_cast (Finset.card_pos.2 hne).ne'
        have hStop : (S.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
        have hinner : 4 * (s : ℝ≥0∞) + ((c * d : ℕ) : ℝ≥0∞) ≤
            4 * ((S.card : ℝ≥0∞)⁻¹ * ∑ e ∈ S, (hitTime τ ((L₀ ++ [e]).map toBEdge) : ℝ≥0∞)) := by
          have hcast : ((S.card * (4 * s + c * d) : ℕ) : ℝ≥0∞) ≤
              ((4 * ∑ e ∈ S, hitTime τ ((L₀ ++ [e]).map toBEdge) : ℕ) : ℝ≥0∞) :=
            Nat.cast_le.2 hnat_bound
          push_cast at hcast
          have hmul_inv := mul_le_mul_of_nonneg_left hcast
            (zero_le : (0 : ℝ≥0∞) ≤ (S.card : ℝ≥0∞)⁻¹)
          calc 4 * (s : ℝ≥0∞) + ((c * d : ℕ) : ℝ≥0∞)
              = (S.card : ℝ≥0∞)⁻¹ *
                  ((S.card : ℝ≥0∞) * (4 * (s : ℝ≥0∞) + ((c * d : ℕ) : ℝ≥0∞))) := by
                rw [← mul_assoc, ENNReal.inv_mul_cancel hSpos hStop, one_mul]
            _ ≤ (S.card : ℝ≥0∞)⁻¹ *
                  (4 * ∑ e ∈ S, (hitTime τ ((L₀ ++ [e]).map toBEdge) : ℝ≥0∞)) := by
                simpa [Nat.cast_mul, Nat.cast_add] using hmul_inv
            _ = 4 * ((S.card : ℝ≥0∞)⁻¹ *
                  ∑ e ∈ S, (hitTime τ ((L₀ ++ [e]).map toBEdge) : ℝ≥0∞)) := by
                ring
        calc seqBEdgePMF hc t L₀ * (4 * (s : ℝ≥0∞) + ((c * d : ℕ) : ℝ≥0∞))
            ≤ seqBEdgePMF hc t L₀ * (4 * ((S.card : ℝ≥0∞)⁻¹ *
                ∑ e ∈ S, (hitTime τ ((L₀ ++ [e]).map toBEdge) : ℝ≥0∞))) :=
              mul_le_mul_of_nonneg_left hinner zero_le
          _ = 4 * (seqBEdgePMF hc t L₀ * ((S.card : ℝ≥0∞)⁻¹ *
                ∑ e ∈ S, (hitTime τ ((L₀ ++ [e]).map toBEdge) : ℝ≥0∞))) := by ring
      · have h0 : seqBEdgePMF hc t L₀ = 0 := (PMF.apply_eq_zero_iff _ _).2 hsupp
        simp [h0]
    have hsum_le := tsum_le_tsum hpoint
    rw [ENNReal.tsum_mul_left] at hsum_le
    have hlhs : ∑' L₀, seqBEdgePMF hc t L₀ *
        (4 * (hitTime τ (L₀.map toBEdge) : ℝ≥0∞) + ((c * d : ℕ) : ℝ≥0∞)) =
        4 * (∑' L₀, seqBEdgePMF hc t L₀ * (hitTime τ (L₀.map toBEdge) : ℝ≥0∞)) +
          ((c * d : ℕ) : ℝ≥0∞) := by
      simp_rw [mul_add]
      rw [tsum_add, ENNReal.tsum_mul_right, (seqBEdgePMF hc t).tsum_coe, one_mul]
      congr 1
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun L₀ ↦ by ring
    rw [hlhs, ← hstep_exp] at hsum_le
    calc (((t + 1) * (c * d) : ℕ) : ℝ≥0∞)
        = ((t * (c * d) : ℕ) : ℝ≥0∞) + ((c * d : ℕ) : ℝ≥0∞) := by
          rw [add_mul, one_mul, Nat.cast_add]
      _ ≤ 4 * (∑' L₀, seqBEdgePMF hc t L₀ * (hitTime τ (L₀.map toBEdge) : ℝ≥0∞)) +
            ((c * d : ℕ) : ℝ≥0∞) := add_le_add hih le_rfl
      _ ≤ 4 * ∑' L, seqBEdgePMF hc (t + 1) L * (hitTime τ (L.map toBEdge) : ℝ≥0∞) := hsum_le

/-- Master lower bound from a rearrangeable non-blocking network `N : DirectedNetwork (Fin v) c`
with `4 ≤ c`, `1 ≤ d ≤ c`, `v ≤ n`, and `edgeCount N.graph + c * d ≤ m ≤ 2 * Nat.choose n 2`:
constructs a loopless `n`-vertex, `m`-edge digraph `G` with source `s` and hard weight
distribution `D` achieving lower bound `((c / 4) * (c * d)) / 4` on expected reduced cost
(and deterministic step count), and `(1 / 4 - δ) * ((c / 4) * (c * d))` on any randomized
algorithm erring with probability at most `δ < 1 / 4`. -/
theorem network_graph_lower_bound {v c d n m : ℕ}
    (N : DirectedNetwork (Fin v) c)
    (hnb : N.IsRearrangeableNonBlocking) (hout : N.NoEdgeOutToIn)
    (hv : v ≤ n) (hc4 : 4 ≤ c) (hd1 : 1 ≤ d) (hdc : d ≤ c)
    (hm_lo : edgeCount N.graph + c * d ≤ m) (hm_hi : m ≤ 2 * Nat.choose n 2) :
    ∃ (G : Digraph (Fin n)) (s : Fin n) (D : WeightDist G s),
      (∀ u, ¬ G.Adj u u) ∧
      edgeCount G = m ∧
      (∀ σ : ValidRelaxSeq G s,
        ENNReal.ofReal ((((c / 4) * (c * d) : ℕ) : ℝ) / 4) ≤
          distExpectedReducedCost G s σ D) ∧
      (∀ σ : ValidRelaxSeq G s,
        ((((c / 4) * (c * d) : ℕ) : ℝ) / 4) ≤ (σ.1.length : ℝ)) ∧
      (∀ ℬ : ValidRandRelaxAlg G s, ∃ w : ValidWeight G s,
        ENNReal.ofReal ((((c / 4) * (c * d) : ℕ) : ℝ) / 4) ≤
          expectedReducedCost G s ℬ w) ∧
      (∀ (𝒜 : RandRelaxAlg G) (steps : ℕ) (δ : ℝ),
        δ < 1 / 4 →
        (∀ σ ∈ 𝒜.support, σ.length ≤ steps) →
        (∀ w : ValidWeight G s, relaxErrorProb G s 𝒜 w ≤ δ) →
        (1 / 4 - δ) * (((c / 4) * (c * d) : ℕ) : ℝ) ≤ (steps : ℝ)) := by
  classical
  have hc : 0 < c := by omega
  obtain ⟨G, hloop, hedge, hN_sub, hB_sub⟩ :=
    exists_augmented_graph N hout hv hc hdc hm_lo hm_hi
  let s : Fin n := Fin.castLE hv (N.inputs ⟨0, hc⟩)
  let toBEdge : Fin c × Fin d → DirEdge G := fun e ↦
    ⟨Fin.castLE hv (N.outputs (bOutIdx e)), Fin.castLE hv (N.inputs (bInIdx hc e)), hB_sub e⟩
  have htoB_inj : Function.Injective toBEdge := by
    intro e₁ e₂ h
    have h1 := congrArg DirEdge.src h
    have h2 := congrArg DirEdge.dst h
    exact bEdge_endpoints_injective hc hdc
      (N.outputs.injective (Fin.castLE_injective hv h1))
      (N.inputs.injective (Fin.castLE_injective hv h2))
  let k : ℕ := c / 4
  let toWeight : List (Fin c × Fin d) → ValidWeight G s := fun L ↦
    if hL : IsValidBSeq hc L then
      let hex := exists_stitched_simple_walk N hnb G hv hc hN_sub hB_sub L hL
      pathValidWeight (Classical.choose (Classical.choose_spec hex))
    else
      ⟨fun _ ↦ 0, noNegCycle_of_nonneg fun _ ↦ le_rfl⟩
  have hsub_of_correct : ∀ (L : List (Fin c × Fin d)) (hL : IsValidBSeq hc L)
      (σ : List (DirEdge G)),
      IsCorrect G s (toWeight L).1 σ → List.Sublist (L.map toBEdge) σ := by
    intro L hL σ hcorr
    simp only [toWeight, dite_eq_left hL] at hcorr
    rw [pathValidWeight_val] at hcorr
    let hex := exists_stitched_simple_walk N hnb G hv hc hN_sub hB_sub L hL
    have hspec := Classical.choose_spec (Classical.choose_spec hex)
    exact hspec.2.trans (edges_sublist_of_isCorrect_pathWeight _ hspec.1 σ hcorr)
  let D : WeightDist G s := (seqBEdgePMF hc k).map toWeight
  have hdist_lb : ∀ σ : ValidRelaxSeq G s,
      ENNReal.ofReal (((k * (c * d) : ℕ) : ℝ) / 4) ≤ distExpectedReducedCost G s σ D := by
    intro σ
    rw [distExpectedReducedCost_map]
    have hσ_all : ∀ w : ValidWeight G s, IsCorrect G s w.1 σ.1 := isCorrectOnAll_iff.1 σ.2
    have hsub_all : ∀ L : List (Fin c × Fin d), IsValidBSeq hc L → L.length = k →
        List.Sublist (L.map toBEdge) σ.1 := fun L hL _ ↦
      hsub_of_correct L hL σ.1 (hσ_all (toWeight L))
    have hht := expected_hitTime_seqBEdgePMF_ge hc4 hd1 toBEdge htoB_inj σ.1 k le_rfl hsub_all
    have hpt : ∀ L : List (Fin c × Fin d),
        seqBEdgePMF hc k L * (hitTime σ.1 (L.map toBEdge) : ℝ≥0∞) ≤
          seqBEdgePMF hc k L * (reducedCost G s σ.1 (toWeight L).1 : ℝ≥0∞) := by
      intro L
      by_cases hsupp : L ∈ (seqBEdgePMF hc k).support
      · obtain ⟨hL_val, _⟩ := seqBEdgePMF_support hc4 hd1 k le_rfl L hsupp
        have hrc_corr : IsCorrect G s (toWeight L).1
            (σ.1.take (reducedCost G s σ.1 (toWeight L).1)) :=
          isCorrect_take_reducedCost (hσ_all (toWeight L))
        have hsub_take := hsub_of_correct L hL_val _ hrc_corr
        have hle_nat : hitTime σ.1 (L.map toBEdge) ≤ reducedCost G s σ.1 (toWeight L).1 :=
          hitTime_le_of_sublist_take (reducedCost_le_length G s σ.1 (toWeight L).1) hsub_take
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 hle_nat) zero_le
      · have h0 : seqBEdgePMF hc k L = 0 := (PMF.apply_eq_zero_iff _ _).2 hsupp
        simp [h0]
    have h4le : ((k * (c * d) : ℕ) : ℝ≥0∞) ≤
        4 * ∑' L, seqBEdgePMF hc k L * (reducedCost G s σ.1 (toWeight L).1 : ℝ≥0∞) :=
      hht.trans (mul_le_mul_of_nonneg_left (tsum_le_tsum hpt) zero_le)
    have h4ne0 : (4 : ℝ≥0∞) ≠ 0 := by norm_num
    have h4net : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4), ENNReal.ofReal_natCast,
      show ENNReal.ofReal 4 = 4 by norm_num,
      ENNReal.div_le_iff_le_mul (Or.inl h4ne0) (Or.inl h4net)]
    simpa [mul_comm] using h4le
  refine ⟨G, s, D, hloop, hedge, hdist_lb, ?_, ?_, ?_⟩
  · intro σ
    have h1 := hdist_lb σ
    have h2 : distExpectedReducedCost G s σ D ≤ (σ.1.length : ℝ≥0∞) :=
      distExpectedReducedCost_le_length G s σ D
    have h3 : ENNReal.ofReal (((k * (c * d) : ℕ) : ℝ) / 4) ≤ ENNReal.ofReal (σ.1.length : ℝ) := by
      rw [ENNReal.ofReal_natCast]
      exact h1.trans h2
    exact (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)).1 h3
  · intro ℬ
    obtain ⟨w, hw⟩ := yao_lower_bound G s D ℬ
    exact ⟨w, (le_iInf hdist_lb).trans hw⟩
  · intro 𝒜 steps δ hδ hlen herr
    have herr' : ∀ w ∈ D.support,
        Cslib.Probability.PMF.errorProb (fun σ (w : ValidWeight G s) ↦ IsCorrect G s w.1 σ) 𝒜 w ≤
          δ := fun w _ ↦ by
      rw [← relaxErrorProb_eq]
      exact herr w
    obtain ⟨σ, hσ_supp, hσ_err⟩ :=
      Cslib.Probability.PMF.exists_errorProb_le
        (Acc := fun (σ : List (DirEdge G)) (w : ValidWeight G s) ↦ IsCorrect G s w.1 σ)
        D herr'
    have hσ_len : σ.length ≤ steps := hlen σ hσ_supp
    let BList : List (DirEdge G) := (Finset.univ : Finset (Fin c × Fin d)).toList.map toBEdge
    have hBList_len : BList.length = c * d := by
      simp [BList, Fintype.card_prod, Fintype.card_fin]
    let pad : List (DirEdge G) := (List.replicate k BList).flatten
    have hpad_len : pad.length = k * (c * d) := by
      simp [pad, List.length_flatten, List.map_replicate, hBList_len]
    let τ : List (DirEdge G) := σ ++ pad
    have hτ_len : τ.length ≤ steps + k * (c * d) := by
      rw [List.length_append, hpad_len]; omega
    have hsub_pad : ∀ (t : ℕ) (L : List (Fin c × Fin d)), L.length = t →
        List.Sublist (L.map toBEdge) (List.replicate t BList).flatten := by
      intro t
      induction t with
      | zero =>
        intro L hL
        have hnil : L = [] := List.eq_nil_of_length_eq_zero hL
        subst hnil; simp
      | succ t iht =>
        intro L hL
        cases L with
        | nil => simp at hL
        | cons e rest =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hL
          rw [List.map_cons, List.replicate_succ, List.flatten_cons]
          have hmem : toBEdge e ∈ BList :=
            List.mem_map.2 ⟨e, Finset.mem_toList.2 (Finset.mem_univ e), rfl⟩
          have h1 : List.Sublist [toBEdge e] BList := List.singleton_sublist.2 hmem
          simpa using h1.append (iht rest hL)
    have hsub_τ : ∀ L : List (Fin c × Fin d), IsValidBSeq hc L → L.length = k →
        List.Sublist (L.map toBEdge) τ := fun L _ hLlen ↦
      (hsub_pad k L hLlen).trans (List.sublist_append_right σ pad)
    have hht := expected_hitTime_seqBEdgePMF_ge hc4 hd1 toBEdge htoB_inj τ k le_rfl hsub_τ
    have hpt_ub : ∀ L : List (Fin c × Fin d),
        seqBEdgePMF hc k L * (hitTime τ (L.map toBEdge) : ℝ≥0∞) ≤
          seqBEdgePMF hc k L * (steps : ℝ≥0∞) +
            (if ¬ IsCorrect G s (toWeight L).1 σ then seqBEdgePMF hc k L else 0) *
              ((k * (c * d) : ℕ) : ℝ≥0∞) := by
      intro L
      by_cases hsupp : L ∈ (seqBEdgePMF hc k).support
      · obtain ⟨hL_val, hL_len⟩ := seqBEdgePMF_support hc4 hd1 k le_rfl L hsupp
        by_cases hcorr : IsCorrect G s (toWeight L).1 σ
        · simp only [hcorr, not_true_eq_false, ↓reduceIte, zero_mul, add_zero]
          have hsub_σ : List.Sublist (L.map toBEdge) (τ.take σ.length) := by
            rw [show τ.take σ.length = σ from by simp [τ]]
            exact hsub_of_correct L hL_val σ hcorr
          have hht_le : hitTime τ (L.map toBEdge) ≤ steps :=
            (hitTime_le_of_sublist_take (by simp [τ]) hsub_σ).trans hσ_len
          exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 hht_le) zero_le
        · simp only [hcorr, not_false_eq_true, ↓reduceIte]
          have hht_le : hitTime τ (L.map toBEdge) ≤ steps + k * (c * d) :=
            (hitTime_le_length_of_sublist (hsub_τ L hL_val hL_len)).trans hτ_len
          calc seqBEdgePMF hc k L * (hitTime τ (L.map toBEdge) : ℝ≥0∞)
              ≤ seqBEdgePMF hc k L * ((steps + k * (c * d) : ℕ) : ℝ≥0∞) :=
                mul_le_mul_of_nonneg_left (Nat.cast_le.2 hht_le) zero_le
            _ = seqBEdgePMF hc k L * (steps : ℝ≥0∞) +
                  seqBEdgePMF hc k L * ((k * (c * d) : ℕ) : ℝ≥0∞) := by
                rw [Nat.cast_add, mul_add]
      · have h0 : seqBEdgePMF hc k L = 0 := (PMF.apply_eq_zero_iff _ _).2 hsupp
        simp [h0]
    have hsum_ub := tsum_le_tsum hpt_ub
    rw [tsum_add, ENNReal.tsum_mul_right, (seqBEdgePMF hc k).tsum_coe, one_mul,
      ENNReal.tsum_mul_right] at hsum_ub
    have hfail_eq :
        (∑' L, if ¬ IsCorrect G s (toWeight L).1 σ then seqBEdgePMF hc k L else 0) =
          D.toOuterMeasure { w : ValidWeight G s | ¬ IsCorrect G s w.1 σ } := by
      have h1 : D.toOuterMeasure { w : ValidWeight G s | ¬ IsCorrect G s w.1 σ } =
          ∑' w, D w * (if ¬ IsCorrect G s w.1 σ then (1 : ℝ≥0∞) else 0) := by
        rw [PMF.toOuterMeasure_apply]
        refine tsum_congr fun w ↦ ?_
        by_cases h : ¬ IsCorrect G s w.1 σ <;> simp [Set.indicator, h]
      rw [h1]
      dsimp only [D]
      rw [pmf_tsum_map_mul]
      refine tsum_congr fun L ↦ ?_
      split_ifs <;> simp
    have hδ_nonneg : 0 ≤ δ :=
      Cslib.Probability.PMF.errorProb_nonneg.trans hσ_err
    have hfail_le :
        (∑' L, if ¬ IsCorrect G s (toWeight L).1 σ then seqBEdgePMF hc k L else 0) ≤
          ENNReal.ofReal δ := by
      rw [hfail_eq]
      have hne_top : D.toOuterMeasure { w : ValidWeight G s | ¬ IsCorrect G s w.1 σ } ≠ ⊤ := by
        refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
        rw [← D.tsum_coe, PMF.toOuterMeasure_apply]
        exact tsum_le_tsum fun w ↦ Set.indicator_le_self _ _ w
      unfold Cslib.Probability.PMF.errorProb at hσ_err
      rwa [← ENNReal.ofReal_le_ofReal_iff hδ_nonneg, ENNReal.ofReal_toReal hne_top] at hσ_err
    have hcomb : ((k * (c * d) : ℕ) : ℝ≥0∞) ≤
        4 * ((steps : ℝ≥0∞) + ENNReal.ofReal δ * ((k * (c * d) : ℕ) : ℝ≥0∞)) :=
      hht.trans (mul_le_mul_of_nonneg_left
        (hsum_ub.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hfail_le zero_le))) zero_le)
    have hrhs_eq : 4 * ((steps : ℝ≥0∞) + ENNReal.ofReal δ * ((k * (c * d) : ℕ) : ℝ≥0∞)) =
        ENNReal.ofReal (4 * ((steps : ℝ) + δ * ((k * (c * d) : ℕ) : ℝ))) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
        ENNReal.ofReal_add (Nat.cast_nonneg _) (mul_nonneg hδ_nonneg (Nat.cast_nonneg _)),
        ENNReal.ofReal_mul hδ_nonneg, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
      norm_num
    rw [hrhs_eq, ← ENNReal.ofReal_natCast] at hcomb
    have hreal := (ENNReal.ofReal_le_ofReal_iff
      (by positivity : 0 ≤ 4 * ((steps : ℝ) + δ * ((k * (c * d) : ℕ) : ℝ)))).1 hcomb
    linarith

/-! ### Part 3: Small-`n` Base Graph Lower Bound -/

/-- For any `2 ≤ n` and `n ≤ m ≤ 2 * Nat.choose n 2`, there exists a loopless `n`-vertex,
`m`-edge digraph containing edge `0 → 1` on which every valid relaxation sequence has reduced cost
at least `1` and every randomized algorithm erring with probability `≤ δ < 1` takes at least `1`
step. -/
theorem exists_small_graph_lower_bound {n m : ℕ}
    (hn : 2 ≤ n) (hm_lo : n ≤ m) (hm_hi : m ≤ 2 * Nat.choose n 2) :
    ∃ (G : Digraph (Fin n)) (s : Fin n) (D : WeightDist G s),
      (∀ u, ¬ G.Adj u u) ∧
      edgeCount G = m ∧
      (∀ σ : ValidRelaxSeq G s, (1 : ℝ≥0∞) ≤ distExpectedReducedCost G s σ D) ∧
      (∀ σ : ValidRelaxSeq G s, (1 : ℝ) ≤ (σ.1.length : ℝ)) ∧
      (∀ ℬ : ValidRandRelaxAlg G s, ∃ w : ValidWeight G s,
        (1 : ℝ≥0∞) ≤ expectedReducedCost G s ℬ w) ∧
      (∀ (𝒜 : RandRelaxAlg G) (steps : ℕ) (δ : ℝ),
        δ < 1 →
        (∀ σ ∈ 𝒜.support, σ.length ≤ steps) →
        (∀ w : ValidWeight G s, relaxErrorProb G s 𝒜 w ≤ δ) →
        (1 : ℝ) ≤ (steps : ℝ)) := by
  classical
  let s : Fin n := ⟨0, by omega⟩
  let t : Fin n := ⟨1, by omega⟩
  have hst : s ≠ t := by intro h; simp [s, t] at h
  let AllE : Finset (Fin n × Fin n) := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2)
  have hAll_card : AllE.card = 2 * Nat.choose n 2 := by
    have hcomp := edgeCount_looplessCompleteDigraph (V := Fin n)
    rw [Fintype.card_fin, ← two_mul_choose_two n] at hcomp
    rw [← hcomp, edgeCount_eq_card,
      Fintype.card_congr (dirEdgeEquivSubtype (looplessCompleteDigraph (Fin n)))]
    simpa [AllE, looplessCompleteDigraph_adj] using
      (Fintype.card_subtype
        (fun p : Fin n × Fin n ↦ (looplessCompleteDigraph (Fin n)).Adj p.1 p.2)).symm
  have hmem0 : (s, t) ∈ AllE := Finset.mem_filter.2 ⟨Finset.mem_univ _, hst⟩
  have hrem : m - 1 ≤ (AllE.erase (s, t)).card := by
    rw [Finset.card_erase_of_mem hmem0, hAll_card]; omega
  obtain ⟨PadE, hPad_sub, hPad_card⟩ := Finset.exists_subset_card_eq hrem
  have hnotmem : (s, t) ∉ PadE := fun h ↦ (Finset.mem_erase.1 (hPad_sub h)).1 rfl
  let E : Finset (Fin n × Fin n) := insert (s, t) PadE
  have hE_card : E.card = m := by
    rw [Finset.card_insert_of_notMem hnotmem, hPad_card]; omega
  have hE_sub : E ⊆ AllE := Finset.insert_subset hmem0 (hPad_sub.trans (Finset.erase_subset _ _))
  let G : Digraph (Fin n) := ⟨fun u w ↦ (u, w) ∈ E⟩
  have hloop : ∀ u, ¬ G.Adj u u := fun u hu ↦ (Finset.mem_filter.1 (hE_sub hu)).2 rfl
  have hedge : edgeCount G = m := by
    have : Fintype (DirEdge G) := Fintype.ofFinite _
    rw [edgeCount_eq_card, Fintype.card_congr (dirEdgeEquivSubtype G),
      ← hE_card, ← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Iff.rfl)
  have hadj0 : G.Adj s t := Finset.mem_insert_self _ _
  let p0 : DirWalk G s t := .cons hadj0 .nil
  have hp0_nd : p0.support.Nodup := by simp [p0, hst]
  let w0 : ValidWeight G s := pathValidWeight p0
  let D : WeightDist G s := PMF.pure w0
  have hlen_of_corr : ∀ σ : List (DirEdge G), IsCorrect G s w0.1 σ → 1 ≤ σ.length := by
    intro σ hcorr
    have hcorr' : IsCorrect G s (pathWeight p0) σ := by
      rwa [pathValidWeight_val] at hcorr
    have hsub := edges_sublist_of_isCorrect_pathWeight p0 hp0_nd σ hcorr'
    have hle := hsub.length_le
    simpa [p0] using hle
  have hdist : ∀ σ : ValidRelaxSeq G s, (1 : ℝ≥0∞) ≤ distExpectedReducedCost G s σ D := by
    intro σ
    rw [distExpectedReducedCost_pure]
    have hrc_corr := isCorrect_take_reducedCost (isCorrectOnAll_iff.1 σ.2 w0)
    have h1 := hlen_of_corr _ hrc_corr
    have h2 : (σ.1.take (reducedCost G s σ.1 w0.1)).length ≤ reducedCost G s σ.1 w0.1 :=
      List.length_take_le _ _
    exact_mod_cast (h1.trans h2)
  refine ⟨G, s, D, hloop, hedge, hdist, ?_, ?_, ?_⟩
  · intro σ
    exact_mod_cast hlen_of_corr σ.1 (isCorrectOnAll_iff.1 σ.2 w0)
  · intro ℬ
    obtain ⟨w, hw⟩ := yao_lower_bound G s D ℬ
    exact ⟨w, (le_iInf hdist).trans hw⟩
  · intro 𝒜 steps δ hδ hlen herr
    have herr' : ∀ w ∈ D.support,
        Cslib.Probability.PMF.errorProb (fun σ (w : ValidWeight G s) ↦ IsCorrect G s w.1 σ) 𝒜 w ≤
          δ := fun w _ ↦ by
      rw [← relaxErrorProb_eq]
      exact herr w
    obtain ⟨σ, hσ_supp, hσ_err⟩ :=
      Cslib.Probability.PMF.exists_errorProb_le
        (Acc := fun (σ : List (DirEdge G)) (w : ValidWeight G s) ↦ IsCorrect G s w.1 σ)
        D herr'
    have hcorr : IsCorrect G s w0.1 σ := by
      by_contra hnc
      have herr1 : Cslib.Probability.PMF.errorProb
          (fun (w : ValidWeight G s) (σ : List (DirEdge G)) ↦ IsCorrect G s w.1 σ) D σ = 1 := by
        unfold Cslib.Probability.PMF.errorProb
        have hmeas : D.toOuterMeasure { w : ValidWeight G s | ¬ IsCorrect G s w.1 σ } = 1 := by
          rw [PMF.toOuterMeasure_apply, tsum_eq_single w0 (fun w hw ↦ by simp [D, hw])]
          simp [D, Set.indicator, hnc]
        rw [hmeas]
        simp
      linarith
    have h1 : 1 ≤ σ.length := hlen_of_corr σ hcorr
    have h2 : 1 ≤ steps := h1.trans (hlen σ hσ_supp)
    exact_mod_cast h2

end Papers.arxiv_2305_09230
