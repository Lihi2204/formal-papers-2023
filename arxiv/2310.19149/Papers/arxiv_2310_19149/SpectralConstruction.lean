module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swastik Kopparty, Noga Ron-Zewi, Shubhangi
   Saraf, "Simple Constructions of Unique Neighbor Expanders from Error-correcting Codes",
   arXiv:2310.19149 (v1), https://arxiv.org/abs/2310.19149v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.BipartiteExpander.Basic
public import PaperLib.Combinatorics.SpectralGraph.BipartiteExpander.RandomExpander
public import PaperLib.Combinatorics.SpectralGraph.BipartiteExpander.RoutedProduct
public import PaperLib.Combinatorics.SpectralGraph.ExpanderFamily

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unique-Neighbor Expanders from Spectral Expanders via the Routed Product

Formalization of Section 3 of Kopparty, Ron-Zewi, and Saraf
(`arXiv:2310.19149v1`), constructing constant-degree unbalanced unique-neighbor and strong
unique-neighbor expanders by routing the edge-vertex incidence graph of a spectral expander with a
constant-size inner unique-neighbor expander.

## Main declarations

- **Single unique neighbor**:
  - `Papers.arxiv_2310_19149.lem_spectral_one_UN`: minimum-degree
    edge-subset density lower bound in a `(d, lam)`-spectral expander via the Expander Mixing
    Lemma.
  - `Papers.arxiv_2310_19149.lem_spectral_one_UN'`: equivalent
    formulation on the edge-vertex incidence bipartite graph `G.edgeVertexIncidenceGraph`.
  - `Papers.arxiv_2310_19149.lem_spectral_one_UN_comp`:
    unique-neighbor expansion of `G₀.edgeVertexIncidenceGraph.routedProduct ord G'` with
    threshold `δ' * (δ' - lam / d)`.
- **Constant fraction of unique neighbors**:
  - `Papers.arxiv_2310_19149.lem_spectral_more_UN`: quantitative
    edge-subset density lower bound when at least a `γ`-fraction of incident vertices have degree
    at least `δ * d` in `S`.
  - `Papers.arxiv_2310_19149.lem_spectral_more_UN'`: equivalent
    incidence-graph formulation of `lem_spectral_more_UN`.
  - `Papers.arxiv_2310_19149.lem_spectral_more_UN_comp`:
    strong unique-neighbor expansion of `G₀.edgeVertexIncidenceGraph.routedProduct ord G'` with
    parameters `(γ * δ' * (γ * δ' - lam / d), (1 - γ) * α' / d)`.
- **Unbalanced family instantiation**:
  - `Papers.arxiv_2310_19149.thm_spectral_UN`: unconditional
    existence of constant-degree `β`-unbalanced strong unique-neighbor expander families for any
    `β ∈ (0, 1]`, combining explicit spectral expander families with finite-counting unbalanced
    unique-neighbor expanders.
- **Concrete non-vacuity witness**:
  - `Papers.arxiv_2310_19149.spectral_construction_witness`: concrete instantiation of
    `lem_spectral_one_UN_comp` and `lem_spectral_more_UN_comp` on `K₄`
    (`(⊤ : SimpleGraph (Fin 4))`) routed with `completeGraph (Fin 3) (Fin 1)` and `matching 3`.

## Source correspondence

Corresponds to `Main.tex` (`arXiv:2310.19149v1`), Section 3:
- `\label{lem:spectral_one_UN_comp}`: `Papers.arxiv_2310_19149.lem_spectral_one_UN_comp`.
- `\label{lem:spectral_one_UN}`: `Papers.arxiv_2310_19149.lem_spectral_one_UN`.
- `\label{lem:spectral_one_UN'}`: `Papers.arxiv_2310_19149.lem_spectral_one_UN'`.
- `\label{lem:spectral_more_UN_comp}`: `Papers.arxiv_2310_19149.lem_spectral_more_UN_comp`.
- `\label{lem:spectral_more_UN}`: `Papers.arxiv_2310_19149.lem_spectral_more_UN`.
- `\label{lem:spectral_more_UN'}`: `Papers.arxiv_2310_19149.lem_spectral_more_UN'`.
- `\label{thm:spectral_UN}`: `Papers.arxiv_2310_19149.thm_spectral_UN`.

## Formalization Notes

None.
-/

public section

open Finset
open scoped BigOperators Matrix

namespace Papers.arxiv_2310_19149

/-! ### 1. Single Unique Neighbor via Expander Mixing -/

section OneUniqueNeighbor

private lemma filter_mem_edge_eq_botNeighborFinset_inter {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableEq G.edgeSet]
    (S : Finset G.edgeSet) (v : V) :
    S.filter (fun e ↦ v ∈ e.1) = G.edgeVertexIncidenceGraph.botNeighborFinset v ∩ S := by
  ext e
  simp only [Finset.mem_filter, Finset.mem_inter, BipartiteGraph.mem_botNeighborFinset,
    SimpleGraph.edgeVertexIncidenceGraph_adj, and_comm]

private lemma card_edgeSet_mul_le_of_sum_botNeighborFinset_inter {V : Type*} [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableEq G.edgeSet] {d : ℕ} {lam c : ℝ}
    (hG : G.IsSpectralExpander d lam) (hd : 0 < d) (hc : 0 ≤ c)
    (S : Finset G.edgeSet) (hS : S.Nonempty)
    (hsum : c * (d : ℝ) * (#(G.edgeVertexIncidenceGraph.rightNeighbors S) : ℝ) ≤
      ∑ v ∈ G.edgeVertexIncidenceGraph.rightNeighbors S,
        (#(G.edgeVertexIncidenceGraph.botNeighborFinset v ∩ S) : ℝ)) :
    c * (c - lam / (d : ℝ)) * (Fintype.card G.edgeSet : ℝ) ≤ (#S : ℝ) := by
  classical
  let U : Finset V := G.edgeVertexIncidenceGraph.rightNeighbors S
  have hU_ne : U.Nonempty := by
    obtain ⟨⟨e, he⟩, heS⟩ := hS
    induction e using Sym2.inductionOn with
    | _ x y =>
      exact ⟨x, (G.edgeVertexIncidenceGraph.mem_rightNeighbors_iff S x).mpr
        ⟨⟨s(x, y), he⟩, heS,
          (SimpleGraph.edgeVertexIncidenceGraph_adj G _ x).mpr (Sym2.mem_mk_left x y)⟩⟩
  have hU_pos : (0 : ℝ) < (#U : ℝ) := Nat.cast_pos.mpr hU_ne.card_pos
  have hsum_eq :
      ∑ v ∈ U, (#(G.edgeVertexIncidenceGraph.botNeighborFinset v ∩ S) : ℝ) = 2 * (#S : ℝ) := by
    have hnat := G.edgeVertexIncidenceGraph_sum_card_botNeighborFinset_inter S
    have hcast :
        ((∑ v ∈ U, #(G.edgeVertexIncidenceGraph.botNeighborFinset v ∩ S) : ℕ) : ℝ) =
          ((2 * #S : ℕ) : ℝ) := congrArg Nat.cast hnat
    simpa [U] using hcast
  have hS_bound : c * (d : ℝ) * (#U : ℝ) ≤ 2 * (#S : ℝ) := hsum.trans_eq hsum_eq
  have hinter_le : 2 * (#S : ℝ) ≤ ((Rel.interedges G.Adj U U).card : ℝ) := by
    have hnat : 2 * #S ≤ (Rel.interedges G.Adj U U).card :=
      G.two_mul_card_le_card_interedges_rightNeighbors S
    exact_mod_cast hnat
  have hett :
      ((Rel.interedges G.Adj U U).card : ℝ) ≤
        (d : ℝ) / Fintype.card V * (#U : ℝ) * (#U : ℝ) + lam * (#U : ℝ) := by
    have hmix := (abs_le.mp (hG.abs_card_interedges_sub_div_le U U)).2
    have hsqrt : Real.sqrt ((#U : ℝ) * (#U : ℝ)) = (#U : ℝ) :=
      Real.sqrt_mul_self (Nat.cast_nonneg _)
    rw [hsqrt] at hmix
    linarith
  have hquad :
      c * (d : ℝ) * (#U : ℝ) ≤ ((d : ℝ) / Fintype.card V * (#U : ℝ) + lam) * (#U : ℝ) := by
    have h1 :
        c * (d : ℝ) * (#U : ℝ) ≤
          (d : ℝ) / Fintype.card V * (#U : ℝ) * (#U : ℝ) + lam * (#U : ℝ) :=
      (hS_bound.trans hinter_le).trans hett
    linarith [show ((d : ℝ) / Fintype.card V * (#U : ℝ) + lam) * (#U : ℝ) =
      (d : ℝ) / Fintype.card V * (#U : ℝ) * (#U : ℝ) + lam * (#U : ℝ) by ring]
  have hlin : c * (d : ℝ) ≤ (d : ℝ) / Fintype.card V * (#U : ℝ) + lam :=
    le_of_mul_le_mul_right hquad hU_pos
  have : Nonempty V := hG.nonempty
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hU_lower : (c - lam / (d : ℝ)) * (Fintype.card V : ℝ) ≤ (#U : ℝ) := by
    have hsub : c * (d : ℝ) - lam ≤ (d : ℝ) / Fintype.card V * (#U : ℝ) := by linarith
    have hmul :=
      mul_le_mul_of_nonneg_right hsub (by positivity : 0 ≤ (Fintype.card V : ℝ) / (d : ℝ))
    have hlhs : (c * (d : ℝ) - lam) * ((Fintype.card V : ℝ) / (d : ℝ)) =
        (c - lam / (d : ℝ)) * (Fintype.card V : ℝ) := by
      field_simp [hd_pos.ne']
    have hrhs : ((d : ℝ) / Fintype.card V * (#U : ℝ)) * ((Fintype.card V : ℝ) / (d : ℝ)) =
        (#U : ℝ) := by
      field_simp [hn_pos.ne', hd_pos.ne']
    rwa [hlhs, hrhs] at hmul
  have hedge : 2 * (Fintype.card G.edgeSet : ℝ) = (d : ℝ) * (Fintype.card V : ℝ) := by
    exact_mod_cast hG.isRegularOfDegree.two_mul_card_edgeSet
  have hcd_nn : 0 ≤ c * (d : ℝ) := mul_nonneg hc hd_pos.le
  have hfinal : 2 * (c * (c - lam / (d : ℝ)) * (Fintype.card G.edgeSet : ℝ)) ≤ 2 * (#S : ℝ) := by
    calc 2 * (c * (c - lam / (d : ℝ)) * (Fintype.card G.edgeSet : ℝ))
        = c * (c - lam / (d : ℝ)) * (2 * (Fintype.card G.edgeSet : ℝ)) := by ring
      _ = c * (c - lam / (d : ℝ)) * ((d : ℝ) * (Fintype.card V : ℝ)) := by rw [hedge]
      _ = c * (d : ℝ) * ((c - lam / (d : ℝ)) * (Fintype.card V : ℝ)) := by ring
      _ ≤ c * (d : ℝ) * (#U : ℝ) := mul_le_mul_of_nonneg_left hU_lower hcd_nn
      _ ≤ 2 * (#S : ℝ) := hS_bound
  linarith

/-- Edge-subset density lower bound in a `(d, lam)`-spectral expander: if `S` is a nonempty
subset of edges of `G` and every vertex incident to `S` is incident to at least `δ * d` edges in
`S`, then `|S| ≥ δ * (δ - lam / d) * |E(G)|`. -/
theorem lem_spectral_one_UN {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {d : ℕ} {lam δ : ℝ} (hG : G.IsSpectralExpander d lam)
    (hd : 0 < d) (hδ : 0 ≤ δ) (S : Finset G.edgeSet) (hS : S.Nonempty)
    (hinc : ∀ v : V, (∃ e ∈ S, v ∈ e.1) →
      δ * (d : ℝ) ≤ (#(S.filter (fun e ↦ v ∈ e.1)) : ℝ)) :
    δ * (δ - lam / (d : ℝ)) * (Fintype.card G.edgeSet : ℝ) ≤ (#S : ℝ) := by
  let U : Finset V := G.edgeVertexIncidenceGraph.rightNeighbors S
  have hsum :
      δ * (d : ℝ) * (#U : ℝ) ≤
        ∑ v ∈ U, (#(G.edgeVertexIncidenceGraph.botNeighborFinset v ∩ S) : ℝ) := by
    calc δ * (d : ℝ) * (#U : ℝ)
        = ∑ _v ∈ U, (δ * (d : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ U, (#(G.edgeVertexIncidenceGraph.botNeighborFinset v ∩ S) : ℝ) := by
          refine Finset.sum_le_sum fun v hv ↦ ?_
          obtain ⟨e, heS, hadj⟩ :=
            (G.edgeVertexIncidenceGraph.mem_rightNeighbors_iff S v).mp hv
          have hex : ∃ e ∈ S, v ∈ e.1 :=
            ⟨e, heS, (SimpleGraph.edgeVertexIncidenceGraph_adj G e v).mp hadj⟩
          rw [← filter_mem_edge_eq_botNeighborFinset_inter G S v]
          exact hinc v hex
  exact card_edgeSet_mul_le_of_sum_botNeighborFinset_inter hG hd hδ S hS hsum

/-- Incidence-graph formulation of the minimum-degree edge-subset density bound: if `S` is a
nonempty left-vertex subset of `G.edgeVertexIncidenceGraph` and every vertex `v ∈ N(S)` has at
least `δ * d` neighbors in `S`, then `|S| ≥ δ * (δ - lam / d) * |E(G)|`. -/
theorem lem_spectral_one_UN' {V : Type*} [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] [DecidableEq G.edgeSet] {d : ℕ} {lam δ : ℝ}
    (hG : G.IsSpectralExpander d lam) (hd : 0 < d) (hδ : 0 ≤ δ)
    (S : Finset G.edgeSet) (hS : S.Nonempty)
    (hinc : ∀ v ∈ G.edgeVertexIncidenceGraph.rightNeighbors S,
      δ * (d : ℝ) ≤ (#(G.edgeVertexIncidenceGraph.botNeighborFinset v ∩ S) : ℝ)) :
    δ * (δ - lam / (d : ℝ)) * (Fintype.card G.edgeSet : ℝ) ≤ (#S : ℝ) := by
  let U : Finset V := G.edgeVertexIncidenceGraph.rightNeighbors S
  have hsum :
      δ * (d : ℝ) * (#U : ℝ) ≤
        ∑ v ∈ U, (#(G.edgeVertexIncidenceGraph.botNeighborFinset v ∩ S) : ℝ) := by
    calc δ * (d : ℝ) * (#U : ℝ)
        = ∑ _v ∈ U, (δ * (d : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ U, (#(G.edgeVertexIncidenceGraph.botNeighborFinset v ∩ S) : ℝ) :=
          Finset.sum_le_sum hinc
  exact card_edgeSet_mul_le_of_sum_botNeighborFinset_inter hG hd hδ S hS hsum

/-- Routed product of the edge-vertex incidence graph of a `(d, lam)`-spectral expander `G₀`
with an inner `(d', δ')`-weak unique-neighbor expander `G'` is a
`(2 * d', δ' * (δ' - lam / d))`-weak unique-neighbor expander. -/
theorem lem_spectral_one_UN_comp {V R' : Type*} [Fintype V] [Fintype R']
    {G₀ : SimpleGraph V} [Fintype G₀.edgeSet] {d d' : ℕ} {lam δ' : ℝ}
    (hG₀ : G₀.IsSpectralExpander d lam) (hδ' : 0 ≤ δ')
    (ord : ∀ v : V, Fin d ≃ {e : G₀.edgeSet // G₀.edgeVertexIncidenceGraph.Adj e v})
    {G' : BipartiteGraph (Fin d) R'} (hG' : G'.IsWeakUniqueNeighborExpander d' δ') :
    (G₀.edgeVertexIncidenceGraph.routedProduct ord G').IsWeakUniqueNeighborExpander
      (2 * d') (δ' * (δ' - lam / (d : ℝ))) := by
  rw [BipartiteGraph.isWeakUniqueNeighborExpander_iff]
  refine ⟨G₀.edgeVertexIncidenceGraph_isLeftRegular.routedProduct ord hG'.isLeftRegular, ?_⟩
  intro S hSne hS
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · classical
    have hemp : IsEmpty G₀.edgeSet := hG₀.isRegularOfDegree.isEmpty_edgeSet_of_zero
    obtain ⟨e, _⟩ := hSne
    exact False.elim (hemp.false e)
  · classical
    have hex :
        ∃ v ∈ G₀.edgeVertexIncidenceGraph.rightNeighbors S,
          (#(G₀.edgeVertexIncidenceGraph.botNeighborFinset v ∩ S) : ℝ) < δ' * (d : ℝ) := by
      by_contra hno
      push Not at hno
      have hge := lem_spectral_one_UN' hG₀ hd hδ' S hSne hno
      exact not_lt_of_ge hge hS
    obtain ⟨v, hvU, hv_lt⟩ := hex
    let I : Finset (Fin d) := BipartiteGraph.routedIndexSet G₀.edgeVertexIncidenceGraph ord S v
    have hIne : I.Nonempty := BipartiteGraph.routedIndexSet_nonempty_iff.mpr hvU
    have hIlt : (#I : ℝ) < δ' * (Fintype.card (Fin d) : ℝ) := by
      rw [Fintype.card_fin]
      have hcard : (#I : ℝ) = (#(G₀.edgeVertexIncidenceGraph.botNeighborFinset v ∩ S) : ℝ) :=
        congrArg Nat.cast (BipartiteGraph.card_routedIndexSet G₀.edgeVertexIncidenceGraph ord S v)
      rwa [hcard]
    obtain ⟨v', hv'⟩ := hG'.nonempty_uniqueNeighbors hIne hIlt
    exact ⟨(v, v'), BipartiteGraph.mem_uniqueNeighbors_routedProduct.mpr hv'⟩

end OneUniqueNeighbor

/-! ### 2. Constant Fraction of Unique Neighbors via Expander Mixing -/

section MoreUniqueNeighbors

/-- Quantitative edge-subset density lower bound in a `(d, lam)`-spectral expander: if `S` is a
nonempty edge subset and at least a `γ`-fraction of vertices incident to `S` are incident to at
least `δ * d` edges in `S`, then `|S| ≥ γ * δ * (γ * δ - lam / d) * |E(G)|`. -/
theorem lem_spectral_more_UN {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {d : ℕ} {lam γ δ : ℝ} (hG : G.IsSpectralExpander d lam)
    (hd : 0 < d) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (S : Finset G.edgeSet) (hS : S.Nonempty)
    (hfrac : γ * (#(G.edgeVertexIncidenceGraph.rightNeighbors S) : ℝ) ≤
      (#((G.edgeVertexIncidenceGraph.rightNeighbors S).filter
        (fun v ↦ δ * (d : ℝ) ≤ (#(S.filter (fun e ↦ v ∈ e.1)) : ℝ))) : ℝ)) :
    γ * δ * (γ * δ - lam / (d : ℝ)) * (Fintype.card G.edgeSet : ℝ) ≤ (#S : ℝ) := by
  let U : Finset V := G.edgeVertexIncidenceGraph.rightNeighbors S
  let U_hi : Finset V := U.filter
    (fun v ↦ δ * (d : ℝ) ≤ (#(S.filter (fun e ↦ v ∈ e.1)) : ℝ))
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hδd_nn : 0 ≤ δ * (d : ℝ) := mul_nonneg hδ hd_pos.le
  have hsum :
      (γ * δ) * (d : ℝ) * (#U : ℝ) ≤
        ∑ v ∈ U, (#(G.edgeVertexIncidenceGraph.botNeighborFinset v ∩ S) : ℝ) := by
    calc (γ * δ) * (d : ℝ) * (#U : ℝ)
        = (γ * (#U : ℝ)) * (δ * (d : ℝ)) := by ring
      _ ≤ (#U_hi : ℝ) * (δ * (d : ℝ)) := mul_le_mul_of_nonneg_right hfrac hδd_nn
      _ = ∑ _v ∈ U_hi, (δ * (d : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ U_hi, (#(S.filter (fun e ↦ v ∈ e.1)) : ℝ) :=
          Finset.sum_le_sum fun v hv ↦ (Finset.mem_filter.mp hv).2
      _ = ∑ v ∈ U_hi, (#(G.edgeVertexIncidenceGraph.botNeighborFinset v ∩ S) : ℝ) := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [filter_mem_edge_eq_botNeighborFinset_inter G S v]
      _ ≤ ∑ v ∈ U, (#(G.edgeVertexIncidenceGraph.botNeighborFinset v ∩ S) : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ ↦ Nat.cast_nonneg _)
  exact card_edgeSet_mul_le_of_sum_botNeighborFinset_inter hG hd (mul_nonneg hγ hδ) S hS hsum

/-- Incidence-graph formulation of the quantitative edge-subset density bound: if `S` is a
nonempty left-vertex subset of `G.edgeVertexIncidenceGraph` and at least a `γ`-fraction of
vertices `v ∈ N(S)` satisfy `|N(v) ∩ S| ≥ δ * d`, then
`|S| ≥ γ * δ * (γ * δ - lam / d) * |E(G)|`. -/
theorem lem_spectral_more_UN' {V : Type*} [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] [DecidableEq G.edgeSet] {d : ℕ} {lam γ δ : ℝ}
    (hG : G.IsSpectralExpander d lam) (hd : 0 < d) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (S : Finset G.edgeSet) (hS : S.Nonempty)
    (hfrac : γ * (#(G.edgeVertexIncidenceGraph.rightNeighbors S) : ℝ) ≤
      (#((G.edgeVertexIncidenceGraph.rightNeighbors S).filter
        (fun v ↦ δ * (d : ℝ) ≤
          (#(G.edgeVertexIncidenceGraph.botNeighborFinset v ∩ S) : ℝ))) : ℝ)) :
    γ * δ * (γ * δ - lam / (d : ℝ)) * (Fintype.card G.edgeSet : ℝ) ≤ (#S : ℝ) := by
  let U : Finset V := G.edgeVertexIncidenceGraph.rightNeighbors S
  let U_hi : Finset V := U.filter
    (fun v ↦ δ * (d : ℝ) ≤ (#(G.edgeVertexIncidenceGraph.botNeighborFinset v ∩ S) : ℝ))
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hδd_nn : 0 ≤ δ * (d : ℝ) := mul_nonneg hδ hd_pos.le
  have hsum :
      (γ * δ) * (d : ℝ) * (#U : ℝ) ≤
        ∑ v ∈ U, (#(G.edgeVertexIncidenceGraph.botNeighborFinset v ∩ S) : ℝ) := by
    calc (γ * δ) * (d : ℝ) * (#U : ℝ)
        = (γ * (#U : ℝ)) * (δ * (d : ℝ)) := by ring
      _ ≤ (#U_hi : ℝ) * (δ * (d : ℝ)) := mul_le_mul_of_nonneg_right hfrac hδd_nn
      _ = ∑ _v ∈ U_hi, (δ * (d : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ U_hi, (#(G.edgeVertexIncidenceGraph.botNeighborFinset v ∩ S) : ℝ) :=
          Finset.sum_le_sum fun v hv ↦ (Finset.mem_filter.mp hv).2
      _ ≤ ∑ v ∈ U, (#(G.edgeVertexIncidenceGraph.botNeighborFinset v ∩ S) : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ ↦ Nat.cast_nonneg _)
  exact card_edgeSet_mul_le_of_sum_botNeighborFinset_inter hG hd (mul_nonneg hγ hδ) S hS hsum

/-- Routed product of the edge-vertex incidence graph of a `(d, lam)`-spectral expander `G₀`
with an inner `(d', δ', α')`-strong unique-neighbor expander `G'` is a
`(2 * d', γ * δ' * (γ * δ' - lam / d), (1 - γ) * α' / d)`-strong unique-neighbor expander
for every `γ ∈ (0, 1)`. -/
theorem lem_spectral_more_UN_comp {V R' : Type*} [Fintype V] [Fintype R']
    {G₀ : SimpleGraph V} [Fintype G₀.edgeSet] {d d' : ℕ} {lam δ' α' γ : ℝ}
    (hG₀ : G₀.IsSpectralExpander d lam) (hδ' : 0 ≤ δ') (hα' : 0 ≤ α')
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (ord : ∀ v : V, Fin d ≃ {e : G₀.edgeSet // G₀.edgeVertexIncidenceGraph.Adj e v})
    {G' : BipartiteGraph (Fin d) R'} (hG' : G'.IsStrongUniqueNeighborExpander d' δ' α') :
    (G₀.edgeVertexIncidenceGraph.routedProduct ord G').IsStrongUniqueNeighborExpander
      (2 * d') (γ * δ' * (γ * δ' - lam / (d : ℝ))) ((1 - γ) * α' / (d : ℝ)) := by
  rw [BipartiteGraph.isStrongUniqueNeighborExpander_iff]
  refine ⟨G₀.edgeVertexIncidenceGraph_isLeftRegular.routedProduct ord hG'.isLeftRegular, ?_⟩
  intro S hSne hS
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · classical
    have hemp : IsEmpty G₀.edgeSet := hG₀.isRegularOfDegree.isEmpty_edgeSet_of_zero
    obtain ⟨e, _⟩ := hSne
    exact False.elim (hemp.false e)
  · classical
    let G := G₀.edgeVertexIncidenceGraph
    let U : Finset V := G.rightNeighbors S
    let U_hi : Finset V := U.filter
      (fun v ↦ δ' * (d : ℝ) ≤ (#(G.botNeighborFinset v ∩ S) : ℝ))
    let U_lo : Finset V := U.filter
      (fun v ↦ (#(G.botNeighborFinset v ∩ S) : ℝ) < δ' * (d : ℝ))
    have hdisj : Disjoint U_lo U_hi := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      have h1 := (Finset.mem_filter.mp hv1).2
      have h2 := (Finset.mem_filter.mp hv2).2
      linarith
    have hunion : U_lo ∪ U_hi = U := by
      ext v
      simp only [U_lo, U_hi, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
      · intro hv
        rcases lt_or_ge (#(G.botNeighborFinset v ∩ S) : ℝ) (δ' * (d : ℝ)) with hlt | hge
        · exact Or.inl ⟨hv, hlt⟩
        · exact Or.inr ⟨hv, hge⟩
    have hcard_sum : (#U_lo : ℝ) + (#U_hi : ℝ) = (#U : ℝ) := by
      have hnat : #U_lo + #U_hi = #U := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      exact_mod_cast hnat
    have hU_hi_lt : (#U_hi : ℝ) < γ * (#U : ℝ) := by
      by_contra hge
      push Not at hge
      exact not_lt_of_ge (lem_spectral_more_UN' hG₀ hd hγ0.le hδ' S hSne hge) hS
    have hU_lo_ge : (1 - γ) * (#U : ℝ) ≤ (#U_lo : ℝ) := by linarith
    have hfib_le : ∀ v ∈ U_lo,
        α' * (d' : ℝ) ≤
          (#(G'.uniqueNeighbors (BipartiteGraph.routedIndexSet G ord S v)) : ℝ) := by
      intro v hv
      have hvU : v ∈ U := (Finset.mem_filter.mp hv).1
      have hv_lt : (#(G.botNeighborFinset v ∩ S) : ℝ) < δ' * (d : ℝ) := (Finset.mem_filter.mp hv).2
      let I : Finset (Fin d) := BipartiteGraph.routedIndexSet G ord S v
      have hIne : I.Nonempty := BipartiteGraph.routedIndexSet_nonempty_iff.mpr hvU
      have hIlt : (#I : ℝ) < δ' * (Fintype.card (Fin d) : ℝ) := by
        rw [Fintype.card_fin]
        have hcard : (#I : ℝ) = (#(G.botNeighborFinset v ∩ S) : ℝ) :=
          congrArg Nat.cast (BipartiteGraph.card_routedIndexSet G ord S v)
        rwa [hcard]
      have hI_bound : α' * (d' : ℝ) * (#I : ℝ) ≤ (#(G'.uniqueNeighbors I) : ℝ) :=
        hG'.le_card_uniqueNeighbors hIne hIlt
      have hI_ge_one : (1 : ℝ) ≤ (#I : ℝ) := by
        exact_mod_cast hIne.card_pos
      have hαd'_nn : 0 ≤ α' * (d' : ℝ) := mul_nonneg hα' (Nat.cast_nonneg d')
      calc α' * (d' : ℝ)
          = α' * (d' : ℝ) * 1 := by ring
        _ ≤ α' * (d' : ℝ) * (#I : ℝ) := mul_le_mul_of_nonneg_left hI_ge_one hαd'_nn
        _ ≤ (#(G'.uniqueNeighbors I) : ℝ) := hI_bound
    have hsum_fib :
        (#U_lo : ℝ) * (α' * (d' : ℝ)) ≤
          (#((G.routedProduct ord G').uniqueNeighbors S) : ℝ) := by
      have hsub_le :
          ∑ v ∈ U_lo, #(G'.uniqueNeighbors (BipartiteGraph.routedIndexSet G ord S v)) ≤
            #((G.routedProduct ord G').uniqueNeighbors S) :=
        BipartiteGraph.card_uniqueNeighbors_routedProduct_subset_le G ord G' S
          (Finset.filter_subset _ _)
      have hsub_real :
          ∑ v ∈ U_lo, (#(G'.uniqueNeighbors (BipartiteGraph.routedIndexSet G ord S v)) : ℝ) ≤
            (#((G.routedProduct ord G').uniqueNeighbors S) : ℝ) := by
        exact_mod_cast hsub_le
      calc (#U_lo : ℝ) * (α' * (d' : ℝ))
          = ∑ _v ∈ U_lo, (α' * (d' : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ U_lo,
              (#(G'.uniqueNeighbors (BipartiteGraph.routedIndexSet G ord S v)) : ℝ) :=
            Finset.sum_le_sum hfib_le
        _ ≤ (#((G.routedProduct ord G').uniqueNeighbors S) : ℝ) := hsub_real
    have hU_ge_S : 2 * (#S : ℝ) / (d : ℝ) ≤ (#U : ℝ) := by
      have hbireg : G.IsBiregular 2 d :=
        hG₀.isRegularOfDegree.edgeVertexIncidenceGraph_isBiregular
      have hnat : 2 * #S ≤ d * #U := hbireg.mul_card_le_mul_card_rightNeighbors S
      have hreal : 2 * (#S : ℝ) ≤ (#U : ℝ) * (d : ℝ) := by
        have hcast : (2 : ℝ) * (#S : ℝ) ≤ (d : ℝ) * (#U : ℝ) := by exact_mod_cast hnat
        linarith
      exact (div_le_iff₀ (Nat.cast_pos.mpr hd)).mpr hreal
    have hcoeff_nn : 0 ≤ (1 - γ) * α' * (d' : ℝ) := by
      have : 0 ≤ 1 - γ := by linarith
      positivity
    calc ((1 - γ) * α' / (d : ℝ)) * ((2 * d' : ℕ) : ℝ) * (#S : ℝ)
        = ((1 - γ) * α' * (d' : ℝ)) * (2 * (#S : ℝ) / (d : ℝ)) := by
          push_cast
          ring
      _ ≤ ((1 - γ) * α' * (d' : ℝ)) * (#U : ℝ) :=
          mul_le_mul_of_nonneg_left hU_ge_S hcoeff_nn
      _ = ((1 - γ) * (#U : ℝ)) * (α' * (d' : ℝ)) := by ring
      _ ≤ (#U_lo : ℝ) * (α' * (d' : ℝ)) :=
          mul_le_mul_of_nonneg_right hU_lo_ge (mul_nonneg hα' (Nat.cast_nonneg d'))
      _ ≤ (#((G.routedProduct ord G').uniqueNeighbors S) : ℝ) := hsum_fib

end MoreUniqueNeighbors

/-! ### 3. Explicit Constant-Degree Strong Unique-Neighbor Expander Family -/

section Instantiation

/-- Unconditional existence of arbitrarily unbalanced constant-degree strong unique-neighbor
expanders from spectral expanders: for any `β ∈ (0, 1]`, there exist `δ, α > 0` and integers
`c ≥ 1`, `n₀` such that for every `n ≥ n₀` there is a `c`-left-regular, `β`-unbalanced
`(c, δ, α)`-strong unique-neighbor expander `H` with `|L| ≥ n` and `|R| ≤ β * n`. -/
theorem thm_spectral_UN {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    ∃ (δ α : ℝ) (c n₀ : ℕ), 0 < δ ∧ 0 < α ∧ 1 ≤ c ∧
      ∀ n : ℕ, n₀ ≤ n →
        ∃ (L R : Type) (_ : Fintype L) (_ : Fintype R) (H : BipartiteGraph L R),
          n ≤ Fintype.card L ∧ (Fintype.card R : ℝ) ≤ β * (n : ℝ) ∧
            H.IsLeftRegular c ∧ H.IsUnbalanced β ∧ H.IsStrongUniqueNeighborExpander c δ α := by
  classical
  obtain ⟨δ', d', n'₀, hδ'_pos, hd'_pos, hInnerFam⟩ :=
    BipartiteGraph.exists_strongUniqueNeighborExpander_unbalanced
      (by norm_num : (0 : ℝ) < 1 / 2) (by linarith : 0 < β / 8) (by linarith : β / 8 ≤ 1)
  obtain ⟨d, hd1, hd_ge_d₀, N₀, hSpecFam⟩ :=
    SimpleGraph.exists_isSpectralExpander_family_ge (max 1 n'₀)
      (by positivity : 0 < δ' / 4) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
  have hd_pos : 0 < d := hd1
  have hn'₀_le_d : n'₀ ≤ d := (le_max_right 1 n'₀).trans hd_ge_d₀
  obtain ⟨m, G', hG'_reg, hG'_unb, hG'_un⟩ := hInnerFam d hn'₀_le_d
  have hG'_un' : G'.IsStrongUniqueNeighborExpander d' δ' (1 / 2) := by
    rwa [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hG'_un
  refine ⟨δ' ^ 2 / 8, 1 / (4 * (d : ℝ)), 2 * d', max d (d * N₀),
    by positivity, by positivity, by omega, fun n hn ↦ ?_⟩
  have hd_le_n : d ≤ n := (le_max_left d (d * N₀)).trans hn
  have hdN₀_le_n : d * N₀ ≤ n := (le_max_right d (d * N₀)).trans hn
  let M : ℕ := 2 * (2 * n / d + 1)
  have hN₀_le_M : N₀ ≤ M := by
    have h1 : N₀ ≤ n / d :=
      (Nat.le_div_iff_mul_le hd_pos).mpr (by simpa [mul_comm] using hdN₀_le_n)
    have h2 : n / d ≤ 2 * n / d := Nat.div_le_div_right (by omega)
    omega
  obtain ⟨k, ⟨hk_ge, hk_le⟩, G₀, hG₀⟩ := hSpecFam M hN₀_le_M
  have hk_ge_nat : 2 * n / d + 1 ≤ k := by
    have hcast : ((2 * n / d + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
      have heq : (1 - (1 / 2 : ℝ)) * (M : ℝ) = ((2 * n / d + 1 : ℕ) : ℝ) := by
        dsimp only [M]
        push_cast
        ring
      linarith
    exact Nat.cast_le.mp hcast
  have hk_le_nat : k ≤ M := Nat.cast_le.mp hk_le
  have hbireg : G₀.edgeVertexIncidenceGraph.IsBiregular 2 d :=
    hG₀.isRegularOfDegree.edgeVertexIncidenceGraph_isBiregular
  obtain ⟨ord⟩ := BipartiteGraph.exists_rightOrdering_of_isBiregular hbireg
  let H : BipartiteGraph (↥G₀.edgeSet) (Fin k × Fin m) :=
    G₀.edgeVertexIncidenceGraph.routedProduct ord G'
  have hedge : 2 * Fintype.card G₀.edgeSet = d * k := by
    simpa [Fintype.card_fin] using hG₀.isRegularOfDegree.two_mul_card_edgeSet
  have hn_le_L : n ≤ Fintype.card G₀.edgeSet := by
    have hlt : 2 * n < d * (2 * n / d + 1) := Nat.lt_mul_div_succ (2 * n) hd_pos
    have hmul : d * (2 * n / d + 1) ≤ d * k := Nat.mul_le_mul_left d hk_ge_nat
    omega
  have hL_le_4n : Fintype.card G₀.edgeSet ≤ 4 * n := by
    have hdiv : d * (2 * n / d) ≤ 2 * n := Nat.mul_div_le (2 * n) d
    have hdM : d * M ≤ 8 * n := by
      calc d * M = 2 * (d * (2 * n / d) + d) := by dsimp only [M]; ring
        _ ≤ 2 * (2 * n + n) := by omega
        _ ≤ 8 * n := by omega
    have hdk : d * k ≤ d * M := Nat.mul_le_mul_left d hk_le_nat
    omega
  have hH_unb_quarter : H.IsUnbalanced (β / 4) := by
    have hunb := BipartiteGraph.IsUnbalanced.routedProduct hbireg ord hG'_unb
    rwa [show ((2 : ℕ) : ℝ) * (β / 8) = β / 4 by push_cast; ring] at hunb
  have hH_unb : H.IsUnbalanced β := hH_unb_quarter.mono (by linarith)
  have hR_le_bn : (Fintype.card (Fin k × Fin m) : ℝ) ≤ β * (n : ℝ) := by
    have h1 : (Fintype.card (Fin k × Fin m) : ℝ) ≤ (β / 4) * (Fintype.card G₀.edgeSet : ℝ) :=
      BipartiteGraph.isUnbalanced_iff.mp hH_unb_quarter
    have h2 : (Fintype.card G₀.edgeSet : ℝ) ≤ 4 * (n : ℝ) := by exact_mod_cast hL_le_4n
    calc (Fintype.card (Fin k × Fin m) : ℝ)
        ≤ (β / 4) * (Fintype.card G₀.edgeSet : ℝ) := h1
      _ ≤ (β / 4) * (4 * (n : ℝ)) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = β * (n : ℝ) := by ring
  have hH_un_raw := lem_spectral_more_UN_comp hG₀ (le_of_lt hδ'_pos)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) ord hG'_un'
  have hd_ne : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd_pos).ne'
  have hδ_eq :
      (1 / 2 : ℝ) * δ' * ((1 / 2 : ℝ) * δ' - ((δ' / 4) * (d : ℝ)) / (d : ℝ)) = δ' ^ 2 / 8 := by
    field_simp [hd_ne]
    ring
  have hα_eq : (1 - (1 / 2 : ℝ)) * (1 / 2 : ℝ) / (d : ℝ) = 1 / (4 * (d : ℝ)) := by
    field_simp [hd_ne]
    norm_num
  have hH_un : H.IsStrongUniqueNeighborExpander (2 * d') (δ' ^ 2 / 8) (1 / (4 * (d : ℝ))) := by
    rwa [hδ_eq, hα_eq] at hH_un_raw
  exact ⟨↥G₀.edgeSet, Fin k × Fin m, inferInstance, inferInstance, H,
    hn_le_L, hR_le_bn, hH_un.isLeftRegular, hH_unb, hH_un⟩

end Instantiation

/-! ### 4. Concrete Intended-Domain Non-Vacuity Witness -/

section Witness

private lemma top_fin_four_isSpectralExpander :
    (⊤ : SimpleGraph (Fin 4)).IsSpectralExpander 3 1 := by
  have hreg : (⊤ : SimpleGraph (Fin 4)).IsRegularOfDegree 3 := fun v ↦ by
    fin_cases v <;> decide
  have hcontr : ∀ g : Fin 4 → ℝ, (∑ v : Fin 4, g v = 0) →
      ∑ v : Fin 4, (((⊤ : SimpleGraph (Fin 4)).adjMatrix ℝ *ᵥ g) v) ^ 2 ≤
        (1 : ℝ) ^ 2 * ∑ v : Fin 4, g v ^ 2 := fun g hg ↦ by
    have heig : ∀ v : Fin 4,
        ((⊤ : SimpleGraph (Fin 4)).adjMatrix ℝ *ᵥ g) v = -g v := fun v ↦ by
      rw [SimpleGraph.adjMatrix_mulVec_apply, SimpleGraph.neighborFinset_eq_filter]
      rw [Fin.sum_univ_four] at hg
      fin_cases v <;> simp [Finset.sum_filter, Fin.sum_univ_four] <;> linarith
    simp_rw [heig, neg_sq, one_pow, one_mul, le_rfl]
  exact SimpleGraph.isSpectralExpander_of_mulVec_norm_le (G := (⊤ : SimpleGraph (Fin 4)))
    (d := 3) (μ := 1) (by norm_num) (by norm_num) hreg hcontr

private lemma completeGraph_three_one_isStrongUniqueNeighborExpander :
    (BipartiteGraph.completeGraph (Fin 3) (Fin 1)).IsStrongUniqueNeighborExpander 1 (2 / 3) 1 := by
  rw [BipartiteGraph.isStrongUniqueNeighborExpander_iff,
    BipartiteGraph.isLeftRegular_iff_leftDegree]
  refine ⟨fun u ↦ ?_, fun S hSne hS ↦ ?_⟩
  · have hset :
        (BipartiteGraph.completeGraph (Fin 3) (Fin 1)).topNeighborFinset u = Finset.univ := by
      ext v
      fin_cases v
      simp
    rw [BipartiteGraph.leftDegree_def, hset, Finset.card_univ, Fintype.card_fin]
  · rw [Fintype.card_fin] at hS
    have hS1 : #S = 1 := by
      have hpos : 0 < #S := hSne.card_pos
      have hlt : (#S : ℝ) < 2 := by linarith
      have hlt_nat : #S < 2 := by exact_mod_cast hlt
      omega
    obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.mp hS1
    have huniq :
        (BipartiteGraph.completeGraph (Fin 3) (Fin 1)).uniqueNeighbors {i₀} =
          Finset.univ := by
      ext w
      simp only [BipartiteGraph.mem_uniqueNeighbors_iff, Finset.mem_singleton,
        BipartiteGraph.completeGraph_adj, and_true, Finset.mem_univ, iff_true]
      exact ⟨i₀, rfl, fun _ h ↦ h⟩
    rw [huniq, Finset.card_univ, Fintype.card_fin]
    norm_num

private lemma matching_three_isStrongUniqueNeighborExpander :
    (BipartiteGraph.matching 3).IsStrongUniqueNeighborExpander 1 1 1 := by
  rw [BipartiteGraph.isStrongUniqueNeighborExpander_iff,
    BipartiteGraph.isLeftRegular_iff_leftDegree]
  refine ⟨fun u ↦ ?_, fun S _ _ ↦ ?_⟩
  · have hset : (BipartiteGraph.matching 3).topNeighborFinset u = {u} := by
      ext v
      simp [eq_comm]
    rw [BipartiteGraph.leftDegree_def, hset, Finset.card_singleton]
  · have hsub : S ⊆ (BipartiteGraph.matching 3).uniqueNeighbors S := by
      intro u hu
      rw [(BipartiteGraph.matching 3).mem_uniqueNeighbors_iff S u]
      exact ⟨u, ⟨hu, rfl⟩, fun u' ⟨_, hadj⟩ ↦ hadj⟩
    have hcast : (#S : ℝ) ≤ (#((BipartiteGraph.matching 3).uniqueNeighbors S) : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    simpa using hcast

/-- Concrete intended-domain non-vacuity witness instantiating `lem_spectral_one_UN_comp` and
`lem_spectral_more_UN_comp` on `K₄` (`(⊤ : SimpleGraph (Fin 4))`, a `(3, 1)`-spectral expander)
routed with `completeGraph (Fin 3) (Fin 1)` and `matching 3`. -/
theorem spectral_construction_witness :
    ∃ (ord : ∀ v : Fin 4,
      Fin 3 ≃ {e : (⊤ : SimpleGraph (Fin 4)).edgeSet //
        (⊤ : SimpleGraph (Fin 4)).edgeVertexIncidenceGraph.Adj e v}),
      ((⊤ : SimpleGraph (Fin 4)).edgeVertexIncidenceGraph.routedProduct ord
        (BipartiteGraph.completeGraph (Fin 3) (Fin 1))).IsWeakUniqueNeighborExpander 2 (2 / 9) ∧
      ((⊤ : SimpleGraph (Fin 4)).edgeVertexIncidenceGraph.routedProduct ord
        (BipartiteGraph.completeGraph (Fin 3) (Fin 1))).IsStrongUniqueNeighborExpander
        2 (1 / 12) (1 / 12) ∧
      ((⊤ : SimpleGraph (Fin 4)).edgeVertexIncidenceGraph.routedProduct ord
        (BipartiteGraph.matching 3)).IsWeakUniqueNeighborExpander 2 (2 / 3) ∧
      ((⊤ : SimpleGraph (Fin 4)).edgeVertexIncidenceGraph.routedProduct ord
        (BipartiteGraph.matching 3)).IsStrongUniqueNeighborExpander 2 (1 / 12) (1 / 6) := by
  have hK4 := top_fin_four_isSpectralExpander
  have hbireg := hK4.isRegularOfDegree.edgeVertexIncidenceGraph_isBiregular
  obtain ⟨ord⟩ := BipartiteGraph.exists_rightOrdering_of_isBiregular hbireg
  have hK31_strong := completeGraph_three_one_isStrongUniqueNeighborExpander
  have hK31_un := hK31_strong.isWeakUniqueNeighborExpander (by norm_num) (by omega)
  have hM3_strong := matching_three_isStrongUniqueNeighborExpander
  have hM3_un := hM3_strong.isWeakUniqueNeighborExpander (by norm_num) (by omega)
  refine ⟨ord, ?_, ?_, ?_, ?_⟩
  · have h := lem_spectral_one_UN_comp hK4 (by norm_num : (0 : ℝ) ≤ 2 / 3) ord hK31_un
    rwa [show (2 / 3 : ℝ) * (2 / 3 - 1 / ((3 : ℕ) : ℝ)) = 2 / 9 by norm_num] at h
  · have h := lem_spectral_more_UN_comp hK4 (by norm_num : (0 : ℝ) ≤ 2 / 3)
      (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 3 / 4)
      (by norm_num : (3 / 4 : ℝ) < 1) ord hK31_strong
    rwa [show (3 / 4 : ℝ) * (2 / 3) * ((3 / 4) * (2 / 3) - 1 / ((3 : ℕ) : ℝ)) = 1 / 12 by
        norm_num,
      show (1 - (3 / 4 : ℝ)) * 1 / ((3 : ℕ) : ℝ) = 1 / 12 by norm_num] at h
  · have h := lem_spectral_one_UN_comp hK4 (by norm_num : (0 : ℝ) ≤ 1) ord hM3_un
    rwa [show (1 : ℝ) * (1 - 1 / ((3 : ℕ) : ℝ)) = 2 / 3 by norm_num] at h
  · have h := lem_spectral_more_UN_comp hK4 (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) ord hM3_strong
    rwa [show (1 / 2 : ℝ) * 1 * ((1 / 2) * 1 - 1 / ((3 : ℕ) : ℝ)) = 1 / 12 by norm_num,
      show (1 - (1 / 2 : ℝ)) * 1 / ((3 : ℕ) : ℝ) = 1 / 6 by norm_num] at h

end Witness

end Papers.arxiv_2310_19149
