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

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unique-Neighbor Expanders from Combinatorial Expanders

Formalization of Section 4 ("Unique Neighbor Expanders from Combinatorial Expanders") of
Swastik Kopparty, Noga Ron-Zewi, and Shubhangi Saraf, *Simple Constructions of Unique Neighbor
Expanders from Error-correcting Codes* (`arXiv:2310.19149v1`), developed under standard Lean
axioms on `BipartiteGraph` and `BipartiteGraph.routedProduct`.

## Main declarations

- **Single unique neighbor**:
  `Papers.arxiv_2310_19149.lem_comb_one_UN`,
  `Papers.arxiv_2310_19149.lem_comb_one_UN_comp_of_lt`,
  `Papers.arxiv_2310_19149.lem_comb_one_UN_comp_of_not_nat`.
- **Triangular-prism incidence graph and boundary counterexample**:
  `Papers.arxiv_2310_19149.prismIncidenceGraph`,
  `Papers.arxiv_2310_19149.prismIncidenceGraph_isBiregular`,
  `Papers.arxiv_2310_19149.prismIncidenceGraph_isCombinatorialExpander`,
  `Papers.arxiv_2310_19149.prismOrdering`,
  `Papers.arxiv_2310_19149.lem_comb_one_UN_comp_counterexample`.
- **Constant fraction of unique neighbors**:
  `Papers.arxiv_2310_19149.lem_comb_more_UN`,
  `Papers.arxiv_2310_19149.lem_comb_more_UN_comp`.
- **Instantiation with unbalanced lossless inner expanders**:
  `Papers.arxiv_2310_19149.comb_UN_single`,
  `Papers.arxiv_2310_19149.thm_comb_UN`.
- **Concrete intended-domain witnesses**:
  `Papers.arxiv_2310_19149.combinatorial_construction_witness`,
  `Papers.arxiv_2310_19149.prismIncidenceGraph_routed_of_not_nat_witness`
  (see also `Papers.arxiv_2310_19149.CombinatorialWitness` for `comb_UN_single_witness` and
  `thm_comb_UN_witness`).

## Source correspondence

Corresponds to `Main.tex`, Section 4:

- `\label{lem:comb_one_UN_comp}` (Lemma 4.1):
  `Papers.arxiv_2310_19149.lem_comb_one_UN_comp_of_lt`,
  `Papers.arxiv_2310_19149.lem_comb_one_UN_comp_of_not_nat`, and the boundary counterexample
  `Papers.arxiv_2310_19149.lem_comb_one_UN_comp_counterexample`.
- `\label{lem:comb_one_UN}` (Lemma 4.2):
  `Papers.arxiv_2310_19149.lem_comb_one_UN`.
- `\label{lem:comb_more_UN_comp}` (Lemma 4.3):
  `Papers.arxiv_2310_19149.lem_comb_more_UN_comp`.
- `\label{lem:comb_more_UN}` (Lemma 4.4):
  `Papers.arxiv_2310_19149.lem_comb_more_UN` (which holds for every $\gamma > 0$).
- `\label{thm:comb_UN}` (Theorem 4.5):
  `Papers.arxiv_2310_19149.comb_UN_single` and
  `Papers.arxiv_2310_19149.thm_comb_UN`.

## Formalization Notes

In `arXiv:2310.19149v1`, Lemma 4.1 assumes that the inner
bipartite graph $G'$ on $[d_2]$ is a $(1 / (\alpha d_2))$-unique-neighbor expander and concludes
that $G \circ G'$ is a $\delta$-unique-neighbor expander. In its proof, Lemma 4.2 yields an
outer neighbor $v \in \Gamma_G(S)$ with $|\Gamma_G(v) \cap S| \le 1 / \alpha$, which is then
rewritten as the strict inequality $|I| < 1 / \alpha = (1 / (\alpha d_2)) |L'|$. When
$1 / \alpha \in \mathbb{N}$, equality $|\Gamma_G(v) \cap S| = 1 / \alpha$ can occur at every
$v \in \Gamma_G(S)$, in which case a $(1 / (\alpha d_2))$-unique-neighbor expander need not
produce a unique neighbor for $I$. This boundary discrepancy is witnessed by
`lem_comb_one_UN_comp_counterexample` on the $(2, 3)$-biregular $(1/2, 1/2)$-combinatorial
expander $I(K_3 \square K_2)$ routed with $K_{3, 1}$, and resolved in two sharp ways by
`lem_comb_one_UN_comp_of_lt` (strictly larger inner threshold $\delta' > 1 / (\alpha d_2)$) and
`lem_comb_one_UN_comp_of_not_nat` ($1 / \alpha \notin \mathbb{N}$). By contrast, Lemma 4.3 holds
verbatim even when $1 / (\gamma \alpha) \in \mathbb{N}$,
because $\gamma < 1$ forces strict inequality on the complementary fraction of outer neighbors.
-/

public section

open Finset
open scoped BigOperators

namespace Papers.arxiv_2310_19149

/-! ### 1. Single Unique Neighbor -/

section OneUniqueNeighbor

private lemma sum_natCast_eq {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    (∑ i ∈ s, (f i : ℝ)) = ((∑ i ∈ s, f i : ℕ) : ℝ) :=
  (Nat.cast_sum s f).symm

private lemma card_filter_add_card_filter_not {α : Type*} (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    #(s.filter p) + #(s.filter (fun x ↦ ¬ p x)) = #s := by
  rw [Finset.card_eq_sum_ones, Finset.card_eq_sum_ones, Finset.card_eq_sum_ones]
  exact Finset.sum_filter_add_sum_filter_not s p (fun _ ↦ 1)

private lemma rightNeighbors_nonempty_of_isLeftRegular {L R : Type*} [Fintype R]
    {G : BipartiteGraph L R} {d₁ : ℕ} (hreg : G.IsLeftRegular d₁) (hd₁ : 0 < d₁)
    {S : Finset L} (hS : S.Nonempty) :
    (G.rightNeighbors S).Nonempty := by
  obtain ⟨u, hu⟩ := hS
  have hdeg : 0 < #(G.topNeighborFinset u) := by
    rw [← BipartiteGraph.leftDegree_def, hreg.leftDegree_eq u]
    exact hd₁
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hdeg
  exact ⟨v, (G.mem_rightNeighbors_iff S v).mpr
    ⟨u, hu, BipartiteGraph.mem_topNeighborFinset.mp hv⟩⟩

private lemma rightDegree_pos_of_mem_rightNeighbors {L R : Type*} [Fintype L] [Fintype R]
    {G : BipartiteGraph L R} {d₁ d₂ : ℕ} (hG : G.IsBiregular d₁ d₂)
    {S : Finset L} {v : R} (hv : v ∈ G.rightNeighbors S) :
    0 < d₂ := by
  obtain ⟨u, _, hadj⟩ := (G.mem_rightNeighbors_iff S v).mp hv
  rw [← hG.rightDegree_eq v, BipartiteGraph.rightDegree_def]
  exact Finset.card_pos.mpr ⟨u, BipartiteGraph.mem_botNeighborFinset.mpr hadj⟩

/-- Double-counting size lower bound for subsets $S \subseteq L$ in a $(d_1, d_2)$-biregular
$(\delta, \alpha)$-combinatorial expander: if every neighbor $v \in N_G(S)$ has strictly more
than $1 / \alpha$ neighbors in $S$, then $|S| \ge \delta |L|$. -/
theorem lem_comb_one_UN {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L]
    {G : BipartiteGraph L R} {d₁ d₂ : ℕ} {δ α : ℝ}
    (hG : G.IsBiregular d₁ d₂) (hcomp : G.IsCombinatorialExpander d₁ δ α)
    (hd₁ : 0 < d₁) (hα : 0 < α) (S : Finset L) (hS : S.Nonempty)
    (hdeg : ∀ v ∈ G.rightNeighbors S, 1 / α < (#(G.botNeighborFinset v ∩ S) : ℝ)) :
    δ * (Fintype.card L : ℝ) ≤ (#S : ℝ) := by
  by_contra! hlt
  have hUne : (G.rightNeighbors S).Nonempty :=
    rightNeighbors_nonempty_of_isLeftRegular hG.isLeftRegular hd₁ hS
  have hsum_lt :
      (#(G.rightNeighbors S) : ℝ) * (1 / α) <
        ∑ v ∈ G.rightNeighbors S, (#(G.botNeighborFinset v ∩ S) : ℝ) := by
    calc
      (#(G.rightNeighbors S) : ℝ) * (1 / α)
          = ∑ _ ∈ G.rightNeighbors S, (1 / α) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ < ∑ v ∈ G.rightNeighbors S, (#(G.botNeighborFinset v ∩ S) : ℝ) :=
            Finset.sum_lt_sum_of_nonempty hUne hdeg
  have hsum_eq :
      ∑ v ∈ G.rightNeighbors S, (#(G.botNeighborFinset v ∩ S) : ℝ) = (d₁ : ℝ) * (#S : ℝ) := by
    rw [sum_natCast_eq]
    exact_mod_cast hG.isLeftRegular.sum_card_botNeighborFinset_inter_eq S
  have hnb_lt : (#(G.rightNeighbors S) : ℝ) < α * (d₁ : ℝ) * (#S : ℝ) := by
    have h1 : (#(G.rightNeighbors S) : ℝ) * (1 / α) < (d₁ : ℝ) * (#S : ℝ) :=
      hsum_lt.trans_eq hsum_eq
    have h2 :
        α * ((#(G.rightNeighbors S) : ℝ) * (1 / α)) < α * ((d₁ : ℝ) * (#S : ℝ)) :=
      mul_lt_mul_of_pos_left h1 hα
    have hcancel : α * ((#(G.rightNeighbors S) : ℝ) * (1 / α)) = (#(G.rightNeighbors S) : ℝ) := by
      field_simp
    linarith
  have hnb_ge : α * (d₁ : ℝ) * (#S : ℝ) ≤ (#(G.rightNeighbors S) : ℝ) :=
    hcomp.le_card_rightNeighbors hS hlt
  linarith

private lemma exists_low_degree_neighbor {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L]
    {G : BipartiteGraph L R} {d₁ d₂ : ℕ} {δ α : ℝ}
    (hG : G.IsBiregular d₁ d₂) (hcomp : G.IsCombinatorialExpander d₁ δ α)
    (hd₁ : 0 < d₁) (hα : 0 < α) {S : Finset L} (hS : S.Nonempty)
    (hSlt : (#S : ℝ) < δ * (Fintype.card L : ℝ)) :
    ∃ v ∈ G.rightNeighbors S, (#(G.botNeighborFinset v ∩ S) : ℝ) ≤ 1 / α := by
  by_contra! hall
  exact not_le_of_gt hSlt (lem_comb_one_UN hG hcomp hd₁ hα S hS hall)

/-- Single-unique-neighbor routed-product composition when the inner weak unique-neighbor expander
threshold $\delta'$ strictly exceeds $1 / (\alpha d_2)$: if $G$ is a $(d_1, d_2)$-biregular
$(\delta, \alpha)$-combinatorial expander with $d_1 > 0$ and $\alpha > 0$, and $G'$ is a
$(d', \delta')$-weak unique-neighbor expander on $\mathrm{Fin}\,d_2$ with
$1 / (\alpha d_2) < \delta'$, then $G \circ_{\pi} G'$ is a $(d_1 d', \delta)$-weak
unique-neighbor expander. -/
theorem lem_comb_one_UN_comp_of_lt {L R R' : Type*} [Fintype L] [Fintype R] [Fintype R']
    {G : BipartiteGraph L R} {d₁ d₂ d' : ℕ}
    {G' : BipartiteGraph (Fin d₂) R'} {δ α δ' : ℝ}
    (hd₁ : 0 < d₁) (hα : 0 < α)
    (hG : G.IsBiregular d₁ d₂) (hcomp : G.IsCombinatorialExpander d₁ δ α)
    (ord : ∀ v : R, Fin d₂ ≃ {u : L // G.Adj u v})
    (hδ' : 1 / (α * (d₂ : ℝ)) < δ') (hG' : G'.IsWeakUniqueNeighborExpander d' δ') :
    (G.routedProduct ord G').IsWeakUniqueNeighborExpander (d₁ * d') δ := by
  classical
  refine ⟨hG.isLeftRegular.routedProduct ord hG'.isLeftRegular, fun S hSne hSlt ↦ ?_⟩
  obtain ⟨v, hv, hdeg_le⟩ := exists_low_degree_neighbor hG hcomp hd₁ hα hSne hSlt
  have hd₂_pos : (0 : ℝ) < (d₂ : ℝ) :=
    Nat.cast_pos.mpr (rightDegree_pos_of_mem_rightNeighbors hG hv)
  let I := BipartiteGraph.routedIndexSet G ord S v
  have hIne : I.Nonempty := (BipartiteGraph.routedIndexSet_nonempty_iff (ord := ord)).mpr hv
  have hIcard : (#I : ℝ) ≤ 1 / α := by
    have hcard_eq : (#I : ℝ) = (#(G.botNeighborFinset v ∩ S) : ℝ) := by
      exact_mod_cast BipartiteGraph.card_routedIndexSet G ord S v
    linarith
  have hIlt : (#I : ℝ) < δ' * (Fintype.card (Fin d₂) : ℝ) := by
    have hrewrite : 1 / α = (1 / (α * (d₂ : ℝ))) * (d₂ : ℝ) := by
      field_simp
    rw [Fintype.card_fin]
    calc
      (#I : ℝ) ≤ 1 / α := hIcard
      _ = (1 / (α * (d₂ : ℝ))) * (d₂ : ℝ) := hrewrite
      _ < δ' * (d₂ : ℝ) := mul_lt_mul_of_pos_right hδ' hd₂_pos
  obtain ⟨v', hv'⟩ := hG'.nonempty_uniqueNeighbors hIne hIlt
  exact ⟨(v, v'), BipartiteGraph.mem_uniqueNeighbors_routedProduct.mpr hv'⟩

/-- Single-unique-neighbor routed-product composition at the boundary threshold
$1 / (\alpha d_2)$ when $1 / \alpha \notin \mathbb{N}$: if $G$ is a $(d_1, d_2)$-biregular
$(\delta, \alpha)$-combinatorial expander with $d_1 > 0$, $\alpha > 0$, $1 / \alpha < d_2$, and
$1 / \alpha \notin \mathbb{N}$, and $G'$ is a $(d', 1 / (\alpha d_2))$-weak unique-neighbor
expander on $\mathrm{Fin}\,d_2$, then $G \circ_{\pi} G'$ is a $(d_1 d', \delta)$-weak
unique-neighbor expander. -/
theorem lem_comb_one_UN_comp_of_not_nat {L R R' : Type*} [Fintype L] [Fintype R] [Fintype R']
    {G : BipartiteGraph L R} {d₁ d₂ d' : ℕ}
    {G' : BipartiteGraph (Fin d₂) R'} {δ α : ℝ}
    (hd₁ : 0 < d₁) (hα : 0 < α) (hnot_nat : ¬ ∃ k : ℕ, (k : ℝ) = 1 / α)
    (hd₂ : 1 / α < (d₂ : ℝ))
    (hG : G.IsBiregular d₁ d₂) (hcomp : G.IsCombinatorialExpander d₁ δ α)
    (ord : ∀ v : R, Fin d₂ ≃ {u : L // G.Adj u v})
    (hG' : G'.IsWeakUniqueNeighborExpander d' (1 / (α * (d₂ : ℝ)))) :
    (G.routedProduct ord G').IsWeakUniqueNeighborExpander (d₁ * d') δ := by
  classical
  refine ⟨hG.isLeftRegular.routedProduct ord hG'.isLeftRegular, fun S hSne hSlt ↦ ?_⟩
  obtain ⟨v, hv, hdeg_le⟩ := exists_low_degree_neighbor hG hcomp hd₁ hα hSne hSlt
  have hd₂_pos : (0 : ℝ) < (d₂ : ℝ) := (by positivity : (0 : ℝ) < 1 / α).trans hd₂
  let I := BipartiteGraph.routedIndexSet G ord S v
  have hIne : I.Nonempty := (BipartiteGraph.routedIndexSet_nonempty_iff (ord := ord)).mpr hv
  have hIle : (#I : ℝ) ≤ 1 / α := by
    have hcard_eq : (#I : ℝ) = (#(G.botNeighborFinset v ∩ S) : ℝ) := by
      exact_mod_cast BipartiteGraph.card_routedIndexSet G ord S v
    linarith
  have hIne_eq : (#I : ℝ) ≠ 1 / α := fun heq ↦ hnot_nat ⟨#I, heq⟩
  have hIlt_alpha : (#I : ℝ) < 1 / α := lt_of_le_of_ne hIle hIne_eq
  have hIlt : (#I : ℝ) < (1 / (α * (d₂ : ℝ))) * (Fintype.card (Fin d₂) : ℝ) := by
    have hrewrite : (1 / (α * (d₂ : ℝ))) * (d₂ : ℝ) = 1 / α := by
      field_simp
    rwa [Fintype.card_fin, hrewrite]
  obtain ⟨v', hv'⟩ := hG'.nonempty_uniqueNeighbors hIne hIlt
  exact ⟨(v, v'), BipartiteGraph.mem_uniqueNeighbors_routedProduct.mpr hv'⟩

end OneUniqueNeighbor

/-! ### 2. Triangular-Prism Incidence Graph and Boundary Counterexample -/

section PrismCounterexample

private def prismEndpoints : Fin 9 → Fin 6 × Fin 6
  | ⟨0, _⟩ => (0, 1)
  | ⟨1, _⟩ => (1, 2)
  | ⟨2, _⟩ => (2, 0)
  | ⟨3, _⟩ => (0, 3)
  | ⟨4, _⟩ => (1, 4)
  | ⟨5, _⟩ => (2, 5)
  | ⟨6, _⟩ => (3, 4)
  | ⟨7, _⟩ => (4, 5)
  | ⟨8, _⟩ => (5, 3)

private lemma prismEndpoints_ne : ∀ e : Fin 9, (prismEndpoints e).1 ≠ (prismEndpoints e).2 := by
  decide

private lemma prismEndpoints_inj :
    ∀ e₁ e₂ : Fin 9,
      ((prismEndpoints e₁).1 = (prismEndpoints e₂).1 ∧
          (prismEndpoints e₁).2 = (prismEndpoints e₂).2) ∨
        ((prismEndpoints e₁).1 = (prismEndpoints e₂).2 ∧
          (prismEndpoints e₁).2 = (prismEndpoints e₂).1) →
      e₁ = e₂ := by
  decide

/-- The edge-vertex incidence bipartite graph $I(K_3 \square K_2)$ of the triangular prism graph
on $9$ edges (`Fin 9`) and $6$ vertices (`Fin 6`). -/
def prismIncidenceGraph : BipartiteGraph (Fin 9) (Fin 6) :=
  BipartiteGraph.ofAdj (fun e v ↦ v = (prismEndpoints e).1 ∨ v = (prismEndpoints e).2)

private instance : DecidableRel prismIncidenceGraph.Adj :=
  BipartiteGraph.instDecidableRelOfAdj _

private lemma prismIncidenceGraph_adj (e : Fin 9) (v : Fin 6) :
    prismIncidenceGraph.Adj e v ↔ v = (prismEndpoints e).1 ∨ v = (prismEndpoints e).2 :=
  Iff.rfl

private def prismRightFinset : Fin 6 → Finset (Fin 9)
  | ⟨0, _⟩ => {0, 2, 3}
  | ⟨1, _⟩ => {0, 1, 4}
  | ⟨2, _⟩ => {1, 2, 5}
  | ⟨3, _⟩ => {3, 6, 8}
  | ⟨4, _⟩ => {4, 6, 7}
  | ⟨5, _⟩ => {5, 7, 8}

private lemma prismRightFinset_mem :
    ∀ (v : Fin 6) (e : Fin 9), e ∈ prismRightFinset v ↔ prismIncidenceGraph.Adj e v := by
  decide

private lemma prismRightFinset_card : ∀ v : Fin 6, #(prismRightFinset v) = 3 := by
  decide

/-- The triangular-prism incidence graph $I(K_3 \square K_2)$ is $(2, 3)$-biregular. -/
theorem prismIncidenceGraph_isBiregular : prismIncidenceGraph.IsBiregular 2 3 := by
  rw [BipartiteGraph.isBiregular_iff_degrees]
  refine ⟨fun e ↦ ?_, fun v ↦ ?_⟩
  · have hset :
        prismIncidenceGraph.topNeighborFinset e =
          {(prismEndpoints e).1, (prismEndpoints e).2} := by
      ext v
      simp [BipartiteGraph.mem_topNeighborFinset, prismIncidenceGraph_adj,
        Finset.mem_insert, Finset.mem_singleton]
    rw [BipartiteGraph.leftDegree_def, hset, Finset.card_pair (prismEndpoints_ne e)]
  · have hset : prismIncidenceGraph.botNeighborFinset v = prismRightFinset v := by
      ext e
      rw [BipartiteGraph.mem_botNeighborFinset, prismRightFinset_mem]
    rw [BipartiteGraph.rightDegree_def, hset, prismRightFinset_card]

private lemma prismIncidenceGraph_two_mul_card_le (S : Finset (Fin 9)) :
    2 * #S ≤ #(prismIncidenceGraph.rightNeighbors S) * #(prismIncidenceGraph.rightNeighbors S) -
      #(prismIncidenceGraph.rightNeighbors S) := by
  let N := prismIncidenceGraph.rightNeighbors S
  let p₁ : Fin 9 → Fin 6 × Fin 6 := fun e ↦ ((prismEndpoints e).1, (prismEndpoints e).2)
  let p₂ : Fin 9 → Fin 6 × Fin 6 := fun e ↦ ((prismEndpoints e).2, (prismEndpoints e).1)
  have hsub₁ : S.image p₁ ⊆ N.offDiag := by
    intro q hq
    obtain ⟨e, heS, rfl⟩ := Finset.mem_image.mp hq
    rw [Finset.mem_offDiag]
    exact ⟨(prismIncidenceGraph.mem_rightNeighbors_iff S _).mpr ⟨e, heS, Or.inl rfl⟩,
      (prismIncidenceGraph.mem_rightNeighbors_iff S _).mpr ⟨e, heS, Or.inr rfl⟩,
      prismEndpoints_ne e⟩
  have hsub₂ : S.image p₂ ⊆ N.offDiag := by
    intro q hq
    obtain ⟨e, heS, rfl⟩ := Finset.mem_image.mp hq
    rw [Finset.mem_offDiag]
    exact ⟨(prismIncidenceGraph.mem_rightNeighbors_iff S _).mpr ⟨e, heS, Or.inr rfl⟩,
      (prismIncidenceGraph.mem_rightNeighbors_iff S _).mpr ⟨e, heS, Or.inl rfl⟩,
      (prismEndpoints_ne e).symm⟩
  have hdisj : Disjoint (S.image p₁) (S.image p₂) := by
    rw [Finset.disjoint_left]
    intro q hq₁ hq₂
    obtain ⟨e₁, _, rfl⟩ := Finset.mem_image.mp hq₁
    obtain ⟨e₂, _, heq⟩ := Finset.mem_image.mp hq₂
    have hp := Prod.mk.inj heq
    have he12 : e₁ = e₂ := prismEndpoints_inj e₁ e₂ (Or.inr ⟨hp.1.symm, hp.2.symm⟩)
    rw [he12] at hp
    exact prismEndpoints_ne e₂ hp.1.symm
  have hinj₁ : Set.InjOn p₁ S := by
    intro e₁ _ e₂ _ heq
    have hp := Prod.mk.inj heq
    exact prismEndpoints_inj e₁ e₂ (Or.inl hp)
  have hinj₂ : Set.InjOn p₂ S := by
    intro e₁ _ e₂ _ heq
    have hp := Prod.mk.inj heq
    exact prismEndpoints_inj e₁ e₂ (Or.inl ⟨hp.2, hp.1⟩)
  have hcard_union : #(S.image p₁ ∪ S.image p₂) = 2 * #S := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj₁,
      Finset.card_image_of_injOn hinj₂]
    omega
  calc
    2 * #S = #(S.image p₁ ∪ S.image p₂) := hcard_union.symm
    _ ≤ #(N.offDiag) := Finset.card_le_card (Finset.union_subset hsub₁ hsub₂)
    _ = #N * #N - #N := Finset.offDiag_card N

/-- The triangular-prism incidence graph $I(K_3 \square K_2)$ is a
$(2, 1/2, 1/2)$-combinatorial expander. -/
theorem prismIncidenceGraph_isCombinatorialExpander :
    prismIncidenceGraph.IsCombinatorialExpander 2 (1 / 2) (1 / 2) := by
  refine ⟨prismIncidenceGraph_isBiregular.isLeftRegular, fun S hSne hSlt ↦ ?_⟩
  rw [Fintype.card_fin] at hSlt
  have hS_le : #S ≤ 4 := by
    have hlt_nat : #S < 5 := by
      have hreal : (#S : ℝ) < (5 : ℝ) := by linarith
      exact Nat.cast_lt.mp hreal
    omega
  have hS_pos : 1 ≤ #S := hSne.card_pos
  have hcard := prismIncidenceGraph_two_mul_card_le S
  have hle_nat : #S ≤ #(prismIncidenceGraph.rightNeighbors S) := by
    generalize hk : #(prismIncidenceGraph.rightNeighbors S) = k at hcard ⊢
    rcases k with _ | _ | _ | _ | k
    · change 2 * #S ≤ 0 at hcard; omega
    · change 2 * #S ≤ 0 at hcard; omega
    · change 2 * #S ≤ 2 at hcard; omega
    · change 2 * #S ≤ 6 at hcard; omega
    · omega
  have hle_real : (#S : ℝ) ≤ (#(prismIncidenceGraph.rightNeighbors S) : ℝ) :=
    Nat.cast_le.mpr hle_nat
  linarith

private def prismPort : Fin 6 → Fin 3 → Fin 9
  | ⟨0, _⟩, ⟨0, _⟩ => 0
  | ⟨0, _⟩, ⟨1, _⟩ => 2
  | ⟨0, _⟩, ⟨2, _⟩ => 3
  | ⟨1, _⟩, ⟨0, _⟩ => 0
  | ⟨1, _⟩, ⟨1, _⟩ => 1
  | ⟨1, _⟩, ⟨2, _⟩ => 4
  | ⟨2, _⟩, ⟨0, _⟩ => 1
  | ⟨2, _⟩, ⟨1, _⟩ => 2
  | ⟨2, _⟩, ⟨2, _⟩ => 5
  | ⟨3, _⟩, ⟨0, _⟩ => 3
  | ⟨3, _⟩, ⟨1, _⟩ => 6
  | ⟨3, _⟩, ⟨2, _⟩ => 8
  | ⟨4, _⟩, ⟨0, _⟩ => 4
  | ⟨4, _⟩, ⟨1, _⟩ => 6
  | ⟨4, _⟩, ⟨2, _⟩ => 7
  | ⟨5, _⟩, ⟨0, _⟩ => 5
  | ⟨5, _⟩, ⟨1, _⟩ => 7
  | ⟨5, _⟩, ⟨2, _⟩ => 8

private def prismInvPort : Fin 6 → Fin 9 → Fin 3
  | ⟨0, _⟩, ⟨0, _⟩ => 0
  | ⟨0, _⟩, ⟨2, _⟩ => 1
  | ⟨0, _⟩, ⟨3, _⟩ => 2
  | ⟨1, _⟩, ⟨0, _⟩ => 0
  | ⟨1, _⟩, ⟨1, _⟩ => 1
  | ⟨1, _⟩, ⟨4, _⟩ => 2
  | ⟨2, _⟩, ⟨1, _⟩ => 0
  | ⟨2, _⟩, ⟨2, _⟩ => 1
  | ⟨2, _⟩, ⟨5, _⟩ => 2
  | ⟨3, _⟩, ⟨3, _⟩ => 0
  | ⟨3, _⟩, ⟨6, _⟩ => 1
  | ⟨3, _⟩, ⟨8, _⟩ => 2
  | ⟨4, _⟩, ⟨4, _⟩ => 0
  | ⟨4, _⟩, ⟨6, _⟩ => 1
  | ⟨4, _⟩, ⟨7, _⟩ => 2
  | ⟨5, _⟩, ⟨5, _⟩ => 0
  | ⟨5, _⟩, ⟨7, _⟩ => 1
  | ⟨5, _⟩, ⟨8, _⟩ => 2
  | _, _ => 0

private lemma prismPort_adj :
    ∀ (v : Fin 6) (i : Fin 3), prismIncidenceGraph.Adj (prismPort v i) v := by
  decide

private lemma prismInvPort_left :
    ∀ (v : Fin 6) (i : Fin 3), prismInvPort v (prismPort v i) = i := by
  decide

private lemma prismInvPort_right :
    ∀ (v : Fin 6) (u : Fin 9),
      prismIncidenceGraph.Adj u v → prismPort v (prismInvPort v u) = u := by
  decide

/-- Local right-incident edge ordering on `prismIncidenceGraph`, placing the triangle edges
`{0, 1, 2}` in ports `0` and `1` at vertices `0`, `1`, and `2`. -/
def prismOrdering : ∀ v : Fin 6, Fin 3 ≃ {u : Fin 9 // prismIncidenceGraph.Adj u v} :=
  fun v ↦
    { toFun := fun i ↦ ⟨prismPort v i, prismPort_adj v i⟩
      invFun := fun u ↦ prismInvPort v u.1
      left_inv := prismInvPort_left v
      right_inv := fun ⟨u, hu⟩ ↦ Subtype.ext (prismInvPort_right v u hu) }

private lemma prismOrdering_apply_val (v : Fin 6) (i : Fin 3) :
    (prismOrdering v i).1 = prismPort v i := rfl

private lemma completeGraph_three_one_isWeakUniqueNeighborExpander :
    (BipartiteGraph.completeGraph (Fin 3) (Fin 1)).IsWeakUniqueNeighborExpander 1
      (1 / ((1 / 2 : ℝ) * (3 : ℝ))) := by
  rw [BipartiteGraph.isWeakUniqueNeighborExpander_iff,
    BipartiteGraph.isLeftRegular_iff_leftDegree]
  refine ⟨fun u ↦ ?_, fun I hIne hIlt ↦ ?_⟩
  · have hset :
        (BipartiteGraph.completeGraph (Fin 3) (Fin 1)).topNeighborFinset u = Finset.univ := by
      ext v
      fin_cases v
      simp
    rw [BipartiteGraph.leftDegree_def, hset, Finset.card_univ, Fintype.card_fin]
  · rw [Fintype.card_fin] at hIlt
    have hI_lt_two : #I < 2 := by
      have hreal : (#I : ℝ) < (2 : ℝ) := by linarith
      exact Nat.cast_lt.mp hreal
    have hI_pos : 1 ≤ #I := hIne.card_pos
    obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.mp (by omega : #I = 1)
    refine ⟨0,
      ((BipartiteGraph.completeGraph (Fin 3) (Fin 1)).mem_uniqueNeighbors_iff {i₀} 0).mpr ?_⟩
    exact ⟨i₀, ⟨Finset.mem_singleton_self i₀, BipartiteGraph.completeGraph_adj i₀ 0⟩,
      fun j ⟨hj, _⟩ ↦ Finset.mem_singleton.mp hj⟩

private lemma prism_routed_complete_not_isWeakUniqueNeighborExpander :
    ¬ (prismIncidenceGraph.routedProduct prismOrdering
      (BipartiteGraph.completeGraph (Fin 3) (Fin 1))).IsWeakUniqueNeighborExpander
        (2 * 1) (1 / 2) := by
  intro h
  let S : Finset (Fin 9) := {0, 1, 2}
  have h01 : (0 : Fin 9) ≠ 1 := by decide
  have h02 : (0 : Fin 9) ≠ 2 := by decide
  have h12 : (1 : Fin 9) ≠ 2 := by decide
  have hScard : #S = 3 := by
    simp only [S, Finset.mem_insert, Finset.mem_singleton, h01, h02, h12, or_self,
      not_false_eq_true, Finset.card_insert_of_notMem, Finset.card_singleton]
  have hSne : S.Nonempty := ⟨0, by simp [S]⟩
  have hSlt : (#S : ℝ) < (1 / 2) * (Fintype.card (Fin 9) : ℝ) := by
    rw [hScard, Fintype.card_fin]
    norm_num
  obtain ⟨⟨v, v'⟩, hv⟩ := h.nonempty_uniqueNeighbors hSne hSlt
  have hv' := BipartiteGraph.mem_uniqueNeighbors_routedProduct.mp hv
  have hcard_one :
      #(BipartiteGraph.routedIndexSet prismIncidenceGraph prismOrdering S v) = 1 := by
    have h1 := BipartiteGraph.mem_uniqueNeighbors_iff_card.mp hv'
    have hinter :
        (BipartiteGraph.completeGraph (Fin 3) (Fin 1)).botNeighborFinset v' ∩
            BipartiteGraph.routedIndexSet prismIncidenceGraph prismOrdering S v =
          BipartiteGraph.routedIndexSet prismIncidenceGraph prismOrdering S v := by
      ext i
      simp
    rwa [hinter] at h1
  have hnot_one :
      ∀ w : Fin 6,
        #(BipartiteGraph.routedIndexSet prismIncidenceGraph prismOrdering S w) ≠ 1 := by
    intro w
    have hmem_iff :
        ∀ i : Fin 3,
          i ∈ BipartiteGraph.routedIndexSet prismIncidenceGraph prismOrdering S w ↔
            prismPort w i ∈ S := fun i ↦ by
      rw [BipartiteGraph.mem_routedIndexSet, prismOrdering_apply_val]
    have hpair_ge :
        prismPort w 0 ∈ S → prismPort w 1 ∈ S →
          #(BipartiteGraph.routedIndexSet prismIncidenceGraph prismOrdering S w) ≠ 1 := by
      intro h0 h1
      have hsub :
          ({0, 1} : Finset (Fin 3)) ⊆
            BipartiteGraph.routedIndexSet prismIncidenceGraph prismOrdering S w := by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl
        · exact (hmem_iff 0).mpr h0
        · exact (hmem_iff 1).mpr h1
      have h2 : 2 ≤ #(BipartiteGraph.routedIndexSet prismIncidenceGraph prismOrdering S w) := by
        simpa [Finset.card_pair (by decide : (0 : Fin 3) ≠ 1)] using Finset.card_le_card hsub
      omega
    have hemp_ne :
        (∀ i : Fin 3, prismPort w i ∉ S) →
          #(BipartiteGraph.routedIndexSet prismIncidenceGraph prismOrdering S w) ≠ 1 := by
      intro hall
      have hemp : BipartiteGraph.routedIndexSet prismIncidenceGraph prismOrdering S w = ∅ := by
        ext i
        simp only [hmem_iff i, Finset.notMem_empty, iff_false]
        exact hall i
      rw [hemp, Finset.card_empty]
      omega
    fin_cases w
    · exact hpair_ge (by decide) (by decide)
    · exact hpair_ge (by decide) (by decide)
    · exact hpair_ge (by decide) (by decide)
    · exact hemp_ne (by decide)
    · exact hemp_ne (by decide)
    · exact hemp_ne (by decide)
  exact hnot_one v hcard_one

/-- Explicit finite-graph boundary counterexample to the literal non-strict threshold statement
when $1 / \alpha \in \mathbb{N}$: $G = I(K_3 \square K_2)$ is $(2, 3)$-biregular and a
$(2, 1/2, 1/2)$-combinatorial expander with $1 / \alpha = 2 < 3$, and $G' = K_{3, 1}$ is a
$(1, 1 / (\alpha d_2))$-weak unique-neighbor expander, yet $G \circ_{\pi} G'$ fails to be a
$(2, 1/2)$-weak unique-neighbor expander on the triangle edge set $S = \{0, 1, 2\}$. -/
theorem lem_comb_one_UN_comp_counterexample :
    ∃ (G : BipartiteGraph (Fin 9) (Fin 6))
      (ord : ∀ v : Fin 6, Fin 3 ≃ {u : Fin 9 // G.Adj u v})
      (G' : BipartiteGraph (Fin 3) (Fin 1)),
      G.IsBiregular 2 3 ∧
      G.IsCombinatorialExpander 2 (1 / 2) (1 / 2) ∧
      (1 / (1 / 2 : ℝ) < (3 : ℝ)) ∧
      G'.IsWeakUniqueNeighborExpander 1 (1 / ((1 / 2 : ℝ) * (3 : ℝ))) ∧
      ¬ (G.routedProduct ord G').IsWeakUniqueNeighborExpander (2 * 1) (1 / 2) :=
  ⟨prismIncidenceGraph, prismOrdering, BipartiteGraph.completeGraph (Fin 3) (Fin 1),
    prismIncidenceGraph_isBiregular, prismIncidenceGraph_isCombinatorialExpander, by norm_num,
    completeGraph_three_one_isWeakUniqueNeighborExpander,
    prism_routed_complete_not_isWeakUniqueNeighborExpander⟩

end PrismCounterexample

/-! ### 3. Constant Fraction of Unique Neighbors -/

section MoreUniqueNeighbors

/-- Quantitative double-counting lower bound: if at least a $\gamma$-fraction of the neighbors
$v \in N_G(S)$ have strictly more than $1 / (\gamma \alpha)$ neighbors in $S$, then
$|S| \ge \delta |L|$. -/
theorem lem_comb_more_UN {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L]
    {G : BipartiteGraph L R} {d₁ d₂ : ℕ} {δ α γ : ℝ}
    (hG : G.IsBiregular d₁ d₂) (hcomp : G.IsCombinatorialExpander d₁ δ α)
    (hd₁ : 0 < d₁) (hα : 0 < α) (hγ0 : 0 < γ)
    (S : Finset L) (hS : S.Nonempty)
    (hA : γ * (#(G.rightNeighbors S) : ℝ) ≤
      (#((G.rightNeighbors S).filter
        (fun v ↦ 1 / (γ * α) < (#(G.botNeighborFinset v ∩ S) : ℝ))) : ℝ)) :
    δ * (Fintype.card L : ℝ) ≤ (#S : ℝ) := by
  by_contra! hlt
  let U := G.rightNeighbors S
  let A := U.filter (fun v ↦ 1 / (γ * α) < (#(G.botNeighborFinset v ∩ S) : ℝ))
  have hUne : U.Nonempty := rightNeighbors_nonempty_of_isLeftRegular hG.isLeftRegular hd₁ hS
  have hUpos : (0 : ℝ) < (#U : ℝ) := Nat.cast_pos.mpr hUne.card_pos
  have hApos : (0 : ℝ) < (#A : ℝ) := (mul_pos hγ0 hUpos).trans_le hA
  have hAne : A.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hApos)
  have hγα_pos : 0 < 1 / (γ * α) := by positivity
  have hsum_A :
      (#A : ℝ) * (1 / (γ * α)) < ∑ v ∈ A, (#(G.botNeighborFinset v ∩ S) : ℝ) := by
    calc
      (#A : ℝ) * (1 / (γ * α))
          = ∑ _ ∈ A, (1 / (γ * α)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ < ∑ v ∈ A, (#(G.botNeighborFinset v ∩ S) : ℝ) :=
            Finset.sum_lt_sum_of_nonempty hAne fun v hv ↦ (Finset.mem_filter.mp hv).2
  have hsum_le :
      ∑ v ∈ A, (#(G.botNeighborFinset v ∩ S) : ℝ) ≤
        ∑ v ∈ U, (#(G.botNeighborFinset v ∩ S) : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ Nat.cast_nonneg _
  have hsum_eq :
      ∑ v ∈ U, (#(G.botNeighborFinset v ∩ S) : ℝ) = (d₁ : ℝ) * (#S : ℝ) := by
    rw [sum_natCast_eq]
    exact_mod_cast hG.isLeftRegular.sum_card_botNeighborFinset_inter_eq S
  have hU_mul : (#U : ℝ) * (1 / α) < (d₁ : ℝ) * (#S : ℝ) := by
    have h1 : (#U : ℝ) * (1 / α) ≤ (#A : ℝ) * (1 / (γ * α)) := by
      have hmul := mul_le_mul_of_nonneg_right hA (le_of_lt hγα_pos)
      have hcancel : (γ * (#U : ℝ)) * (1 / (γ * α)) = (#U : ℝ) * (1 / α) := by
        field_simp
      linarith
    linarith
  have hnb_lt : (#U : ℝ) < α * (d₁ : ℝ) * (#S : ℝ) := by
    have h2 : α * ((#U : ℝ) * (1 / α)) < α * ((d₁ : ℝ) * (#S : ℝ)) :=
      mul_lt_mul_of_pos_left hU_mul hα
    have hcancel : α * ((#U : ℝ) * (1 / α)) = (#U : ℝ) := by
      field_simp
    linarith
  have hnb_ge : α * (d₁ : ℝ) * (#S : ℝ) ≤ (#U : ℝ) :=
    hcomp.le_card_rightNeighbors hS hlt
  linarith

private lemma comb_more_UN_ge {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L]
    {G : BipartiteGraph L R} {d₁ d₂ : ℕ} {δ α γ : ℝ}
    (hG : G.IsBiregular d₁ d₂) (hcomp : G.IsCombinatorialExpander d₁ δ α)
    (hd₁ : 0 < d₁) (hα : 0 < α) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (S : Finset L) (hS : S.Nonempty)
    (hA : γ * (#(G.rightNeighbors S) : ℝ) ≤
      (#((G.rightNeighbors S).filter
        (fun v ↦ 1 / (γ * α) ≤ (#(G.botNeighborFinset v ∩ S) : ℝ))) : ℝ)) :
    δ * (Fintype.card L : ℝ) ≤ (#S : ℝ) := by
  by_contra! hlt
  let p : R → Prop := fun v ↦ 1 / (γ * α) ≤ (#(G.botNeighborFinset v ∩ S) : ℝ)
  let U := G.rightNeighbors S
  let A := U.filter p
  let B := U.filter (fun v ↦ ¬ p v)
  have hUne : U.Nonempty := rightNeighbors_nonempty_of_isLeftRegular hG.isLeftRegular hd₁ hS
  have hUpos : (0 : ℝ) < (#U : ℝ) := Nat.cast_pos.mpr hUne.card_pos
  have hγα_pos : 0 < 1 / (γ * α) := by positivity
  have hsum_eq :
      ∑ v ∈ U, (#(G.botNeighborFinset v ∩ S) : ℝ) = (d₁ : ℝ) * (#S : ℝ) := by
    rw [sum_natCast_eq]
    exact_mod_cast hG.isLeftRegular.sum_card_botNeighborFinset_inter_eq S
  have hU_mul : (#U : ℝ) * (1 / α) < (d₁ : ℝ) * (#S : ℝ) := by
    by_cases hAU : A = U
    · have hγ_lt : γ * (#U : ℝ) < (#A : ℝ) := by
        rw [hAU]
        nlinarith
      have h1 : (#U : ℝ) * (1 / α) < (#A : ℝ) * (1 / (γ * α)) := by
        have hmul := mul_lt_mul_of_pos_right hγ_lt hγα_pos
        have hcancel : (γ * (#U : ℝ)) * (1 / (γ * α)) = (#U : ℝ) * (1 / α) := by
          field_simp
        linarith
      have h2 : (#A : ℝ) * (1 / (γ * α)) ≤ ∑ v ∈ A, (#(G.botNeighborFinset v ∩ S) : ℝ) := by
        calc
          (#A : ℝ) * (1 / (γ * α))
              = ∑ _ ∈ A, (1 / (γ * α)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ v ∈ A, (#(G.botNeighborFinset v ∩ S) : ℝ) :=
                Finset.sum_le_sum fun v hv ↦ (Finset.mem_filter.mp hv).2
      rw [hAU] at h1 h2
      linarith
    · have hA_ssub : A ⊂ U := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset p U, hAU⟩
      have hcard_lt : #A < #U := Finset.card_lt_card hA_ssub
      have hcard_part : #A + #B = #U := card_filter_add_card_filter_not U p
      have hBpos : (0 : ℝ) < (#B : ℝ) := by
        have hBnat : 0 < #B := by omega
        exact Nat.cast_pos.mpr hBnat
      have hsum_part :
          (∑ v ∈ A, (#(G.botNeighborFinset v ∩ S) : ℝ)) +
            (∑ v ∈ B, (#(G.botNeighborFinset v ∩ S) : ℝ)) =
          ∑ v ∈ U, (#(G.botNeighborFinset v ∩ S) : ℝ) :=
        Finset.sum_filter_add_sum_filter_not U p (fun v ↦ (#(G.botNeighborFinset v ∩ S) : ℝ))
      have hA_le : (#U : ℝ) * (1 / α) ≤ ∑ v ∈ A, (#(G.botNeighborFinset v ∩ S) : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hA (le_of_lt hγα_pos)
        have hcancel : (γ * (#U : ℝ)) * (1 / (γ * α)) = (#U : ℝ) * (1 / α) := by
          field_simp
        have hsumA :
            (#A : ℝ) * (1 / (γ * α)) ≤ ∑ v ∈ A, (#(G.botNeighborFinset v ∩ S) : ℝ) := by
          calc
            (#A : ℝ) * (1 / (γ * α))
                = ∑ _ ∈ A, (1 / (γ * α)) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ v ∈ A, (#(G.botNeighborFinset v ∩ S) : ℝ) :=
                  Finset.sum_le_sum fun v hv ↦ (Finset.mem_filter.mp hv).2
        linarith
      have hB_le : (#B : ℝ) ≤ ∑ v ∈ B, (#(G.botNeighborFinset v ∩ S) : ℝ) := by
        calc
          (#B : ℝ) = ∑ _ ∈ B, (1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          _ ≤ ∑ v ∈ B, (#(G.botNeighborFinset v ∩ S) : ℝ) := by
                refine Finset.sum_le_sum fun v hv ↦ ?_
                have hvU : v ∈ U := (Finset.filter_subset (fun v ↦ ¬ p v) U) hv
                exact Nat.one_le_cast.mpr
                  (BipartiteGraph.one_le_card_botNeighborFinset_inter hvU)
      linarith
  have hnb_lt : (#U : ℝ) < α * (d₁ : ℝ) * (#S : ℝ) := by
    have h2 : α * ((#U : ℝ) * (1 / α)) < α * ((d₁ : ℝ) * (#S : ℝ)) :=
      mul_lt_mul_of_pos_left hU_mul hα
    have hcancel : α * ((#U : ℝ) * (1 / α)) = (#U : ℝ) := by
      field_simp
    linarith
  have hnb_ge : α * (d₁ : ℝ) * (#S : ℝ) ≤ (#U : ℝ) :=
    hcomp.le_card_rightNeighbors hS hlt
  linarith

/-- Strong unique-neighbor routed-product composition: for any $\gamma \in (0, 1)$, if $G$ is a
$(d_1, d_2)$-biregular $(\delta, \alpha)$-combinatorial expander with $d_1 > 0$, $\alpha > 0$,
and $d_2 > 1 / (\gamma \alpha)$, and $G'$ is a
$(d', 1 / (\gamma \alpha d_2), \alpha')$-strong unique-neighbor expander on $\mathrm{Fin}\,d_2$
with $\alpha' \ge 0$, then $G \circ_{\pi} G'$ is a
$(d_1 d', \delta, (1 - \gamma) \alpha' \alpha)$-strong unique-neighbor expander. -/
theorem lem_comb_more_UN_comp {L R R' : Type*} [Fintype L] [Fintype R] [Fintype R']
    {G : BipartiteGraph L R} {d₁ d₂ d' : ℕ}
    {G' : BipartiteGraph (Fin d₂) R'} {δ α γ α' : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hd₁ : 0 < d₁) (hα : 0 < α) (hα' : 0 ≤ α')
    (hG : G.IsBiregular d₁ d₂) (hcomp : G.IsCombinatorialExpander d₁ δ α)
    (hd₂ : 1 / (γ * α) < (d₂ : ℝ))
    (ord : ∀ v : R, Fin d₂ ≃ {u : L // G.Adj u v})
    (hG' : G'.IsStrongUniqueNeighborExpander d' (1 / (γ * α * (d₂ : ℝ))) α') :
    (G.routedProduct ord G').IsStrongUniqueNeighborExpander (d₁ * d') δ ((1 - γ) * α' * α) := by
  classical
  refine ⟨hG.isLeftRegular.routedProduct ord hG'.isLeftRegular, fun S hSne hSlt ↦ ?_⟩
  let p : R → Prop := fun v ↦ 1 / (γ * α) ≤ (#(G.botNeighborFinset v ∩ S) : ℝ)
  let U := G.rightNeighbors S
  let A := U.filter p
  let B := U.filter (fun v ↦ ¬ p v)
  have hA_lt : (#A : ℝ) < γ * (#U : ℝ) := by
    by_contra! hA_ge
    exact not_le_of_gt hSlt (comb_more_UN_ge hG hcomp hd₁ hα hγ0 hγ1 S hSne hA_ge)
  have hB_ge : (1 - γ) * (#U : ℝ) ≤ (#B : ℝ) := by
    have hcard_part : (#A : ℝ) + (#B : ℝ) = (#U : ℝ) := by
      exact_mod_cast card_filter_add_card_filter_not U p
    linarith
  have hd₂_pos : (0 : ℝ) < (d₂ : ℝ) := (by positivity : (0 : ℝ) < 1 / (γ * α)).trans hd₂
  have hfib :
      ∀ v ∈ B,
        α' * (d' : ℝ) ≤
          (#(G'.uniqueNeighbors (BipartiteGraph.routedIndexSet G ord S v)) : ℝ) := by
    intro v hv
    have hvU : v ∈ U := (Finset.filter_subset (fun v ↦ ¬ p v) U) hv
    have hnotp : ¬ (1 / (γ * α) ≤ (#(G.botNeighborFinset v ∩ S) : ℝ)) :=
      (Finset.mem_filter.mp hv).2
    let I := BipartiteGraph.routedIndexSet G ord S v
    have hIne : I.Nonempty := (BipartiteGraph.routedIndexSet_nonempty_iff (ord := ord)).mpr hvU
    have hIcard_eq : (#I : ℝ) = (#(G.botNeighborFinset v ∩ S) : ℝ) := by
      exact_mod_cast BipartiteGraph.card_routedIndexSet G ord S v
    have hIlt_ga : (#I : ℝ) < 1 / (γ * α) := by
      linarith
    have hIlt : (#I : ℝ) < (1 / (γ * α * (d₂ : ℝ))) * (Fintype.card (Fin d₂) : ℝ) := by
      have hrewrite : (1 / (γ * α * (d₂ : ℝ))) * (d₂ : ℝ) = 1 / (γ * α) := by
        field_simp
      rwa [Fintype.card_fin, hrewrite]
    have hstrong := hG'.le_card_uniqueNeighbors hIne hIlt
    have hIone : (1 : ℝ) ≤ (#I : ℝ) := Nat.one_le_cast.mpr hIne.card_pos
    calc
      α' * (d' : ℝ) = (α' * (d' : ℝ)) * 1 := by ring
      _ ≤ (α' * (d' : ℝ)) * (#I : ℝ) := mul_le_mul_of_nonneg_left hIone (by positivity)
      _ = α' * (d' : ℝ) * (#I : ℝ) := by ring
      _ ≤ (#(G'.uniqueNeighbors I) : ℝ) := hstrong
  have hsum_B :
      (#B : ℝ) * (α' * (d' : ℝ)) ≤
        (#((G.routedProduct ord G').uniqueNeighbors S) : ℝ) := by
    have hfilter_le :
        ((∑ v ∈ B, #(G'.uniqueNeighbors (BipartiteGraph.routedIndexSet G ord S v)) : ℕ) : ℝ)
          ≤ (#((G.routedProduct ord G').uniqueNeighbors S) : ℝ) := by
      exact_mod_cast
        BipartiteGraph.card_uniqueNeighbors_routedProduct_filter_le G ord G' S (fun v ↦ ¬ p v)
    calc
      (#B : ℝ) * (α' * (d' : ℝ))
          = ∑ _ ∈ B, (α' * (d' : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ B,
            (#(G'.uniqueNeighbors (BipartiteGraph.routedIndexSet G ord S v)) : ℝ) :=
            Finset.sum_le_sum hfib
      _ ≤ (#((G.routedProduct ord G').uniqueNeighbors S) : ℝ) := by
            rwa [sum_natCast_eq]
  have hU_ge : α * (d₁ : ℝ) * (#S : ℝ) ≤ (#U : ℝ) :=
    hcomp.le_card_rightNeighbors hSne hSlt
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ1
  have hαd'_nonneg : 0 ≤ α' * (d' : ℝ) := by positivity
  calc
    (1 - γ) * α' * α * ((d₁ * d' : ℕ) : ℝ) * (#S : ℝ)
        = ((1 - γ) * (α * (d₁ : ℝ) * (#S : ℝ))) * (α' * (d' : ℝ)) := by
          rw [Nat.cast_mul]
          ring
    _ ≤ ((1 - γ) * (#U : ℝ)) * (α' * (d' : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hU_ge (le_of_lt h1γ_pos)) hαd'_nonneg
    _ ≤ (#B : ℝ) * (α' * (d' : ℝ)) := mul_le_mul_of_nonneg_right hB_ge hαd'_nonneg
    _ ≤ (#((G.routedProduct ord G').uniqueNeighbors S) : ℝ) := hsum_B

end MoreUniqueNeighbors

/-! ### 4. Instantiation with Unbalanced Lossless Inner Expanders -/

section Instantiation

/-- Single-graph transformation from a $(d, d_2)$-biregular ($d_2 \ge d / \mu$)
$(\delta, \alpha)$-combinatorial expander on $\mathrm{Fin}\,n$ to a $c$-left-regular,
$\beta$-unbalanced $(c, \delta, (1 - \varepsilon)\alpha)$-strong unique-neighbor expander on
$\mathrm{Fin}\,n$. -/
theorem comb_UN_single.{u} {ε α β : ℝ} (hε : 0 < ε) (hα : 0 < α) (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (d : ℕ) :
    ∃ (μ : ℝ) (c : ℕ), 0 < μ ∧ (1 ≤ d → 1 ≤ c) ∧
      ∀ (δ : ℝ) (n : ℕ) {R : Type u} [Fintype R] (G : BipartiteGraph (Fin n) R) (d₂ : ℕ),
        (d : ℝ) / μ ≤ (d₂ : ℝ) →
        G.IsBiregular d d₂ →
        G.IsCombinatorialExpander d δ α →
        ∃ (R' : Type u) (_ : Fintype R') (H : BipartiteGraph (Fin n) R'),
          H.IsLeftRegular c ∧
          H.IsUnbalanced β ∧
          H.IsStrongUniqueNeighborExpander c δ ((1 - ε) * α) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨1, 0, by norm_num, fun hd1 ↦ absurd hd1 (by omega), fun δ n R _ G d₂ _ _ _ ↦ ?_⟩
    refine ⟨ULift.{u} (Fin 0), inferInstance,
      BipartiteGraph.emptyGraph (Fin n) (ULift.{u} (Fin 0)), ?_, ?_, ?_⟩
    · rw [BipartiteGraph.isLeftRegular_iff_leftDegree]
      intro x
      have hemp :
          (BipartiteGraph.emptyGraph (Fin n) (ULift.{u} (Fin 0))).topNeighborFinset x = ∅ := by
        ext v
        exact Fin.elim0 v.down
      rw [BipartiteGraph.leftDegree_def, hemp, Finset.card_empty]
    · rw [BipartiteGraph.isUnbalanced_iff, Fintype.card_ulift, Fintype.card_fin]
      simp only [Nat.cast_zero]
      positivity
    · rw [BipartiteGraph.isStrongUniqueNeighborExpander_iff,
        BipartiteGraph.isLeftRegular_iff_leftDegree]
      refine ⟨fun x ↦ ?_, fun S _ _ ↦ ?_⟩
      · have hemp :
            (BipartiteGraph.emptyGraph (Fin n) (ULift.{u} (Fin 0))).topNeighborFinset x = ∅ := by
          ext v
          exact Fin.elim0 v.down
        rw [BipartiteGraph.leftDegree_def, hemp, Finset.card_empty]
      · simp
  · let ε₀ : ℝ := min ε (1 / 2)
    have hε₀_pos : 0 < ε₀ := lt_min hε (by norm_num)
    have hε₀_le_ε : ε₀ ≤ ε := min_le_left ε (1 / 2)
    have hε₀_le_half : ε₀ ≤ 1 / 2 := min_le_right ε (1 / 2)
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have hd_ge_one : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
    have hβ'_pos : 0 < β / (d : ℝ) := div_pos hβ0 hd_pos
    have hβ'_le_one : β / (d : ℝ) ≤ 1 := by
      rw [div_le_one hd_pos]
      exact hβ1.trans hd_ge_one
    obtain ⟨δ', d', n₀', hδ'_pos, hd'_ge_one, hgen⟩ :=
      BipartiteGraph.exists_strongUniqueNeighborExpander_unbalanced
        (by linarith : 0 < ε₀ / 2) hβ'_pos hβ'_le_one
    let m₀ : ℕ := max 1 n₀'
    have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 n₀'))
    let γ : ℝ := ε₀ / 2
    have hγ0 : 0 < γ := by positivity
    have hγ1 : γ < 1 := by
      change ε₀ / 2 < 1
      linarith
    let μ : ℝ := min (γ * α * δ' * (d : ℝ)) (min (γ * α * (d : ℝ) / 2) (1 / (m₀ : ℝ)))
    have hμ_pos : 0 < μ := by
      dsimp only [μ]
      refine lt_min (by positivity) (lt_min (by positivity) (by positivity))
    refine ⟨μ, d * d', hμ_pos, fun _ ↦ Nat.mul_pos hd hd'_ge_one,
      fun δ n R _ G d₂ hd₂_ge hG hcomp ↦ ?_⟩
    have hm₀_le_d₂ : m₀ ≤ d₂ := by
      have hμ_le : μ ≤ 1 / (m₀ : ℝ) :=
        (min_le_right _ _).trans (min_le_right _ _)
      have hreal : (m₀ : ℝ) ≤ (d₂ : ℝ) := by
        calc
          (m₀ : ℝ) ≤ (m₀ : ℝ) * (d : ℝ) := le_mul_of_one_le_right (Nat.cast_nonneg _) hd_ge_one
          _ = (d : ℝ) / (1 / (m₀ : ℝ)) := by field_simp
          _ ≤ (d : ℝ) / μ := div_le_div_of_nonneg_left (Nat.cast_nonneg _) hμ_pos hμ_le
          _ ≤ (d₂ : ℝ) := hd₂_ge
      exact Nat.cast_le.mp hreal
    obtain ⟨r', G', _, hG'_unb, hG'_exp⟩ := hgen d₂ ((le_max_right 1 n₀').trans hm₀_le_d₂)
    have hd₂_gt : 1 / (γ * α) < (d₂ : ℝ) := by
      have hμ_le : μ ≤ γ * α * (d : ℝ) / 2 :=
        (min_le_right _ _).trans (min_le_left _ _)
      have hγα_pos : 0 < γ * α := mul_pos hγ0 hα
      have hlt_div : 1 / (γ * α) < (d : ℝ) / μ := by
        rw [div_lt_div_iff₀ hγα_pos hμ_pos]
        have hprod : 0 < γ * α * (d : ℝ) := by positivity
        linarith
      exact hlt_div.trans_le hd₂_ge
    have hd₂_pos : (0 : ℝ) < (d₂ : ℝ) := (by positivity : (0 : ℝ) < 1 / (γ * α)).trans hd₂_gt
    have hδ_le : 1 / (γ * α * (d₂ : ℝ)) ≤ δ' := by
      have hμ_le : μ ≤ γ * α * δ' * (d : ℝ) := min_le_left _ _
      have hden_pos : 0 < γ * α * (d₂ : ℝ) := by positivity
      rw [div_le_iff₀ hden_pos]
      have h1 : 1 ≤ δ' * (γ * α * ((d : ℝ) / μ)) := by
        have heq : δ' * (γ * α * ((d : ℝ) / μ)) = (γ * α * δ' * (d : ℝ)) / μ := by ring
        rw [heq, le_div_iff₀ hμ_pos]
        linarith
      have h2 : δ' * (γ * α * ((d : ℝ) / μ)) ≤ δ' * (γ * α * (d₂ : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd₂_ge (by positivity))
          (le_of_lt hδ'_pos)
      exact h1.trans h2
    obtain ⟨ord⟩ := BipartiteGraph.exists_rightOrdering_of_isBiregular hG
    let H := G.routedProduct ord G'
    refine ⟨R × Fin r', inferInstance, H, ?_, ?_, ?_⟩
    · exact hG.isLeftRegular.routedProduct ord hG'_exp.isLeftRegular
    · have hunb := BipartiteGraph.IsUnbalanced.routedProduct hG ord hG'_unb
      have hβ_eq : (d : ℝ) * (β / (d : ℝ)) = β := mul_div_cancel₀ β (ne_of_gt hd_pos)
      rwa [hβ_eq] at hunb
    · have hα'_nonneg : 0 ≤ 1 - ε₀ / 2 := by linarith
      have hcomp_prod :=
        lem_comb_more_UN_comp hγ0 hγ1 hd hα hα'_nonneg hG hcomp hd₂_gt ord
          (hG'_exp.mono_delta hδ_le)
      have hα_le : (1 - ε) * α ≤ (1 - γ) * (1 - ε₀ / 2) * α := by
        have h1 : 1 - ε ≤ 1 - ε₀ := by linarith
        have h2 : 1 - ε₀ ≤ (1 - γ) * (1 - ε₀ / 2) := by
          change 1 - ε₀ ≤ (1 - ε₀ / 2) * (1 - ε₀ / 2)
          nlinarith
        exact mul_le_mul_of_nonneg_right (h1.trans h2) (le_of_lt hα)
      exact hcomp_prod.mono_alpha hα_le

/-- Family transformation from $(d, d_2)$-biregular ($d_2 \ge d / \mu$)
$(\delta, \alpha)$-combinatorial expanders on a sequence of left vertex counts $n_k$ to
$c$-left-regular, $\beta$-unbalanced $(c, \delta, (1 - \varepsilon)\alpha)$-strong
unique-neighbor expanders on $\mathrm{Fin}\,n_k$. -/
theorem thm_comb_UN.{u} {ε α β : ℝ} (hε : 0 < ε) (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (d : ℕ) :
    ∃ (μ : ℝ) (c : ℕ), 0 < μ ∧ (1 ≤ d → 1 ≤ c) ∧
      ∀ (δ : ℝ) (n : ℕ → ℕ) (R : ℕ → Type u) [∀ k, Fintype (R k)]
        (G : ∀ k : ℕ, BipartiteGraph (Fin (n k)) (R k)) (d₂ : ℕ → ℕ),
        (∀ k, (d : ℝ) / μ ≤ (d₂ k : ℝ)) →
        (∀ k, (G k).IsBiregular d (d₂ k)) →
        (∀ k, (G k).IsCombinatorialExpander d δ α) →
        ∃ (R' : ℕ → Type u) (_ : ∀ k, Fintype (R' k))
          (H : ∀ k : ℕ, BipartiteGraph (Fin (n k)) (R' k)),
          (∀ k, (H k).IsLeftRegular c) ∧
          (∀ k, (H k).IsUnbalanced β) ∧
          (∀ k, (H k).IsStrongUniqueNeighborExpander c δ ((1 - ε) * α)) := by
  obtain ⟨μ, c, hμ, hc, hsingle⟩ := comb_UN_single.{u} hε hα hβ0 hβ1 d
  refine ⟨μ, c, hμ, hc, fun δ n R _ G d₂ hd₂ hG hcomp ↦ ?_⟩
  have hP :
      ∀ k : ℕ, ∃ (R'_k : Type u) (_ : Fintype R'_k)
        (H_k : BipartiteGraph (Fin (n k)) R'_k),
        H_k.IsLeftRegular c ∧
        H_k.IsUnbalanced β ∧
        H_k.IsStrongUniqueNeighborExpander c δ ((1 - ε) * α) :=
    fun k ↦ hsingle δ (n k) (G k) (d₂ k) (hd₂ k) (hG k) (hcomp k)
  refine ⟨fun k ↦ (hP k).choose, fun k ↦ (hP k).choose_spec.choose,
    fun k ↦ (hP k).choose_spec.choose_spec.choose,
    fun k ↦ (hP k).choose_spec.choose_spec.choose_spec.1,
    fun k ↦ (hP k).choose_spec.choose_spec.choose_spec.2.1,
    fun k ↦ (hP k).choose_spec.choose_spec.choose_spec.2.2⟩

end Instantiation

/-! ### 5. Concrete Intended-Domain Non-Vacuity Witnesses -/

section ConcreteWitnesses

private lemma matching_three_isStrongUniqueNeighborExpander (δ' : ℝ) :
    (BipartiteGraph.matching 3).IsStrongUniqueNeighborExpander 1 δ' 1 := by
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

private lemma matching_three_isWeakUniqueNeighborExpander (δ' : ℝ) :
    (BipartiteGraph.matching 3).IsWeakUniqueNeighborExpander 1 δ' :=
  (matching_three_isStrongUniqueNeighborExpander δ').isWeakUniqueNeighborExpander
    (by norm_num) (by omega)

/-- Concrete non-vacuity witness instantiating `lem_comb_one_UN_comp_of_lt` and
`lem_comb_more_UN_comp` on the $(2, 3)$-biregular $(2, 1/2, 1/2)$-combinatorial expander
$I(K_3 \square K_2)$ (`prismIncidenceGraph`) routed with `BipartiteGraph.matching 3`. -/
theorem combinatorial_construction_witness :
    (prismIncidenceGraph.routedProduct prismOrdering
      (BipartiteGraph.matching 3)).IsWeakUniqueNeighborExpander (2 * 1) (1 / 2) ∧
    (prismIncidenceGraph.routedProduct prismOrdering
      (BipartiteGraph.matching 3)).IsStrongUniqueNeighborExpander (2 * 1) (1 / 2)
      ((1 - 3 / 4) * 1 * (1 / 2)) := by
  refine ⟨?_, ?_⟩
  · exact lem_comb_one_UN_comp_of_lt (by omega) (by norm_num)
      prismIncidenceGraph_isBiregular prismIncidenceGraph_isCombinatorialExpander
      prismOrdering (by norm_num) (matching_three_isWeakUniqueNeighborExpander 1)
  · exact lem_comb_more_UN_comp (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num)
      prismIncidenceGraph_isBiregular prismIncidenceGraph_isCombinatorialExpander
      (by norm_num) prismOrdering
      (matching_three_isStrongUniqueNeighborExpander (1 / ((3 / 4 : ℝ) * (1 / 2) * (3 : ℝ))))

/-- Concrete non-vacuity witness instantiating `lem_comb_one_UN_comp_of_not_nat` on
$I(K_3 \square K_2)$ (`prismIncidenceGraph`) at $\alpha = 2 / 5$ ($1 / \alpha = 5 / 2 \notin
\mathbb{N}$) routed with `BipartiteGraph.matching 3`. -/
theorem prismIncidenceGraph_routed_of_not_nat_witness :
    (prismIncidenceGraph.routedProduct prismOrdering
      (BipartiteGraph.matching 3)).IsWeakUniqueNeighborExpander (2 * 1) (1 / 2) := by
  have hnot_nat : ¬ ∃ k : ℕ, (k : ℝ) = 1 / (2 / 5 : ℝ) := by
    rintro ⟨k, hk⟩
    have hk_eq : (k : ℝ) = 5 / 2 := by linarith
    have hk_gt_real : (2 : ℝ) < (k : ℝ) := by linarith
    have hk_lt_real : (k : ℝ) < (3 : ℝ) := by linarith
    have hk_gt : 2 < k := by exact_mod_cast hk_gt_real
    have hk_lt : k < 3 := by exact_mod_cast hk_lt_real
    omega
  exact lem_comb_one_UN_comp_of_not_nat (by omega) (by norm_num) hnot_nat (by norm_num)
    prismIncidenceGraph_isBiregular
    (prismIncidenceGraph_isCombinatorialExpander.mono_alpha (by norm_num))
    prismOrdering (matching_three_isWeakUniqueNeighborExpander (1 / ((2 / 5 : ℝ) * (3 : ℝ))))

end ConcreteWitnesses

end Papers.arxiv_2310_19149
