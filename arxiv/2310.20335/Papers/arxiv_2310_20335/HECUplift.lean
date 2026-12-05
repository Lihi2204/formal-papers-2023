module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gonzalo Contreras-Aso, Cristian Pérez-Corral, and Miguel Romance, "Uplifting edges in higher order
networks: spectral centralities for non-uniform hypergraphs", arXiv:2310.20335,
https://arxiv.org/abs/2310.20335 (published in AIMS Mathematics, DOI 10.3934/math.20241539).
Original paper copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2310_20335.Preliminaries
public import Papers.arxiv_2310_20335.Uplift

import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Factorial.Cast

/-!
# Uplifted $\mathcal{H}$-Eigenvector Centrality ($m$-UHEC) and the Pairwise Uplift Equations

Formalizes the $m$-UHEC theory and pairwise order-3 uplift analysis of Section 4
(`HEC-uplift.tex`, Definition 4.1, Theorem 4.2, and
`\subsection{The pairwise case}`) of Contreras-Aso, Pérez-Corral, and Romance (*Uplifting edges
in higher order networks: spectral centralities for non-uniform hypergraphs*, `arXiv:2310.20335`):

* **$m$-UHEC (`Hypergraph.IsUHECVec`, `Hypergraph.uhecVec`,
  `Hypergraph.existsUnique_uhecVec_l1`)**: defines the $m$-Uplifted $\mathcal{H}$-Eigenvector
  Centrality of a strongly connected hypergraph `H` (`m ≥ H.maxRank`), coinciding with standard HEC
  when `H` is already `m`-uniform (`∀ e ∈ E(H), e.ncard = m`) and restricting the unique positive
  Perron $\mathcal{H}$-eigenvector of `H.upliftedTensor m` to `V` when an edge has size `< m`.
  Proves existence and uniqueness up to positive scaling (`Hypergraph.exists_pos_smul_of_isUHECVec`)
  and unique `ℓ₁`-normalized existence (`Hypergraph.existsUnique_uhecVec_l1`).
* **The Pairwise Case (`SimpleGraph.upliftThreeTensor`,
  `SimpleGraph.upliftThreeTensor_eq_upliftedTensor`,
  `SimpleGraph.contract_upliftThreeTensor_some`, `SimpleGraph.contract_upliftThreeTensor_none`,
  `SimpleGraph.not_pairwise_hec_third_formula_complete_two`)**: formalizes the order-3 uplifted
  tensor of a pairwise graph `G`, proves its exact agreement with
  `(G.toUniformHypergraph.toHypergraph).upliftedTensor 3`, establishes the contraction equations
  `(T̃ c²)_i = (2/3) c_★ ∑_j A_{ij} c_j` and `(T̃ c²)_★ = (1/3) ∑_{j,k} A_{jk} c_j c_k`, and gives
  a compiling counterexample on `K₂` (`⊤ : SimpleGraph (Fin 2)`) demonstrating the omitted factor
  of `2` in eqs. `(IV.2)` and `(IV.4)`.

## Main declarations

* `Hypergraph.IsUHECVec`, `Hypergraph.uhecVec`, `Hypergraph.exists_pos_smul_of_isUHECVec`,
  `Hypergraph.existsUnique_uhecVec_l1`, `Hypergraph.uhecVec_spec`,
  `Hypergraph.isUHECVec_iff_isHEC_of_isUniform`: `m`-UHEC definition, existence, uniqueness, and
  uniform-case coincidence.
* `SimpleGraph.upliftThreeTensor`, `SimpleGraph.upliftThreeTensor_eq_upliftedTensor`,
  `SimpleGraph.contract_upliftThreeTensor_some`, `SimpleGraph.contract_upliftThreeTensor_none`,
  `SimpleGraph.hec_pairwise_some_of_star_eq_one`,
  `SimpleGraph.not_pairwise_hec_third_formula_complete_two`: pairwise order-3 uplift tensor,
  canonical bridge to `Hypergraph.upliftedTensor`, contraction equations, and `K₂` counterexample.

## Source correspondence

* `HEC-uplift.tex` (Section 4):
  - Definition 4.1 (`\label{def:m-UHEC}`) & Theorem 4.2 (Existence and uniqueness of the UHEC) ->
    `Hypergraph.IsUHECVec`, `Hypergraph.isUHECVec_iff_isHEC_of_isUniform`,
    `Hypergraph.exists_pos_smul_of_isUHECVec`, `Hypergraph.existsUnique_uhecVec_l1`,
    `Hypergraph.uhecVec`, `Hypergraph.uhecVec_spec`;
  - Pairwise case (eqs. `(IV.1)`–`(IV.4)`, `\label{eq:HEC-pairwise}`) ->
    `SimpleGraph.upliftThreeTensor`, `SimpleGraph.upliftThreeTensor_eq_upliftedTensor`,
    `SimpleGraph.contract_upliftThreeTensor_some`, `SimpleGraph.contract_upliftThreeTensor_none`,
    `SimpleGraph.hec_pairwise_some_of_star_eq_one`,
    `SimpleGraph.not_pairwise_hec_third_formula_complete_two`.
  (Uplifting and projecting, Definitions 4.3–4.4, Lemma 4.5, Theorem 4.6, Example 4.7, and
  eq. `(IV.9)`, are formalized in `Papers.arxiv_2310_20335.UPHEC`.)
-/

@[expose] public section

namespace Papers.arxiv_2310_20335

open scoped BigOperators Finset Matrix

namespace Hypergraph

open _root_.Hypergraph

/-! ### Section 1: $m$-UHEC Existence, Uniqueness, and Uniform Coincidence -/

section MUHEC

variable {V : Type*}

/-- Unnormalized positive order-`m` uplifted $\mathcal{H}$-eigenvector centrality predicate on `V`:
when `H` contains a hyperedge of cardinality strictly less than `m`, `c` is the `V`-restriction
`fun v ↦ cTil (some v)` of a strictly positive $\mathcal{H}$-eigenvector `cTil : Option V → ℝ` of
`H.upliftedTensor m`; when no hyperedge has cardinality strictly less than `m`, `c` is a strictly
positive $\mathcal{H}$-eigenvector of `H.unweightedAdjTensor m`. -/
def IsUHECVec [Fintype V] (m : ℕ) (H : Hypergraph V) (c : V → ℝ) : Prop :=
  ((∃ e ∈ H.edgeFinset, #e < m) ∧
    ∃ (lam : ℝ) (cTil : Option V → ℝ),
      cTil ∈ Hypermatrix.posOrthant (Option V) ∧
      (upliftedTensor m H).IsEigenvector lam cTil ∧
      c = fun v ↦ cTil (some v)) ∨
  (¬ (∃ e ∈ H.edgeFinset, #e < m) ∧
    c ∈ Hypermatrix.posOrthant V ∧
    ∃ lam : ℝ, (unweightedAdjTensor m H).IsEigenvector lam c)

/-- Definitional unfolding of `Hypergraph.IsUHECVec`. -/
theorem isUHECVec_def [Fintype V] (m : ℕ) (H : Hypergraph V) (c : V → ℝ) :
    IsUHECVec m H c =
      (((∃ e ∈ H.edgeFinset, #e < m) ∧
        ∃ (lam : ℝ) (cTil : Option V → ℝ),
          cTil ∈ Hypermatrix.posOrthant (Option V) ∧
          (upliftedTensor m H).IsEigenvector lam cTil ∧
          c = fun v ↦ cTil (some v)) ∨
      (¬ (∃ e ∈ H.edgeFinset, #e < m) ∧
        c ∈ Hypermatrix.posOrthant V ∧
        ∃ lam : ℝ, (unweightedAdjTensor m H).IsEigenvector lam c)) := rfl

/-- When `H` is already `m`-uniform, `H.IsUHECVec m c` holds if and only if `c` lies in the
positive orthant and is an unweighted order-`m` $\mathcal{H}$-eigenvector centrality vector of
`H`. -/
theorem isUHECVec_iff_isHEC_of_isUniform [Fintype V] {m : ℕ} {H : Hypergraph V}
    (hU : H.IsUniform m) (c : V → ℝ) :
    IsUHECVec m H c ↔
      c ∈ Hypermatrix.posOrthant V ∧ ∃ lam : ℝ, IsHEC m H (fun _ ↦ 1) lam c := by
  have hno : ¬ ∃ e ∈ H.edgeFinset, #e < m := by
    rintro ⟨e, he, hlt⟩
    exact hlt.ne (hU.card_eq_of_mem_edgeFinset he)
  rw [isUHECVec_def]
  simp only [hno, false_and, not_false_eq_true, true_and, false_or, isHEC_iff,
    unweightedAdjTensor_def]

/-- Every vector satisfying `H.IsUHECVec m c` has strictly positive entries. -/
theorem IsUHECVec.mem_posOrthant [Fintype V] {m : ℕ} {H : Hypergraph V} {c : V → ℝ}
    (hc : IsUHECVec m H c) : c ∈ Hypermatrix.posOrthant V := by
  rcases hc with ⟨_, _, cTil, hpos, _, rfl⟩ | ⟨_, hpos, _⟩
  · exact fun v ↦ hpos (some v)
  · exact hpos

/-- For `1 ≤ m`, any positive scalar multiple of a vector satisfying `H.IsUHECVec m c` also
satisfies `H.IsUHECVec m (α • c)`. -/
theorem IsUHECVec.smul [Fintype V] {m : ℕ} (hm : 1 ≤ m) {H : Hypergraph V} {c : V → ℝ}
    (hc : IsUHECVec m H c) {α : ℝ} (hα : 0 < α) : IsUHECVec m H (α • c) := by
  rcases hc with ⟨hb, lam, cTil, hpos, heig, rfl⟩ | ⟨hnb, hpos, lam, heig⟩
  · exact Or.inl ⟨hb, lam, α • cTil, fun x ↦ mul_pos hα (hpos x), heig.smul hm hα.ne', rfl⟩
  · exact Or.inr ⟨hnb, fun v ↦ mul_pos hα (hpos v), lam, heig.smul hm hα.ne'⟩

private lemma exists_nonempty_lt_of_exists_lt [Fintype V] {m : ℕ} {H : Hypergraph V}
    (hNE : H.HasNonemptyEdges) (hbelow : ∃ e ∈ H.edgeFinset, #e < m) :
    ∃ e ∈ H.edgeFinset, e.Nonempty ∧ #e < m := by
  obtain ⟨e, he, hlt⟩ := hbelow
  have hne_set : (e : Set V).Nonempty := hNE _ (mem_edgeFinset.mp he)
  exact ⟨e, he, Finset.coe_nonempty.mp hne_set, hlt⟩

/-- **Existence and uniqueness up to positive scaling of the order-`m` uplifted
$\mathcal{H}$-eigenvector centrality**: for any strongly connected hypergraph `H` with nonempty
hyperedges on a nontrivial finite vertex type `V` (`V(H) = Set.univ`) and any target order `m`
satisfying `2 ≤ m` and `H.maxRank ≤ m`, a vector satisfying `H.IsUHECVec m` exists and any two such
vectors are positive scalar multiples of one another. -/
theorem exists_pos_smul_of_isUHECVec [Fintype V] [Nontrivial V] {m : ℕ} (hm2 : 2 ≤ m)
    {H : Hypergraph V} (hV : V(H) = Set.univ) (hConn : H.IsConnected)
    (hNE : H.HasNonemptyEdges) (hm : H.maxRank ≤ m) :
    (∃ c : V → ℝ, IsUHECVec m H c) ∧
      ∀ c₁ c₂ : V → ℝ, IsUHECVec m H c₁ → IsUHECVec m H c₂ →
        ∃ α : ℝ, 0 < α ∧ c₁ = α • c₂ := by
  have hE_fin : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet (Set.toFinite V(H))
  have hle : ∀ e ∈ H.edgeFinset, #e ≤ m := fun e he ↦ by
    have hleM := H.le_maxRank_of_mem hE_fin (mem_edgeFinset.mp he)
    rw [Set.ncard_coe_finset] at hleM
    omega
  by_cases hbelow : ∃ e ∈ H.edgeFinset, #e < m
  · have hlt := exists_nonempty_lt_of_exists_lt hNE hbelow
    have hSym := isSymmetric_upliftedTensor m H
    have hNonneg := isNonneg_upliftedTensor m H
    have hIrr := isWeaklyIrreducible_upliftedTensor_of_exists_lt hV hConn hle hlt
    set u := Hypermatrix.principalEigenvector hm2 (upliftedTensor m H)
    have hu_pos := Hypermatrix.principalEigenvector_mem_posOrthant hm2 hNonneg hIrr
    have hu_eig := Hypermatrix.isEigenvector_principalEigenvector hm2 hSym hNonneg
    refine ⟨⟨fun v ↦ u (some v), Or.inl ⟨hbelow, _, u, hu_pos, hu_eig, rfl⟩⟩, ?_⟩
    intro c₁ c₂ hc₁ hc₂
    rcases hc₁ with ⟨_, lam₁, u₁, hu₁_pos, hu₁_eig, rfl⟩ | ⟨hnb, _⟩
    · rcases hc₂ with ⟨_, lam₂, u₂, hu₂_pos, hu₂_eig, rfl⟩ | ⟨hnb, _⟩
      · obtain ⟨α, hα, hu_eq⟩ :=
          Hypermatrix.exists_pos_smul_eq_of_isEigenvector_of_mem_posOrthant hm2 hNonneg hIrr
            hu₁_pos hu₂_pos hu₁_eig hu₂_eig
        exact ⟨α, hα, funext fun v ↦ congrFun hu_eq (some v)⟩
      · exact absurd hbelow hnb
    · exact absurd hbelow hnb
  · have hU : H.IsUniform m := by
      rw [isUniform_def]
      intro e he
      have hfin : e.Finite := H.finite_of_mem_edgeSet (Set.toFinite V(H)) he
      refine ⟨hfin, ?_⟩
      set ef := hfin.toFinset
      have hef : ef ∈ H.edgeFinset := by rw [mem_edgeFinset]; simpa [ef] using he
      have hge : m ≤ #ef := not_lt.mp fun hlt ↦ hbelow ⟨ef, hef, hlt⟩
      have heq : #ef = m := le_antisymm (hle ef hef) hge
      simpa [ef, Set.ncard_eq_toFinset_card e hfin] using heq
    have hSym := isSymmetric_unweightedAdjTensor m H
    have hNonneg := isNonneg_unweightedAdjTensor m H
    have hIrr := (isConnected_iff_isWeaklyIrreducible_unweightedAdjTensor hm2 hV hU).mp hConn
    set u := Hypermatrix.principalEigenvector hm2 (unweightedAdjTensor m H)
    have hu_pos := Hypermatrix.principalEigenvector_mem_posOrthant hm2 hNonneg hIrr
    have hu_eig := Hypermatrix.isEigenvector_principalEigenvector hm2 hSym hNonneg
    refine ⟨⟨u, Or.inr ⟨hbelow, hu_pos, _, hu_eig⟩⟩, ?_⟩
    intro c₁ c₂ hc₁ hc₂
    rcases hc₁ with ⟨hb, _⟩ | ⟨_, hc₁_pos, lam₁, hc₁_eig⟩
    · exact absurd hb hbelow
    · rcases hc₂ with ⟨hb, _⟩ | ⟨_, hc₂_pos, lam₂, hc₂_eig⟩
      · exact absurd hb hbelow
      · exact Hypermatrix.exists_pos_smul_eq_of_isEigenvector_of_mem_posOrthant hm2 hNonneg hIrr
          hc₁_pos hc₂_pos hc₁_eig hc₂_eig

/-- **Existence and uniqueness of the `ℓ₁`-normalized order-`m` uplifted
$\mathcal{H}$-eigenvector centrality**: for any strongly connected hypergraph `H` with nonempty
hyperedges on a nontrivial finite vertex type `V` (`V(H) = Set.univ`) and any target order `m`
satisfying `2 ≤ m` and `H.maxRank ≤ m`, there exists a unique vector `c : V → ℝ` satisfying
`H.IsUHECVec m c` and `∑ v, c v = 1`. -/
theorem existsUnique_uhecVec_l1 [Fintype V] [Nontrivial V] {m : ℕ} (hm2 : 2 ≤ m)
    {H : Hypergraph V} (hV : V(H) = Set.univ) (hConn : H.IsConnected)
    (hNE : H.HasNonemptyEdges) (hm : H.maxRank ≤ m) :
    ∃! c : V → ℝ, IsUHECVec m H c ∧ ∑ v : V, c v = 1 := by
  obtain ⟨⟨c₀, hc₀⟩, huniq⟩ := exists_pos_smul_of_isUHECVec hm2 hV hConn hNE hm
  have hc₀_pos := hc₀.mem_posOrthant
  have hS_pos : 0 < ∑ v : V, c₀ v := Finset.sum_pos (fun v _ ↦ hc₀_pos v) Finset.univ_nonempty
  set c₁ : V → ℝ := (∑ v : V, c₀ v)⁻¹ • c₀
  refine ⟨c₁, ⟨hc₀.smul (by omega) (inv_pos.mpr hS_pos), ?_⟩, ?_⟩
  · simp only [c₁, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_cancel₀ hS_pos.ne']
  · rintro c ⟨hc, hc_sum⟩
    obtain ⟨α, _, rfl⟩ := huniq c c₁ hc (hc₀.smul (by omega) (inv_pos.mpr hS_pos))
    have h1 : ∑ v : V, c₁ v = 1 := by
      simp only [c₁, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_cancel₀ hS_pos.ne']
    have hα1 : α = 1 := by
      simpa [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, h1] using hc_sum
    rw [hα1, one_smul]

/-- The canonical `ℓ₁`-normalized order-`m` uplifted $\mathcal{H}$-eigenvector centrality vector of
`H` (`0` when no `ℓ₁`-normalized vector satisfying `H.IsUHECVec m` exists). -/
noncomputable def uhecVec [Fintype V] (m : ℕ) (H : Hypergraph V) : V → ℝ :=
  @dite _ (∃ c : V → ℝ, IsUHECVec m H c ∧ ∑ v : V, c v = 1) (Classical.propDecidable _)
    (fun h ↦ h.choose) (fun _ ↦ 0)

/-- Definitional unfolding of `Hypergraph.uhecVec`. -/
theorem uhecVec_def [Fintype V] (m : ℕ) (H : Hypergraph V) :
    uhecVec m H =
      @dite _ (∃ c : V → ℝ, IsUHECVec m H c ∧ ∑ v : V, c v = 1) (Classical.propDecidable _)
        (fun h ↦ h.choose) (fun _ ↦ 0) := rfl

/-- For a strongly connected hypergraph `H` with nonempty hyperedges on a nontrivial finite vertex
type `V` (`V(H) = Set.univ`) with `2 ≤ m` and `H.maxRank ≤ m`, `H.uhecVec m` satisfies
`H.IsUHECVec m` and sums to `1`. -/
theorem uhecVec_spec [Fintype V] [Nontrivial V] {m : ℕ} (hm2 : 2 ≤ m) {H : Hypergraph V}
    (hV : V(H) = Set.univ) (hConn : H.IsConnected) (hNE : H.HasNonemptyEdges)
    (hm : H.maxRank ≤ m) :
    IsUHECVec m H (uhecVec m H) ∧ ∑ v : V, uhecVec m H v = 1 := by
  obtain ⟨c, hc, _⟩ := existsUnique_uhecVec_l1 hm2 hV hConn hNE hm
  have hex : ∃ c : V → ℝ, IsUHECVec m H c ∧ ∑ v : V, c v = 1 := ⟨c, hc⟩
  rw [uhecVec_def, dite_eq_left hex]
  exact hex.choose_spec

end MUHEC

end Hypergraph

/-! ### Section 2: Order-3 Uplift of Pairwise Graphs -/

namespace SimpleGraph

open _root_.SimpleGraph

section PairwiseUplift

private def pairToFinTwo {α : Type*} : (α × α) ≃ (Fin 2 → α) where
  toFun p := ![p.1, p.2]
  invFun f := (f 0, f 1)
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv f := funext fun i ↦ by fin_cases i <;> rfl

/-- The order-`3` uplifted adjacency tensor of a simple graph `G` on `Option V`, assigning
`G.adjMatrix ℝ u v / 3` when one index is `none` and the remaining two indices are `some u` and
`some v`, and `0` otherwise. -/
noncomputable def upliftThreeTensor {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    Hypermatrix 3 (Option V) ℝ :=
  fun t ↦
    match t 0, t 1, t 2 with
    | some u, some v, none => G.adjMatrix ℝ u v / 3
    | none, some u, some v => G.adjMatrix ℝ u v / 3
    | some u, none, some v => G.adjMatrix ℝ u v / 3
    | _, _, _ => 0

/-- Definitional unfolding of `SimpleGraph.upliftThreeTensor`. -/
theorem upliftThreeTensor_def {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    upliftThreeTensor G = fun t ↦
      match t 0, t 1, t 2 with
      | some u, some v, none => G.adjMatrix ℝ u v / 3
      | none, some u, some v => G.adjMatrix ℝ u v / 3
      | some u, none, some v => G.adjMatrix ℝ u v / 3
      | _, _, _ => 0 := rfl

variable {V : Type*} [Fintype V]

private lemma tupleMultiset_three {α : Type*} (t : Fin 3 → α) :
    Hypergraph.tupleMultiset t = t 0 ::ₘ t 1 ::ₘ t 2 ::ₘ 0 := by
  have huniv : (Finset.univ : Finset (Fin 3)).val = 0 ::ₘ 1 ::ₘ 2 ::ₘ 0 := by decide
  rw [Hypergraph.tupleMultiset_def, huniv]
  rfl

private lemma upliftedTensor_three_eq_zero_of_count_none_ne_one [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {t : Fin 3 → Option V}
    (hcnt : Multiset.count (none : Option V) (Hypergraph.tupleMultiset t) ≠ 1) :
    Hypergraph.upliftedTensor 3 G.toUniformHypergraph.toHypergraph t = 0 := by
  have hnot_mem :
      Hypergraph.tupleMultiset t ∉
        Hypergraph.upliftEdges 3 G.toUniformHypergraph.toHypergraph := by
    rw [Hypergraph.mem_upliftEdges]
    rintro ⟨e, he, heq⟩
    rw [Hypergraph.mem_edgeFinset,
      TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet] at he
    have hc : #e = 2 := G.toUniformHypergraph.edge_card e he
    have hc_none : Multiset.count (none : Option V) (Hypergraph.tupleMultiset t) = 1 := by
      rw [← heq, Hypergraph.count_none_upliftEdge, hc]
    exact hcnt hc_none
  simp only [Hypergraph.upliftedTensor_apply, hnot_mem, ↓reduceIte]

private lemma upliftedTensor_three_pair_none [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) {t : Fin 3 → Option V}
    (ht : Hypergraph.tupleMultiset t = some u ::ₘ some v ::ₘ none ::ₘ 0) :
    Hypergraph.upliftedTensor 3 G.toUniformHypergraph.toHypergraph t = G.adjMatrix ℝ u v / 3 := by
  by_cases hadj : G.Adj u v
  · have huv_ne : u ≠ v := hadj.ne
    have he_mem : ({u, v} : Finset V) ∈ (G.toUniformHypergraph.toHypergraph).edgeFinset := by
      rw [Hypergraph.mem_edgeFinset, TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet,
        SimpleGraph.insert_mem_toUniformHypergraph_edges]
      exact hadj
    have hcard : #({u, v} : Finset V) = 2 := Finset.card_pair huv_ne
    have ht_eq : Hypergraph.tupleMultiset t = Hypergraph.upliftEdge 3 ({u, v} : Finset V) := by
      rw [ht]
      ext x
      cases x with
      | none =>
        rw [Hypergraph.count_none_upliftEdge, hcard]
        simp
      | some w =>
        rw [Hypergraph.count_some_upliftEdge]
        by_cases hwu : w = u
        · subst hwu
          simp [huv_ne]
        · by_cases hwv : w = v
          · subst hwv
            simp [hwu]
          · simp [hwu, hwv]
    rw [Hypergraph.upliftedTensor_eq_upliftWeight he_mem ht_eq, hcard,
      SimpleGraph.adjMatrix_apply, ite_eq_left hadj, Hypergraph.upliftWeight_def]
    norm_num
  · have hnot_mem :
        Hypergraph.tupleMultiset t ∉
          Hypergraph.upliftEdges 3 G.toUniformHypergraph.toHypergraph := by
      rw [Hypergraph.mem_upliftEdges]
      rintro ⟨e, he, heq⟩
      have he_edges : e ∈ G.toUniformHypergraph.edges := by
        rwa [Hypergraph.mem_edgeFinset,
          TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet] at he
      by_cases huv : u = v
      · subst huv
        have hc1 : Multiset.count (some u) (Hypergraph.upliftEdge 3 e) ≤ 1 := by
          rw [Hypergraph.count_some_upliftEdge]
          split_ifs <;> omega
        have hc2 : Multiset.count (some u) (Hypergraph.tupleMultiset t) = 2 := by
          rw [ht]
          simp
        rw [heq] at hc1
        omega
      · have he_pair : e = {u, v} := by
          ext w
          have hcw := congrArg (Multiset.count (some w)) (heq.trans ht)
          rw [Hypergraph.count_some_upliftEdge] at hcw
          constructor
          · intro hwe
            rw [ite_eq_left hwe] at hcw
            by_contra hnot
            rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            simp [hnot.1, hnot.2] at hcw
          · intro hwuv
            by_contra hwe
            rw [ite_eq_right hwe] at hcw
            rcases Finset.mem_insert.mp hwuv with rfl | hwv
            · simp at hcw
            · rw [Finset.mem_singleton.mp hwv] at hcw
              simp [Ne.symm huv] at hcw
        rw [he_pair, SimpleGraph.insert_mem_toUniformHypergraph_edges] at he_edges
        exact hadj he_edges
    simp only [Hypergraph.upliftedTensor_apply, hnot_mem, ↓reduceIte,
      SimpleGraph.adjMatrix_apply, hadj, zero_div]

/-- For a finite simple graph `G`, the explicit pairwise order-`3` uplifted tensor
`G.upliftThreeTensor` agrees with the general hypergraph uplifted tensor
`(G.toUniformHypergraph.toHypergraph).upliftedTensor 3`. -/
theorem upliftThreeTensor_eq_upliftedTensor [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    upliftThreeTensor G = Hypergraph.upliftedTensor 3 G.toUniformHypergraph.toHypergraph := by
  funext t
  rw [upliftThreeTensor_def]
  dsimp only
  have hms := tupleMultiset_three t
  cases h0 : t 0 with
  | none =>
    cases h1 : t 1 with
    | none =>
      exact (upliftedTensor_three_eq_zero_of_count_none_ne_one G (by
        rw [hms, h0, h1]; cases t 2 <;> simp)).symm
    | some u =>
      cases h2 : t 2 with
      | none =>
        exact (upliftedTensor_three_eq_zero_of_count_none_ne_one G (by
          rw [hms, h0, h1, h2]; simp)).symm
      | some v =>
        refine (upliftedTensor_three_pair_none G u v ?_).symm
        rw [hms, h0, h1, h2, Multiset.cons_swap (none : Option V) (some u),
          Multiset.cons_swap (none : Option V) (some v)]
  | some u =>
    cases h1 : t 1 with
    | none =>
      cases h2 : t 2 with
      | none =>
        exact (upliftedTensor_three_eq_zero_of_count_none_ne_one G (by
          rw [hms, h0, h1, h2]; simp)).symm
      | some v =>
        refine (upliftedTensor_three_pair_none G u v ?_).symm
        rw [hms, h0, h1, h2, Multiset.cons_swap (none : Option V) (some v)]
    | some v =>
      cases h2 : t 2 with
      | none =>
        refine (upliftedTensor_three_pair_none G u v ?_).symm
        rw [hms, h0, h1, h2]
      | some w =>
        exact (upliftedTensor_three_eq_zero_of_count_none_ne_one G (by
          rw [hms, h0, h1, h2]; simp)).symm

/-- Contraction of `G.upliftThreeTensor` with `c : Option V → ℝ` at a graph vertex `some i`:
`Hypermatrix.contract G.upliftThreeTensor c (some i) =
  (2 / 3) * c none * ∑ j, G.adjMatrix ℝ i j * c (some j)`,
summing both symmetric index placements `(some i, some j, none)` and `(some i, none, some j)`. -/
theorem contract_upliftThreeTensor_some (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : Option V → ℝ) (i : V) :
    Hypermatrix.contract (upliftThreeTensor G) c (some i) =
      (2 / 3 : ℝ) * c none * ∑ j : V, G.adjMatrix ℝ i j * c (some j) := by
  rw [Hypermatrix.contract_apply_succ]
  rw [← Equiv.sum_comp pairToFinTwo, Fintype.sum_prod_type]
  have hrow (a : Option V) :
      (∑ b : Option V,
          upliftThreeTensor G (Fin.cons (some i) (pairToFinTwo (a, b))) *
            ∏ l : Fin 2, c (pairToFinTwo (a, b) l)) =
        match a with
        | none => (1 / 3 : ℝ) * c none * ∑ j : V, G.adjMatrix ℝ i j * c (some j)
        | some j => G.adjMatrix ℝ i j / 3 * c (some j) * c none := by
    rw [Fintype.sum_option]
    cases a with
    | none =>
      have h0 : upliftThreeTensor G (Fin.cons (some i) (pairToFinTwo (none, none))) = 0 := rfl
      rw [h0, zero_mul, zero_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h1 : upliftThreeTensor G (Fin.cons (some i) (pairToFinTwo (none, some j))) =
          G.adjMatrix ℝ i j / 3 := rfl
      have hp : (∏ l : Fin 2, c (pairToFinTwo (none, some j) l)) = c none * c (some j) := by
        simp [Fin.prod_univ_two, pairToFinTwo]
      rw [h1, hp]; ring
    | some j =>
      have h1 : upliftThreeTensor G (Fin.cons (some i) (pairToFinTwo (some j, none))) =
          G.adjMatrix ℝ i j / 3 := rfl
      have hp : (∏ l : Fin 2, c (pairToFinTwo (some j, none) l)) = c (some j) * c none := by
        simp [Fin.prod_univ_two, pairToFinTwo]
      have hsum0 : ∑ k : V,
          upliftThreeTensor G (Fin.cons (some i) (pairToFinTwo (some j, some k))) *
            ∏ l : Fin 2, c (pairToFinTwo (some j, some k) l) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          have h0 : upliftThreeTensor G (Fin.cons (some i) (pairToFinTwo (some j, some k))) = 0 :=
            rfl
          rw [h0, zero_mul]
      rw [h1, hp, hsum0, add_zero]; ring
  simp_rw [hrow]
  rw [Fintype.sum_option]
  have hsum2 : ∑ j : V, G.adjMatrix ℝ i j / 3 * c (some j) * c none =
      (1 / 3 : ℝ) * c none * ∑ j : V, G.adjMatrix ℝ i j * c (some j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum2]; ring

/-- Contraction of `G.upliftThreeTensor` with `c : Option V → ℝ` at the auxiliary vertex `none`:
`Hypermatrix.contract G.upliftThreeTensor c none =
  (1 / 3) * ∑ j, ∑ k, G.adjMatrix ℝ j k * c (some j) * c (some k)`. -/
theorem contract_upliftThreeTensor_none (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : Option V → ℝ) :
    Hypermatrix.contract (upliftThreeTensor G) c none =
      (1 / 3 : ℝ) * ∑ j : V, ∑ k : V, G.adjMatrix ℝ j k * c (some j) * c (some k) := by
  rw [Hypermatrix.contract_apply_succ, ← Equiv.sum_comp pairToFinTwo, Fintype.sum_prod_type,
    Fintype.sum_option]
  have hnone : ∑ b : Option V,
      upliftThreeTensor G (Fin.cons none (pairToFinTwo (none, b))) *
        ∏ l : Fin 2, c (pairToFinTwo (none, b) l) = 0 :=
    Finset.sum_eq_zero fun b _ ↦ by
      cases b with
      | none =>
        have h0 : upliftThreeTensor G (Fin.cons none (pairToFinTwo (none, none))) = 0 := rfl
        rw [h0, zero_mul]
      | some k =>
        have h0 : upliftThreeTensor G (Fin.cons none (pairToFinTwo (none, some k))) = 0 := rfl
        rw [h0, zero_mul]
  rw [hnone, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fintype.sum_option, Finset.mul_sum]
  have h0 : upliftThreeTensor G (Fin.cons none (pairToFinTwo (some j, none))) = 0 := rfl
  rw [h0, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : upliftThreeTensor G (Fin.cons none (pairToFinTwo (some j, some k))) =
      G.adjMatrix ℝ j k / 3 := rfl
  have hp : (∏ l : Fin 2, c (pairToFinTwo (some j, some k) l)) = c (some j) * c (some k) := by
    simp [Fin.prod_univ_two, pairToFinTwo]
  rw [h1, hp]; ring

/-- If `(lam, c)` is an $\mathcal{H}$-eigenpair of `G.upliftThreeTensor` normalized so that
`c none = 1`, then `lam * c (some i) ^ 2 = (2 / 3) * ∑ j, G.adjMatrix ℝ i j * c (some j)` for every
`i : V`. -/
theorem hec_pairwise_some_of_star_eq_one (G : SimpleGraph V) [DecidableRel G.Adj]
    {lam : ℝ} {c : Option V → ℝ} (heig : (upliftThreeTensor G).IsEigenvector lam c)
    (hstar : c none = 1) (i : V) :
    lam * c (some i) ^ 2 = (2 / 3 : ℝ) * ∑ j : V, G.adjMatrix ℝ i j * c (some j) := by
  have hi := congrFun heig.2 (some i)
  rw [contract_upliftThreeTensor_some, hstar, mul_one] at hi
  simpa [Pi.smul_apply, smul_eq_mul, Hypermatrix.powVec_apply] using hi.symm

/-- On the connected complete graph `⊤ : SimpleGraph (Fin 2)`, the all-ones vector
`c = fun _ ↦ 1` lies in the positive orthant with `c none = 1` and is an $\mathcal{H}$-eigenvector
of `G.upliftThreeTensor` with eigenvalue `2 / 3`, while
`(2 / 3) * c (some 0) ^ 2 ≠ (1 / 3) * ∑ j, G.adjMatrix ℝ 0 j * c (some j)`. -/
theorem not_pairwise_hec_third_formula_complete_two :
    let G : SimpleGraph (Fin 2) := ⊤
    let c : Option (Fin 2) → ℝ := fun _ ↦ 1
    c ∈ Hypermatrix.posOrthant (Option (Fin 2)) ∧
      c none = 1 ∧
      G.Connected ∧
      (upliftThreeTensor G).IsEigenvector (2 / 3 : ℝ) c ∧
      (2 / 3 : ℝ) * c (some 0) ^ 2 ≠
        (1 / 3 : ℝ) * ∑ j : Fin 2, G.adjMatrix ℝ 0 j * c (some j) := by
  dsimp only
  refine ⟨fun _ ↦ zero_lt_one, rfl, SimpleGraph.connected_top, ?_, ?_⟩
  · refine ⟨fun h0 ↦ one_ne_zero (congrFun h0 none), funext fun x ↦ ?_⟩
    cases x with
    | none =>
      rw [contract_upliftThreeTensor_none]
      simp [Fin.sum_univ_two, SimpleGraph.adjMatrix_apply]
      norm_num
    | some i =>
      rw [contract_upliftThreeTensor_some]
      fin_cases i <;> simp [Fin.sum_univ_two, SimpleGraph.adjMatrix_apply]
  · simp [Fin.sum_univ_two, SimpleGraph.adjMatrix_apply]
    norm_num

end PairwiseUplift

end SimpleGraph

end Papers.arxiv_2310_20335
