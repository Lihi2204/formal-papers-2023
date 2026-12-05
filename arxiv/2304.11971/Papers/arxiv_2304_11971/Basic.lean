module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dániel Keliger, László Lovász, Tamás Móri, and Gergely Ódor,
"Switchover phenomenon for general graphs", arXiv:2304.11971v1
(https://arxiv.org/abs/2304.11971; Journal of Graph Theory, 2024-10-08,
DOI 10.1002/jgt.23184). Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Probability.Percolation.Isoperimetry
public import Mathlib.Combinatorics.SimpleGraph.Density

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.Probability.Distributions.Hypergeometric.Moments
import TauCeti.Probability.Distributions.Hypergeometric.Sampling

/-!
# Foundations for the Switchover Phenomenon on General Graphs

Basic definitions, graph-combinatorial identities, percolation expectations, switchover predicates,
edge-expansion predicates, and the expected-boundary identity for uniform fixed-size seed sets,
formalized from `swtichover_2023_april.tex`.

## Main declarations

- **Infected vertex set**: `infectedSet`, `infectedSet_def`,
  `mem_infectedSet`, `subset_infectedSet`, `infectedSet_mono`,
  `infectedSet_mono_graph`, `infectedSet_empty`,
  `infectedSet_eq_univ_of_connected`, `ncard_infectedSet_le_card`,
  `mem_infectedSet_iff_inter_supp_nonempty`,
  `ncard_infectedSet_eq_sum_connectedComponent`.
- **Ordered interedge count**: `interedgesCount`, `interedgesCount_def`,
  `interedgesCount_eq_card_interedges`, `interedgesCount_comm`,
  `interedgesCount_mono`, `interedgesCount_sdiff_add`,
  `interedgesCount_sdiff_eq_sub`,
  `interedgesCount_compl_eq_ncard_edgeBoundarySet`,
  `interedgesCount_sdiff_univ_eq_ncard_edgeBoundarySet`,
  `ncard_edgeBoundarySet_add_interedgesCount_self`,
  `interedgesCount_eq_sum_ncard_inter`,
  `two_mul_ncard_edgeSet_eq_interedgesCount`.
- **Degree moments**: `avgDeg`, `avgSqDeg`, `avgDeg_def`,
  `avgSqDeg_def`, `avgDeg_nonneg`, `avgSqDeg_nonneg`,
  `avgDeg_eq_sum_degree_div`, `avgSqDeg_eq_sum_degree_sq_div`,
  `interedgesCount_univ_eq_card_mul_avgDeg`,
  `interedgesCount_self_le_card_mul_avgDeg`, `avgDeg_le_avgSqDeg`,
  `avgDeg_sq_le_avgSqDeg`, `card_mul_avgDeg_univ_eq_add`,
  `avgDeg_induce_eq_interedgesCount`, `avgDeg_induce_le_avgDeg`.
- **Uniform random seed sets and percolation expectations**: `uniSubsetMeasure`,
  `uniSubsetMeasure_def`,
  `isFiniteMeasure_uniSubsetMeasure`,
  `isProbabilityMeasure_uniSubsetMeasure`,
  `integral_uniSubsetMeasure`, `expectedInfected`,
  `expectedInfectedRand`, `expectedInfected_def`,
  `expectedInfectedRand_def`, `expectedInfected_empty`,
  `expectedInfectedRand_eq_prod_integral`,
  `expectedInfectedRand_eq_integral_bondMeasure`, `expectedInfected_nonneg`,
  `expectedInfected_le_card`, `expectedInfectedRand_nonneg`,
  `expectedInfectedRand_le_card`, `expectedInfected_eq_sum_prob`.
- **Switchover, property `(*)`, and edge-expansion**: `IsWeakSwitchover`,
  `IsStrongSwitchover`, `HasPropertyStar`,
  `hasPropertyStar_iff_degree`, `edgeBoundarySet_singleton`,
  `HasEdgeExpansion`, `HasNonStrictEdgeExpansion`,
  `HasEdgeExpansion.mono`, `HasNonStrictEdgeExpansion.mono`,
  `HasNonStrictEdgeExpansion.hasEdgeExpansion`.
- **Expected seed-boundary identity**: `integral_interedgesCount_univ_uniSubsetMeasure`,
  `integral_interedgesCount_self_uniSubsetMeasure`,
  `integral_interedgesCount_compl_uniSubsetMeasure`,
  `integral_interedgesCount_univ_sdiff_uniSubsetMeasure`,
  `integral_ncard_edgeBoundarySet_uniSubsetMeasure`,
  `interedgesCount_self_coeff_le_avgDeg`,
  `interedgesCount_self_coeff_lt_avgDeg`.

## Source correspondence

- `swtichover_2023_april.tex`:
  - Section 2.1: `infectedSet`,
    `interedgesCount`, `avgDeg`, `avgSqDeg`,
    `uniSubsetMeasure`, `expectedInfected`,
    `expectedInfectedRand`.
  - `\label{def:weak-swichover}`: `IsWeakSwitchover`.
  - `\label{def:strong_switchover}`: `IsStrongSwitchover`.
  - Section 2.2 property `(*)`: `HasPropertyStar`,
    `edgeBoundarySet_singleton`.
  - Section 2.3 edge-expansion Definition and Remark: `HasEdgeExpansion`,
    `HasNonStrictEdgeExpansion`, `HasEdgeExpansion.mono`,
    `HasNonStrictEdgeExpansion.hasEdgeExpansion`.
  - Section 3 Lemma `\label{l:V_minus_S}` and Remark:
    `integral_interedgesCount_compl_uniSubsetMeasure`,
    `integral_interedgesCount_univ_sdiff_uniSubsetMeasure`,
    `integral_ncard_edgeBoundarySet_uniSubsetMeasure`,
    `interedgesCount_self_coeff_le_avgDeg`,
    `interedgesCount_self_coeff_lt_avgDeg`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_11971

open SimpleGraph MeasureTheory ProbabilityTheory

/-! ### Infected vertex set -/

section InfectedSet

variable {V : Type*} (G : SimpleGraph V)

/-- Set of vertices $G(S)$ reachable from some seed vertex in $S \subseteq V$ (union of connected
components meeting $S$). -/
def infectedSet (S : Set V) : Set V :=
  {v : V | ∃ u ∈ S, G.Reachable u v}

/-- Definitional expansion of `infectedSet`. -/
theorem infectedSet_def (S : Set V) :
    infectedSet G S = {v : V | ∃ u ∈ S, G.Reachable u v} := rfl

/-- Membership characterization of `infectedSet`. -/
@[simp, grind =]
theorem mem_infectedSet (S : Set V) (v : V) :
    v ∈ infectedSet G S ↔ ∃ u ∈ S, G.Reachable u v := Iff.rfl

/-- Every seed vertex belongs to its own infected set. -/
theorem subset_infectedSet (S : Set V) : S ⊆ infectedSet G S :=
  fun v hv ↦ ⟨v, hv, Reachable.refl v⟩

/-- `infectedSet` is monotone with respect to the seed set. -/
@[gcongr]
theorem infectedSet_mono {S T : Set V} (hST : S ⊆ T) :
    infectedSet G S ⊆ infectedSet G T :=
  fun _ ⟨u, hu, hr⟩ ↦ ⟨u, hST hu, hr⟩

/-- `infectedSet` is monotone with respect to the underlying graph. -/
@[gcongr]
theorem infectedSet_mono_graph {G H : SimpleGraph V} (hGH : G ≤ H) (S : Set V) :
    infectedSet G S ⊆ infectedSet H S :=
  fun _ ⟨u, hu, hr⟩ ↦ ⟨u, hu, hr.mono hGH⟩

/-- The infected set of the empty seed set is empty. -/
@[simp]
theorem infectedSet_empty : infectedSet G ∅ = ∅ := by
  ext v
  simp

/-- In a connected graph, every nonempty seed set infects the entire vertex set. -/
theorem infectedSet_eq_univ_of_connected {G : SimpleGraph V} (hconn : G.Connected)
    {S : Set V} (hS : S.Nonempty) : infectedSet G S = Set.univ := by
  ext v
  simp only [mem_infectedSet, Set.mem_univ, iff_true]
  obtain ⟨u, hu⟩ := hS
  exact ⟨u, hu, hconn u v⟩

/-- On a finite vertex type, the infected set has cardinality at most `Fintype.card V`. -/
theorem ncard_infectedSet_le_card [Fintype V] (S : Set V) :
    (infectedSet G S).ncard ≤ Fintype.card V := by
  simpa only [Set.ncard_univ, Nat.card_eq_fintype_card] using
    Set.ncard_le_ncard (Set.subset_univ (infectedSet G S)) Set.finite_univ

/-- A vertex belongs to `infectedSet G S` iff its connected component meets `S`. -/
theorem mem_infectedSet_iff_inter_supp_nonempty (S : Set V) (v : V) :
    v ∈ infectedSet G S ↔ ((G.connectedComponentMk v).supp ∩ S).Nonempty := by
  constructor
  · rintro ⟨u, hu, huv⟩
    exact ⟨u, (ConnectedComponent.mem_supp_iff _ _).mpr (ConnectedComponent.sound huv), hu⟩
  · rintro ⟨u, huSupp, huS⟩
    exact ⟨u, huS, ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ _).mp huSupp)⟩

/-- Component decomposition of the infected vertex count on a finite graph. -/
theorem ncard_infectedSet_eq_sum_connectedComponent [Finite V] [Fintype G.ConnectedComponent]
    (S : Set V) [∀ c : G.ConnectedComponent, Decidable (c.supp ∩ S).Nonempty] :
    ((infectedSet G S).ncard : ℝ) =
      ∑ c : G.ConnectedComponent,
        if (c.supp ∩ S).Nonempty then (c.supp.ncard : ℝ) else 0 := by
  classical
  let act : Finset G.ConnectedComponent :=
    Finset.univ.filter fun c : G.ConnectedComponent ↦ (c.supp ∩ S).Nonempty
  have hfin_supp : ∀ c : G.ConnectedComponent, c.supp.Finite := fun _ ↦ Set.toFinite _
  have hset_eq : infectedSet G S = (act.biUnion (fun c ↦ (hfin_supp c).toFinset) : Set V) := by
    ext v
    simp only [mem_infectedSet_iff_inter_supp_nonempty, Finset.coe_biUnion, Finset.mem_coe,
      Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_iUnion, Set.Finite.mem_toFinset,
      ConnectedComponent.mem_supp_iff, exists_prop, act]
    constructor
    · intro h
      exact ⟨G.connectedComponentMk v, h, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      exact hc
  have hdisj : Set.PairwiseDisjoint (act : Set G.ConnectedComponent)
      fun c ↦ (hfin_supp c).toFinset := by
    intro c₁ _ c₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv₁ hv₂
    exact Set.disjoint_left.mp (G.pairwise_disjoint_supp_connectedComponent hne)
      ((Set.Finite.mem_toFinset (hfin_supp c₁)).mp hv₁)
      ((Set.Finite.mem_toFinset (hfin_supp c₂)).mp hv₂)
  have hncard : (infectedSet G S).ncard =
      ∑ c ∈ act, c.supp.ncard := by
    rw [hset_eq, Set.ncard_coe_finset, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    exact (Set.ncard_eq_toFinset_card _ (hfin_supp c)).symm
  rw [hncard, Nat.cast_sum, Finset.sum_filter]

end InfectedSet

/-! ### Ordered interedge count -/

section InteredgesCount

variable {V : Type*} (G : SimpleGraph V)

/-- Number $e(K, L)$ of ordered adjacent vertex pairs $(u, v) \in K \times L$. -/
noncomputable def interedgesCount (K L : Finset V) : ℕ :=
  ({p : V × V | p.1 ∈ K ∧ p.2 ∈ L ∧ G.Adj p.1 p.2}).ncard

/-- Definitional expansion of `interedgesCount`. -/
theorem interedgesCount_def (K L : Finset V) :
    interedgesCount G K L = ({p : V × V | p.1 ∈ K ∧ p.2 ∈ L ∧ G.Adj p.1 p.2}).ncard := rfl

/-- Bridge lemma identifying `interedgesCount G K L` with `(G.interedges K L).card` when adjacency
is decidable. -/
@[simp]
theorem interedgesCount_eq_card_interedges [DecidableRel G.Adj] (K L : Finset V) :
    interedgesCount G K L = (G.interedges K L).card := by
  rw [interedgesCount_def, ← Set.ncard_coe_finset]
  congr 1
  ext p
  simp [SimpleGraph.mem_interedges_iff]

/-- Symmetry of the ordered interedge count: $e(K, L) = e(L, K)$. -/
theorem interedgesCount_comm (K L : Finset V) :
    interedgesCount G K L = interedgesCount G L K := by
  classical
  simp only [interedgesCount_eq_card_interedges]
  exact have := G.symm; Rel.card_interedges_comm K L

/-- Monotonicity of `interedgesCount` with respect to both vertex finsets. -/
@[gcongr]
theorem interedgesCount_mono {K₁ K₂ L₁ L₂ : Finset V} (hK : K₁ ⊆ K₂) (hL : L₁ ⊆ L₂) :
    interedgesCount G K₁ L₁ ≤ interedgesCount G K₂ L₂ := by
  classical
  simp only [interedgesCount_eq_card_interedges]
  exact Finset.card_le_card (G.interedges_mono hK hL)

/-- Left empty finset gives zero interedges. -/
@[simp]
theorem interedgesCount_empty_left (L : Finset V) : interedgesCount G ∅ L = 0 := by
  classical
  simp

/-- Right empty finset gives zero interedges. -/
@[simp]
theorem interedgesCount_empty_right (K : Finset V) : interedgesCount G K ∅ = 0 := by
  rw [interedgesCount_comm]
  exact interedgesCount_empty_left G K

/-- Disjointness decomposition of `interedgesCount` on a right set difference. -/
theorem interedgesCount_sdiff_add [DecidableEq V] (K : Finset V) {L₁ L₂ : Finset V}
    (hL : L₁ ⊆ L₂) :
    interedgesCount G K (L₂ \ L₁) + interedgesCount G K L₁ = interedgesCount G K L₂ := by
  classical
  simp only [interedgesCount_eq_card_interedges]
  have hdisj : Disjoint (G.interedges K (L₂ \ L₁)) (G.interedges K L₁) :=
    G.interedges_disjoint_right K Finset.sdiff_disjoint
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext ⟨u, v⟩
  simp only [Finset.mem_union, SimpleGraph.mk_mem_interedges_iff, Finset.mem_sdiff]
  constructor
  · rintro (⟨hu, ⟨hv, _⟩, ha⟩ | ⟨hu, hv, ha⟩)
    · exact ⟨hu, hv, ha⟩
    · exact ⟨hu, hL hv, ha⟩
  · rintro ⟨hu, hv, ha⟩
    by_cases hv1 : v ∈ L₁
    · exact Or.inr ⟨hu, hv1, ha⟩
    · exact Or.inl ⟨hu, ⟨hv, hv1⟩, ha⟩

/-- Subtraction identity for `interedgesCount` on a right set difference. -/
theorem interedgesCount_sdiff_eq_sub [DecidableEq V] (K : Finset V) {L₁ L₂ : Finset V}
    (hL : L₁ ⊆ L₂) :
    interedgesCount G K (L₂ \ L₁) = interedgesCount G K L₂ - interedgesCount G K L₁ := by
  have h := interedgesCount_sdiff_add G K hL
  omega

/-- On a finite graph, $e(K, K^c)$ equals the cardinality of the edge boundary
$\partial_E^G K$. -/
theorem interedgesCount_compl_eq_ncard_edgeBoundarySet [Fintype V] [DecidableEq V] (K : Finset V) :
    interedgesCount G K Kᶜ = (G.edgeBoundarySet (K : Set V)).ncard := by
  rw [interedgesCount_def]
  refine Set.ncard_congr (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_
  · rintro ⟨u, v⟩ ⟨hu, hv, hadj⟩
    simp only [Finset.mem_compl] at hu hv
    exact (G.mem_edgeBoundarySet_mk (K : Set V) u v).mpr ⟨hadj, Or.inl ⟨hu, hv⟩⟩
  · rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ ⟨hu₁, hv₁, _⟩ ⟨hu₂, hv₂, _⟩ heq
    simp only [Finset.mem_compl] at hu₁ hv₁ hu₂ hv₂
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact False.elim (hv₂ hu₁)
  · intro e he
    refine Sym2.ind (fun u v huv ↦ ?_) e he
    rw [G.mem_edgeBoundarySet_mk] at huv
    rcases huv with ⟨hadj, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩
    · exact ⟨(u, v), ⟨hu, Finset.mem_compl.mpr hv, hadj⟩, rfl⟩
    · exact ⟨(v, u), ⟨hv, Finset.mem_compl.mpr hu, hadj.symm⟩, Sym2.eq_swap⟩

/-- Variant of `interedgesCount_compl_eq_ncard_edgeBoundarySet` using `Finset.univ \ K`. -/
theorem interedgesCount_sdiff_univ_eq_ncard_edgeBoundarySet [Fintype V] [DecidableEq V]
    (K : Finset V) :
    interedgesCount G K (Finset.univ \ K) = (G.edgeBoundarySet (K : Set V)).ncard := by
  rw [← Finset.compl_eq_univ_sdiff]
  exact interedgesCount_compl_eq_ncard_edgeBoundarySet G K

/-- Additive decomposition $|\partial_E^G K| + e(K, K) = e(K, V)$ without `DecidableEq V`. -/
theorem ncard_edgeBoundarySet_add_interedgesCount_self [Fintype V] (K : Finset V) :
    (G.edgeBoundarySet (K : Set V)).ncard + interedgesCount G K K =
      interedgesCount G K Finset.univ := by
  classical
  rw [← interedgesCount_sdiff_univ_eq_ncard_edgeBoundarySet G K]
  exact interedgesCount_sdiff_add G K (Finset.subset_univ K)

/-- Degree-intersection decomposition of `interedgesCount`. -/
theorem interedgesCount_eq_sum_ncard_inter (K L : Finset V) :
    interedgesCount G K L = ∑ v ∈ K, (G.neighborSet v ∩ (L : Set V)).ncard := by
  classical
  rw [interedgesCount_eq_card_interedges]
  have hbi : G.interedges K L =
      K.biUnion fun v ↦ (L.filter fun w ↦ G.Adj v w).map ⟨(v, ·), Prod.mk_right_injective v⟩ := by
    simpa only [SimpleGraph.interedges] using
      Rel.interedges_eq_biUnion (r := G.Adj) (s := K) (t := L)
  rw [hbi, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.card_map, ← Set.ncard_coe_finset]
    congr 1
    ext w
    simp [G.mem_neighborSet, and_comm]
  · intro u _ v _ huv
    rw [Function.onFun, Finset.disjoint_left]
    rintro ⟨a, b⟩ ha hb
    simp only [Finset.mem_map, Finset.mem_filter, Function.Embedding.coeFn_mk,
      Prod.mk.injEq] at ha hb
    obtain ⟨_, _, rfl, rfl⟩ := ha
    obtain ⟨_, _, hvu, _⟩ := hb
    exact huv hvu.symm

/-- Evaluating `interedgesCount K Finset.univ` as a sum of vertex neighbor counts. -/
theorem interedgesCount_univ_right [Fintype V] (K : Finset V) :
    interedgesCount G K Finset.univ = ∑ v ∈ K, (G.neighborSet v).ncard := by
  rw [interedgesCount_eq_sum_ncard_inter G]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp

/-- Handshaking identity: twice the number of edges equals $e(V, V)$. -/
theorem two_mul_ncard_edgeSet_eq_interedgesCount [Fintype V] (G : SimpleGraph V) :
    2 * G.edgeSet.ncard = interedgesCount G Finset.univ Finset.univ := by
  classical
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset, interedgesCount_eq_card_interedges G,
    SimpleGraph.two_mul_card_edgeFinset]
  congr 1

end InteredgesCount

/-! ### Average degree and second degree moment -/

section DegreeMoments

variable {V : Type*} (G : SimpleGraph V)

/-- Average degree $\overline{\deg}(K) = \frac{1}{|K|} \sum_{v \in K} \deg(v)$ of a vertex
subset $K$ (totalized to $0$ when $K = \emptyset$). -/
noncomputable def avgDeg (K : Finset V) : ℝ :=
  (∑ v ∈ K, ((G.neighborSet v).ncard : ℝ)) / K.card

/-- Second moment of degrees $\overline{\deg^2}(K) = \frac{1}{|K|} \sum_{v \in K} \deg(v)^2$
(totalized to $0$ when $K = \emptyset$). -/
noncomputable def avgSqDeg (K : Finset V) : ℝ :=
  (∑ v ∈ K, ((G.neighborSet v).ncard : ℝ) ^ 2) / K.card

/-- Definitional expansion of `avgDeg`. -/
theorem avgDeg_def (K : Finset V) :
    avgDeg G K = (∑ v ∈ K, ((G.neighborSet v).ncard : ℝ)) / K.card := rfl

/-- Definitional expansion of `avgSqDeg`. -/
theorem avgSqDeg_def (K : Finset V) :
    avgSqDeg G K = (∑ v ∈ K, ((G.neighborSet v).ncard : ℝ) ^ 2) / K.card := rfl

/-- Average degree of the empty set is $0$. -/
@[simp]
theorem avgDeg_empty : avgDeg G ∅ = 0 := by simp [avgDeg_def]

/-- Second degree moment of the empty set is $0$. -/
@[simp]
theorem avgSqDeg_empty : avgSqDeg G ∅ = 0 := by simp [avgSqDeg_def]

/-- Average degree is nonnegative. -/
theorem avgDeg_nonneg (K : Finset V) : 0 ≤ avgDeg G K := by
  rw [avgDeg_def]
  positivity

/-- Second degree moment is nonnegative. -/
theorem avgSqDeg_nonneg (K : Finset V) : 0 ≤ avgSqDeg G K := by
  rw [avgSqDeg_def]
  positivity

/-- Bridge lemma expressing `avgDeg G K` via `G.degree v` under local finiteness. -/
theorem avgDeg_eq_sum_degree_div [∀ v, Fintype (G.neighborSet v)] (K : Finset V) :
    avgDeg G K = (∑ v ∈ K, (G.degree v : ℝ)) / K.card := by
  simp [avgDeg_def, SimpleGraph.ncard_neighborSet]

/-- Bridge lemma expressing `avgSqDeg G K` via `G.degree v` under local finiteness. -/
theorem avgSqDeg_eq_sum_degree_sq_div [∀ v, Fintype (G.neighborSet v)] (K : Finset V) :
    avgSqDeg G K = (∑ v ∈ K, (G.degree v : ℝ) ^ 2) / K.card := by
  simp [avgSqDeg_def, SimpleGraph.ncard_neighborSet]

/-- Multiplying `avgDeg G K` by `K.card` recovers the degree sum over `K`. -/
theorem card_mul_avgDeg (K : Finset V) :
    (K.card : ℝ) * avgDeg G K = ∑ v ∈ K, ((G.neighborSet v).ncard : ℝ) := by
  by_cases hK : K.card = 0
  · rw [Finset.card_eq_zero.mp hK]
    simp
  · rw [avgDeg_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hK)]

/-- On a finite graph, $e(K, V) = |K|\,\overline{\deg}(K)$. -/
theorem interedgesCount_univ_eq_card_mul_avgDeg [Fintype V] (K : Finset V) :
    (interedgesCount G K Finset.univ : ℝ) = (K.card : ℝ) * avgDeg G K := by
  rw [interedgesCount_univ_right G K, card_mul_avgDeg G K, Nat.cast_sum]

/-- On a finite graph, $e(K, K) \le |K|\,\overline{\deg}(K)$. -/
theorem interedgesCount_self_le_card_mul_avgDeg [Finite V] (K : Finset V) :
    (interedgesCount G K K : ℝ) ≤ (K.card : ℝ) * avgDeg G K := by
  let _ := Fintype.ofFinite V
  rw [← interedgesCount_univ_eq_card_mul_avgDeg G K]
  exact_mod_cast interedgesCount_mono G Finset.Subset.rfl (Finset.subset_univ K)

/-- Pointwise inequality $\overline{\deg}(K) \le \overline{\deg^2}(K)$. -/
theorem avgDeg_le_avgSqDeg (K : Finset V) : avgDeg G K ≤ avgSqDeg G K := by
  rw [avgDeg_def, avgSqDeg_def]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun v _ ↦ ?_) (Nat.cast_nonneg _)
  have hle : (G.neighborSet v).ncard ≤ (G.neighborSet v).ncard ^ 2 := by
    rw [sq]
    exact Nat.le_mul_self _
  exact_mod_cast hle

/-- Cauchy–Schwarz inequality $\overline{\deg}(K)^2 \le \overline{\deg^2}(K)$. -/
theorem avgDeg_sq_le_avgSqDeg (K : Finset V) : (avgDeg G K) ^ 2 ≤ avgSqDeg G K := by
  by_cases hK : K.card = 0
  · rw [Finset.card_eq_zero.mp hK]
    simp
  · have hpos : (0 : ℝ) < (K.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK)
    rw [avgDeg_def, avgSqDeg_def, div_pow, div_le_div_iff₀ (sq_pos_of_pos hpos) hpos]
    have hcs : (∑ v ∈ K, ((G.neighborSet v).ncard : ℝ)) ^ 2 ≤
        (K.card : ℝ) * ∑ v ∈ K, ((G.neighborSet v).ncard : ℝ) ^ 2 := by
      simpa only [nsmul_eq_mul] using
        sq_sum_le_card_mul_sum_sq (s := K) (f := fun v ↦ ((G.neighborSet v).ncard : ℝ))
    calc
      (∑ v ∈ K, ((G.neighborSet v).ncard : ℝ)) ^ 2 * (K.card : ℝ)
          ≤ ((K.card : ℝ) * ∑ v ∈ K, ((G.neighborSet v).ncard : ℝ) ^ 2) * (K.card : ℝ) :=
        mul_le_mul_of_nonneg_right hcs hpos.le
      _ = (∑ v ∈ K, ((G.neighborSet v).ncard : ℝ) ^ 2) * (K.card : ℝ) ^ 2 := by ring

/-- Partition identity $|V|\,\overline{\deg}(V) = |K|\,\overline{\deg}(K) +
|K^c|\,\overline{\deg}(K^c)$. -/
theorem card_mul_avgDeg_univ_eq_add [Fintype V] [DecidableEq V] (K : Finset V) :
    (Fintype.card V : ℝ) * avgDeg G Finset.univ =
      (K.card : ℝ) * avgDeg G K + (Kᶜ.card : ℝ) * avgDeg G Kᶜ := by
  rw [← Finset.card_univ, card_mul_avgDeg G, card_mul_avgDeg G, card_mul_avgDeg G]
  exact (Finset.sum_add_sum_compl K fun v ↦ ((G.neighborSet v).ncard : ℝ)).symm

/-- Average degree of the induced subgraph $G[C]$ equals $e(C, C) / |C|$. -/
theorem avgDeg_induce_eq_interedgesCount (C : Finset V) :
    avgDeg (G.induce (C : Set V)) Finset.univ = (interedgesCount G C C : ℝ) / C.card := by
  rw [avgDeg_def, Finset.card_univ, ← Set.ncard_coe_finset C,
    ← Nat.card_coe_set_eq (C : Set V), Nat.card_eq_fintype_card]
  congr 1
  rw [interedgesCount_eq_sum_ncard_inter G C C, Nat.cast_sum,
    ← Finset.sum_coe_sort C fun v : V ↦ ((G.neighborSet v ∩ (C : Set V)).ncard : ℝ)]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  congr 1
  refine Set.ncard_congr (fun w _ ↦ w.1) (fun w hw ↦ ⟨hw, w.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun w ⟨hwN, hwC⟩ ↦ ⟨⟨w, hwC⟩, hwN, rfl⟩)

/-- Average degree of $G[C]$ is at most $\overline{\deg}(C)$. -/
theorem avgDeg_induce_le_avgDeg [Finite V] (C : Finset V) :
    avgDeg (G.induce (C : Set V)) Finset.univ ≤ avgDeg G C := by
  rw [avgDeg_induce_eq_interedgesCount G C, avgDeg_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [← card_mul_avgDeg G C]
  exact interedgesCount_self_le_card_mul_avgDeg G C

end DegreeMoments

/-! ### Uniform random seed measure and percolation expectations -/

section UniSubsetMeasure

/-- Uniform probability measure $\mathrm{Uni}(L, k)$ on the $k$-element subsets of $L$. -/
noncomputable def uniSubsetMeasure {V : Type*} (L : Finset V) (k : ℕ) : Measure (Finset V) :=
  uniformOn (L.powersetCard k : Set (Finset V))

/-- Definitional expansion of `uniSubsetMeasure`. -/
theorem uniSubsetMeasure_def {V : Type*} (L : Finset V) (k : ℕ) :
    uniSubsetMeasure L k = uniformOn (L.powersetCard k : Set (Finset V)) := rfl

/-- `uniSubsetMeasure L k` is always a finite measure (either a probability measure or zero). -/
instance isFiniteMeasure_uniSubsetMeasure {V : Type*} (L : Finset V) (k : ℕ) :
    IsFiniteMeasure (uniSubsetMeasure L k) := by
  rw [uniSubsetMeasure_def]
  infer_instance

/-- When `k ≤ L.card`, `uniSubsetMeasure L k` is a probability measure. -/
theorem isProbabilityMeasure_uniSubsetMeasure {V : Type*} [MeasurableSingletonClass (Finset V)]
    {L : Finset V} {k : ℕ} (hk : k ≤ L.card) :
    IsProbabilityMeasure (uniSubsetMeasure L k) := by
  rw [uniSubsetMeasure_def]
  exact isProbabilityMeasure_uniformOn (L.powersetCard k).finite_toSet
    (Finset.powersetCard_nonempty.mpr hk)

/-- Every real-valued function on `Finset V` is integrable under `uniSubsetMeasure L k`. -/
theorem integrable_uniSubsetMeasure {V : Type*} [MeasurableSingletonClass (Finset V)]
    (L : Finset V) (k : ℕ) (f : Finset V → ℝ) :
    Integrable f (uniSubsetMeasure L k) := by
  rw [uniSubsetMeasure_def]
  exact Finset.integrable_uniformOn_finset (L.powersetCard k) f

/-- Expectation against `uniSubsetMeasure L k` is the uniform average over `L.powersetCard k`. -/
theorem integral_uniSubsetMeasure {V : Type*} [MeasurableSingletonClass (Finset V)]
    (L : Finset V) (k : ℕ) (f : Finset V → ℝ) :
    ∫ S, f S ∂uniSubsetMeasure L k =
      (∑ S ∈ L.powersetCard k, f S) / ((L.powersetCard k).card : ℝ) := by
  rw [uniSubsetMeasure_def, Finset.integral_uniformOn_finset, smul_eq_mul, inv_mul_eq_div]

end UniSubsetMeasure

section PercolationExpectation

variable {V : Type*} (G : SimpleGraph V)

/-- Expected infected count $\mathbb{E}_\beta(|G^\beta(S)|)$ for a deterministic seed $S$. -/
noncomputable def expectedInfected (β : unitInterval) (S : Finset V) : ℝ :=
  ∫ ω, ((infectedSet (G.bondOpenGraph ω) (S : Set V)).ncard : ℝ) ∂G.bondMeasure β

/-- Definitional expansion of `expectedInfected`. -/
theorem expectedInfected_def (β : unitInterval) (S : Finset V) :
    expectedInfected G β S =
      ∫ ω, ((infectedSet (G.bondOpenGraph ω) (S : Set V)).ncard : ℝ) ∂G.bondMeasure β := rfl

/-- Joint expectation $\mathbb{E}(|G^\beta(\mathbf{S})|)$ for a random $k$-element seed
$\mathbf{S} \sim \mathrm{Uni}(L, k)$. -/
noncomputable def expectedInfectedRand (β : unitInterval) (L : Finset V) (k : ℕ) : ℝ :=
  ∫ S, expectedInfected G β S ∂uniSubsetMeasure L k

/-- Definitional expansion of `expectedInfectedRand`. -/
theorem expectedInfectedRand_def (β : unitInterval) (L : Finset V) (k : ℕ) :
    expectedInfectedRand G β L k =
      ∫ S, expectedInfected G β S ∂uniSubsetMeasure L k := rfl

private lemma integrable_uncurry_ncard_infectedSet [Finite V] (β : unitInterval) (L : Finset V)
    (k : ℕ) :
    Integrable
      (Function.uncurry fun (ω : G.edgeSet → Bool) (S : Finset V) ↦
        ((infectedSet (G.bondOpenGraph ω) (S : Set V)).ncard : ℝ))
      ((G.bondMeasure β).prod (uniSubsetMeasure L k)) := by
  have htop : (MeasurableSpace.pi : MeasurableSpace (G.edgeSet → Bool)) = ⊤ :=
    measurableSpace_pi_bool_eq_top
  have hmsc : MeasurableSingletonClass (G.edgeSet → Bool) := ⟨fun s ↦ htop ▸ trivial⟩
  exact Integrable.of_finite

/-- Fubini swap expressing `expectedInfectedRand` with percolation expectation on the outside. -/
theorem expectedInfectedRand_eq_integral_bondMeasure [Finite V] (β : unitInterval) (L : Finset V)
    (k : ℕ) :
    expectedInfectedRand G β L k =
      ∫ ω, (∫ S, ((infectedSet (G.bondOpenGraph ω) (S : Set V)).ncard : ℝ)
        ∂uniSubsetMeasure L k) ∂G.bondMeasure β := by
  rw [expectedInfectedRand_def]
  simp_rw [expectedInfected_def]
  exact (integral_integral_swap (integrable_uncurry_ncard_infectedSet G β L k)).symm

/-- Product-measure representation of `expectedInfectedRand`. -/
theorem expectedInfectedRand_eq_prod_integral [Finite V] (β : unitInterval) (L : Finset V)
    (k : ℕ) :
    expectedInfectedRand G β L k =
      ∫ p : (G.edgeSet → Bool) × Finset V,
        ((infectedSet (G.bondOpenGraph p.1) (p.2 : Set V)).ncard : ℝ)
        ∂((G.bondMeasure β).prod (uniSubsetMeasure L k)) := by
  rw [expectedInfectedRand_eq_integral_bondMeasure G]
  exact (integral_prod _ (integrable_uncurry_ncard_infectedSet G β L k)).symm

/-- `expectedInfected` vanishes for the empty seed set. -/
@[simp]
theorem expectedInfected_empty (β : unitInterval) : expectedInfected G β ∅ = 0 := by
  simp [expectedInfected_def]

/-- `expectedInfected` is nonnegative. -/
theorem expectedInfected_nonneg (β : unitInterval) (S : Finset V) :
    0 ≤ expectedInfected G β S := by
  rw [expectedInfected_def]
  exact integral_nonneg fun _ ↦ Nat.cast_nonneg _

/-- On a finite graph, `expectedInfected` is at most `Fintype.card V`. -/
theorem expectedInfected_le_card [Fintype V] (β : unitInterval) (S : Finset V) :
    expectedInfected G β S ≤ Fintype.card V := by
  have htop : (MeasurableSpace.pi : MeasurableSpace (G.edgeSet → Bool)) = ⊤ :=
    measurableSpace_pi_bool_eq_top
  have hmsc : MeasurableSingletonClass (G.edgeSet → Bool) := ⟨fun s ↦ htop ▸ trivial⟩
  rw [expectedInfected_def]
  have hle : ∫ ω, ((infectedSet (G.bondOpenGraph ω) (S : Set V)).ncard : ℝ) ∂G.bondMeasure β ≤
      ∫ _ : G.edgeSet → Bool, (Fintype.card V : ℝ) ∂G.bondMeasure β :=
    integral_mono Integrable.of_finite (integrable_const _) fun ω ↦ by
      exact_mod_cast ncard_infectedSet_le_card (G.bondOpenGraph ω) (S : Set V)
  simpa using hle

/-- `expectedInfectedRand` is nonnegative. -/
theorem expectedInfectedRand_nonneg (β : unitInterval) (L : Finset V) (k : ℕ) :
    0 ≤ expectedInfectedRand G β L k := by
  rw [expectedInfectedRand_def]
  exact integral_nonneg fun _ ↦ expectedInfected_nonneg G β _

/-- On a finite graph, `expectedInfectedRand` is at most `Fintype.card V`. -/
theorem expectedInfectedRand_le_card [Fintype V] (β : unitInterval) (L : Finset V) (k : ℕ) :
    expectedInfectedRand G β L k ≤ Fintype.card V := by
  rw [expectedInfectedRand_def]
  have hle : ∫ S, expectedInfected G β S ∂uniSubsetMeasure L k ≤
      ∫ _ : Finset V, (Fintype.card V : ℝ) ∂uniSubsetMeasure L k :=
    integral_mono (integrable_uniSubsetMeasure L k _) (integrable_const _)
      fun S ↦ expectedInfected_le_card G β S
  rw [integral_const, smul_eq_mul] at hle
  have hprob : (uniSubsetMeasure L k).real Set.univ ≤ 1 := by
    rw [uniSubsetMeasure_def, measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  calc
    ∫ S, expectedInfected G β S ∂uniSubsetMeasure L k
        ≤ (uniSubsetMeasure L k).real Set.univ * (Fintype.card V : ℝ) := hle
    _ ≤ 1 * (Fintype.card V : ℝ) :=
      mul_le_mul_of_nonneg_right hprob (Nat.cast_nonneg _)
    _ = Fintype.card V := one_mul _

/-- Linearity-of-expectation identity $\mathbb{E}_\beta(|G^\beta(S)|) =
\sum_{v \in V} \mathbb{P}_\beta(v \in G^\beta(S))$. -/
theorem expectedInfected_eq_sum_prob [Fintype V] (β : unitInterval) (S : Finset V) :
    expectedInfected G β S =
      ∑ v : V, (G.bondMeasure β).real {ω | v ∈ infectedSet (G.bondOpenGraph ω) (S : Set V)} := by
  classical
  have htop : (MeasurableSpace.pi : MeasurableSpace (G.edgeSet → Bool)) = ⊤ :=
    measurableSpace_pi_bool_eq_top
  have hmsc : MeasurableSingletonClass (G.edgeSet → Bool) := ⟨fun s ↦ htop ▸ trivial⟩
  rw [expectedInfected_def]
  have hsum : (fun ω : G.edgeSet → Bool ↦
      ((infectedSet (G.bondOpenGraph ω) (S : Set V)).ncard : ℝ)) =
      fun ω ↦ ∑ v : V,
        {ω' : G.edgeSet → Bool | v ∈ infectedSet (G.bondOpenGraph ω') (S : Set V)}.indicator
          (1 : (G.edgeSet → Bool) → ℝ) ω := by
    ext ω
    have hset : infectedSet (G.bondOpenGraph ω) (S : Set V) =
        ↑(Finset.univ.filter fun v : V ↦ v ∈ infectedSet (G.bondOpenGraph ω) (S : Set V)) := by
      ext v
      simp
    rw [hset, Set.ncard_coe_finset, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, mem_infectedSet, Finset.mem_coe]
  rw [hsum, integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [integral_indicator_one (htop ▸ trivial)]

end PercolationExpectation

/-! ### Switchover predicates, property `(*)`, and edge expansion -/

section MainPredicates

/-- A finite graph `G` with central region `C` exhibits weak switchover at seed size `k` if
`1 ≤ k ≤ |C|` and there exist `β₁, β₂ ∈ (0, 1)` where central seeding strictly exceeds uniform
seeding at `β₁` and uniform seeding strictly exceeds central seeding at `β₂`. -/
def IsWeakSwitchover {V : Type*} [Fintype V] (G : SimpleGraph V) (C : Finset V) (k : ℕ) :
    Prop :=
  1 ≤ k ∧ k ≤ C.card ∧ ∃ β₁ β₂ : unitInterval,
    (β₁ : ℝ) ∈ Set.Ioo 0 1 ∧ (β₂ : ℝ) ∈ Set.Ioo 0 1 ∧
    expectedInfectedRand G β₁ C k > expectedInfectedRand G β₁ Finset.univ k ∧
    expectedInfectedRand G β₂ C k < expectedInfectedRand G β₂ Finset.univ k

/-- Definitional expansion of `IsWeakSwitchover`. -/
theorem isWeakSwitchover_def {V : Type*} [Fintype V] (G : SimpleGraph V) (C : Finset V) (k : ℕ) :
    IsWeakSwitchover G C k =
      (1 ≤ k ∧ k ≤ C.card ∧ ∃ β₁ β₂ : unitInterval,
        (β₁ : ℝ) ∈ Set.Ioo 0 1 ∧ (β₂ : ℝ) ∈ Set.Ioo 0 1 ∧
        expectedInfectedRand G β₁ C k > expectedInfectedRand G β₁ Finset.univ k ∧
        expectedInfectedRand G β₂ C k < expectedInfectedRand G β₂ Finset.univ k) := rfl

/-- Characterization of `IsWeakSwitchover`. -/
@[simp, grind =]
theorem isWeakSwitchover_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (C : Finset V) (k : ℕ) :
    IsWeakSwitchover G C k ↔
      1 ≤ k ∧ k ≤ C.card ∧ ∃ β₁ β₂ : unitInterval,
        (β₁ : ℝ) ∈ Set.Ioo 0 1 ∧ (β₂ : ℝ) ∈ Set.Ioo 0 1 ∧
        expectedInfectedRand G β₁ C k > expectedInfectedRand G β₁ Finset.univ k ∧
        expectedInfectedRand G β₂ C k < expectedInfectedRand G β₂ Finset.univ k := Iff.rfl

/-- A sequence of finite graphs `G n` with central regions `C n` and seed sizes `k n` exhibits
strong switchover if there exist `δ > 0` and `β₁, β₂ : ℕ → (0, 1)` separating the two expected
infected counts by at least `δ * |V n|` eventually. -/
def IsStrongSwitchover {V : ℕ → Type*} [∀ n, Fintype (V n)]
    (G : ∀ n, SimpleGraph (V n)) (C : ∀ n, Finset (V n)) (k : ℕ → ℕ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ β₁ β₂ : ℕ → unitInterval, ∀ᶠ n in Filter.atTop,
    (β₁ n : ℝ) ∈ Set.Ioo 0 1 ∧ (β₂ n : ℝ) ∈ Set.Ioo 0 1 ∧
    expectedInfectedRand (G n) (β₁ n) Finset.univ (k n) ≥
      expectedInfectedRand (G n) (β₁ n) (C n) (k n) + δ * (Fintype.card (V n) : ℝ) ∧
    expectedInfectedRand (G n) (β₂ n) Finset.univ (k n) ≤
      expectedInfectedRand (G n) (β₂ n) (C n) (k n) - δ * (Fintype.card (V n) : ℝ)

/-- Definitional expansion of `IsStrongSwitchover`. -/
theorem isStrongSwitchover_def {V : ℕ → Type*} [∀ n, Fintype (V n)]
    (G : ∀ n, SimpleGraph (V n)) (C : ∀ n, Finset (V n)) (k : ℕ → ℕ) :
    IsStrongSwitchover G C k =
      (∃ δ : ℝ, 0 < δ ∧ ∃ β₁ β₂ : ℕ → unitInterval, ∀ᶠ n in Filter.atTop,
        (β₁ n : ℝ) ∈ Set.Ioo 0 1 ∧ (β₂ n : ℝ) ∈ Set.Ioo 0 1 ∧
        expectedInfectedRand (G n) (β₁ n) Finset.univ (k n) ≥
          expectedInfectedRand (G n) (β₁ n) (C n) (k n) + δ * (Fintype.card (V n) : ℝ) ∧
        expectedInfectedRand (G n) (β₂ n) Finset.univ (k n) ≤
          expectedInfectedRand (G n) (β₂ n) (C n) (k n) - δ * (Fintype.card (V n) : ℝ)) := rfl

/-- Characterization of `IsStrongSwitchover`. -/
@[simp, grind =]
theorem isStrongSwitchover_iff {V : ℕ → Type*} [∀ n, Fintype (V n)]
    (G : ∀ n, SimpleGraph (V n)) (C : ∀ n, Finset (V n)) (k : ℕ → ℕ) :
    IsStrongSwitchover G C k ↔
      ∃ δ : ℝ, 0 < δ ∧ ∃ β₁ β₂ : ℕ → unitInterval, ∀ᶠ n in Filter.atTop,
        (β₁ n : ℝ) ∈ Set.Ioo 0 1 ∧ (β₂ n : ℝ) ∈ Set.Ioo 0 1 ∧
        expectedInfectedRand (G n) (β₁ n) Finset.univ (k n) ≥
          expectedInfectedRand (G n) (β₁ n) (C n) (k n) + δ * (Fintype.card (V n) : ℝ) ∧
        expectedInfectedRand (G n) (β₂ n) Finset.univ (k n) ≤
          expectedInfectedRand (G n) (β₂ n) (C n) (k n) - δ * (Fintype.card (V n) : ℝ) := Iff.rfl

/-- Property `(*)` at minimum degree `d`: `G` has minimum degree `d`, is not `d`-regular, and
every proper nonempty edge-cut of size at most `d` is the star of a minimum-degree vertex. -/
def HasPropertyStar {V : Type*} (G : SimpleGraph V) (d : ℕ) : Prop :=
  (∃ v : V, (G.neighborSet v).ncard = d) ∧
  (∀ v : V, d ≤ (G.neighborSet v).ncard) ∧
  (∃ v : V, d < (G.neighborSet v).ncard) ∧
  (∀ A : Set V, A.Nonempty → Aᶜ.Nonempty → (G.edgeBoundarySet A).ncard ≤ d →
    ∃ v : V, (G.neighborSet v).ncard = d ∧ G.edgeBoundarySet A = G.edgeBoundarySet {v})

/-- Definitional expansion of `HasPropertyStar`. -/
theorem hasPropertyStar_def {V : Type*} (G : SimpleGraph V) (d : ℕ) :
    HasPropertyStar G d =
      ((∃ v : V, (G.neighborSet v).ncard = d) ∧
      (∀ v : V, d ≤ (G.neighborSet v).ncard) ∧
      (∃ v : V, d < (G.neighborSet v).ncard) ∧
      (∀ A : Set V, A.Nonempty → Aᶜ.Nonempty → (G.edgeBoundarySet A).ncard ≤ d →
        ∃ v : V, (G.neighborSet v).ncard = d ∧ G.edgeBoundarySet A = G.edgeBoundarySet {v})) :=
  rfl

/-- Characterization of `HasPropertyStar`. -/
@[simp, grind =]
theorem hasPropertyStar_iff {V : Type*} (G : SimpleGraph V) (d : ℕ) :
    HasPropertyStar G d ↔
      (∃ v : V, (G.neighborSet v).ncard = d) ∧
      (∀ v : V, d ≤ (G.neighborSet v).ncard) ∧
      (∃ v : V, d < (G.neighborSet v).ncard) ∧
      (∀ A : Set V, A.Nonempty → Aᶜ.Nonempty → (G.edgeBoundarySet A).ncard ≤ d →
        ∃ v : V, (G.neighborSet v).ncard = d ∧ G.edgeBoundarySet A = G.edgeBoundarySet {v}) :=
  Iff.rfl

/-- The edge boundary of a singleton `{v}` equals the incidence set of `v`. -/
theorem edgeBoundarySet_singleton {V : Type*} (G : SimpleGraph V) (v : V) :
    G.edgeBoundarySet {v} = G.incidenceSet v := by
  ext e
  refine Sym2.ind (fun x y ↦ ?_) e
  rw [G.mem_edgeBoundarySet_mk, G.mk'_mem_incidenceSet_iff]
  simp only [Set.mem_singleton_iff]
  constructor
  · rintro ⟨hadj, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
    · exact ⟨hadj, Or.inl rfl⟩
    · exact ⟨hadj, Or.inr rfl⟩
  · rintro ⟨hadj, rfl | rfl⟩
    · exact ⟨hadj, Or.inl ⟨rfl, hadj.ne'⟩⟩
    · exact ⟨hadj, Or.inr ⟨rfl, hadj.ne⟩⟩

/-- Degree-and-incidence formulation of `HasPropertyStar` under local finiteness. -/
theorem hasPropertyStar_iff_degree {V : Type*} (G : SimpleGraph V)
    [∀ v, Fintype (G.neighborSet v)] (d : ℕ) :
    HasPropertyStar G d ↔
      (∃ v : V, G.degree v = d) ∧
      (∀ v : V, d ≤ G.degree v) ∧
      (∃ v : V, d < G.degree v) ∧
      (∀ A : Set V, A.Nonempty → Aᶜ.Nonempty → (G.edgeBoundarySet A).ncard ≤ d →
        ∃ v : V, G.degree v = d ∧ G.edgeBoundarySet A = G.incidenceSet v) := by
  simp [hasPropertyStar_iff, SimpleGraph.ncard_neighborSet, edgeBoundarySet_singleton]

/-- Edge-expansion $(a, q)$ of a finite graph $G$: $a > 0$, $0 \le q < 1/2$, and every vertex
subset $X$ with $q|V| < |X| \le |V|/2$ has edge boundary at least $a|X|$. -/
def HasEdgeExpansion {V : Type*} [Fintype V] (G : SimpleGraph V) (a q : ℝ) : Prop :=
  0 < a ∧ 0 ≤ q ∧ q < 1 / 2 ∧
  ∀ X : Finset V, q * (Fintype.card V : ℝ) < (X.card : ℝ) →
    (X.card : ℝ) ≤ (Fintype.card V : ℝ) / 2 →
    a * (X.card : ℝ) ≤ ((G.edgeBoundarySet (X : Set V)).ncard : ℝ)

/-- Definitional expansion of `HasEdgeExpansion`. -/
theorem hasEdgeExpansion_def {V : Type*} [Fintype V] (G : SimpleGraph V) (a q : ℝ) :
    HasEdgeExpansion G a q =
      (0 < a ∧ 0 ≤ q ∧ q < 1 / 2 ∧
      ∀ X : Finset V, q * (Fintype.card V : ℝ) < (X.card : ℝ) →
        (X.card : ℝ) ≤ (Fintype.card V : ℝ) / 2 →
        a * (X.card : ℝ) ≤ ((G.edgeBoundarySet (X : Set V)).ncard : ℝ)) := rfl

/-- Characterization of `HasEdgeExpansion`. -/
@[simp, grind =]
theorem hasEdgeExpansion_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (a q : ℝ) :
    HasEdgeExpansion G a q ↔
      0 < a ∧ 0 ≤ q ∧ q < 1 / 2 ∧
      ∀ X : Finset V, q * (Fintype.card V : ℝ) < (X.card : ℝ) →
        (X.card : ℝ) ≤ (Fintype.card V : ℝ) / 2 →
        a * (X.card : ℝ) ≤ ((G.edgeBoundarySet (X : Set V)).ncard : ℝ) := Iff.rfl

/-- Non-strict edge-expansion $(a, q)$ of a finite graph $G$: $a > 0$, $0 \le q < 1/2$, and every
vertex subset $X$ with $q|V| \le |X| \le |V|/2$ has edge boundary at least $a|X|$. -/
def HasNonStrictEdgeExpansion {V : Type*} [Fintype V] (G : SimpleGraph V) (a q : ℝ) : Prop :=
  0 < a ∧ 0 ≤ q ∧ q < 1 / 2 ∧
  ∀ X : Finset V, q * (Fintype.card V : ℝ) ≤ (X.card : ℝ) →
    (X.card : ℝ) ≤ (Fintype.card V : ℝ) / 2 →
    a * (X.card : ℝ) ≤ ((G.edgeBoundarySet (X : Set V)).ncard : ℝ)

/-- Definitional expansion of `HasNonStrictEdgeExpansion`. -/
theorem hasNonStrictEdgeExpansion_def {V : Type*} [Fintype V] (G : SimpleGraph V) (a q : ℝ) :
    HasNonStrictEdgeExpansion G a q =
      (0 < a ∧ 0 ≤ q ∧ q < 1 / 2 ∧
      ∀ X : Finset V, q * (Fintype.card V : ℝ) ≤ (X.card : ℝ) →
        (X.card : ℝ) ≤ (Fintype.card V : ℝ) / 2 →
        a * (X.card : ℝ) ≤ ((G.edgeBoundarySet (X : Set V)).ncard : ℝ)) := rfl

/-- Characterization of `HasNonStrictEdgeExpansion`. -/
@[simp, grind =]
theorem hasNonStrictEdgeExpansion_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (a q : ℝ) :
    HasNonStrictEdgeExpansion G a q ↔
      0 < a ∧ 0 ≤ q ∧ q < 1 / 2 ∧
      ∀ X : Finset V, q * (Fintype.card V : ℝ) ≤ (X.card : ℝ) →
        (X.card : ℝ) ≤ (Fintype.card V : ℝ) / 2 →
        a * (X.card : ℝ) ≤ ((G.edgeBoundarySet (X : Set V)).ncard : ℝ) := Iff.rfl

/-- Non-strict edge-expansion implies strict-lower-bound edge-expansion. -/
theorem HasNonStrictEdgeExpansion.hasEdgeExpansion {V : Type*} [Fintype V] {G : SimpleGraph V}
    {a q : ℝ} (h : HasNonStrictEdgeExpansion G a q) : HasEdgeExpansion G a q :=
  ⟨h.1, h.2.1, h.2.2.1, fun X hlt hle ↦ h.2.2.2 X hlt.le hle⟩

/-- Parameter monotonicity for edge-expansion: decreasing $a$ (within $(0, \infty)$) and increasing
$q$ (within $[0, 1/2)$) preserves edge-expansion. -/
theorem HasEdgeExpansion.mono {V : Type*} [Fintype V] {G : SimpleGraph V} {a₁ a₂ q₁ q₂ : ℝ}
    (h : HasEdgeExpansion G a₂ q₁) (ha₀ : 0 < a₁) (ha : a₁ ≤ a₂) (hq : q₁ ≤ q₂)
    (hq₂ : q₂ < 1 / 2) :
    HasEdgeExpansion G a₁ q₂ := by
  refine ⟨ha₀, h.2.1.trans hq, hq₂, fun X hlt hle ↦ ?_⟩
  have hlt₁ : q₁ * (Fintype.card V : ℝ) < (X.card : ℝ) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg _)) hlt
  exact (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)).trans (h.2.2.2 X hlt₁ hle)

/-- Parameter monotonicity for non-strict edge-expansion. -/
theorem HasNonStrictEdgeExpansion.mono {V : Type*} [Fintype V] {G : SimpleGraph V}
    {a₁ a₂ q₁ q₂ : ℝ} (h : HasNonStrictEdgeExpansion G a₂ q₁) (ha₀ : 0 < a₁) (ha : a₁ ≤ a₂)
    (hq : q₁ ≤ q₂) (hq₂ : q₂ < 1 / 2) :
    HasNonStrictEdgeExpansion G a₁ q₂ := by
  refine ⟨ha₀, h.2.1.trans hq, hq₂, fun X hle₁ hle₂ ↦ ?_⟩
  have hle' : q₁ * (Fintype.card V : ℝ) ≤ (X.card : ℝ) :=
    (mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg _)).trans hle₁
  exact (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)).trans (h.2.2.2 X hle' hle₂)

end MainPredicates

/-! ### Expected boundary identity for uniform random seed sets -/

section SeedBoundaryExpectation

private lemma integral_card_inter_singleton_uniSubsetMeasure {V : Type*} [Countable V]
    [DecidableEq V] {L : Finset V} {k : ℕ} (hk : k ≤ L.card) {u : V} (hu : u ∈ L) :
    ∫ S, (if u ∈ S then (1 : ℝ) else 0) ∂uniSubsetMeasure L k =
      (k : ℝ) / (L.card : ℝ) := by
  have hfn : (fun S : Finset V ↦ if u ∈ S then (1 : ℝ) else 0) =
      fun S : Finset V ↦ ((S ∩ ({u} : Finset V)).card : ℝ) := by
    ext S
    by_cases h : u ∈ S <;> simp [h]
  rw [hfn, uniSubsetMeasure_def]
  have hmap := Finset.map_card_inter_uniformOn_powersetCard L ({u} : Finset V) k
  have hae : AEMeasurable (fun S : Finset V ↦ (S ∩ ({u} : Finset V)).card)
      (uniformOn (L.powersetCard k : Set (Finset V))) :=
    Finset.aemeasurable_uniformOn_finset _ _
  have hint_map : ∫ S, ((S ∩ ({u} : Finset V)).card : ℝ)
      ∂uniformOn (L.powersetCard k : Set (Finset V)) =
      ∫ x, (x : ℝ) ∂((uniformOn (L.powersetCard k : Set (Finset V))).map
        fun S ↦ (S ∩ ({u} : Finset V)).card) := by
    rw [integral_map hae (Measurable.of_discrete.aestronglyMeasurable)]
  have hLu : (L ∩ ({u} : Finset V)).card = 1 := by
    have : L ∩ ({u} : Finset V) = {u} := by ext x; simp [hu]
    simp [this]
  have hLpos : 1 ≤ L.card := Finset.one_le_card.mpr ⟨u, hu⟩
  have hint_hg : ∫ x : ℕ, (x : ℝ) ∂TauCeti.Probability.hypergeometricMeasure L.card 1 k =
      (k : ℝ) / (L.card : ℝ) := by
    have hmean := TauCeti.Probability.integral_id_map_cast_hypergeometricMeasure hLpos hk
    rw [integral_map (Measurable.of_discrete.aemeasurable) (by fun_prop)] at hmean
    simpa using hmean
  rw [hint_map, hmap, hLu, hint_hg]

private lemma integral_mem_pair_uniSubsetMeasure {V : Type*} [Countable V] [DecidableEq V]
    {L : Finset V} {k : ℕ} (hL : 2 ≤ L.card) (hk : k ≤ L.card) {u v : V} (hu : u ∈ L)
    (hv : v ∈ L) (huv : u ≠ v) :
    ∫ S, (if u ∈ S ∧ v ∈ S then (1 : ℝ) else 0) ∂uniSubsetMeasure L k =
      ((k : ℝ) * ((k : ℝ) - 1)) / ((L.card : ℝ) * ((L.card : ℝ) - 1)) := by
  have hfn : (fun S : Finset V ↦ if u ∈ S ∧ v ∈ S then (1 : ℝ) else 0) =
      fun S : Finset V ↦ (((S ∩ ({u, v} : Finset V)).card).descFactorial 2 : ℝ) / 2 := by
    ext S
    by_cases h1 : u ∈ S <;> by_cases h2 : v ∈ S
    · have hinter : S ∩ ({u, v} : Finset V) = {u, v} := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨by rcases hx with rfl | rfl <;> assumption, hx⟩⟩
      rw [hinter, Finset.card_pair huv]
      norm_num [h1, h2, Nat.descFactorial_succ]
    · have hinter : S ∩ ({u, v} : Finset V) = {u} := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        grind
      rw [hinter, Finset.card_singleton]
      norm_num [h1, h2, Nat.descFactorial_succ]
    · have hinter : S ∩ ({u, v} : Finset V) = {v} := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        grind
      rw [hinter, Finset.card_singleton]
      norm_num [h1, h2, Nat.descFactorial_succ]
    · have hinter : S ∩ ({u, v} : Finset V) = ∅ := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        grind
      rw [hinter, Finset.card_empty]
      norm_num [h1, h2]
  rw [hfn, integral_div, uniSubsetMeasure_def]
  have hmap := Finset.map_card_inter_uniformOn_powersetCard L ({u, v} : Finset V) k
  have hae : AEMeasurable (fun S : Finset V ↦ (S ∩ ({u, v} : Finset V)).card)
      (uniformOn (L.powersetCard k : Set (Finset V))) :=
    Finset.aemeasurable_uniformOn_finset _ _
  have hint_map : ∫ S, (((S ∩ ({u, v} : Finset V)).card).descFactorial 2 : ℝ)
      ∂uniformOn (L.powersetCard k : Set (Finset V)) =
      ∫ n, (n.descFactorial 2 : ℝ) ∂((uniformOn (L.powersetCard k : Set (Finset V))).map
        fun S ↦ (S ∩ ({u, v} : Finset V)).card) := by
    rw [integral_map hae (Measurable.of_discrete.aestronglyMeasurable)]
  have hLuv : (L ∩ ({u, v} : Finset V)).card = 2 := by
    have : L ∩ ({u, v} : Finset V) = {u, v} := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rcases h with rfl | rfl <;> assumption, h⟩⟩
    rw [this, Finset.card_pair huv]
  rw [hint_map, hmap, TauCeti.Probability.integral_descFactorial_hypergeometricMeasure
    (hLuv ▸ hL) hk 2, hLuv]
  have hcast_desc : ∀ n : ℕ, (n.descFactorial 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := fun n ↦ by
    cases n with
    | zero => simp
    | succ m =>
      rw [Nat.succ_descFactorial_succ, Nat.descFactorial_one, Nat.cast_mul, Nat.cast_succ]
      ring
  rw [hcast_desc k, hcast_desc L.card]
  norm_num [Nat.descFactorial_succ]
  ring

/-- Expected total degree $\mathbb{E}_{\mathbf{S}}[e(\mathbf{S}, V)] = k\,\overline{\deg}(L)$ for
$\mathbf{S} \sim \mathrm{Uni}(L, k)$. -/
theorem integral_interedgesCount_univ_uniSubsetMeasure {V : Type*} [Fintype V]
    (G : SimpleGraph V) {L : Finset V} {k : ℕ} (hk : k ≤ L.card) :
    ∫ S, (interedgesCount G S Finset.univ : ℝ) ∂uniSubsetMeasure L k =
      (k : ℝ) * avgDeg G L := by
  classical
  have hcongr : ∀ᵐ S ∂uniSubsetMeasure L k,
      (interedgesCount G S Finset.univ : ℝ) =
        ∑ u ∈ L, (if u ∈ S then (1 : ℝ) else 0) * ((G.neighborSet u).ncard : ℝ) := by
    rw [uniSubsetMeasure_def, ae_iff_of_countable]
    intro S hS
    have hSmem : S ∈ L.powersetCard k := by
      by_contra hnot
      have hzero : uniformOn (L.powersetCard k : Set (Finset V)) {S} = 0 := by
        rw [Finset.uniformOn_coe_finset_apply_singleton, ite_eq_right]
        exact fun hmem ↦ False.elim (hnot hmem)
      exact hS hzero
    have hSL : S ⊆ L := (Finset.mem_powersetCard.mp hSmem).1
    rw [interedgesCount_univ_right G S, Nat.cast_sum]
    simp_rw [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
    refine Finset.sum_congr (Finset.ext fun u ↦ ?_) fun _ _ ↦ rfl
    simp only [Finset.mem_filter]
    exact ⟨fun hu ↦ ⟨hSL hu, hu⟩, fun h ↦ h.2⟩
  rw [integral_congr_ae hcongr,
    integral_finsetSum L fun _ _ ↦ integrable_uniSubsetMeasure L k _]
  have hsum : ∑ u ∈ L, ∫ S, (if u ∈ S then (1 : ℝ) else 0) * ((G.neighborSet u).ncard : ℝ)
      ∂uniSubsetMeasure L k =
      ∑ u ∈ L, ((k : ℝ) / (L.card : ℝ)) * ((G.neighborSet u).ncard : ℝ) := by
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [integral_mul_const, integral_card_inter_singleton_uniSubsetMeasure hk hu]
  rw [hsum, ← Finset.mul_sum, avgDeg_def G]
  ring

/-- Expected internal interedge count
$\mathbb{E}_{\mathbf{S}}[e(\mathbf{S}, \mathbf{S})] =
k \frac{k - 1}{|L| - 1} \frac{e(L, L)}{|L|}$ for $\mathbf{S} \sim \mathrm{Uni}(L, k)$. -/
theorem integral_interedgesCount_self_uniSubsetMeasure {V : Type*} [Countable V]
    (G : SimpleGraph V) {L : Finset V} {k : ℕ} (hL : 2 ≤ L.card) (hk : k ≤ L.card) :
    ∫ S, (interedgesCount G S S : ℝ) ∂uniSubsetMeasure L k =
      (k : ℝ) * (((k : ℝ) - 1) / ((L.card : ℝ) - 1)) *
        ((interedgesCount G L L : ℝ) / (L.card : ℝ)) := by
  classical
  have hcongr : ∀ᵐ S ∂uniSubsetMeasure L k,
      (interedgesCount G S S : ℝ) =
        ∑ p ∈ G.interedges L L, if p.1 ∈ S ∧ p.2 ∈ S then (1 : ℝ) else 0 := by
    rw [uniSubsetMeasure_def, ae_iff_of_countable]
    intro S hS
    have hSmem : S ∈ L.powersetCard k := by
      by_contra hnot
      have hzero : uniformOn (L.powersetCard k : Set (Finset V)) {S} = 0 := by
        rw [Finset.uniformOn_coe_finset_apply_singleton, ite_eq_right]
        exact fun hmem ↦ False.elim (hnot hmem)
      exact hS hzero
    have hSL : S ⊆ L := (Finset.mem_powersetCard.mp hSmem).1
    have hfilt : G.interedges S S = (G.interedges L L).filter fun p ↦ p.1 ∈ S ∧ p.2 ∈ S := by
      ext p
      simp only [Finset.mem_filter, SimpleGraph.mem_interedges_iff]
      exact ⟨fun ⟨h1, h2, ha⟩ ↦ ⟨⟨hSL h1, hSL h2, ha⟩, h1, h2⟩,
        fun ⟨⟨_, _, ha⟩, h1, h2⟩ ↦ ⟨h1, h2, ha⟩⟩
    rw [interedgesCount_eq_card_interedges G, hfilt, Finset.card_filter, Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [integral_congr_ae hcongr,
    integral_finsetSum _ fun _ _ ↦ integrable_uniSubsetMeasure L k _]
  have hsum : ∑ p ∈ G.interedges L L,
      ∫ S, (if p.1 ∈ S ∧ p.2 ∈ S then (1 : ℝ) else 0) ∂uniSubsetMeasure L k =
      ∑ _p ∈ G.interedges L L,
        ((k : ℝ) * ((k : ℝ) - 1)) / ((L.card : ℝ) * ((L.card : ℝ) - 1)) := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    obtain ⟨hu, hv, hadj⟩ := (G.mem_interedges_iff).mp hp
    exact integral_mem_pair_uniSubsetMeasure hL hk hu hv hadj.ne
  rw [hsum, Finset.sum_const, nsmul_eq_mul, ← interedgesCount_eq_card_interedges G L L]
  have hL0 : (L.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hLm1 : (L.card : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (L.card : ℝ) := by exact_mod_cast hL
    linarith
  field_simp [hL0, hLm1]

/-- Expected seed-boundary count (`l:V_minus_S`):
$\mathbb{E}_{\mathbf{S}}[e(\mathbf{S}, \mathbf{S}^c)] =
k\big(\overline{\deg}(L) - \frac{k - 1}{|L| - 1}\frac{e(L, L)}{|L|}\big)$. -/
theorem integral_interedgesCount_compl_uniSubsetMeasure {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {L : Finset V} {k : ℕ} (hL : 2 ≤ L.card) (hk : k ≤ L.card) :
    ∫ S, (interedgesCount G S Sᶜ : ℝ) ∂uniSubsetMeasure L k =
      (k : ℝ) * (avgDeg G L -
        (((k : ℝ) - 1) / ((L.card : ℝ) - 1)) *
          ((interedgesCount G L L : ℝ) / (L.card : ℝ))) := by
  have hsplit : (fun S : Finset V ↦ (interedgesCount G S Sᶜ : ℝ)) =
      fun S ↦ (interedgesCount G S Finset.univ : ℝ) - (interedgesCount G S S : ℝ) := by
    ext S
    have hle : interedgesCount G S S ≤ interedgesCount G S Finset.univ :=
      interedgesCount_mono G Finset.Subset.rfl (Finset.subset_univ S)
    have hsdiff := interedgesCount_sdiff_eq_sub G S (Finset.subset_univ S)
    rw [← Finset.compl_eq_univ_sdiff] at hsdiff
    rw [hsdiff, Nat.cast_sub hle]
  rw [hsplit, integral_sub (integrable_uniSubsetMeasure L k _)
    (integrable_uniSubsetMeasure L k _),
    integral_interedgesCount_univ_uniSubsetMeasure G hk,
    integral_interedgesCount_self_uniSubsetMeasure G hL hk]
  ring

/-- Variant of `integral_interedgesCount_compl_uniSubsetMeasure` using `Finset.univ \ S`. -/
theorem integral_interedgesCount_univ_sdiff_uniSubsetMeasure {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) {L : Finset V} {k : ℕ} (hL : 2 ≤ L.card)
    (hk : k ≤ L.card) :
    ∫ S, (interedgesCount G S (Finset.univ \ S) : ℝ) ∂uniSubsetMeasure L k =
      (k : ℝ) * (avgDeg G L -
        (((k : ℝ) - 1) / ((L.card : ℝ) - 1)) *
          ((interedgesCount G L L : ℝ) / (L.card : ℝ))) := by
  simp_rw [← Finset.compl_eq_univ_sdiff]
  exact integral_interedgesCount_compl_uniSubsetMeasure G hL hk

/-- Edge-boundary formulation of `integral_interedgesCount_compl_uniSubsetMeasure` without
`DecidableEq V`. -/
theorem integral_ncard_edgeBoundarySet_uniSubsetMeasure {V : Type*} [Finite V]
    (G : SimpleGraph V) {L : Finset V} {k : ℕ} (hL : 2 ≤ L.card) (hk : k ≤ L.card) :
    ∫ S, ((G.edgeBoundarySet (S : Set V)).ncard : ℝ) ∂uniSubsetMeasure L k =
      (k : ℝ) * (avgDeg G L -
        (((k : ℝ) - 1) / ((L.card : ℝ) - 1)) *
          ((interedgesCount G L L : ℝ) / (L.card : ℝ))) := by
  classical
  let _ := Fintype.ofFinite V
  simp_rw [← interedgesCount_compl_eq_ncard_edgeBoundarySet G]
  exact integral_interedgesCount_compl_uniSubsetMeasure G hL hk

/-- Non-strict error-term estimate $\frac{k - 1}{m - 1}\frac{e(L, L)}{m} \le
\frac{k}{m}\overline{\deg}(L)$ for $2 \le m = |L|$ and $k \le m$. -/
theorem interedgesCount_self_coeff_le_avgDeg {V : Type*} [Finite V] (G : SimpleGraph V)
    {L : Finset V} {k : ℕ} (hL : 2 ≤ L.card) (hk : k ≤ L.card) :
    (((k : ℝ) - 1) / ((L.card : ℝ) - 1)) * ((interedgesCount G L L : ℝ) / (L.card : ℝ)) ≤
      ((k : ℝ) / (L.card : ℝ)) * avgDeg G L := by
  have hm1_pos : (0 : ℝ) < (L.card : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (L.card : ℝ) := by exact_mod_cast hL
    linarith
  have hm_pos : (0 : ℝ) < (L.card : ℝ) := by linarith
  have hk_le : (k : ℝ) ≤ (L.card : ℝ) := by exact_mod_cast hk
  have hcoeff : ((k : ℝ) - 1) / ((L.card : ℝ) - 1) ≤ (k : ℝ) / (L.card : ℝ) := by
    rw [div_le_div_iff₀ hm1_pos hm_pos]
    nlinarith
  have heLL : (interedgesCount G L L : ℝ) / (L.card : ℝ) ≤ avgDeg G L := by
    rw [div_le_iff₀ hm_pos, mul_comm]
    exact interedgesCount_self_le_card_mul_avgDeg G L
  have heLL_nonneg : 0 ≤ (interedgesCount G L L : ℝ) / (L.card : ℝ) := by positivity
  have hk_div_nonneg : 0 ≤ (k : ℝ) / (L.card : ℝ) := by positivity
  calc
    (((k : ℝ) - 1) / ((L.card : ℝ) - 1)) * ((interedgesCount G L L : ℝ) / (L.card : ℝ))
        ≤ ((k : ℝ) / (L.card : ℝ)) * ((interedgesCount G L L : ℝ) / (L.card : ℝ)) :=
      mul_le_mul_of_nonneg_right hcoeff heLL_nonneg
    _ ≤ ((k : ℝ) / (L.card : ℝ)) * avgDeg G L :=
      mul_le_mul_of_nonneg_left heLL hk_div_nonneg

/-- Strict error-term estimate $\frac{k - 1}{m - 1}\frac{e(L, L)}{m} <
\frac{k}{m}\overline{\deg}(L)$ when $2 \le m = |L|$, $1 \le k < m$, and $0 < \overline{\deg}(L)$. -/
theorem interedgesCount_self_coeff_lt_avgDeg {V : Type*} [Finite V] (G : SimpleGraph V)
    {L : Finset V} {k : ℕ} (hL : 2 ≤ L.card) (hk1 : 1 ≤ k) (hk : k < L.card)
    (hdeg : 0 < avgDeg G L) :
    (((k : ℝ) - 1) / ((L.card : ℝ) - 1)) * ((interedgesCount G L L : ℝ) / (L.card : ℝ)) <
      ((k : ℝ) / (L.card : ℝ)) * avgDeg G L := by
  have hm1_pos : (0 : ℝ) < (L.card : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (L.card : ℝ) := by exact_mod_cast hL
    linarith
  have hm_pos : (0 : ℝ) < (L.card : ℝ) := by linarith
  have hk_lt : (k : ℝ) < (L.card : ℝ) := by exact_mod_cast hk
  have hk1_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hcoeff_lt : ((k : ℝ) - 1) / ((L.card : ℝ) - 1) < (k : ℝ) / (L.card : ℝ) := by
    rw [div_lt_div_iff₀ hm1_pos hm_pos]
    nlinarith
  have hcoeff_nonneg : 0 ≤ ((k : ℝ) - 1) / ((L.card : ℝ) - 1) :=
    div_nonneg (sub_nonneg.mpr hk1_ge) hm1_pos.le
  have heLL : (interedgesCount G L L : ℝ) / (L.card : ℝ) ≤ avgDeg G L := by
    rw [div_le_iff₀ hm_pos, mul_comm]
    exact interedgesCount_self_le_card_mul_avgDeg G L
  calc
    (((k : ℝ) - 1) / ((L.card : ℝ) - 1)) * ((interedgesCount G L L : ℝ) / (L.card : ℝ))
        ≤ (((k : ℝ) - 1) / ((L.card : ℝ) - 1)) * avgDeg G L :=
      mul_le_mul_of_nonneg_left heLL hcoeff_nonneg
    _ < ((k : ℝ) / (L.card : ℝ)) * avgDeg G L :=
      mul_lt_mul_of_pos_right hcoeff_lt hdeg

end SeedBoundaryExpectation

end Papers.arxiv_2304_11971
