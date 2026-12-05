module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Rotenberg, Wasim Huleihel, Ofer
   Shayevitz, "Planted Bipartite Graph Detection", arXiv:2302.03658,
   https://arxiv.org/abs/2302.03658, DOI: https://doi.org/10.1109/tit.2024.3382228. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.MaxAverageDegree
public import PaperLib.Statistics.LowDegree.Conjecture
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs

import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Foundations for Planted Bipartite Subgraph Detection

This module develops the mathematical definitions and foundational theorems for the planted
bipartite subgraph detection problem $\mathsf{PDBS}(n, k_{\mathrm{R}}, k_{\mathrm{L}}, p, q)$
(`arXiv:2302.03658`, IEEE Trans. Inf. Theory 2024, Rotenberg, Huleihel, and Shayevitz; all
declarations inside `namespace Papers.arxiv_2302_03658`):

1. **Maximal subgraph density and planted bicliques**:
   `maxSubgraphDensity` ($\frac{1}{2}\mathrm{mad}(G)$), equivalence with the
   arbitrary-nonempty-subgraph formulation $\max_{\emptyset \neq H \subseteq G} |E(H)| / |V(H)|$
   (`maxSubgraphDensity_le_iff_forall_subgraph`), `plantedBipartiteGraph`,
   and exact density formulas `maxSubgraphDensity_plantedBipartiteGraph` and
   `maxSubgraphDensity_completeBipartiteGraph` equal to
   $k_{\mathrm{R}} k_{\mathrm{L}} / (k_{\mathrm{R}} + k_{\mathrm{L}})$.
2. **Planted bipartite random graph law $\mathcal{G}(V, k_{\mathrm{R}}, k_{\mathrm{L}}, p, q)$**:
   configuration finset `bipartiteConfigs` of size
   $\binom{|V|}{k_{\mathrm{R}}}\binom{|V|-k_{\mathrm{R}}}{k_{\mathrm{L}}}$, planted edge-probability
   assignment `plantedBipartiteEdgeProb`, conditional law
   `fixedPlantedBipartiteMeasure`, and uniform mixture
   `plantedBipartiteMeasure`, together with null reduction (`p = q`), part-swap
   symmetry, vertex-permutation invariance, and $\delta$-edge resampling stability.
3. **Hypothesis testing risk, Neyman–Pearson optimality, and second-moment lower bound**:
   `testRisk`, `randTestRisk`, `paperTvDist`
   ($\frac{1}{2}$ of Mathlib's `tvDist`), `optimalTestRisk`, Hahn-decomposition
   and finite-sum formulas (`MeasureTheory.tvDist_eq_sum_abs`), optimality of
   `neymanPearsonTest`, and the Cauchy–Schwarz lower bound
   `one_sub_half_sqrt_probNormSq_sub_one_le_optimalTestRisk` and strict threshold
   `half_lt_optimalTestRisk_of_probNormSq_lt_two` (alongside the imported
   positivity witness `SimpleGraph.binomialRandomMeasure_real_singleton_pos`).
4. **Bernoulli $\chi^2$-divergence, $\gamma_n$, and asymptotic dominance predicates**:
   `bernoulliChiSq` and its second-moment identity, `plantedGamma`
   ($\gamma_n(x, y) = \log(1 + \frac{n}{xy}\frac{\log 2}{2})$), polynomial dominance
   `IsPolyLess`, literal log-`liminf` comparison `IsLiminfLogLt`, and
   subpolynomial sequences `IsSubpolySeq`.

## Main declarations

- `maxSubgraphDensity`, `maxSubgraphDensity_def`,
  `maxSubgraphDensity_nonneg`, `maxSubgraphDensity_bot`,
  `maxSubgraphDensity_eq_of_iso`,
  `maxSubgraphDensity_le_iff_forall_subgraph`,
  `card_edgeFinset_le_maxSubgraphDensity_mul_card`,
  `card_edgeFinset_induce_le_maxSubgraphDensity_mul_card`,
  `card_edgeFinset_le_maxSubgraphDensity_mul_card_of_le_induce`.
- `plantedBipartiteGraph`, `plantedBipartiteGraph_adj`,
  `plantedBipartiteGraph_comm`,
  `card_edgeFinset_induce_plantedBipartiteGraph`,
  `card_edgeFinset_plantedBipartiteGraph`,
  `maxSubgraphDensity_plantedBipartiteGraph`,
  `maxSubgraphDensity_completeBipartiteGraph`.
- `bipartiteConfigs`, `bipartiteConfigs_def`,
  `mem_bipartiteConfigs_iff`, `card_bipartiteConfigs`,
  `bipartiteConfigs_nonempty_iff`, `card_bipartiteConfigs_pos_iff`,
  `plantedBipartiteEdgeProb`, `plantedBipartiteEdgeProb_def`,
  `plantedBipartiteEdgeProb_of_mem`, `plantedBipartiteEdgeProb_of_notMem`,
  `plantedBipartiteEdgeProb_self`, `plantedBipartiteEdgeProb_comm`,
  `fixedPlantedBipartiteMeasure`, `fixedPlantedBipartiteMeasure_def`,
  `fixedPlantedBipartiteMeasure_real_singleton`,
  `fixedPlantedBipartiteMeasure_comm`,
  `fixedPlantedBipartiteMeasure_self`,
  `plantedBipartiteMeasure`, `plantedBipartiteMeasure_def`,
  `isProbabilityMeasure_plantedBipartiteMeasure`,
  `plantedBipartiteMeasure_real_singleton`,
  `integral_plantedBipartiteMeasure`,
  `plantedBipartiteMeasure_self_eq_binomialRandomMeasure`,
  `plantedBipartiteMeasure_comm`,
  `isVertexPermInvariant_plantedBipartiteMeasure`,
  `edgeResampleMeasure_plantedBipartiteMeasure`.
- `testRisk`, `testRisk_def`,
  `randTestRisk`, `randTestRisk_def`,
  `paperTvDist`, `paperTvDist_def`,
  `optimalTestRisk`, `optimalTestRisk_def`,
  `tvDist_eq_sum_abs`, `paperTvDist_eq_half_sum_abs`,
  `optimalTestRisk_eq_sum_min`, `optimalTestRisk_le_testRisk`,
  `optimalTestRisk_le_randTestRisk`, `neymanPearsonTest`,
  `neymanPearsonTest_def`, `testRisk_neymanPearsonTest`,
  `optimalTestRisk_eq_ciInf`, `one_le_probNormSq_likelihoodRatio`,
  `paperTvDist_le_half_sqrt_probNormSq_sub_one`,
  `one_sub_half_sqrt_probNormSq_sub_one_le_optimalTestRisk`,
  `half_lt_optimalTestRisk_of_probNormSq_lt_two`.
- `bernoulliChiSq`, `bernoulliChiSq_def`,
  `bernoulliChiSq_nonneg`, `bernoulliChiSq_self`,
  `bernoulliChiSq_pos_iff`,
  `bernoulli_second_moment_eq_one_add_chiSq`,
  `plantedGamma`, `plantedGamma_def`,
  `plantedGamma_nonneg`, `plantedGamma_pos`,
  `plantedGamma_comm`,
  `IsPolyLess`, `isPolyLess_def`, `isPolyLess_iff`,
  `IsLiminfLogLt`, `isLiminfLogLt_def`, `isLiminfLogLt_iff`,
  `IsPolyLess.isLiminfLogLt`,
  `IsSubpolySeq`, `isSubpolySeq_def`, `isSubpolySeq_iff`,
  `isSubpolySeq_const`, `isSubpolySeq_log`,
  `IsSubpolySeq.add`, `IsSubpolySeq.mul`,
  `IsPolyLess.mul_isSubpolySeq`.

## Source correspondence

`main.tex`:
- Definition 1 and eqs. (1)–(2) (lines 150–159): `maxSubgraphDensity`,
  `maxSubgraphDensity_le_iff_forall_subgraph`, `plantedBipartiteGraph`,
  `maxSubgraphDensity_plantedBipartiteGraph`,
  `maxSubgraphDensity_completeBipartiteGraph`.
- Section 2, Problem 1 and eq. (3) (lines 319–331): `bipartiteConfigs`,
  `plantedBipartiteEdgeProb`, `fixedPlantedBipartiteMeasure`,
  `plantedBipartiteMeasure`, `testRisk`,
  `randTestRisk`, `paperTvDist`, `optimalTestRisk`.
- Section 2 notation paragraph and Section 3 eq. (4) (lines 315–317, 351–354):
  `bernoulliChiSq`, `plantedGamma`, `IsPolyLess`,
  `IsLiminfLogLt`, `IsSubpolySeq`.
- Section 4.1 Neyman–Pearson test and Cauchy–Schwarz risk bound (lines 890–903):
  `neymanPearsonTest`, `testRisk_neymanPearsonTest`,
  `optimalTestRisk_eq_ciInf`,
  `paperTvDist_le_half_sqrt_probNormSq_sub_one`,
  `one_sub_half_sqrt_probNormSq_sub_one_le_optimalTestRisk`,
  `half_lt_optimalTestRisk_of_probNormSq_lt_two`.

## Formalization Notes

- **Asymptotic notation `a_n ≪ b_n`** (`main.tex` line 317): `main.tex` defines `a_n ≪ b_n` via
  $\liminf \log a_n / \log n < \liminf \log b_n / \log n$ (`IsLiminfLogLt`), which does not control
  subsequence spikes (`counterexample_liminfLogLt_dense` in `ComputationalLowerBounds.lean`); in
  `IsPolyLess` we formalize the uniform polynomial dominance $a_n = O(n^{-\varepsilon} b_n)$ used
  in the paper's proofs (`main.tex` lines 1244, 1250, 1408), while also exposing `IsLiminfLogLt`
  and proving `IsPolyLess.isLiminfLogLt` under positivity and boundedness.
-/

public section

namespace Papers.arxiv_2302_03658

open scoped Finset BigOperators

/-! ### 1. Maximal Subgraph Density and Planted Bicliques -/

section MaxSubgraphDensitySection

open SimpleGraph

section MaxSubgraphDensity

variable {V W : Type*}

/-- The *maximal subgraph density* $m(G) := \max_{\emptyset \neq H \subseteq G} |E(H)| / |V(H)|$
of a finite simple graph `G`, realized as `(1 / 2) * G.maxAverageDegree`. -/
noncomputable def maxSubgraphDensity [Fintype V] (G : SimpleGraph V) : ℝ :=
  (1 / 2 : ℝ) * G.maxAverageDegree

/-- Definitional expansion of `maxSubgraphDensity`. -/
theorem maxSubgraphDensity_def [Fintype V] (G : SimpleGraph V) :
    maxSubgraphDensity G = (1 / 2 : ℝ) * G.maxAverageDegree := by rfl

/-- The maximal subgraph density of any finite simple graph is nonnegative. -/
theorem maxSubgraphDensity_nonneg [Fintype V] (G : SimpleGraph V) : 0 ≤ maxSubgraphDensity G := by
  rw [maxSubgraphDensity_def]
  exact mul_nonneg (by norm_num) G.maxAverageDegree_nonneg

/-- The edgeless graph `⊥` has maximal subgraph density `0`. -/
@[simp, grind =]
theorem maxSubgraphDensity_bot [Fintype V] : maxSubgraphDensity (⊥ : SimpleGraph V) = 0 := by
  simp [maxSubgraphDensity_def]

/-- Graph isomorphisms preserve `maxSubgraphDensity`. -/
theorem maxSubgraphDensity_eq_of_iso [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : maxSubgraphDensity G = maxSubgraphDensity H := by
  simp [maxSubgraphDensity_def, e.maxAverageDegree_eq]

/-- Characterization via nonempty subgraphs: for `0 ≤ M`, `maxSubgraphDensity G ≤ M` holds iff
every nonempty subgraph `H ≤ G.induce (S : Set V)` satisfies `|E(H)| / |V(H)| ≤ M`. -/
theorem maxSubgraphDensity_le_iff_forall_subgraph [Fintype V] (G : SimpleGraph V) {M : ℝ}
    (hM : 0 ≤ M) :
    maxSubgraphDensity G ≤ M ↔
      ∀ (S : Finset V), S.Nonempty →
        ∀ (H : SimpleGraph (S : Set V)) [DecidableRel H.Adj],
          H ≤ G.induce (S : Set V) → (#H.edgeFinset : ℝ) / (#S : ℝ) ≤ M := by
  rw [maxSubgraphDensity_def]
  have hhalf : (1 / 2 : ℝ) * G.maxAverageDegree ≤ M ↔ G.maxAverageDegree ≤ 2 * M := by
    constructor <;> intro h <;> linarith
  rw [hhalf, G.maxAverageDegree_le_iff_forall_subgraph (by linarith)]
  refine forall₂_congr fun S _ ↦ forall₂_congr fun H _ ↦ imp_congr_right fun _ ↦ ?_
  have hcard : Fintype.card (S : Set V) = #S := by simp
  rw [H.averageDegree_def, hcard, mul_div_assoc]
  constructor <;> intro h <;> linarith

/-- Global edge-count bound: `#G.edgeFinset ≤ maxSubgraphDensity G * |V|`. -/
theorem card_edgeFinset_le_maxSubgraphDensity_mul_card [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (#G.edgeFinset : ℝ) ≤ maxSubgraphDensity G * (Fintype.card V : ℝ) := by
  rw [maxSubgraphDensity_def]
  linarith [G.two_mul_card_edgeFinset_le_maxAverageDegree_mul_card]

/-- Induced-subgraph edge-count bound: `#(G.induce (S : Set V)).edgeFinset ≤ m(G) * |S|`. -/
theorem card_edgeFinset_induce_le_maxSubgraphDensity_mul_card [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) :
    (#(G.induce (S : Set V)).edgeFinset : ℝ) ≤ maxSubgraphDensity G * (#S : ℝ) := by
  rw [maxSubgraphDensity_def]
  linarith [G.two_mul_card_edgeFinset_induce_le_maxAverageDegree_mul_card S]

/-- General subgraph edge-count bound: for any `H ≤ G.induce (S : Set V)`,
`#H.edgeFinset ≤ maxSubgraphDensity G * |S|`. -/
theorem card_edgeFinset_le_maxSubgraphDensity_mul_card_of_le_induce [Fintype V] (G : SimpleGraph V)
    {S : Finset V} {H : SimpleGraph (S : Set V)} [DecidableRel H.Adj]
    (hHG : H ≤ G.induce (S : Set V)) :
    (#H.edgeFinset : ℝ) ≤ maxSubgraphDensity G * (#S : ℝ) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · have hEmpty : IsEmpty ((∅ : Finset V) : Set V) := by simp
    have hE : H.edgeFinset = ∅ := by
      ext e
      induction e using Sym2.ind with | _ u _ => exact isEmptyElim u
    simp [hE]
  · have hAvg := G.averageDegree_le_maxAverageDegree_of_le_induce hS hHG
    have hcard : Fintype.card (S : Set V) = #S := by simp
    rw [H.averageDegree_def, hcard] at hAvg
    have hSpos : (0 : ℝ) < (#S : ℝ) := Nat.cast_pos.mpr hS.card_pos
    rw [div_le_iff₀ hSpos] at hAvg
    rw [maxSubgraphDensity_def]
    linarith

end MaxSubgraphDensity

section PlantedBiclique

variable {V : Type*}

/-- The complete bipartite graph on vertex subsets `R, L : Finset V` inside `V`: two distinct
vertices are adjacent iff one lies in `R` and the other lies in `L`. -/
def plantedBipartiteGraph (R L : Finset V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ((u ∈ R ∧ v ∈ L) ∨ (u ∈ L ∧ v ∈ R))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm,
    h.2.elim (fun ⟨hu, hv⟩ ↦ Or.inr ⟨hv, hu⟩) (fun ⟨hu, hv⟩ ↦ Or.inl ⟨hv, hu⟩)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidability of adjacency in `plantedBipartiteGraph`. -/
instance instDecidableRelAdjPlantedBipartiteGraph [DecidableEq V] (R L : Finset V) :
    DecidableRel (plantedBipartiteGraph R L).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ ((u ∈ R ∧ v ∈ L) ∨ (u ∈ L ∧ v ∈ R))))

/-- Adjacency characterization for `plantedBipartiteGraph`. -/
@[simp, grind =]
theorem plantedBipartiteGraph_adj (R L : Finset V) (u v : V) :
    (plantedBipartiteGraph R L).Adj u v ↔ u ≠ v ∧ ((u ∈ R ∧ v ∈ L) ∨ (u ∈ L ∧ v ∈ R)) := by
  exact Iff.rfl

/-- Symmetry in the two vertex parts of `plantedBipartiteGraph`. -/
theorem plantedBipartiteGraph_comm (R L : Finset V) :
    plantedBipartiteGraph R L = plantedBipartiteGraph L R := by
  ext u v
  simp only [plantedBipartiteGraph_adj, or_comm]

/-- Edge count of the induced subgraph `(plantedBipartiteGraph R L).induce (S : Set V)` when
`R` and `L` are disjoint: `#(S ∩ R) * #(S ∩ L)`. -/
theorem card_edgeFinset_induce_plantedBipartiteGraph [DecidableEq V] {R L : Finset V}
    (hDisj : Disjoint R L) (S : Finset V) :
    #((plantedBipartiteGraph R L).induce (S : Set V)).edgeFinset = #(S ∩ R) * #(S ∩ L) := by
  classical
  symm
  rw [← Finset.card_product]
  refine Finset.card_bij
    (fun uv huv ↦
      s(⟨uv.1, (Finset.mem_inter.mp (Finset.mem_product.mp huv).1).1⟩,
        ⟨uv.2, (Finset.mem_inter.mp (Finset.mem_product.mp huv).2).1⟩))
    ?_ ?_ ?_
  · intro uv huv
    rcases Finset.mem_product.mp huv with ⟨hu, hv⟩
    have huR : uv.1 ∈ R := (Finset.mem_inter.mp hu).2
    have hvL : uv.2 ∈ L := (Finset.mem_inter.mp hv).2
    have hne : uv.1 ≠ uv.2 := fun hEq ↦ Finset.disjoint_left.mp hDisj huR (hEq ▸ hvL)
    rw [mem_edgeFinset, mem_edgeSet, induce_adj, plantedBipartiteGraph_adj]
    exact ⟨hne, Or.inl ⟨huR, hvL⟩⟩
  · intro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ hEq
    rcases Finset.mem_product.mp h₁ with ⟨hu₁, hv₁⟩
    rcases Finset.mem_product.mp h₂ with ⟨hu₂, hv₂⟩
    rcases Sym2.eq_iff.mp hEq with ⟨hL, hR⟩ | ⟨hL, hR⟩
    · exact Prod.ext (congrArg Subtype.val hL) (congrArg Subtype.val hR)
    · exfalso
      have hu1R : u₁ ∈ R := (Finset.mem_inter.mp hu₁).2
      have hv2L : v₂ ∈ L := (Finset.mem_inter.mp hv₂).2
      have hSub : u₁ = v₂ := congrArg Subtype.val hL
      exact Finset.disjoint_left.mp hDisj hu1R (hSub ▸ hv2L)
  · intro e he
    induction e using Sym2.ind with | _ a b =>
    rw [mem_edgeFinset, mem_edgeSet, induce_adj, plantedBipartiteGraph_adj] at he
    rcases he with ⟨_, ⟨haR, hbL⟩ | ⟨haL, hbR⟩⟩
    · refine ⟨(a.1, b.1), Finset.mem_product.mpr
        ⟨Finset.mem_inter.mpr ⟨a.2, haR⟩, Finset.mem_inter.mpr ⟨b.2, hbL⟩⟩, rfl⟩
    · refine ⟨(b.1, a.1), Finset.mem_product.mpr
        ⟨Finset.mem_inter.mpr ⟨b.2, hbR⟩, Finset.mem_inter.mpr ⟨a.2, haL⟩⟩, ?_⟩
      exact Sym2.eq_swap

/-- Exact edge count of `plantedBipartiteGraph R L` when `Disjoint R L`: `R.card * L.card`. -/
theorem card_edgeFinset_plantedBipartiteGraph [Fintype V] [DecidableEq V] {R L : Finset V}
    (hDisj : Disjoint R L) :
    #(plantedBipartiteGraph R L).edgeFinset = R.card * L.card := by
  have hiso : (plantedBipartiteGraph R L).induce ((Finset.univ : Finset V) : Set V) ≃g
      plantedBipartiteGraph R L := by
    rw [Finset.coe_univ]
    exact (plantedBipartiteGraph R L).induceUnivIso
  rw [← hiso.card_edgeFinset_eq, card_edgeFinset_induce_plantedBipartiteGraph hDisj Finset.univ,
    Finset.univ_inter, Finset.univ_inter]

/-- Exact maximal subgraph density formula for a planted biclique `plantedBipartiteGraph R L`
on disjoint parts with `1 ≤ R.card + L.card`:
`m(K_{R,L}) = (R.card * L.card) / (R.card + L.card)`. -/
theorem maxSubgraphDensity_plantedBipartiteGraph [Fintype V] {R L : Finset V}
    (hDisj : Disjoint R L) (hPos : 1 ≤ R.card + L.card) :
    maxSubgraphDensity (plantedBipartiteGraph R L) =
      (R.card * L.card : ℝ) / (R.card + L.card : ℝ) := by
  classical
  set G := plantedBipartiteGraph R L
  set M : ℝ := (R.card * L.card : ℝ) / (R.card + L.card : ℝ)
  have hdenPos : (0 : ℝ) < (R.card : ℝ) + (L.card : ℝ) := by exact_mod_cast hPos
  have hMnonneg : 0 ≤ M := by positivity
  refine le_antisymm ?_ ?_
  · rw [maxSubgraphDensity_def]
    have h2M : G.maxAverageDegree ≤ 2 * M := by
      rw [G.maxAverageDegree_le_iff (by positivity)]
      intro S hS
      rw [G.inducedAverageDegree_eq_two_mul_card_edgeFinset_div,
        card_edgeFinset_induce_plantedBipartiteGraph hDisj S,
        div_le_iff₀ (Nat.cast_pos.mpr hS.card_pos)]
      have hDisjS : Disjoint (S ∩ R) (S ∩ L) :=
        Finset.disjoint_left.mpr fun x hx1 hx2 ↦
          Finset.disjoint_left.mp hDisj (Finset.mem_inter.mp hx1).2 (Finset.mem_inter.mp hx2).2
      have hSubS : (S ∩ R) ∪ (S ∩ L) ⊆ S :=
        Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
      have hSumLe : #(S ∩ R) + #(S ∩ L) ≤ #S := by
        rw [← Finset.card_union_of_disjoint hDisjS]
        exact Finset.card_le_card hSubS
      have haLe : #(S ∩ R) ≤ R.card := Finset.card_le_card Finset.inter_subset_right
      have hbLe : #(S ∩ L) ≤ L.card := Finset.card_le_card Finset.inter_subset_right
      set a : ℝ := (#(S ∩ R) : ℝ)
      set b : ℝ := (#(S ∩ L) : ℝ)
      set r : ℝ := (R.card : ℝ)
      set l : ℝ := (L.card : ℝ)
      set s : ℝ := (#S : ℝ)
      have ha0 : 0 ≤ a := Nat.cast_nonneg _
      have hb0 : 0 ≤ b := Nat.cast_nonneg _
      have hr0 : 0 ≤ r := Nat.cast_nonneg _
      have hl0 : 0 ≤ l := Nat.cast_nonneg _
      have ha_r : a ≤ r := Nat.cast_le.mpr haLe
      have hb_l : b ≤ l := Nat.cast_le.mpr hbLe
      have hab_s : a + b ≤ s := by
        simpa only [a, b, s, ← Nat.cast_add] using (Nat.cast_le (α := ℝ)).mpr hSumLe
      have hAlg : a * b * (r + l) ≤ r * l * s := by
        have h1 : a * b * (r + l) ≤ r * l * (a + b) := by
          have hDiff : 0 ≤ r * a * (l - b) + l * b * (r - a) :=
            add_nonneg (mul_nonneg (mul_nonneg hr0 ha0) (sub_nonneg.mpr hb_l))
              (mul_nonneg (mul_nonneg hl0 hb0) (sub_nonneg.mpr ha_r))
          linarith
        have h2 : r * l * (a + b) ≤ r * l * s :=
          mul_le_mul_of_nonneg_left hab_s (mul_nonneg hr0 hl0)
        exact h1.trans h2
      have hTarget : 2 * (a * b) ≤ 2 * M * s := by
        change 2 * (a * b) ≤ 2 * (r * l / (r + l)) * s
        rw [show 2 * (r * l / (r + l)) * s = (2 * (r * l * s)) / (r + l) from by ring,
          le_div_iff₀ hdenPos]
        linarith
      simpa [a, b, s, Nat.cast_mul] using hTarget
    linarith
  · have hUnionNe : (R ∪ L).Nonempty := by
      rw [← Finset.card_pos, Finset.card_union_of_disjoint hDisj]
      exact hPos
    have hInd : G.inducedAverageDegree (R ∪ L) = 2 * M := by
      rw [G.inducedAverageDegree_eq_two_mul_card_edgeFinset_div,
        card_edgeFinset_induce_plantedBipartiteGraph hDisj (R ∪ L),
        Finset.card_union_of_disjoint hDisj]
      have hInterR : (R ∪ L) ∩ R = R := Finset.inter_eq_right.mpr Finset.subset_union_left
      have hInterL : (R ∪ L) ∩ L = L := Finset.inter_eq_right.mpr Finset.subset_union_right
      rw [hInterR, hInterL]
      simp [M]
      ring
    rw [maxSubgraphDensity_def]
    linarith [G.inducedAverageDegree_le_maxAverageDegree hUnionNe]

/-- Exact maximal subgraph density formula for `completeBipartiteGraph (Fin kR) (Fin kL)` when
`1 ≤ kR + kL`. -/
theorem maxSubgraphDensity_completeBipartiteGraph (kR kL : ℕ) (hPos : 1 ≤ kR + kL) :
    maxSubgraphDensity (completeBipartiteGraph (Fin kR) (Fin kL)) =
      (kR * kL : ℝ) / (kR + kL : ℝ) := by
  let R : Finset (Fin kR ⊕ Fin kL) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
  let L : Finset (Fin kR ⊕ Fin kL) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  have hDisj : Disjoint R L := by
    rw [Finset.disjoint_left]
    intro x hxR hxL
    rcases Finset.mem_map.mp hxR with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp hxL with ⟨_, _, hEq⟩
    cases hEq
  have hRcard : R.card = kR := by simp [R]
  have hLcard : L.card = kL := by simp [L]
  have hiso : completeBipartiteGraph (Fin kR) (Fin kL) ≃g plantedBipartiteGraph R L :=
    { toEquiv := Equiv.refl _
      map_rel_iff' := by
        intro u v
        cases u <;> cases v <;> simp [R, L] }
  rw [maxSubgraphDensity_eq_of_iso hiso, maxSubgraphDensity_plantedBipartiteGraph hDisj
    (by omega), hRcard, hLcard]

end PlantedBiclique

end MaxSubgraphDensitySection

/-! ### 2. Planted Bipartite Random Graph Law `G(V, kR, kL, p, q)` -/

section PlantedBipartiteMeasure

open SimpleGraph MeasureTheory ProbabilityTheory unitInterval

/-- Finset of valid planted bipartite configurations `(R, L)` with `|R| = kR`, `|L| = kL`, and
`Disjoint R L`. -/
def bipartiteConfigs (V : Type*) [Fintype V] [DecidableEq V] (kR kL : ℕ) :
    Finset (Finset V × Finset V) :=
  Finset.univ.filter (fun cfg ↦ cfg.1.card = kR ∧ cfg.2.card = kL ∧ Disjoint cfg.1 cfg.2)

/-- Definitional expansion of `bipartiteConfigs`. -/
theorem bipartiteConfigs_def (V : Type*) [Fintype V] [DecidableEq V] (kR kL : ℕ) :
    bipartiteConfigs V kR kL =
      Finset.univ.filter (fun cfg ↦ cfg.1.card = kR ∧ cfg.2.card = kL ∧ Disjoint cfg.1 cfg.2) := by
  rfl

/-- Membership characterization for `bipartiteConfigs`. -/
@[simp, grind =]
theorem mem_bipartiteConfigs_iff {V : Type*} [Fintype V] [DecidableEq V] {kR kL : ℕ}
    {cfg : Finset V × Finset V} :
    cfg ∈ bipartiteConfigs V kR kL ↔ cfg.1.card = kR ∧ cfg.2.card = kL ∧ Disjoint cfg.1 cfg.2 := by
  simp [bipartiteConfigs_def]

/-- Exact cardinality of `bipartiteConfigs V kR kL`:
`C(|V|, kR) * C(|V| - kR, kL)`. -/
theorem card_bipartiteConfigs (V : Type*) [Fintype V] [DecidableEq V] (kR kL : ℕ) :
    #(bipartiteConfigs V kR kL) =
      (Fintype.card V).choose kR * (Fintype.card V - kR).choose kL := by
  let S : Finset ((R : Finset V) × Finset V) :=
    (Finset.univ.powersetCard kR).sigma fun R ↦ (Finset.univ \ R).powersetCard kL
  have hBij : #(bipartiteConfigs V kR kL) = #S := by
    refine Finset.card_bij (fun cfg _ ↦ ⟨cfg.1, cfg.2⟩) ?_ ?_ ?_
    · intro cfg hcfg
      rcases mem_bipartiteConfigs_iff.mp hcfg with ⟨hR, hL, hDisj⟩
      refine Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hR⟩, ?_⟩
      refine Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_, hL⟩
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_right.mp hDisj hx⟩
    · intro cfg₁ _ cfg₂ _ hEq
      cases cfg₁; cases cfg₂
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at hEq
      exact Prod.ext hEq.1 hEq.2
    · intro x hx
      rcases Finset.mem_sigma.mp hx with ⟨hx1, hx2⟩
      rcases Finset.mem_powersetCard.mp hx1 with ⟨_, hR⟩
      rcases Finset.mem_powersetCard.mp hx2 with ⟨hSub, hL⟩
      have hDisj : Disjoint x.1 x.2 := Finset.disjoint_left.mpr fun v hv1 hv2 ↦
        (Finset.mem_sdiff.mp (hSub hv2)).2 hv1
      exact ⟨(x.1, x.2), mem_bipartiteConfigs_iff.mpr ⟨hR, hL, hDisj⟩, rfl⟩
  rw [hBij, Finset.card_sigma]
  have hInner : ∀ R ∈ (Finset.univ : Finset V).powersetCard kR,
      #(((Finset.univ : Finset V) \ R).powersetCard kL) = (Fintype.card V - kR).choose kL := by
    intro R hR
    rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ R),
      Finset.card_univ, (Finset.mem_powersetCard.mp hR).2]
  rw [Finset.sum_congr rfl hInner, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
    Finset.card_univ]

/-- Nonemptiness of `bipartiteConfigs V kR kL` is equivalent to `kR + kL ≤ |V|`. -/
@[simp, grind =]
theorem bipartiteConfigs_nonempty_iff (V : Type*) [Fintype V] [DecidableEq V] (kR kL : ℕ) :
    (bipartiteConfigs V kR kL).Nonempty ↔ kR + kL ≤ Fintype.card V := by
  rw [← Finset.card_pos, card_bipartiteConfigs, Nat.pos_iff_ne_zero, ne_eq, mul_eq_zero, not_or]
  constructor
  · rintro ⟨h1, h2⟩
    have hkR : kR ≤ Fintype.card V := by
      by_contra hlt
      exact h1 (Nat.choose_eq_zero_of_lt (not_le.mp hlt))
    have hkL : kL ≤ Fintype.card V - kR := by
      by_contra hlt
      exact h2 (Nat.choose_eq_zero_of_lt (not_le.mp hlt))
    omega
  · intro h
    exact ⟨(Nat.choose_pos (by omega)).ne', (Nat.choose_pos (by omega)).ne'⟩

/-- Positivity of `#(bipartiteConfigs V kR kL)` is equivalent to `kR + kL ≤ |V|`. -/
@[grind =]
theorem card_bipartiteConfigs_pos_iff (V : Type*) [Fintype V] [DecidableEq V] (kR kL : ℕ) :
    0 < #(bipartiteConfigs V kR kL) ↔ kR + kL ≤ Fintype.card V :=
  Finset.card_pos.trans (bipartiteConfigs_nonempty_iff V kR kL)

/-- Edge-probability assignment for a planted bipartite graph on parts `(R, L)`: probability `p`
for edges inside `plantedBipartiteGraph R L` and `q` outside. -/
noncomputable def plantedBipartiteEdgeProb {V : Type*} (R L : Finset V)
    (p q : unitInterval) (e : Sym2 V) : unitInterval :=
  let _ := Classical.propDecidable (e ∈ (plantedBipartiteGraph R L).edgeSet)
  if e ∈ (plantedBipartiteGraph R L).edgeSet then p else q

/-- Definitional expansion of `plantedBipartiteEdgeProb`. -/
theorem plantedBipartiteEdgeProb_def {V : Type*} (R L : Finset V)
    (p q : unitInterval) (e : Sym2 V) [Decidable (e ∈ (plantedBipartiteGraph R L).edgeSet)] :
    plantedBipartiteEdgeProb R L p q e =
      if e ∈ (plantedBipartiteGraph R L).edgeSet then p else q := by
  classical
  unfold plantedBipartiteEdgeProb
  by_cases he : e ∈ (plantedBipartiteGraph R L).edgeSet <;> simp [he]

/-- Inside the planted biclique, `plantedBipartiteEdgeProb` equals `p`. -/
@[simp]
theorem plantedBipartiteEdgeProb_of_mem {V : Type*} (R L : Finset V)
    (p q : unitInterval) {e : Sym2 V} (he : e ∈ (plantedBipartiteGraph R L).edgeSet) :
    plantedBipartiteEdgeProb R L p q e = p := by
  classical
  simp [plantedBipartiteEdgeProb_def, he]

/-- Outside the planted biclique, `plantedBipartiteEdgeProb` equals `q`. -/
@[simp]
theorem plantedBipartiteEdgeProb_of_notMem {V : Type*} (R L : Finset V)
    (p q : unitInterval) {e : Sym2 V} (he : e ∉ (plantedBipartiteGraph R L).edgeSet) :
    plantedBipartiteEdgeProb R L p q e = q := by
  classical
  simp [plantedBipartiteEdgeProb_def, he]

/-- When `p = q`, `plantedBipartiteEdgeProb R L q q` is identically `q`. -/
@[simp]
theorem plantedBipartiteEdgeProb_self {V : Type*} (R L : Finset V)
    (q : unitInterval) (e : Sym2 V) :
    plantedBipartiteEdgeProb R L q q e = q := by
  classical
  rw [plantedBipartiteEdgeProb_def, ite_self]

/-- Symmetry of `plantedBipartiteEdgeProb` under swapping `R` and `L`. -/
theorem plantedBipartiteEdgeProb_comm {V : Type*} (R L : Finset V)
    (p q : unitInterval) :
    plantedBipartiteEdgeProb R L p q = plantedBipartiteEdgeProb L R p q := by
  classical
  ext e
  by_cases he : e ∈ (plantedBipartiteGraph R L).edgeSet
  · have he' : e ∈ (plantedBipartiteGraph L R).edgeSet := by rwa [← plantedBipartiteGraph_comm]
    rw [plantedBipartiteEdgeProb_of_mem _ _ _ _ he, plantedBipartiteEdgeProb_of_mem _ _ _ _ he']
  · have he' : e ∉ (plantedBipartiteGraph L R).edgeSet := by rwa [← plantedBipartiteGraph_comm]
    rw [plantedBipartiteEdgeProb_of_notMem _ _ _ _ he,
      plantedBipartiteEdgeProb_of_notMem _ _ _ _ he']

/-- Conditional planted bipartite random graph measure given a fixed pair `(R, L)` of vertex
parts. -/
noncomputable def fixedPlantedBipartiteMeasure (V : Type*) [Fintype V]
    (R L : Finset V) (p q : unitInterval) : Measure (SimpleGraph V) :=
  inhomogeneousRandomMeasure V (plantedBipartiteEdgeProb R L p q)

/-- Definitional expansion of `fixedPlantedBipartiteMeasure`. -/
theorem fixedPlantedBipartiteMeasure_def (V : Type*) [Fintype V]
    (R L : Finset V) (p q : unitInterval) :
    fixedPlantedBipartiteMeasure V R L p q =
      inhomogeneousRandomMeasure V (plantedBipartiteEdgeProb R L p q) := by rfl

/-- `fixedPlantedBipartiteMeasure` is a probability measure. -/
instance instIsProbabilityMeasureFixedPlantedBipartiteMeasure (V : Type*) [Fintype V]
    (R L : Finset V) (p q : unitInterval) :
    IsProbabilityMeasure (fixedPlantedBipartiteMeasure V R L p q) := by
  rw [fixedPlantedBipartiteMeasure_def]
  infer_instance

/-- Real singleton mass under `fixedPlantedBipartiteMeasure V R L p q`. -/
@[simp]
theorem fixedPlantedBipartiteMeasure_real_singleton (V : Type*) [Fintype V]
    (R L : Finset V) (p q : unitInterval) (G : SimpleGraph V) :
    (fixedPlantedBipartiteMeasure V R L p q).real {G} =
      inhomogeneousWeight (plantedBipartiteEdgeProb R L p q) G := by
  rw [fixedPlantedBipartiteMeasure_def, inhomogeneousRandomMeasure_real_singleton]

/-- Symmetry of `fixedPlantedBipartiteMeasure` under swapping `R` and `L`. -/
theorem fixedPlantedBipartiteMeasure_comm (V : Type*) [Fintype V]
    (R L : Finset V) (p q : unitInterval) :
    fixedPlantedBipartiteMeasure V R L p q = fixedPlantedBipartiteMeasure V L R p q := by
  rw [fixedPlantedBipartiteMeasure_def, fixedPlantedBipartiteMeasure_def,
    plantedBipartiteEdgeProb_comm]

/-- When `p = q`, `fixedPlantedBipartiteMeasure V R L q q` equals `binomialRandomMeasure V q`. -/
@[simp]
theorem fixedPlantedBipartiteMeasure_self (V : Type*) [Fintype V]
    (R L : Finset V) (q : unitInterval) :
    fixedPlantedBipartiteMeasure V R L q q = binomialRandomMeasure V q := by
  rw [fixedPlantedBipartiteMeasure_def, show plantedBipartiteEdgeProb R L q q = fun _ ↦ q from
    funext (plantedBipartiteEdgeProb_self R L q),
    inhomogeneousRandomMeasure_const_eq_binomialRandomMeasure]

/-- The planted bipartite random graph distribution $\mathcal{G}(V, k_{\mathrm{R}}, k_{\mathrm{L}},
p, q)$: choose disjoint sets `(R, L) ∈ bipartiteConfigs V kR kL` uniformly at random and sample
edges independently with probability `p` between `R` and `L` and `q` elsewhere. -/
noncomputable def plantedBipartiteMeasure (V : Type*) [Fintype V] [DecidableEq V]
    (kR kL : ℕ) (p q : unitInterval) : Measure (SimpleGraph V) :=
  ∑ cfg ∈ bipartiteConfigs V kR kL,
    ENNReal.ofReal ((#(bipartiteConfigs V kR kL) : ℝ)⁻¹) •
      fixedPlantedBipartiteMeasure V cfg.1 cfg.2 p q

/-- Definitional expansion of `plantedBipartiteMeasure`. -/
theorem plantedBipartiteMeasure_def (V : Type*) [Fintype V] [DecidableEq V]
    (kR kL : ℕ) (p q : unitInterval) :
    plantedBipartiteMeasure V kR kL p q =
      ∑ cfg ∈ bipartiteConfigs V kR kL,
        ENNReal.ofReal ((#(bipartiteConfigs V kR kL) : ℝ)⁻¹) •
          fixedPlantedBipartiteMeasure V cfg.1 cfg.2 p q := by rfl

private lemma measure_finsetSum_apply_local {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s has ih => simp [ih]

/-- `plantedBipartiteMeasure V kR kL p q` is always a finite measure. -/
instance instIsFiniteMeasurePlantedBipartiteMeasure (V : Type*) [Fintype V] [DecidableEq V]
    (kR kL : ℕ) (p q : unitInterval) :
    IsFiniteMeasure (plantedBipartiteMeasure V kR kL p q) := by
  refine ⟨?_⟩
  rw [plantedBipartiteMeasure_def, measure_finsetSum_apply_local]
  refine WithTop.sum_lt_top.mpr fun _ _ ↦ ?_
  rw [smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

/-- Whenever `kR + kL ≤ |V|`, `plantedBipartiteMeasure V kR kL p q` is a probability measure. -/
theorem isProbabilityMeasure_plantedBipartiteMeasure {V : Type*} [Fintype V] [DecidableEq V]
    {kR kL : ℕ} (h : kR + kL ≤ Fintype.card V) (p q : unitInterval) :
    IsProbabilityMeasure (plantedBipartiteMeasure V kR kL p q) := by
  refine ⟨?_⟩
  rw [plantedBipartiteMeasure_def, measure_finsetSum_apply_local]
  have h1 : ∀ cfg : Finset V × Finset V,
      (ENNReal.ofReal ((#(bipartiteConfigs V kR kL) : ℝ)⁻¹) •
        fixedPlantedBipartiteMeasure V cfg.1 cfg.2 p q) Set.univ =
        ENNReal.ofReal ((#(bipartiteConfigs V kR kL) : ℝ)⁻¹) := fun cfg ↦ by
    simp [smul_apply, smul_eq_mul, measure_univ]
  simp_rw [h1, Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hpos : (#(bipartiteConfigs V kR kL) : ℝ) ≠ 0 := by
    exact_mod_cast ((card_bipartiteConfigs_pos_iff V kR kL).mpr h).ne'
  rw [mul_inv_cancel₀ hpos, ENNReal.ofReal_one]

/-- Real singleton mass under `plantedBipartiteMeasure V kR kL p q`. -/
theorem plantedBipartiteMeasure_real_singleton (V : Type*) [Fintype V] [DecidableEq V]
    (kR kL : ℕ) (p q : unitInterval) (G : SimpleGraph V) :
    (plantedBipartiteMeasure V kR kL p q).real {G} =
      (#(bipartiteConfigs V kR kL) : ℝ)⁻¹ *
        ∑ cfg ∈ bipartiteConfigs V kR kL,
          (fixedPlantedBipartiteMeasure V cfg.1 cfg.2 p q).real {G} := by
  rw [plantedBipartiteMeasure_def, measureReal_def, measure_finsetSum_apply_local]
  have hterm : ∀ cfg : Finset V × Finset V,
      (ENNReal.ofReal ((#(bipartiteConfigs V kR kL) : ℝ)⁻¹) •
        fixedPlantedBipartiteMeasure V cfg.1 cfg.2 p q) {G} =
        ENNReal.ofReal ((#(bipartiteConfigs V kR kL) : ℝ)⁻¹ *
          (fixedPlantedBipartiteMeasure V cfg.1 cfg.2 p q).real {G}) := fun cfg ↦ by
    rw [smul_apply, smul_eq_mul, ← ofReal_measureReal (measure_ne_top _ _),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg _))]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      measureReal_nonneg,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) measureReal_nonneg),
    ← Finset.mul_sum]

/-- Discrete expectation formula under `plantedBipartiteMeasure V kR kL p q`. -/
theorem integral_plantedBipartiteMeasure (V : Type*) [Fintype V] [DecidableEq V]
    (kR kL : ℕ) (p q : unitInterval) (f : SimpleGraph V → ℝ) :
    ∫ G, f G ∂(plantedBipartiteMeasure V kR kL p q) =
      (#(bipartiteConfigs V kR kL) : ℝ)⁻¹ *
        ∑ cfg ∈ bipartiteConfigs V kR kL,
          ∫ G, f G ∂(fixedPlantedBipartiteMeasure V cfg.1 cfg.2 p q) := by
  rw [integral_fintype Integrable.of_finite]
  simp_rw [smul_eq_mul, plantedBipartiteMeasure_real_singleton, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun cfg _ ↦ ?_
  rw [integral_fintype Integrable.of_finite, Finset.mul_sum]
  refine Finset.sum_congr rfl fun G _ ↦ ?_
  rw [smul_eq_mul]
  ring

/-- When `p = q` and `kR + kL ≤ |V|`, `plantedBipartiteMeasure V kR kL q q` reduces to the
Erdős–Rényi null measure `binomialRandomMeasure V q`. -/
theorem plantedBipartiteMeasure_self_eq_binomialRandomMeasure {V : Type*} [Fintype V]
    [DecidableEq V] {kR kL : ℕ} (h : kR + kL ≤ Fintype.card V) (q : unitInterval) :
    plantedBipartiteMeasure V kR kL q q = binomialRandomMeasure V q := by
  rw [plantedBipartiteMeasure_def]
  have hterm : ∀ cfg ∈ bipartiteConfigs V kR kL,
      ENNReal.ofReal ((#(bipartiteConfigs V kR kL) : ℝ)⁻¹) •
        fixedPlantedBipartiteMeasure V cfg.1 cfg.2 q q =
        ENNReal.ofReal ((#(bipartiteConfigs V kR kL) : ℝ)⁻¹) • binomialRandomMeasure V q := by
    intro cfg _
    rw [fixedPlantedBipartiteMeasure_self]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, ← smul_assoc, nsmul_eq_mul]
  have hpos : (#(bipartiteConfigs V kR kL) : ℝ) ≠ 0 := by
    exact_mod_cast ((card_bipartiteConfigs_pos_iff V kR kL).mpr h).ne'
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_inv_cancel₀ hpos,
    ENNReal.ofReal_one, one_smul]

/-- Swapping `kR` and `kL` leaves `plantedBipartiteMeasure` unchanged. -/
theorem plantedBipartiteMeasure_comm (V : Type*) [Fintype V] [DecidableEq V]
    (kR kL : ℕ) (p q : unitInterval) :
    plantedBipartiteMeasure V kR kL p q = plantedBipartiteMeasure V kL kR p q := by
  have hcard : #(bipartiteConfigs V kR kL) = #(bipartiteConfigs V kL kR) := by
    refine Finset.card_bij (fun cfg _ ↦ (cfg.2, cfg.1)) ?_ ?_ ?_
    · intro cfg hcfg
      rcases mem_bipartiteConfigs_iff.mp hcfg with ⟨h1, h2, hD⟩
      exact mem_bipartiteConfigs_iff.mpr ⟨h2, h1, hD.symm⟩
    · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ hEq
      cases hEq
      rfl
    · intro cfg hcfg
      rcases mem_bipartiteConfigs_iff.mp hcfg with ⟨h1, h2, hD⟩
      exact ⟨(cfg.2, cfg.1), mem_bipartiteConfigs_iff.mpr ⟨h2, h1, hD.symm⟩, rfl⟩
  rw [plantedBipartiteMeasure_def, plantedBipartiteMeasure_def, hcard]
  refine Finset.sum_bij (fun cfg _ ↦ (cfg.2, cfg.1)) ?_ ?_ ?_ ?_
  · intro cfg hcfg
    rcases mem_bipartiteConfigs_iff.mp hcfg with ⟨h1, h2, hD⟩
    exact mem_bipartiteConfigs_iff.mpr ⟨h2, h1, hD.symm⟩
  · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ hEq
    cases hEq
    rfl
  · intro cfg hcfg
    rcases mem_bipartiteConfigs_iff.mp hcfg with ⟨h1, h2, hD⟩
    exact ⟨(cfg.2, cfg.1), mem_bipartiteConfigs_iff.mpr ⟨h2, h1, hD.symm⟩, rfl⟩
  · intro cfg _
    rw [fixedPlantedBipartiteMeasure_comm]

private lemma measure_eq_sum_singleton_local {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) {A : Set α} (hA : A.Finite) :
    μ A = ∑ x ∈ hA.toFinset, μ {x} := by
  symm
  rw [sum_measure_singleton, hA.coe_toFinset]

private def comapPermEquivLocal {V : Type*} (π : Equiv.Perm V) :
    SimpleGraph V ≃ SimpleGraph V where
  toFun := SimpleGraph.comap ⇑π
  invFun := SimpleGraph.comap ⇑π.symm
  left_inv G := by ext x y; simp
  right_inv G := by ext x y; simp

private lemma map_comap_fixedPlantedBipartiteMeasure {V : Type*} [Fintype V]
    (R L : Finset V) (p q : unitInterval) (π : Equiv.Perm V) :
    (fixedPlantedBipartiteMeasure V R L p q).map (SimpleGraph.comap ⇑π) =
      fixedPlantedBipartiteMeasure V (R.map π.symm.toEmbedding)
        (L.map π.symm.toEmbedding) p q := by
  classical
  ext A _
  have hmA : MeasurableSet A := (Set.toFinite A).measurableSet
  rw [Measure.map_apply (measurable_comap ⇑π) hmA]
  have hpre : (SimpleGraph.comap ⇑π ⁻¹' A).Finite := Set.toFinite _
  have hfinA : A.Finite := Set.toFinite A
  rw [measure_eq_sum_singleton_local _ hpre, measure_eq_sum_singleton_local _ hfinA]
  refine Finset.sum_bij (fun G _ ↦ G.comap ⇑π) ?_ ?_ ?_ ?_
  · intro G hG; simpa using hG
  · intro G₁ _ G₂ _ hEq; exact (comapPermEquivLocal π).injective hEq
  · intro G hG
    refine ⟨G.comap ⇑π.symm, ?_, (comapPermEquivLocal π).right_inv G⟩
    simpa [comapPermEquivLocal] using hG
  · intro G _
    rw [← ofReal_measureReal (measure_ne_top _ _), ← ofReal_measureReal (measure_ne_top _ _),
      fixedPlantedBipartiteMeasure_real_singleton, fixedPlantedBipartiteMeasure_real_singleton]
    congr 1
    symm
    rw [inhomogeneousWeight_def, inhomogeneousWeight_def]
    let ePerm : Sym2 V ≃ Sym2 V :=
      { toFun := Sym2.map ⇑π
        invFun := Sym2.map ⇑π.symm
        left_inv := fun e ↦ by induction e using Sym2.ind with | _ u v => simp
        right_inv := fun e ↦ by induction e using Sym2.ind with | _ u v => simp }
    refine Finset.prod_bij (fun e _ ↦ ePerm e) ?_ ?_ ?_ ?_
    · intro e he
      induction e using Sym2.ind with | _ u v =>
      simp only [mem_nonDiagSym2Finset_iff, Sym2.mk_isDiag_iff, ePerm] at he ⊢
      exact fun hEq ↦ he (π.injective hEq)
    · intro _ _ _ _ hEq; exact ePerm.injective hEq
    · intro e he
      refine ⟨ePerm.symm e, ?_, ePerm.apply_symm_apply e⟩
      induction e using Sym2.ind with | _ u v =>
      simp only [mem_nonDiagSym2Finset_iff, Sym2.mk_isDiag_iff, ePerm] at he ⊢
      exact fun hEq ↦ he (π.symm.injective hEq)
    · intro e _
      induction e using Sym2.ind with | _ u v =>
      have hG : s(u, v) ∈ (G.comap ⇑π).edgeSet ↔ ePerm s(u, v) ∈ G.edgeSet := by
        simp [ePerm]
      have hB : s(u, v) ∈ (plantedBipartiteGraph (R.map π.symm.toEmbedding)
          (L.map π.symm.toEmbedding)).edgeSet ↔
          ePerm s(u, v) ∈ (plantedBipartiteGraph R L).edgeSet := by
        simp only [ePerm, Equiv.coe_fn_mk, Sym2.map_mk, mem_edgeSet, plantedBipartiteGraph_adj,
          Finset.mem_map_equiv, Equiv.symm_symm]
        constructor
        · rintro ⟨hne, hRL⟩
          exact ⟨fun hEq ↦ hne (π.injective hEq), hRL⟩
        · rintro ⟨hne, hRL⟩
          exact ⟨fun hEq ↦ hne (congrArg π hEq), hRL⟩
      by_cases hg : s(u, v) ∈ (G.comap ⇑π).edgeSet <;>
        by_cases hb : s(u, v) ∈ (plantedBipartiteGraph (R.map π.symm.toEmbedding)
          (L.map π.symm.toEmbedding)).edgeSet
      · simp only [hg, hG.mp hg, ↓reduceIte, plantedBipartiteEdgeProb_of_mem _ _ _ _ hb,
          plantedBipartiteEdgeProb_of_mem _ _ _ _ (hB.mp hb)]
      · simp only [hg, hG.mp hg, ↓reduceIte, plantedBipartiteEdgeProb_of_notMem _ _ _ _ hb,
          plantedBipartiteEdgeProb_of_notMem _ _ _ _ (hB.not.mp hb)]
      · simp only [hg, mt hG.mpr hg, ↓reduceIte, plantedBipartiteEdgeProb_of_mem _ _ _ _ hb,
          plantedBipartiteEdgeProb_of_mem _ _ _ _ (hB.mp hb)]
      · simp only [hg, mt hG.mpr hg, ↓reduceIte, plantedBipartiteEdgeProb_of_notMem _ _ _ _ hb,
          plantedBipartiteEdgeProb_of_notMem _ _ _ _ (hB.not.mp hb)]

/-- `plantedBipartiteMeasure V kR kL p q` is vertex-permutation invariant. -/
theorem isVertexPermInvariant_plantedBipartiteMeasure {V : Type*} [Fintype V] [DecidableEq V]
    (kR kL : ℕ) (p q : unitInterval) :
    IsVertexPermInvariant (plantedBipartiteMeasure V kR kL p q) := by
  rw [isVertexPermInvariant_iff]
  intro π
  ext A _
  have hmA : MeasurableSet A := (Set.toFinite A).measurableSet
  rw [Measure.map_apply (measurable_comap ⇑π) hmA, plantedBipartiteMeasure_def,
    measure_finsetSum_apply_local, measure_finsetSum_apply_local]
  refine Finset.sum_bij
    (fun cfg _ ↦ (cfg.1.map π.symm.toEmbedding, cfg.2.map π.symm.toEmbedding)) ?_ ?_ ?_ ?_
  · intro cfg hcfg
    rcases mem_bipartiteConfigs_iff.mp hcfg with ⟨h1, h2, hD⟩
    refine mem_bipartiteConfigs_iff.mpr ⟨by simp [h1], by simp [h2], ?_⟩
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_map.mp hx1 with ⟨a, ha1, rfl⟩
    rcases Finset.mem_map.mp hx2 with ⟨b, hb2, hEq⟩
    have hab : a = b := (π.symm.injective hEq).symm
    exact Finset.disjoint_left.mp hD ha1 (hab ▸ hb2)
  · intro cfg₁ _ cfg₂ _ hEq
    have h1 : cfg₁.1.map π.symm.toEmbedding = cfg₂.1.map π.symm.toEmbedding :=
      congrArg Prod.fst hEq
    have h2 : cfg₁.2.map π.symm.toEmbedding = cfg₂.2.map π.symm.toEmbedding :=
      congrArg Prod.snd hEq
    exact Prod.ext ((Finset.map_injective π.symm.toEmbedding) h1)
      ((Finset.map_injective π.symm.toEmbedding) h2)
  · intro cfg hcfg
    rcases mem_bipartiteConfigs_iff.mp hcfg with ⟨h1, h2, hD⟩
    refine ⟨(cfg.1.map π.toEmbedding, cfg.2.map π.toEmbedding), ?_, ?_⟩
    · refine mem_bipartiteConfigs_iff.mpr ⟨by simp [h1], by simp [h2], ?_⟩
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_map.mp hx1 with ⟨a, ha1, rfl⟩
      rcases Finset.mem_map.mp hx2 with ⟨b, hb2, hEq⟩
      exact Finset.disjoint_left.mp hD ha1 ((π.injective hEq) ▸ hb2)
    · ext x <;> simp
  · intro cfg _
    rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      ← map_comap_fixedPlantedBipartiteMeasure cfg.1 cfg.2 p q π,
      Measure.map_apply (measurable_comap ⇑π) hmA]

/-- Action of $\delta$-edge resampling `edgeResampleMeasure q δ` on
`plantedBipartiteMeasure V kR kL p q`: the background density `q` is preserved while the planted
density transforms affinely to `(1 - δ) * p + δ * q`. -/
theorem edgeResampleMeasure_plantedBipartiteMeasure {V : Type*} [Fintype V] [DecidableEq V]
    (kR kL : ℕ) (p q δ : unitInterval) :
    edgeResampleMeasure q δ (plantedBipartiteMeasure V kR kL p q) =
      plantedBipartiteMeasure V kR kL
        ⟨(1 - (δ : ℝ)) * (p : ℝ) + (δ : ℝ) * (q : ℝ),
          by nlinarith [p.2.1, p.2.2, q.2.1, q.2.2, δ.2.1, δ.2.2],
          by nlinarith [p.2.1, p.2.2, q.2.1, q.2.2, δ.2.1, δ.2.2]⟩
        q := by
  let p' : unitInterval := ⟨(1 - (δ : ℝ)) * (p : ℝ) + (δ : ℝ) * (q : ℝ),
    by nlinarith [p.2.1, p.2.2, q.2.1, q.2.2, δ.2.1, δ.2.2],
    by nlinarith [p.2.1, p.2.2, q.2.1, q.2.2, δ.2.1, δ.2.2]⟩
  rw [plantedBipartiteMeasure_def, plantedBipartiteMeasure_def,
    edgeResampleMeasure_finset_sum q δ (bipartiteConfigs V kR kL)
      (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _))]
  refine Finset.sum_congr rfl fun cfg _ ↦ ?_
  congr 1
  rw [fixedPlantedBipartiteMeasure_def, fixedPlantedBipartiteMeasure_def,
    edgeResampleMeasure_inhomogeneousRandomMeasure]
  congr 1
  ext e
  by_cases he : e ∈ (plantedBipartiteGraph cfg.1 cfg.2).edgeSet
  · simp [he]
  · simp only [plantedBipartiteEdgeProb_of_notMem _ _ _ _ he]
    ring

end PlantedBipartiteMeasure

/-! ### 3. Hypothesis Testing Risk, Neyman–Pearson Optimality, and Second-Moment Lower Bound -/

section RiskAndTVSection

open MeasureTheory SimpleGraph

section RiskAndTV

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The deterministic hypothesis-testing risk `R(φ) := μ(φ = true) + ν(φ = false)` (sum of
Type I and Type II errors). -/
noncomputable def testRisk (μ ν : Measure Ω) (φ : Ω → Bool) : ℝ :=
  μ.real {ω | φ ω = true} + ν.real {ω | φ ω = false}

/-- Definitional expansion of `testRisk`. -/
theorem testRisk_def (μ ν : Measure Ω) (φ : Ω → Bool) :
    testRisk μ ν φ = μ.real {ω | φ ω = true} + ν.real {ω | φ ω = false} := by rfl

/-- Deterministic testing risk is always nonnegative. -/
theorem testRisk_nonneg (μ ν : Measure Ω) (φ : Ω → Bool) : 0 ≤ testRisk μ ν φ :=
  add_nonneg measureReal_nonneg measureReal_nonneg

/-- The randomized hypothesis-testing risk `R(ψ) := ∫ ψ dμ + ∫ (1 - ψ) dν` for a randomized test
`ψ : Ω → ℝ`. -/
noncomputable def randTestRisk (μ ν : Measure Ω) (ψ : Ω → ℝ) : ℝ :=
  ∫ ω, ψ ω ∂μ + ∫ ω, (1 - ψ ω) ∂ν

/-- Definitional expansion of `randTestRisk`. -/
theorem randTestRisk_def (μ ν : Measure Ω) (ψ : Ω → ℝ) :
    randTestRisk μ ν ψ = ∫ ω, ψ ω ∂μ + ∫ ω, (1 - ψ ω) ∂ν := by rfl

/-- The paper's total variation distance `d_TV(μ, ν) := (1 / 2) * tvDist μ ν ∈ [0, 1]` on
probability measures (half of `MeasureTheory.tvDist μ ν ∈ [0, 2]`). -/
noncomputable def paperTvDist (μ ν : Measure Ω) : ℝ :=
  (1 / 2 : ℝ) * tvDist μ ν

/-- Definitional expansion of `paperTvDist`. -/
theorem paperTvDist_def (μ ν : Measure Ω) :
    paperTvDist μ ν = (1 / 2 : ℝ) * tvDist μ ν := by rfl

/-- `paperTvDist μ ν` is nonnegative. -/
theorem paperTvDist_nonneg (μ ν : Measure Ω) : 0 ≤ paperTvDist μ ν :=
  mul_nonneg (by norm_num) tvDist_nonneg

/-- `paperTvDist μ μ = 0`. -/
@[simp]
theorem paperTvDist_self (μ : Measure Ω) : paperTvDist μ μ = 0 := by
  simp [paperTvDist_def]

/-- Symmetry of `paperTvDist`. -/
theorem paperTvDist_comm (μ ν : Measure Ω) : paperTvDist μ ν = paperTvDist ν μ := by
  simp [paperTvDist_def, tvDist_comm]

/-- For probability measures `μ, ν`, `paperTvDist μ ν ≤ 1`. -/
theorem paperTvDist_le_one (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    paperTvDist μ ν ≤ 1 := by
  rw [paperTvDist_def]
  have hle : tvDist μ ν ≤ 2 := by
    calc tvDist μ ν ≤ μ.real Set.univ + ν.real Set.univ := tvDist_le_add
      _ = 2 := by simp; norm_num
  linarith

/-- The optimal hypothesis-testing risk `R*(μ, ν) := 1 - d_TV(μ, ν) = 1 - (1 / 2) * tvDist μ ν`. -/
noncomputable def optimalTestRisk (μ ν : Measure Ω) : ℝ :=
  1 - paperTvDist μ ν

/-- Definitional expansion of `optimalTestRisk`. -/
theorem optimalTestRisk_def (μ ν : Measure Ω) :
    optimalTestRisk μ ν = 1 - paperTvDist μ ν := by rfl

/-- For probability measures `μ, ν`, `0 ≤ optimalTestRisk μ ν`. -/
theorem optimalTestRisk_nonneg (μ ν : Measure Ω) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : 0 ≤ optimalTestRisk μ ν := by
  rw [optimalTestRisk_def]
  linarith [paperTvDist_le_one μ ν]

/-- `optimalTestRisk μ ν ≤ 1`. -/
theorem optimalTestRisk_le_one (μ ν : Measure Ω) : optimalTestRisk μ ν ≤ 1 := by
  rw [optimalTestRisk_def]
  linarith [paperTvDist_nonneg μ ν]

/-- `optimalTestRisk μ μ = 1`. -/
@[simp]
theorem optimalTestRisk_self (μ : Measure Ω) : optimalTestRisk μ μ = 1 := by
  simp [optimalTestRisk_def]

/-- The Neyman–Pearson likelihood-ratio threshold test: reject `H₀` (`true`) iff
`μ.real {ω} < ν.real {ω}`. -/
noncomputable def neymanPearsonTest (μ ν : Measure Ω) (ω : Ω) : Bool :=
  let _ := Classical.propDecidable (μ.real {ω} < ν.real {ω})
  decide (μ.real {ω} < ν.real {ω})

/-- Definitional expansion of `neymanPearsonTest`. -/
theorem neymanPearsonTest_def (μ ν : Measure Ω) (ω : Ω) :
    neymanPearsonTest μ ν ω =
      let _ := Classical.propDecidable (μ.real {ω} < ν.real {ω})
      decide (μ.real {ω} < ν.real {ω}) := by rfl

/-- Acceptance characterization of `neymanPearsonTest`. -/
@[simp]
theorem neymanPearsonTest_eq_true_iff (μ ν : Measure Ω) (ω : Ω) :
    neymanPearsonTest μ ν ω = true ↔ μ.real {ω} < ν.real {ω} := by
  classical
  simp [neymanPearsonTest_def]

/-- Rejection-of-alternative characterization of `neymanPearsonTest`. -/
@[simp]
theorem neymanPearsonTest_eq_false_iff (μ ν : Measure Ω) (ω : Ω) :
    neymanPearsonTest μ ν ω = false ↔ ν.real {ω} ≤ μ.real {ω} := by
  classical
  simp [neymanPearsonTest_def]

section FiniteOptRisk

private lemma measureReal_set_eq_sum [Fintype Ω] [MeasurableSingletonClass Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (s : Set Ω) [DecidablePred (· ∈ s)] :
    μ.real s = ∑ ω ∈ Finset.univ.filter (· ∈ s), μ.real {ω} := by
  have hfin : s.Finite := Set.toFinite s
  have htf : hfin.toFinset = Finset.univ.filter (· ∈ s) := by ext ω; simp
  rw [← htf]
  conv_lhs => rw [← hfin.coe_toFinset]
  exact (sum_measureReal_singleton (μ := μ) (s := hfin.toFinset)).symm

/-- Exact finite-sum formula for Mathlib's total variation distance:
`tvDist μ ν = ∑ ω, |μ.real {ω} - ν.real {ω}|`. -/
theorem tvDist_eq_sum_abs [Fintype Ω] [MeasurableSingletonClass Ω] (μ ν : Measure Ω)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    tvDist μ ν = ∑ ω : Ω, |μ.real {ω} - ν.real {ω}| := by
  classical
  let s : Set Ω := {ω : Ω | μ.real {ω} ≤ ν.real {ω}}
  have hs : MeasurableSet s := (Set.toFinite s).measurableSet
  have hleOn : μ.restrict s ≤ ν.restrict s := by
    rw [Measure.le_iff]
    intro A _
    rw [Measure.restrict_apply' hs, Measure.restrict_apply' hs]
    have hfin : (A ∩ s).Finite := Set.toFinite _
    rw [← hfin.coe_toFinset, ← sum_measure_singleton, ← sum_measure_singleton]
    refine Finset.sum_le_sum fun ω hω ↦ ?_
    have hωs : μ.real {ω} ≤ ν.real {ω} := (hfin.mem_toFinset.mp hω).2
    rw [← ofReal_measureReal (measure_ne_top μ {ω}), ← ofReal_measureReal (measure_ne_top ν {ω})]
    exact ENNReal.ofReal_le_ofReal hωs
  have hgeCompl : ν.restrict sᶜ ≤ μ.restrict sᶜ := by
    rw [Measure.le_iff]
    intro A _
    rw [Measure.restrict_apply' hs.compl, Measure.restrict_apply' hs.compl]
    have hfin : (A ∩ sᶜ).Finite := Set.toFinite _
    rw [← hfin.coe_toFinset, ← sum_measure_singleton, ← sum_measure_singleton]
    refine Finset.sum_le_sum fun ω hω ↦ ?_
    have hωc : ν.real {ω} ≤ μ.real {ω} := le_of_not_ge (hfin.mem_toFinset.mp hω).2
    rw [← ofReal_measureReal (measure_ne_top ν {ω}), ← ofReal_measureReal (measure_ne_top μ {ω})]
    exact ENNReal.ofReal_le_ofReal hωc
  have hHahn : IsHahnDecomposition μ ν s := ⟨hs, hleOn, hgeCompl⟩
  rw [hHahn.tvDist_eq, measureReal_set_eq_sum s, measureReal_set_eq_sum s,
    measureReal_set_eq_sum sᶜ, measureReal_set_eq_sum sᶜ, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  have h1 : ∑ ω ∈ Finset.univ.filter (· ∈ s), (ν.real {ω} - μ.real {ω}) =
      ∑ ω ∈ Finset.univ.filter (· ∈ s), |μ.real {ω} - ν.real {ω}| := by
    refine Finset.sum_congr rfl fun ω hω ↦ ?_
    have hle : μ.real {ω} ≤ ν.real {ω} := (Finset.mem_filter.mp hω).2
    rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
  have h2 : ∑ ω ∈ Finset.univ.filter (· ∈ sᶜ), (μ.real {ω} - ν.real {ω}) =
      ∑ ω ∈ Finset.univ.filter (· ∉ s), |μ.real {ω} - ν.real {ω}| := by
    have hfilt : Finset.univ.filter (· ∈ sᶜ) = Finset.univ.filter (· ∉ s) := by ext ω; simp
    rw [hfilt]
    refine Finset.sum_congr rfl fun ω hω ↦ ?_
    have hgt : ν.real {ω} ≤ μ.real {ω} := le_of_not_ge (Finset.mem_filter.mp hω).2
    rw [abs_of_nonneg (sub_nonneg.mpr hgt)]
  rw [h1, h2]
  exact Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ s)
    (fun ω ↦ |μ.real {ω} - ν.real {ω}|)

/-- Finite-sum formula for `paperTvDist`:
`paperTvDist μ ν = (1 / 2) * ∑ ω, |μ.real {ω} - ν.real {ω}|`. -/
theorem paperTvDist_eq_half_sum_abs [Fintype Ω] [MeasurableSingletonClass Ω] (μ ν : Measure Ω)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    paperTvDist μ ν = (1 / 2 : ℝ) * ∑ ω : Ω, |μ.real {ω} - ν.real {ω}| := by
  rw [paperTvDist_def, tvDist_eq_sum_abs]

/-- Sum-of-minima formula for `optimalTestRisk` on finite probability spaces:
`optimalTestRisk μ ν = ∑ ω, min (μ.real {ω}) (ν.real {ω})`. -/
theorem optimalTestRisk_eq_sum_min [Fintype Ω] [MeasurableSingletonClass Ω] (μ ν : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    optimalTestRisk μ ν = ∑ ω : Ω, min (μ.real {ω}) (ν.real {ω}) := by
  have hmin : ∀ ω : Ω, min (μ.real {ω}) (ν.real {ω}) =
      (1 / 2 : ℝ) * (μ.real {ω} + ν.real {ω} - |μ.real {ω} - ν.real {ω}|) := fun ω ↦ by
    rw [min_def]
    split_ifs with h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]; ring
  simp_rw [hmin, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hμ : ∑ ω : Ω, μ.real {ω} = 1 := by simp [sum_measureReal_singleton]
  have hν : ∑ ω : Ω, ν.real {ω} = 1 := by simp [sum_measureReal_singleton]
  rw [hμ, hν, optimalTestRisk_def, paperTvDist_eq_half_sum_abs]
  ring

/-- Deterministic test risk on finite probability spaces as a single finite sum. -/
theorem testRisk_eq_sum [Fintype Ω] [MeasurableSingletonClass Ω] (μ ν : Measure Ω)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (φ : Ω → Bool) :
    testRisk μ ν φ = ∑ ω : Ω, if φ ω = true then μ.real {ω} else ν.real {ω} := by
  classical
  symm
  rw [Finset.sum_ite, testRisk_def, measureReal_set_eq_sum, measureReal_set_eq_sum]
  congr 1

/-- Every deterministic test `φ : Ω → Bool` has risk at least `optimalTestRisk μ ν`. -/
theorem optimalTestRisk_le_testRisk [Finite Ω] [MeasurableSingletonClass Ω] (μ ν : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (φ : Ω → Bool) :
    optimalTestRisk μ ν ≤ testRisk μ ν φ := by
  cases nonempty_fintype Ω
  rw [optimalTestRisk_eq_sum_min, testRisk_eq_sum]
  refine Finset.sum_le_sum fun ω _ ↦ ?_
  split_ifs
  · exact min_le_left _ _
  · exact min_le_right _ _

/-- Every randomized test `ψ : Ω → [0, 1]` has risk at least `optimalTestRisk μ ν`. -/
theorem optimalTestRisk_le_randTestRisk [Finite Ω] [MeasurableSingletonClass Ω] (μ ν : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {ψ : Ω → ℝ}
    (hψ : ∀ ω, ψ ω ∈ Set.Icc (0 : ℝ) 1) :
    optimalTestRisk μ ν ≤ randTestRisk μ ν ψ := by
  cases nonempty_fintype Ω
  rw [optimalTestRisk_eq_sum_min, randTestRisk_def, integral_fintype Integrable.of_finite,
    integral_fintype Integrable.of_finite, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ ↦ ?_
  simp only [smul_eq_mul]
  have h0 : 0 ≤ ψ ω := (hψ ω).1
  have h1 : 0 ≤ 1 - ψ ω := sub_nonneg.mpr (hψ ω).2
  have hm1 : min (μ.real {ω}) (ν.real {ω}) * ψ ω ≤ μ.real {ω} * ψ ω :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) h0
  have hm2 : min (μ.real {ω}) (ν.real {ω}) * (1 - ψ ω) ≤ ν.real {ω} * (1 - ψ ω) :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) h1
  linarith

/-- `neymanPearsonTest μ ν` attains the optimal risk `optimalTestRisk μ ν`. -/
theorem testRisk_neymanPearsonTest [Finite Ω] [MeasurableSingletonClass Ω] (μ ν : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    testRisk μ ν (neymanPearsonTest μ ν) = optimalTestRisk μ ν := by
  cases nonempty_fintype Ω
  rw [testRisk_eq_sum, optimalTestRisk_eq_sum_min]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases h : μ.real {ω} < ν.real {ω}
  · simp [h, min_eq_left h.le]
  · have hle : ν.real {ω} ≤ μ.real {ω} := le_of_not_gt h
    simp [h, min_eq_right hle]

/-- `optimalTestRisk μ ν` equals the infimum of `testRisk μ ν φ` over all deterministic tests
`φ : Ω → Bool`. -/
theorem optimalTestRisk_eq_ciInf [Finite Ω] [MeasurableSingletonClass Ω] (μ ν : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    optimalTestRisk μ ν = ⨅ φ : Ω → Bool, testRisk μ ν φ := by
  refine le_antisymm (le_ciInf fun φ ↦ optimalTestRisk_le_testRisk μ ν φ) ?_
  have hBdd : BddBelow (Set.range fun φ : Ω → Bool ↦ testRisk μ ν φ) :=
    ⟨optimalTestRisk μ ν, Set.forall_mem_range.mpr (optimalTestRisk_le_testRisk μ ν)⟩
  exact (ciInf_le hBdd (neymanPearsonTest μ ν)).trans_eq (testRisk_neymanPearsonTest μ ν)

/-! #### Second-moment (Cauchy–Schwarz) TV and optimal-risk bounds -/

/-- The second moment of the likelihood ratio is at least `1`: `1 ≤ ‖dν / dμ‖_μ²`. -/
theorem one_le_probNormSq_likelihoodRatio [Finite Ω] [MeasurableSingletonClass Ω]
    {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ ω, 0 < μ.real {ω}) :
    1 ≤ probNormSq μ (likelihoodRatio μ ν) := by
  cases nonempty_fintype Ω
  have h1 : (1 : ℝ) ≤ probNorm μ (likelihoodRatio μ ν) := by
    calc (1 : ℝ) = ∫ _ : Ω, (1 : ℝ) ∂ν := by simp
      _ = probInner μ (likelihoodRatio μ ν) (fun _ ↦ 1) :=
          (probInner_likelihoodRatio hμ ν (fun _ ↦ 1)).symm
      _ ≤ probNorm μ (likelihoodRatio μ ν) * probNorm μ (fun _ ↦ 1) :=
          probInner_le_probNorm_mul_probNorm μ _ _
      _ = probNorm μ (likelihoodRatio μ ν) := by rw [probNorm_one, mul_one]
  calc (1 : ℝ) = 1 ^ 2 := by norm_num
    _ ≤ (probNorm μ (likelihoodRatio μ ν)) ^ 2 := by
        nlinarith [probNorm_nonneg μ (likelihoodRatio μ ν)]
    _ = probNormSq μ (likelihoodRatio μ ν) := sq_probNorm μ _

/-- Cauchy–Schwarz total-variation upper bound:
`d_TV(μ, ν) ≤ (1 / 2) * √(‖L‖_μ² - 1)`. -/
theorem paperTvDist_le_half_sqrt_probNormSq_sub_one [Finite Ω] [MeasurableSingletonClass Ω]
    {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ ω, 0 < μ.real {ω}) :
    paperTvDist μ ν ≤ (1 / 2 : ℝ) * Real.sqrt (probNormSq μ (likelihoodRatio μ ν) - 1) := by
  cases nonempty_fintype Ω
  have htv : tvDist μ ν = probInner μ (fun _ ↦ 1) (fun ω ↦ |likelihoodRatio μ ν ω - 1|) := by
    rw [tvDist_eq_sum_abs, probInner_eq_sum]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    have hμpos : 0 < μ.real {ω} := hμ ω
    rw [one_mul, likelihoodRatio_def, abs_sub_comm, ← abs_of_pos hμpos, ← abs_mul,
      abs_of_pos hμpos]
    congr 1
    field_simp [hμpos.ne']
  have hnormSq : probNormSq μ (fun ω ↦ |likelihoodRatio μ ν ω - 1|) =
      probNormSq μ (likelihoodRatio μ ν) - 1 := by
    rw [probNormSq_eq_sum, probNormSq_eq_sum]
    have hpoint : ∀ ω : Ω, μ.real {ω} * (|likelihoodRatio μ ν ω - 1|) ^ 2 =
        μ.real {ω} * (likelihoodRatio μ ν ω) ^ 2 - 2 * ν.real {ω} + μ.real {ω} := fun ω ↦ by
      rw [sq_abs, likelihoodRatio_def]
      field_simp [(hμ ω).ne']
      ring
    simp_rw [hpoint, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hμ1 : ∑ ω : Ω, μ.real {ω} = 1 := by simp [sum_measureReal_singleton]
    have hν1 : ∑ ω : Ω, ν.real {ω} = 1 := by simp [sum_measureReal_singleton]
    rw [hμ1, hν1]
    ring
  have hCS : tvDist μ ν ≤ Real.sqrt (probNormSq μ (likelihoodRatio μ ν) - 1) := by
    calc tvDist μ ν = probInner μ (fun _ ↦ 1) (fun ω ↦ |likelihoodRatio μ ν ω - 1|) := htv
      _ ≤ probNorm μ (fun _ ↦ 1) * probNorm μ (fun ω ↦ |likelihoodRatio μ ν ω - 1|) :=
          probInner_le_probNorm_mul_probNorm μ _ _
      _ = Real.sqrt (probNormSq μ (likelihoodRatio μ ν) - 1) := by
          rw [probNorm_one, one_mul, probNorm_def, hnormSq]
  rw [paperTvDist_def]
  linarith

/-- Second-moment lower bound on optimal hypothesis-testing risk:
`1 - (1 / 2) * √(‖L‖_μ² - 1) ≤ R*(μ, ν)`. -/
theorem one_sub_half_sqrt_probNormSq_sub_one_le_optimalTestRisk [Finite Ω]
    [MeasurableSingletonClass Ω] {μ ν : Measure Ω} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : ∀ ω, 0 < μ.real {ω}) :
    1 - (1 / 2 : ℝ) * Real.sqrt (probNormSq μ (likelihoodRatio μ ν) - 1) ≤ optimalTestRisk μ ν := by
  rw [optimalTestRisk_def]
  linarith [paperTvDist_le_half_sqrt_probNormSq_sub_one (ν := ν) hμ]

/-- Strict half-risk impossibility criterion: if `‖L‖_μ² < 2`, then `1 / 2 < R*(μ, ν)`. -/
theorem half_lt_optimalTestRisk_of_probNormSq_lt_two [Finite Ω] [MeasurableSingletonClass Ω]
    {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ ω, 0 < μ.real {ω})
    (h2 : probNormSq μ (likelihoodRatio μ ν) < 2) :
    (1 / 2 : ℝ) < optimalTestRisk μ ν := by
  have hsqrt : Real.sqrt (probNormSq μ (likelihoodRatio μ ν) - 1) < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  have hLower := one_sub_half_sqrt_probNormSq_sub_one_le_optimalTestRisk (ν := ν) hμ
  linarith

end FiniteOptRisk

end RiskAndTV

end RiskAndTVSection

/-! ### 4. Bernoulli $\chi^2$-Divergence, $\gamma_n$, and Asymptotic Dominance Predicates -/

section DivergenceAndAsymptotics

/-- The Bernoulli $\chi^2$-divergence $\chi^2(p \| q) := (p - q)^2 / (q (1 - q))$. -/
noncomputable def bernoulliChiSq (p q : ℝ) : ℝ :=
  (p - q) ^ 2 / (q * (1 - q))

/-- Definitional expansion of `bernoulliChiSq`. -/
theorem bernoulliChiSq_def (p q : ℝ) :
    bernoulliChiSq p q = (p - q) ^ 2 / (q * (1 - q)) := by rfl

/-- For `q ∈ (0, 1)`, `0 ≤ bernoulliChiSq p q`. -/
theorem bernoulliChiSq_nonneg (p : ℝ) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ bernoulliChiSq p q := by
  rw [bernoulliChiSq_def]
  exact div_nonneg (sq_nonneg _) (mul_pos hq.1 (sub_pos.mpr hq.2)).le

/-- `bernoulliChiSq q q = 0`. -/
@[simp]
theorem bernoulliChiSq_self (q : ℝ) : bernoulliChiSq q q = 0 := by
  simp [bernoulliChiSq_def]

/-- For `q ∈ (0, 1)`, `0 < bernoulliChiSq p q ↔ p ≠ q`. -/
theorem bernoulliChiSq_pos_iff (p : ℝ) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    0 < bernoulliChiSq p q ↔ p ≠ q := by
  rw [bernoulliChiSq_def]
  have hden : 0 < q * (1 - q) := mul_pos hq.1 (sub_pos.mpr hq.2)
  rw [div_pos_iff_of_pos_right hden, sq_pos_iff, sub_ne_zero]

/-- Single-edge second-moment identity: for `q ∈ (0, 1)`,
`p² / q + (1 - p)² / (1 - q) = 1 + bernoulliChiSq p q`. -/
theorem bernoulli_second_moment_eq_one_add_chiSq (p : ℝ) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    p ^ 2 / q + (1 - p) ^ 2 / (1 - q) = 1 + bernoulliChiSq p q := by
  rw [bernoulliChiSq_def]
  have hq0 : q ≠ 0 := hq.1.ne'
  have h1q0 : 1 - q ≠ 0 := (sub_pos.mpr hq.2).ne'
  field_simp [hq0, h1q0]
  ring

/-- Auxiliary logarithmic factor $\gamma_n(x, y) := \log(1 + \frac{n}{xy} \frac{\log 2}{2})$.
-/
noncomputable def plantedGamma (n x y : ℕ) : ℝ :=
  Real.log (1 + ((n : ℝ) / ((x : ℝ) * (y : ℝ))) * (Real.log 2 / 2))

/-- Definitional expansion of `plantedGamma`. -/
theorem plantedGamma_def (n x y : ℕ) :
    plantedGamma n x y = Real.log (1 + ((n : ℝ) / ((x : ℝ) * (y : ℝ))) * (Real.log 2 / 2)) := by rfl

/-- `plantedGamma n x y` is always nonnegative. -/
theorem plantedGamma_nonneg (n x y : ℕ) : 0 ≤ plantedGamma n x y := by
  rw [plantedGamma_def]
  refine Real.log_nonneg ?_
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hterm : 0 ≤ ((n : ℝ) / ((x : ℝ) * (y : ℝ))) * (Real.log 2 / 2) := by positivity
  linarith

/-- For positive `n`, `x`, and `y`, `0 < plantedGamma n x y`. -/
theorem plantedGamma_pos {n x y : ℕ} (hn : 1 ≤ n) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    0 < plantedGamma n x y := by
  rw [plantedGamma_def]
  refine Real.log_pos ?_
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnum : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hden : (0 : ℝ) < (x : ℝ) * (y : ℝ) :=
    mul_pos (by exact_mod_cast hx) (by exact_mod_cast hy)
  have hterm : 0 < ((n : ℝ) / ((x : ℝ) * (y : ℝ))) * (Real.log 2 / 2) := by positivity
  linarith

/-- Symmetry of `plantedGamma` in `x` and `y`. -/
theorem plantedGamma_comm (n x y : ℕ) : plantedGamma n x y = plantedGamma n y x := by
  simp only [plantedGamma_def, mul_comm]

/-- Polynomial asymptotic dominance `a ≪ b`: there exists `ε > 0` such that
`a n = O(n^(-ε) * b n)` as `n → ∞`. -/
def IsPolyLess (a b : ℕ → ℝ) : Prop :=
  ∃ ε > (0 : ℝ), Asymptotics.IsBigO Filter.atTop a (fun n ↦ (n : ℝ) ^ (-ε) * b n)

/-- Definitional expansion of `IsPolyLess`. -/
theorem isPolyLess_def (a b : ℕ → ℝ) :
    IsPolyLess a b =
      (∃ ε > (0 : ℝ), Asymptotics.IsBigO Filter.atTop a (fun n ↦ (n : ℝ) ^ (-ε) * b n)) := by rfl

/-- Equivalence characterization of `IsPolyLess`. -/
@[simp, grind =]
theorem isPolyLess_iff {a b : ℕ → ℝ} :
    IsPolyLess a b ↔
      ∃ ε > (0 : ℝ), Asymptotics.IsBigO Filter.atTop a (fun n ↦ (n : ℝ) ^ (-ε) * b n) := by
  exact Iff.rfl

/-- Literal log-`liminf` dominance relation:
`liminf (log (a n) / log n) < liminf (log (b n) / log n)`. -/
def IsLiminfLogLt (a b : ℕ → ℝ) : Prop :=
  Filter.liminf (fun n : ℕ ↦ Real.log (a n) / Real.log (n : ℝ)) Filter.atTop <
    Filter.liminf (fun n : ℕ ↦ Real.log (b n) / Real.log (n : ℝ)) Filter.atTop

/-- Definitional expansion of `IsLiminfLogLt`. -/
theorem isLiminfLogLt_def (a b : ℕ → ℝ) :
    IsLiminfLogLt a b =
      (Filter.liminf (fun n : ℕ ↦ Real.log (a n) / Real.log (n : ℝ)) Filter.atTop <
        Filter.liminf (fun n : ℕ ↦ Real.log (b n) / Real.log (n : ℝ)) Filter.atTop) := by rfl

/-- Equivalence characterization of `IsLiminfLogLt`. -/
@[simp, grind =]
theorem isLiminfLogLt_iff {a b : ℕ → ℝ} :
    IsLiminfLogLt a b ↔
      Filter.liminf (fun n : ℕ ↦ Real.log (a n) / Real.log (n : ℝ)) Filter.atTop <
        Filter.liminf (fun n : ℕ ↦ Real.log (b n) / Real.log (n : ℝ)) Filter.atTop := by
  exact Iff.rfl

/-- Under eventual positivity and boundedness of the log-ratios, polynomial dominance
`IsPolyLess a b` implies the literal log-`liminf` inequality `IsLiminfLogLt a b`. -/
theorem IsPolyLess.isLiminfLogLt {a b : ℕ → ℝ} (h : IsPolyLess a b)
    (haPos : ∀ᶠ n in Filter.atTop, 0 < a n) (hbPos : ∀ᶠ n in Filter.atTop, 0 < b n)
    (haBddGe : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun n : ℕ ↦ Real.log (a n) / Real.log (n : ℝ)))
    (hbBddLe : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ ↦ Real.log (b n) / Real.log (n : ℝ)))
    (hbBddGe : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun n : ℕ ↦ Real.log (b n) / Real.log (n : ℝ))) :
    IsLiminfLogLt a b := by
  rcases h with ⟨ε, hε, hO⟩
  rcases Asymptotics.isBigO_iff'.mp hO with ⟨C, hCpos, hBound⟩
  let u : ℕ → ℝ := fun n ↦ Real.log C / Real.log (n : ℝ) - ε
  let v : ℕ → ℝ := fun n ↦ Real.log (b n) / Real.log (n : ℝ)
  let w : ℕ → ℝ := fun n ↦ Real.log (a n) / Real.log (n : ℝ)
  have huTendsto : Filter.Tendsto u Filter.atTop (nhds (-ε)) := by
    have hlogTendsto : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hdiv : Filter.Tendsto (fun n : ℕ ↦ Real.log C / Real.log (n : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hlogTendsto
    simpa [u] using hdiv.sub tendsto_const_nhds
  have huLimsup : Filter.limsup u Filter.atTop = -ε := huTendsto.limsup_eq
  have huBddLe : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop u := huTendsto.isBoundedUnder_le
  have huBddGe : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop u := huTendsto.isBoundedUnder_ge
  have hvCobddGe : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop v := hbBddLe.isCoboundedUnder_ge
  have hEvLe : ∀ᶠ n in Filter.atTop, w n ≤ (u + v) n := by
    filter_upwards [hBound, haPos, hbPos, Filter.eventually_ge_atTop 2] with n hn ha hb hn2
    have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
    have hlogPos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
    have hrpowPos : 0 < (n : ℝ) ^ (-ε) := Real.rpow_pos_of_pos hn0 (-ε)
    have hnorm : a n ≤ C * ((n : ℝ) ^ (-ε) * b n) := by
      simpa only [Real.norm_eq_abs, abs_of_pos ha, abs_of_pos (mul_pos hrpowPos hb)] using hn
    have hlog : Real.log (a n) ≤ Real.log C - ε * Real.log (n : ℝ) + Real.log (b n) := by
      have hmulPos : 0 < C * ((n : ℝ) ^ (-ε) * b n) := mul_pos hCpos (mul_pos hrpowPos hb)
      calc Real.log (a n) ≤ Real.log (C * ((n : ℝ) ^ (-ε) * b n)) :=
            Real.log_le_log ha hnorm
        _ = Real.log C + Real.log ((n : ℝ) ^ (-ε) * b n) :=
            Real.log_mul hCpos.ne' (mul_pos hrpowPos hb).ne'
        _ = Real.log C + (Real.log ((n : ℝ) ^ (-ε)) + Real.log (b n)) := by
            rw [Real.log_mul hrpowPos.ne' hb.ne']
        _ = Real.log C + ((-ε) * Real.log (n : ℝ) + Real.log (b n)) := by
            rw [Real.log_rpow hn0]
        _ = Real.log C - ε * Real.log (n : ℝ) + Real.log (b n) := by ring
    have hdiv : Real.log (a n) / Real.log (n : ℝ) ≤
        (Real.log C - ε * Real.log (n : ℝ) + Real.log (b n)) / Real.log (n : ℝ) :=
      div_le_div_of_nonneg_right hlog hlogPos.le
    have hEq : (Real.log C - ε * Real.log (n : ℝ) + Real.log (b n)) / Real.log (n : ℝ) =
        u n + v n := by
      simp only [u, v]
      field_simp [hlogPos.ne']
    exact hdiv.trans_eq hEq
  have huvCobddGe : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop (u + v) := by
    obtain ⟨M₁, hM₁⟩ := huBddLe.eventually_le
    obtain ⟨M₂, hM₂⟩ := hbBddLe.eventually_le
    refine Filter.IsCoboundedUnder.of_frequently_le (a := M₁ + M₂) ?_
    exact (hM₁.and hM₂).frequently.mono fun n ⟨hn1, hn2⟩ ↦ add_le_add hn1 hn2
  have h1 : Filter.liminf w Filter.atTop ≤ Filter.liminf (u + v) Filter.atTop :=
    Filter.liminf_le_liminf hEvLe haBddGe huvCobddGe
  have h2 : Filter.liminf (u + v) Filter.atTop ≤
      Filter.limsup u Filter.atTop + Filter.liminf v Filter.atTop :=
    liminf_add_le huBddGe huBddLe hbBddGe hvCobddGe
  rw [huLimsup] at h2
  rw [isLiminfLogLt_iff]
  change Filter.liminf w Filter.atTop < Filter.liminf v Filter.atTop
  linarith

/-- Subpolynomial sequence $D(n) = n^{o(1)}$: for every `ε > 0`, `D n = o(n^ε)` as `n → ∞`. -/
def IsSubpolySeq (D : ℕ → ℝ) : Prop :=
  ∀ ε > (0 : ℝ), Asymptotics.IsLittleO Filter.atTop D (fun n ↦ (n : ℝ) ^ ε)

/-- Definitional expansion of `IsSubpolySeq`. -/
theorem isSubpolySeq_def (D : ℕ → ℝ) :
    IsSubpolySeq D =
      (∀ ε > (0 : ℝ), Asymptotics.IsLittleO Filter.atTop D (fun n ↦ (n : ℝ) ^ ε)) := by rfl

/-- Equivalence characterization of `IsSubpolySeq`. -/
@[simp, grind =]
theorem isSubpolySeq_iff {D : ℕ → ℝ} :
    IsSubpolySeq D ↔
      ∀ ε > (0 : ℝ), Asymptotics.IsLittleO Filter.atTop D (fun n ↦ (n : ℝ) ^ ε) := by exact Iff.rfl

/-- Constant sequences are subpolynomial. -/
theorem isSubpolySeq_const (c : ℝ) : IsSubpolySeq (fun _ ↦ c) := by
  intro ε hε
  refine Asymptotics.isLittleO_const_left.mpr (Or.inr ?_)
  have ht : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ε) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  simp_rw [Function.comp_def, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  exact ht

/-- `n ↦ Real.log (n : ℝ)` is subpolynomial. -/
theorem isSubpolySeq_log : IsSubpolySeq (fun n : ℕ ↦ Real.log (n : ℝ)) := by
  intro ε hε
  exact (isLittleO_log_rpow_atTop hε).comp_tendsto tendsto_natCast_atTop_atTop

/-- Sum of two subpolynomial sequences is subpolynomial. -/
theorem IsSubpolySeq.add {D₁ D₂ : ℕ → ℝ} (h₁ : IsSubpolySeq D₁) (h₂ : IsSubpolySeq D₂) :
    IsSubpolySeq (fun n ↦ D₁ n + D₂ n) :=
  fun ε hε ↦ (h₁ ε hε).add (h₂ ε hε)

/-- Product of two subpolynomial sequences is subpolynomial. -/
theorem IsSubpolySeq.mul {D₁ D₂ : ℕ → ℝ} (h₁ : IsSubpolySeq D₁) (h₂ : IsSubpolySeq D₂) :
    IsSubpolySeq (fun n ↦ D₁ n * D₂ n) := by
  intro ε hε
  have hm := (h₁ (ε / 2) (half_pos hε)).mul (h₂ (ε / 2) (half_pos hε))
  refine hm.congr' (Filter.Eventually.of_forall fun _ ↦ rfl) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [← Real.rpow_add hn0, add_halves]

/-- Multiplying the left side of `IsPolyLess a b` by a subpolynomial sequence `D` preserves
polynomial dominance `IsPolyLess (fun n ↦ D n * a n) b`. -/
theorem IsPolyLess.mul_isSubpolySeq {a b D : ℕ → ℝ} (h : IsPolyLess a b) (hD : IsSubpolySeq D) :
    IsPolyLess (fun n ↦ D n * a n) b := by
  rcases h with ⟨ε, hε, hO⟩
  refine ⟨ε / 2, half_pos hε, ?_⟩
  have hLit := (hD (ε / 2) (half_pos hε)).mul_isBigO hO
  refine hLit.isBigO.congr' (Filter.Eventually.of_forall fun _ ↦ rfl) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [← mul_assoc, ← Real.rpow_add hn0]
  congr 2
  ring

end DivergenceAndAsymptotics

end Papers.arxiv_2302_03658
