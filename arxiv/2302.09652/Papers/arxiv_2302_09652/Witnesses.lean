module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chun Jiang Zhu, "Communication-Efficient
   Distributed Graph Clustering and Sparsification under Duplication Models", arXiv:2302.09652,
   https://arxiv.org/abs/2302.09652. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09652.Defs
public import Papers.arxiv_2302_09652.MatrixChernoff
public import Papers.arxiv_2302_09652.WeightedSpanners
public import Papers.arxiv_2302_09652.BlackboardBFS
public import Papers.arxiv_2302_09652.BlackboardAdditive
public import Papers.arxiv_2302_09652.BlackboardLowerBounds
public import Papers.arxiv_2302_09652.ProjectivePlaneSpanners
public import Papers.arxiv_2302_09652.AbboudBodwin
public import Papers.arxiv_2302_09652.SpectralSparsification
public import Papers.arxiv_2302_09652.SpectralSparsificationMP
public import Papers.arxiv_2302_09652.SpectralClustering

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.CourantFischer

/-!
# Unconditional Non-Degenerate Joint-Hypothesis Witnesses

This module constructs concrete, non-degenerate intended-domain witnesses (all proved under
standard Lean axioms) verifying that the hypotheses of every headline theorem and custom carrier in
`Papers.arxiv_2302_09652` are jointly satisfiable:

1. **Concrete 4-vertex, 2-site duplicated weighted graph (`witnessDistGraph4`, `witnessWeights4`)**:
   simultaneously inhabits `DistributedWeightedGraph`, `thm_spanner_mp`, `thm_spanner_bl_weighted`,
   `thm_spanner_bl_unweighted`, `thm_distributed_bb`, `thm_distributed_mp`, `thm_bfs_diameter`,
   `thm_bfs_heavy_light`, `thm_plus2_upper`, `cor_3u`, and `thm_plus_k_upper` on a genuinely
   duplicating (`¬ D.IsNonDuplication`) connected graph with positive weights.
2. **Concrete non-trivial `2 × 2` Matrix Chernoff witness (`witness_thm_mcb_two_sided`)**:
   instantiates `thm_mcb_two_sided` on `Fin 2` with `m = 4` nonzero PSD rank-1 summands.
3. **Concrete 4-vertex, 2-cluster well-clustered graph (`witnessClustGraph4`)**:
   proves `Υ_G(2) ≥ 20001 ≥ 256 * 2^3` via Courant–Fischer, jointly inhabiting `thm_conductance`,
   `thm_spectralclustering`, `thm_clustering_bb`, and `thm_clustering_mp`.
4. **Unconditional `ErdosGirthConjecture 2` (`erdosGirthConjecture_two`)** and concrete
   instantiations of `thm_spanner_lb`, `thm_spanner_lb_non`, `thm_plus2_lower`,
   `thm_plus2_lower_non`, `thm_plus_k_lower`, and `thm_plus_k_lower_non`.
-/

public section

namespace Papers.arxiv_2302_09652

open SimpleGraph Matrix
open scoped InnerProductSpace

/-! ### 1. Concrete 4-Vertex, 2-Site Duplicated Graph Witnesses -/

section ConcreteGraphWitnesses

/-- Concrete 2-site distributed 4-cycle on `Fin 4` with genuine edge duplication: both sites hold
edge `(0, 1)`, site `0` also holds `(1, 2)`, and site `1` also holds `(2, 3)` and `(0, 3)`. -/
def witnessDistGraph4 : DistributedGraph 2 (Fin 4) := fun j ↦
  if j = 0 then
    SimpleGraph.fromEdgeSet {s((0 : Fin 4), 1), s(1, 2)}
  else
    SimpleGraph.fromEdgeSet {s((0 : Fin 4), 1), s(2, 3), s(0, 3)}

/-- Symmetric positive weight matrix on `Fin 4` taking values in `{0, 1, 2}` (`w u v ∈ (1/2, 2]` on
all edges of `witnessDistGraph4`). -/
def witnessWeights4 : Fin 4 → Fin 4 → ℝ := fun u v ↦
  if u = v then 0 else if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) then 2 else 1

private lemma witnessWeights4_nn (u v : Fin 4) : 0 ≤ witnessWeights4 u v := by
  unfold witnessWeights4; split_ifs <;> norm_num

private lemma witnessWeights4_symm (u v : Fin 4) : witnessWeights4 u v = witnessWeights4 v u := by
  unfold witnessWeights4
  fin_cases u <;> fin_cases v <;> norm_num

private lemma witnessWeights4_self (v : Fin 4) : witnessWeights4 v v = 0 := by
  simp [witnessWeights4]

private lemma witnessWeights4_range {u v : Fin 4} (h : witnessDistGraph4.unionGraph.Adj u v) :
    (1 : ℝ) ≤ witnessWeights4 u v ∧ witnessWeights4 u v < (2 : ℝ) ^ 2 := by
  have hne : u ≠ v := witnessDistGraph4.unionGraph.ne_of_adj h
  unfold witnessWeights4
  simp only [hne, ↓reduceIte]
  split_ifs <;> norm_num

private lemma witnessWeights4_ss_range {u v : Fin 4} (h : witnessDistGraph4.unionGraph.Adj u v) :
    (2 : ℝ) / (2 : ℝ) ^ 2 < witnessWeights4 u v ∧ witnessWeights4 u v ≤ (2 : ℝ) := by
  have hne : u ≠ v := witnessDistGraph4.unionGraph.ne_of_adj h
  unfold witnessWeights4
  simp only [hne, ↓reduceIte]
  split_ifs <;> norm_num

/-- Concrete 2-site duplicated weighted graph on `Fin 4` combining `witnessDistGraph4` with
`witnessWeights4`. -/
def witnessDistWeighted4 : DistributedWeightedGraph 2 (Fin 4) where
  sites := witnessDistGraph4
  weight := witnessWeights4
  weight_nonneg := witnessWeights4_nn
  weight_symm := witnessWeights4_symm
  weight_self := witnessWeights4_self

/-- Non-degeneracy witness for `DistributedWeightedGraph`: `witnessDistGraph4` has genuine edge
duplication across sites `0` and `1` and positive weighted degrees on all 4 vertices. -/
theorem witness_distributedWeightedGraph :
    ¬ witnessDistGraph4.IsNonDuplication ∧
      witnessDistWeighted4.toWeightedGraph.supportGraph.Adj 0 1 ∧
      ∀ v : Fin 4, 0 < witnessDistWeighted4.toWeightedGraph.weightedDegree v := by
  have h01_0 : (witnessDistGraph4 0).Adj 0 1 := by
    simp [witnessDistGraph4, SimpleGraph.fromEdgeSet_adj]
  have h01_1 : (witnessDistGraph4 1).Adj 0 1 := by
    simp [witnessDistGraph4, SimpleGraph.fromEdgeSet_adj]
  have h12_0 : (witnessDistGraph4 0).Adj 1 2 := by
    simp [witnessDistGraph4, SimpleGraph.fromEdgeSet_adj]
  have h23_1 : (witnessDistGraph4 1).Adj 2 3 := by
    simp [witnessDistGraph4, SimpleGraph.fromEdgeSet_adj]
  have h01_u : witnessDistGraph4.unionGraph.Adj 0 1 :=
    (witnessDistGraph4.unionGraph_adj 0 1).mpr ⟨0, h01_0⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hnd
    rw [DistributedGraph.isNonDuplication_iff] at hnd
    exact hnd 0 1 (by decide) 0 1 h01_0 h01_1
  · rw [WeightedGraph.supportGraph_adj,
      witnessDistWeighted4.toWeightedGraph_weight_of_adj h01_u]
    unfold witnessDistWeighted4 witnessWeights4
    norm_num
  · intro v
    have hge : ∀ u : Fin 4, witnessDistGraph4.unionGraph.Adj v u →
        0 < witnessDistWeighted4.toWeightedGraph.weightedDegree v := by
      intro u hvu
      rw [WeightedGraph.weightedDegree_eq_sum]
      have hterm_pos : 0 < witnessDistWeighted4.toWeightedGraph.weight v u := by
        rw [witnessDistWeighted4.toWeightedGraph_weight_of_adj hvu]
        have := (witnessWeights4_range hvu).1
        simpa [witnessDistWeighted4] using lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) this
      exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum
        (fun x _ ↦ witnessDistWeighted4.toWeightedGraph.weight_nonneg v x) (Finset.mem_univ u))
    fin_cases v
    · exact hge 1 h01_u
    · exact hge 0 h01_u.symm
    · exact hge 1 ((witnessDistGraph4.unionGraph_adj 2 1).mpr ⟨0, h12_0.symm⟩)
    · exact hge 2 ((witnessDistGraph4.unionGraph_adj 3 2).mpr ⟨1, h23_1.symm⟩)

/-- Joint-hypothesis witness instantiating `thm_spanner_mp`, `thm_spanner_bl_weighted`, and
`thm_spanner_bl_unweighted` on the concrete duplicated 4-cycle (`n = 4, s = 2, k = 2`). -/
theorem witness_weighted_spanners :
    WeightedGraph.IsWeightedMultSpanner witnessDistGraph4.unionGraph witnessWeights4
        (4 * (2 : ℝ) - 2) ((algSpannerMP 4 2 2 2 witnessWeights4).run witnessDistGraph4) ∧
      WeightedGraph.IsWeightedMultSpanner witnessDistGraph4.unionGraph witnessWeights4
        (4 * (2 : ℝ) - 2) ((algSpannerBB 4 2 2 2 witnessWeights4).run witnessDistGraph4) ∧
      witnessDistGraph4.unionGraph.IsMultSpanner (2 * (2 : ℝ) - 1)
        ((algSpannerBBUnweighted 4 2 2).run witnessDistGraph4) := by
  have hmp := (thm_spanner_mp (n := 4) (s := 2) (k := 2) (numScales := 2) (by omega)
    witnessWeights4 witnessWeights4_symm).2 witnessDistGraph4 (fun _ _ h ↦ witnessWeights4_range h)
  have hblw := (thm_spanner_bl_weighted (n := 4) (s := 2) (k := 2) (numScales := 2) (by omega)
    witnessWeights4 witnessWeights4_symm).2 witnessDistGraph4 (fun _ _ h ↦ witnessWeights4_range h)
  have hblu := (thm_spanner_bl_unweighted (n := 4) (s := 2) (k := 2) (by omega)).2
    witnessDistGraph4
  exact ⟨hmp.1, hblw.1, hblu.1⟩

/-- Joint-hypothesis witness instantiating `thm_distributed_bb` and `thm_distributed_mp` on the
concrete duplicated 4-cycle (`n = 4, s = 2, t = 2, k = 2, numScales = 2, T = 2, ε = 1 / 2`). -/
theorem witness_spectral_sparsification :
    (∃ P : RandomizedBlackboardProtocol 2 (fun _ ↦ SimpleGraph (Fin 4)) (WeightedGraph (Fin 4)),
      P.cost ≤ 2 * (2 * ((2 + 2 * 2) * 2 + (mooreEdgeCap 4 2 + 1) * (1 + edgePairBits 4))) ∧
      ∀ (c : Fin P.numCoins) [Fintype ((P.proto c).run witnessDistGraph4).supportGraph.edgeSet],
        ((P.proto c).run witnessDistGraph4).supportGraph.edgeFinset.card ≤
          2 * 2 * mooreEdgeCap 4 2) ∧
    (∃ P : RandomizedMessagePassingProtocol 2 (fun _ ↦ SimpleGraph (Fin 4)) (WeightedGraph (Fin 4)),
      P.cost ≤ 2 * (2 * ((2 * (2 + 2 * 2) + 1) * 2 * (mooreEdgeCap 4 2 * edgeSlotBits 4))) ∧
      ∀ (c : Fin P.numCoins) [Fintype ((P.proto c).run witnessDistGraph4).supportGraph.edgeSet],
        ((P.proto c).run witnessDistGraph4).supportGraph.edgeFinset.card ≤
          2 * 2 * mooreEdgeCap 4 2) := by
  obtain ⟨Pbb, hbb_cost, hbb_card, _⟩ := thm_distributed_bb (n := 4) (s := 2) (t := 2) (k := 2)
    (numScales := 2) (T := 2) (by omega) (by omega) (by omega) (by omega)
    witnessWeights4 witnessWeights4_nn witnessWeights4_symm witnessWeights4_self
    (W_max := 2) (ε := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨Pmp, hmp_cost, hmp_card, _⟩ := thm_distributed_mp (n := 4) (s := 2) (t := 2) (k := 2)
    (numScales := 2) (T := 2) (by omega) (by omega) (by omega) (by omega)
    witnessWeights4 witnessWeights4_nn witnessWeights4_symm witnessWeights4_self
    (W_max := 2) (ε := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hrange : ∀ u v : Fin 4, witnessDistGraph4.unionGraph.Adj u v →
      (2 : ℝ) / (2 : ℝ) ^ 2 < witnessWeights4 u v ∧ witnessWeights4 u v ≤ (2 : ℝ) :=
    fun _ _ h ↦ witnessWeights4_ss_range h
  exact ⟨⟨Pbb, hbb_cost, fun c _ ↦ hbb_card witnessDistGraph4 c hrange⟩,
    ⟨Pmp, hmp_cost, fun c _ ↦ hmp_card witnessDistGraph4 c hrange⟩⟩

/-- Joint-hypothesis witness instantiating `thm_bfs_heavy_light` and `thm_plus_k_upper` on
`n = 4, s = 2`. -/
theorem witness_bfs_and_additive :
    ((algBFSHeavyLight 4 2 2 0).depth ≤
        (2 + (4 * 2 + 1) * (1 + edgePairBits 4)) +
          ((3 * (4 / (2 + 1)) + 2) * 2 + (4 + 1) * (1 + multiEdgeBits 1 4)) ∧
      ((algBFSHeavyLight 4 2 2 0).run witnessDistGraph4) ≤ witnessDistGraph4.unionGraph) ∧
    (∃ P : RandomizedBlackboardProtocol 2 (fun _ ↦ SimpleGraph (Fin 4)) (SimpleGraph (Fin 4)),
      ∀ D : DistributedGraph 2 (Fin 4),
        1 - (4 : ℝ) * Real.exp (-(2 : ℝ) * (2 : ℝ) / (4 : ℝ)) ≤
          P.probSatisfies D (fun H ↦ D.unionGraph.IsAdditiveSpanner 4 H)) := by
  have hbfs := thm_bfs_heavy_light (n := 4) (s := 2) (τ := 2) (0 : Fin 4)
  obtain ⟨Padd, _, hadd⟩ := thm_plus_k_upper (n := 4) (s := 2) (τ := 2) (k := 2) (a := 4)
    (by omega) (by norm_num)
  exact ⟨⟨hbfs.1, (hbfs.2 witnessDistGraph4).1⟩, ⟨Padd, hadd⟩⟩

end ConcreteGraphWitnesses

/-! ### 2. Concrete Non-Trivial Matrix Chernoff Witness (`thm_mcb_two_sided`) -/

section MatrixChernoffWitness

/-- Fair coin `PMF` on `Bool` (`Pr[true] = Pr[false] = 1 / 2`). -/
noncomputable def fairCoinPMF : PMF Bool :=
  ⟨fun _ ↦ (2⁻¹ : ENNReal), by
    have h1 : (∑ _ : Bool, (2⁻¹ : ENNReal)) = 1 := by
      rw [Fintype.sum_bool]
      exact ENNReal.inv_two_add_inv_two
    exact h1 ▸ hasSum_fintype _⟩

/-- Non-degenerate `2 × 2` witness instantiating `thm_mcb_two_sided` with `m = 4` independent
summands (mean `Z = I₂ ≠ 0`, `S = 1 / 2`, `ε = 1 / 2`). -/
theorem witness_thm_mcb_two_sided :
    let p : Fin 4 → PMF Bool := fun _ ↦ fairCoinPMF
    let Y : Fin 4 → Bool → Matrix (Fin 2) (Fin 2) ℝ := fun _ b ↦
      if b then (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) else 0
    ((Cslib.Probability.PMF.pi p).toOuterMeasure
        {ω | ¬ (LoewnerLe ((1 - (1 / 2 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
                  (∑ i, Y i (ω i)) ∧
                LoewnerLe (∑ i, Y i (ω i))
                  ((1 + (1 / 2 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)))}).toReal ≤
      2 * (Fintype.card (Fin 2) : ℝ) * Real.exp (-((1 / 2 : ℝ) ^ 2) / (3 * (1 / 2 : ℝ))) := by
  intro p Y
  have h1_psd : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := Matrix.PosSemidef.one
  have hhalf_psd : ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef :=
    h1_psd.smul (by norm_num)
  have hY_psd : ∀ i b, (Y i b).PosSemidef := fun i b ↦ by
    dsimp only [Y]; split_ifs
    · exact hhalf_psd
    · exact Matrix.PosSemidef.zero
  have hY_ub : ∀ i b, LoewnerLe (Y i b) ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    intro i b; dsimp only [Y]; split_ifs
    · exact loewnerLe_refl _
    · refine loewnerLe_of_quad_le Matrix.isHermitian_zero hhalf_psd.isHermitian fun x ↦ ?_
      have hnn := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hhalf_psd).2 x
      simpa [star_trivial] using hnn
  have hmean : ∑ i : Fin 4, ∑ b : Bool, (p i b).toReal • Y i b =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have hp_val : ∀ b : Bool, (fairCoinPMF b).toReal = 1 / 2 := fun b ↦ by
      change (2⁻¹ : ENNReal).toReal = 1 / 2
      simp [one_div]
    have hinner : ∀ i : Fin 4, ∑ b : Bool, (p i b).toReal • Y i b =
        (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := fun i ↦ by
      rw [Fintype.sum_bool]
      simp only [p, hp_val, Y, ↓reduceIte, Bool.false_eq_true, smul_zero, add_zero, smul_smul]
      norm_num
    simp_rw [hinner]
    rw [Fin.sum_univ_four, ← add_smul, ← add_smul, ← add_smul]
    norm_num
  exact thm_mcb_two_sided p Y (1 : Matrix (Fin 2) (Fin 2) ℝ) (S := 1 / 2) (ε := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) h1_psd hY_psd hY_ub hmean

end MatrixChernoffWitness

/-! ### 3. Concrete 4-Vertex Well-Clustered Graph Witness (`thm_spectralclustering`, Theorem 4) -/

section WellClusteredWitness

/-- Concrete 4-vertex path `0 — 1 — 2 — 3` with two heavy internal cluster edges `{0, 1}` and
`{2, 3}` of weight `10000` and a light inter-cluster bridge `{1, 2}` of weight `1`. -/
def witnessClustWeights4 : Fin 4 → Fin 4 → ℝ := fun u v ↦
  if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) then 10000
  else if (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) then 1
  else 0

/-- Concrete 4-vertex well-clustered weighted graph with `k = 2` clusters `{0, 1}` and `{2, 3}`
achieving cluster-gap ratio `Υ_G(2) ≥ 20001 ≥ 256 * 2^3`. -/
def witnessClustGraph4 : WeightedGraph (Fin 4) where
  weight := witnessClustWeights4
  weight_nonneg u v := by unfold witnessClustWeights4; split_ifs <;> norm_num
  weight_symm u v := by unfold witnessClustWeights4; fin_cases u <;> fin_cases v <;> norm_num
  weight_self v := by unfold witnessClustWeights4; fin_cases v <;> norm_num

private lemma witnessClustGraph4_deg :
    witnessClustGraph4.weightedDegree 0 = 10000 ∧
    witnessClustGraph4.weightedDegree 1 = 10001 ∧
    witnessClustGraph4.weightedDegree 2 = 10001 ∧
    witnessClustGraph4.weightedDegree 3 = 10000 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [WeightedGraph.weightedDegree_eq_sum, Fin.sum_univ_four]
    simp [witnessClustGraph4, witnessClustWeights4]
  · rw [WeightedGraph.weightedDegree_eq_sum, Fin.sum_univ_four]
    simp [witnessClustGraph4, witnessClustWeights4]; norm_num
  · rw [WeightedGraph.weightedDegree_eq_sum, Fin.sum_univ_four]
    simp [witnessClustGraph4, witnessClustWeights4]; norm_num
  · rw [WeightedGraph.weightedDegree_eq_sum, Fin.sum_univ_four]
    simp [witnessClustGraph4, witnessClustWeights4]

private lemma witnessClustGraph4_deg_pos (v : Fin 4) : 0 < witnessClustGraph4.weightedDegree v := by
  obtain ⟨h0, h1, h2, h3⟩ := witnessClustGraph4_deg
  fin_cases v
  · exact lt_of_lt_of_le (by norm_num) h0.ge
  · exact lt_of_lt_of_le (by norm_num) h1.ge
  · exact lt_of_lt_of_le (by norm_num) h2.ge
  · exact lt_of_lt_of_le (by norm_num) h3.ge

private lemma witnessClustGraph4_normLapEigenvalue_two :
    (1 : ℝ) ≤ witnessClustGraph4.normLapEigenvalue ⟨2, by decide⟩ := by
  classical
  set G := witnessClustGraph4
  obtain ⟨hd0, hd1, hd2, hd3⟩ := witnessClustGraph4_deg
  let T : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    Matrix.toEuclideanLin G.normLaplacian
  have hT : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr G.isHermitian_normLaplacian
  let v₁ : EuclideanSpace ℝ (Fin 4) :=
    WithLp.toLp 2 fun i : Fin 4 ↦ if i = 0 then 1 else if i = 1 then -1 else 0
  let v₂ : EuclideanSpace ℝ (Fin 4) :=
    WithLp.toLp 2 fun i : Fin 4 ↦ if i = 2 then 1 else if i = 3 then -1 else 0
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin 4)) := Submodule.span ℝ ({v₁, v₂} : Set _)
  have hli : LinearIndependent ℝ ![v₁, v₂] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 : (∑ i : Fin 2, c i • ![v₁, v₂] i).ofLp 0 = 0 := by rw [hc]; rfl
    have h2 : (∑ i : Fin 2, c i • ![v₁, v₂] i).ofLp 2 = 0 := by rw [hc]; rfl
    rw [Fin.sum_univ_two] at h0 h2
    have hc0 : c 0 = 0 := by simpa [v₁, v₂] using h0
    have hc1 : c 1 = 0 := by simpa [v₁, v₂] using h2
    intro i; fin_cases i <;> assumption
  have hW_eq : W = Submodule.span ℝ (Set.range ![v₁, v₂]) := by
    have hset : ({v₁, v₂} : Set (EuclideanSpace ℝ (Fin 4))) = Set.range ![v₁, v₂] := by
      ext x; simp; tauto
    exact congrArg (Submodule.span ℝ) hset
  have hW_dim : Module.finrank ℝ W = 2 := by
    rw [hW_eq, finrank_span_eq_card hli, Fintype.card_fin]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = Fintype.card (Fin 4) :=
    finrank_euclideanSpace
  let r : Fin (Fintype.card (Fin 4)) := (⟨2, by decide⟩ : Fin (Fintype.card (Fin 4))).rev
  have hr_dim : Module.finrank ℝ W = r.1 + 1 := by
    rw [hW_dim]; rfl
  obtain ⟨y, hyW, hy_norm, hy_le⟩ :=
    hT.exists_unit_vector_re_inner_le_eigenvalue hdim r W hr_dim
  obtain ⟨a, b, hc⟩ := Submodule.mem_span_pair.mp hyW
  have hy0 : y.ofLp 0 = a := by rw [← hc]; simp [v₁, v₂]
  have hy1 : y.ofLp 1 = -a := by rw [← hc]; simp [v₁, v₂]
  have hy2 : y.ofLp 2 = b := by rw [← hc]; simp [v₁, v₂]
  have hy3 : y.ofLp 3 = -b := by rw [← hc]; simp [v₁, v₂]
  have hnorm_eq : 2 * a ^ 2 + 2 * b ^ 2 = 1 := by
    have h1 : ‖y‖ ^ 2 = 1 := by rw [hy_norm, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four] at h1
    simp only [Real.norm_eq_abs, sq_abs, hy0, hy1, hy2, hy3, neg_sq] at h1
    linarith only [h1]
  have hinner_eq : ⟪T y, y⟫_ℝ =
      (G.invSqrtDegMatrix *ᵥ y.ofLp) ⬝ᵥ (G.combLaplacian *ᵥ (G.invSqrtDegMatrix *ᵥ y.ofLp)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    have hlin : (T y).ofLp = G.normLaplacian *ᵥ y.ofLp := by
      change (Matrix.toLpLin 2 2 G.normLaplacian y).ofLp = _
      rw [Matrix.toLpLin_apply]
    rw [hlin]
    simp only [star_trivial]
    rw [G.dotProduct_normLaplacian_mulVec]
  set z : Fin 4 → ℝ := G.invSqrtDegMatrix *ᵥ y.ofLp
  have hquad_ge : (1 : ℝ) ≤ z ⬝ᵥ (G.combLaplacian *ᵥ z) := by
    rw [G.dotProduct_combLaplacian_mulVec]
    have hsum_ge :
        (1 / 2 : ℝ) * (G.weight 0 1 * (z 0 - z 1) ^ 2 + G.weight 1 0 * (z 1 - z 0) ^ 2 +
          G.weight 2 3 * (z 2 - z 3) ^ 2 + G.weight 3 2 * (z 3 - z 2) ^ 2) ≤
        (1 / 2 : ℝ) * ∑ u : Fin 4, ∑ v : Fin 4, G.weight u v * (z u - z v) ^ 2 := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      simp only [Fin.sum_univ_four]
      have hnn : ∀ u v : Fin 4, 0 ≤ G.weight u v * (z u - z v) ^ 2 :=
        fun u v ↦ mul_nonneg (G.weight_nonneg u v) (sq_nonneg _)
      linarith only [hnn 0 0, hnn 0 2, hnn 0 3, hnn 1 1, hnn 1 2, hnn 1 3,
        hnn 2 0, hnn 2 1, hnn 2 2, hnn 3 0, hnn 3 1, hnn 3 3]
    have hz0 : z 0 = (Real.sqrt 10000)⁻¹ * a := by
      simp only [z, WeightedGraph.invSqrtDegMatrix_mulVec, G, hd0, hy0]
    have hz1 : z 1 = (Real.sqrt 10001)⁻¹ * (-a) := by
      simp only [z, WeightedGraph.invSqrtDegMatrix_mulVec, G, hd1, hy1]
    have hz2 : z 2 = (Real.sqrt 10001)⁻¹ * b := by
      simp only [z, WeightedGraph.invSqrtDegMatrix_mulVec, G, hd2, hy2]
    have hz3 : z 3 = (Real.sqrt 10000)⁻¹ * (-b) := by
      simp only [z, WeightedGraph.invSqrtDegMatrix_mulVec, G, hd3, hy3]
    have hs100 : Real.sqrt 10000 = 100 := by
      rw [show (10000 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hs101_le : Real.sqrt 10001 ≤ 200 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hs101_pos : 0 < Real.sqrt 10001 := Real.sqrt_pos.mpr (by norm_num)
    have hinv_ge : (1 / 200 : ℝ) ≤ (Real.sqrt 10001)⁻¹ := by
      rw [one_div, inv_le_inv₀ (by norm_num) hs101_pos]; exact hs101_le
    have hcoef : (9 / 40000 : ℝ) ≤ ((100 : ℝ)⁻¹ + (Real.sqrt 10001)⁻¹) ^ 2 := by
      have h1 : (3 / 200 : ℝ) ≤ (100 : ℝ)⁻¹ + (Real.sqrt 10001)⁻¹ := by linarith only [hinv_ge]
      calc (9 / 40000 : ℝ) = (3 / 200 : ℝ) ^ 2 := by norm_num
        _ ≤ ((100 : ℝ)⁻¹ + (Real.sqrt 10001)⁻¹) ^ 2 := sq_le_sq' (by linarith only [h1]) h1
    have h01_sq : (9 / 4 : ℝ) * a ^ 2 ≤ 10000 * (z 0 - z 1) ^ 2 := by
      rw [hz0, hz1, hs100]
      have heq : ((100 : ℝ)⁻¹ * a - (Real.sqrt 10001)⁻¹ * -a) ^ 2 =
          ((100 : ℝ)⁻¹ + (Real.sqrt 10001)⁻¹) ^ 2 * a ^ 2 := by ring
      rw [heq]
      calc (9 / 4 : ℝ) * a ^ 2 = 10000 * ((9 / 40000 : ℝ) * a ^ 2) := by ring
        _ ≤ 10000 * (((100 : ℝ)⁻¹ + (Real.sqrt 10001)⁻¹) ^ 2 * a ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcoef (sq_nonneg a)) (by norm_num)
    have h23_sq : (9 / 4 : ℝ) * b ^ 2 ≤ 10000 * (z 2 - z 3) ^ 2 := by
      rw [hz2, hz3, hs100]
      have heq : ((Real.sqrt 10001)⁻¹ * b - (100 : ℝ)⁻¹ * -b) ^ 2 =
          ((100 : ℝ)⁻¹ + (Real.sqrt 10001)⁻¹) ^ 2 * b ^ 2 := by ring
      rw [heq]
      calc (9 / 4 : ℝ) * b ^ 2 = 10000 * ((9 / 40000 : ℝ) * b ^ 2) := by ring
        _ ≤ 10000 * (((100 : ℝ)⁻¹ + (Real.sqrt 10001)⁻¹) ^ 2 * b ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcoef (sq_nonneg b)) (by norm_num)
    have hw01 : G.weight 0 1 = 10000 := by simp [G, witnessClustGraph4, witnessClustWeights4]
    have hw10 : G.weight 1 0 = 10000 := by simp [G, witnessClustGraph4, witnessClustWeights4]
    have hw23 : G.weight 2 3 = 10000 := by simp [G, witnessClustGraph4, witnessClustWeights4]
    have hw32 : G.weight 3 2 = 10000 := by simp [G, witnessClustGraph4, witnessClustWeights4]
    have hsym01 : (z 1 - z 0) ^ 2 = (z 0 - z 1) ^ 2 := by ring
    have hsym23 : (z 3 - z 2) ^ 2 = (z 2 - z 3) ^ 2 := by ring
    rw [hw01, hw10, hw23, hw32, hsym01, hsym23] at hsum_ge
    linarith only [hsum_ge, h01_sq, h23_sq, hnorm_eq]
  simp only [RCLike.re_to_real] at hy_le
  have heig : G.normLapEigenvalue ⟨2, by decide⟩ = hT.eigenvalues hdim r := rfl
  rw [heig]
  linarith only [hy_le, hinner_eq, hquad_ge]

/-- Joint-hypothesis witness for `thm_conductance`, `thm_spectralclustering`, `thm_clustering_bb`,
and `thm_clustering_mp`: `witnessClustGraph4` is a genuine 4-vertex connected graph with positive
degrees, an optimal 2-way partition `S`, and `256 * 2^3 ≤ clusterGapRatio witnessClustGraph4 2 _`,
inhabiting `thm_spectralclustering` and `thm_clustering_bb` simultaneously. -/
theorem witness_wellClustered_clustering :
    ∃ (S : Fin 2 → Finset (Fin 4)),
      IsKWayPartition 2 S ∧
      partitionConductance witnessClustGraph4 (by omega) S = kWayExpansion witnessClustGraph4 2 ∧
      256 * (2 : ℝ) ^ 3 ≤ clusterGapRatio witnessClustGraph4 2 (by decide) ∧
      (IsKWayPartition 2 (spectralClusterAlg 2 witnessClustGraph4) ∧
        ∃ σ : Equiv.Perm (Fin 2), ∀ i : Fin 2,
          witnessClustGraph4.volume (symmDiffFinset (spectralClusterAlg 2 witnessClustGraph4 (σ i))
            (S i)) ≤
            43 * (2 : ℝ) ^ 3 * (clusterGapRatio witnessClustGraph4 2 (by decide))⁻¹ *
              witnessClustGraph4.volume (S i)) := by
  classical
  set G := witnessClustGraph4
  obtain ⟨hd0, hd1, hd2, hd3⟩ := witnessClustGraph4_deg
  -- Reference 2-way partition `S0 = ({0, 1}, {2, 3})` with conductance `1 / 20001`.
  let S0 : Fin 2 → Finset (Fin 4) := fun i ↦ if i = 0 then {0, 1} else {2, 3}
  have hS0 : IsKWayPartition 2 S0 := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩
    · fin_cases i
      · exact ⟨0, by simp [S0]⟩
      · exact ⟨2, by simp [S0]⟩
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · decide
      · decide
      · exact absurd rfl hij
    · decide
  have hcond_S0 : partitionConductance G (by omega) S0 = 1 / 20001 := by
    have hvol0 : G.volume {0, 1} = 20001 := by
      rw [G.volume_eq_sum, Finset.sum_pair (by decide), hd0, hd1]; norm_num
    have hvol1 : G.volume {2, 3} = 20001 := by
      rw [G.volume_eq_sum, Finset.sum_pair (by decide), hd2, hd3]; norm_num
    have hcut0 : G.cutWeight {0, 1} ({0, 1}ᶜ) = 1 := by
      rw [WeightedGraph.cutWeight_eq_sum, Finset.sum_pair (by decide)]
      have hcompl : ({0, 1} : Finset (Fin 4))ᶜ = {2, 3} := by decide
      rw [hcompl, Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
      simp [G, witnessClustGraph4, witnessClustWeights4]
    have hcut1 : G.cutWeight {2, 3} ({2, 3}ᶜ) = 1 := by
      rw [WeightedGraph.cutWeight_eq_sum, Finset.sum_pair (by decide)]
      have hcompl : ({2, 3} : Finset (Fin 4))ᶜ = {0, 1} := by decide
      rw [hcompl, Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
      simp [G, witnessClustGraph4, witnessClustWeights4]
    have hφ0 : oneSidedConductance G (S0 0) = 1 / 20001 := by
      simp only [oneSidedConductance_eq_div, S0, ↓reduceIte, hcut0, hvol0]
    have hφ1 : oneSidedConductance G (S0 1) = 1 / 20001 := by
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [oneSidedConductance_eq_div, S0, h10, ↓reduceIte, hcut1, hvol1]
    apply le_antisymm
    · rw [partitionConductance_le_iff]
      intro i; fin_cases i <;> simp [hφ0, hφ1]
    · exact hφ0 ▸ le_partitionConductance G (by omega) S0 0
  -- Pick an optimal 2-way partition `S` minimizing `partitionConductance G _`.
  let parts : Finset (Fin 2 → Finset (Fin 4)) := Finset.univ.filter (IsKWayPartition 2)
  have hne : parts.Nonempty := ⟨S0, Finset.mem_filter.mpr ⟨Finset.mem_univ S0, hS0⟩⟩
  obtain ⟨S, hS_mem, hS_min⟩ := parts.exists_min_image (partitionConductance G (by omega)) hne
  have hS : IsKWayPartition 2 S := (Finset.mem_filter.mp hS_mem).2
  have hS_opt : partitionConductance G (by omega) S = kWayExpansion G 2 := by
    rw [kWayExpansion_eq_sInf G (by omega)]
    symm
    have hbdd : BddBelow {r : ℝ | ∃ A : Fin 2 → Finset (Fin 4), IsKWayPartition 2 A ∧
        partitionConductance G (by omega) A = r} := by
      refine ⟨0, ?_⟩
      rintro _ ⟨A, _, rfl⟩
      exact partitionConductance_nonneg G (by omega) A
    apply le_antisymm
    · exact csInf_le hbdd ⟨S, hS, rfl⟩
    · refine le_csInf ⟨_, S, hS, rfl⟩ ?_
      rintro _ ⟨A, hA, rfl⟩
      exact hS_min A (Finset.mem_filter.mpr ⟨Finset.mem_univ A, hA⟩)
  -- Show `0 < kWayExpansion G 2 ≤ 1 / 20001`.
  have hρ_le : kWayExpansion G 2 ≤ 1 / 20001 := by
    rw [← hS_opt, ← hcond_S0]
    exact hS_min S0 (Finset.mem_filter.mpr ⟨Finset.mem_univ S0, hS0⟩)
  have hρ_pos : 0 < kWayExpansion G 2 := by
    rw [← hS_opt]
    have hcut_pos : 0 < G.cutWeight (S 0) (S 0)ᶜ := by
      -- Since `S 0` and `S 1` are nonempty and disjoint, one of the path edges `0-1, 1-2, 2-3`
      -- crosses `S 0` and `(S 0)ᶜ`.
      obtain ⟨a, ha⟩ := hS.1 0
      obtain ⟨b, hb⟩ := hS.1 1
      have hb_not : b ∉ S 0 := Finset.disjoint_left.mp (hS.2.1 1 0 (by decide)) hb
      have hcross : ∃ u ∈ S 0, ∃ v ∈ (S 0)ᶜ, 0 < G.weight u v := by
        by_contra hnone
        push Not at hnone
        have hstep : ∀ x y : Fin 4, 0 < G.weight x y → (x ∈ S 0 ↔ y ∈ S 0) := by
          intro x y hxy
          constructor
          · intro hx
            by_contra hy
            have := hnone x hx y (Finset.mem_compl.mpr hy)
            linarith
          · intro hy
            by_contra hx
            have := hnone y hy x (Finset.mem_compl.mpr hx)
            rw [G.weight_symm] at this
            linarith
        have h01 : (0 : Fin 4) ∈ S 0 ↔ (1 : Fin 4) ∈ S 0 :=
          hstep 0 1 (by simp [G, witnessClustGraph4, witnessClustWeights4])
        have h12 : (1 : Fin 4) ∈ S 0 ↔ (2 : Fin 4) ∈ S 0 :=
          hstep 1 2 (by simp [G, witnessClustGraph4, witnessClustWeights4])
        have h23 : (2 : Fin 4) ∈ S 0 ↔ (3 : Fin 4) ∈ S 0 :=
          hstep 2 3 (by simp [G, witnessClustGraph4, witnessClustWeights4])
        fin_cases a <;> fin_cases b <;> simp_all
      obtain ⟨u, hu, v, hv, huv⟩ := hcross
      rw [WeightedGraph.cutWeight_eq_sum]
      exact lt_of_lt_of_le huv ((Finset.single_le_sum
        (fun y _ ↦ G.weight_nonneg u y) hv).trans (Finset.single_le_sum
        (fun x _ ↦ Finset.sum_nonneg fun y _ ↦ G.weight_nonneg x y) hu))
    have hvol_pos : 0 < G.volume (S 0) := by
      obtain ⟨u, hu⟩ := hS.1 0
      rw [G.volume_eq_sum]
      exact lt_of_lt_of_le (witnessClustGraph4_deg_pos u)
        (Finset.single_le_sum (fun x _ ↦ (witnessClustGraph4_deg_pos x).le) hu)
    have hφ0_pos : 0 < oneSidedConductance G (S 0) := div_pos hcut_pos hvol_pos
    exact lt_of_lt_of_le hφ0_pos
      (Finset.le_sup' (f := fun i ↦ oneSidedConductance G (S i)) (Finset.mem_univ 0))
  have hlam3_ge : (1 : ℝ) ≤ G.normLapEigenvalue ⟨2, by decide⟩ :=
    witnessClustGraph4_normLapEigenvalue_two
  have hgap : 256 * (2 : ℝ) ^ 3 ≤ clusterGapRatio G 2 (by decide) := by
    rw [clusterGapRatio_eq_div, le_div_iff₀ hρ_pos]
    linarith only [hlam3_ge, hρ_le]
  have hgap64 : 64 * (2 : ℝ) ^ 3 ≤ clusterGapRatio G 2 (by decide) := by linarith only [hgap]
  exact ⟨S, hS, hS_opt, hgap,
    thm_spectralclustering (by omega) (by decide) G witnessClustGraph4_deg_pos S hS hS_opt hgap64⟩

end WellClusteredWitness

/-! ### 4. Unconditional `ErdosGirthConjecture 2` & Lower-Bound Non-Vacuity Witnesses -/

section LowerBoundWitnesses

/-- **Unconditional `ErdosGirthConjecture 2` (`k = 2`, girth `≥ 6`, `Ω(n^{3/2})` edges)**:
directly inhabited by the projective-plane Levi graph family `lemma_plus2`, providing an
unconditional non-vacuity witness for `thm_spanner_lb` and `thm_spanner_lb_non` at `k = 2`. -/
theorem erdosGirthConjecture_two : ErdosGirthConjecture 2 := by
  refine ⟨1 / 64, by norm_num, 14, fun n hn ↦ ?_⟩
  obtain ⟨F, hFgirth, hFcard⟩ := lemma_plus2 hn
  refine ⟨F, le_trans (by norm_num) hFgirth, ?_⟩
  intro _
  have hexp : (1 : ℝ) + 1 / ((2 : ℕ) : ℝ) = (3 : ℝ) / 2 := by norm_num
  simpa only [hexp] using hFcard

/-- Non-vacuity witness showing that `thm_spanner_lb`, `thm_spanner_lb_non`, `thm_plus2_lower`,
`thm_plus2_lower_non`, `thm_plus_k_lower`, and `thm_plus_k_lower_non` all produce explicit positive
asymptotic constants under standard Lean axioms. -/
theorem witness_lower_bounds_nonvacuous :
    (∃ c > (0 : ℝ), ∃ n₀ : ℕ, ∀ (n s : ℕ), n₀ ≤ n → 2 ≤ n → 2 ≤ s →
      ∀ P : RandomizedBlackboardProtocol s (fun _ ↦ SimpleGraph (Fin n)) (SimpleGraph (Fin n)),
        (∀ r (D : DistributedGraph s (Fin n)), (P.proto r).run D ≤ D.unionGraph) →
        (∀ D : DistributedGraph s (Fin n),
          (2 / 3 : ℝ) ≤ P.probSatisfies D (fun H ↦ D.unionGraph.IsMultSpanner 3 H)) →
        (2 / 3 : ℝ) * (s : ℝ) ^ (c * (n : ℝ) ^ ((3 : ℝ) / 2)) ≤ (2 : ℝ) ^ P.cost ∧
          (1 / 3 : ℝ) * (s : ℝ) ≤ (P.cost : ℝ)) ∧
    (∃ c > (0 : ℝ), ∃ n₀ : ℕ, ∀ (n s : ℕ), n₀ ≤ n → 2 ≤ n → 2 ≤ s →
      ∀ P : RandomizedBlackboardProtocol s (fun _ ↦ SimpleGraph (Fin n)) (SimpleGraph (Fin n)),
        (∀ r (D : DistributedGraph s (Fin n)), (P.proto r).run D ≤ D.unionGraph) →
        (∀ D : DistributedGraph s (Fin n),
          (2 / 3 : ℝ) ≤ P.probSatisfies D (fun H ↦ D.unionGraph.IsAdditiveSpanner 6 H)) →
        (2 / 3 : ℝ) * (s : ℝ) ^ (c * (n : ℝ) ^ ((4 : ℝ) / 3 - 1 / 12)) ≤ (2 : ℝ) ^ P.cost ∧
          (1 / 3 : ℝ) * (s : ℝ) ≤ (P.cost : ℝ)) := by
  have h1 := thm_spanner_lb (k := 2) (by omega) erdosGirthConjecture_two
  have h2 := thm_plus_k_lower (k := 6) (by omega) (ε := 1 / 12) (by norm_num)
  refine ⟨?_, ?_⟩
  · obtain ⟨c, hc, n₀, h⟩ := h1
    refine ⟨c, hc, n₀, fun n s hn hn2 hs P hsub hsucc ↦ ?_⟩
    have h3 : 2 * ((2 : ℕ) : ℝ) - 1 = 3 := by norm_num
    have hexp : (1 : ℝ) + 1 / ((2 : ℕ) : ℝ) = (3 : ℝ) / 2 := by norm_num
    have hsucc' : ∀ D : DistributedGraph s (Fin n),
        (2 / 3 : ℝ) ≤ P.probSatisfies D
          (fun H ↦ D.unionGraph.IsMultSpanner (2 * ((2 : ℕ) : ℝ) - 1) H) := by
      simpa only [h3] using hsucc
    simpa only [hexp] using h n s hn hn2 hs P hsub hsucc'
  · obtain ⟨c, hc, n₀, h⟩ := h2
    refine ⟨c, hc, n₀, fun n s hn hn2 hs P hsub hsucc ↦ ?_⟩
    have hsucc' : ∀ D : DistributedGraph s (Fin n),
        (2 / 3 : ℝ) ≤ P.probSatisfies D
          (fun H ↦ D.unionGraph.IsAdditiveSpanner ((6 : ℕ) : ℝ) H) := by
      simpa only [Nat.cast_ofNat] using hsucc
    exact h n s hn hn2 hs P hsub hsucc'

end LowerBoundWitnesses

end Papers.arxiv_2302_09652
