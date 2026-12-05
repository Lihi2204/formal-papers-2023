module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Owusu Adu, Daniel Keliher, "Optimal
   transport for some symmetric, multidimensional integer partitions", arXiv:2310.10474,
   https://arxiv.org/abs/2310.10474. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_10474.Symmetry
public import TauCeti.MeasureTheory.OptimalTransport.Cost.CyclicalMonotonicity
public import TauCeti.MeasureTheory.OptimalTransport.Finite.CyclicalMonotonicity
public import TauCeti.MeasureTheory.OptimalTransport.GraphPlan.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Monge
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import PaperLib.MeasureTheory.OptimalTransport.BirkhoffMatching
import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Topology.MetricSpace.Polish
import TauCeti.MeasureTheory.OptimalTransport.Duality.SchachermayerTeichmann
import TauCeti.MeasureTheory.OptimalTransport.Finite.Duality

/-!
# Optimal Transport Framework, Cyclical Monotonicity, and Lattice Lower Bounds

This module formalizes Section 3 (`\label{sec:OT}`) of Daniel Owusu Adu and Daniel Keliher,
*"Optimal transport for some symmetric, multidimensional integer partitions"* (`arXiv:2310.10474`),
together with the Birkhoff–von Neumann empirical matching identities, Schachermayer–Teichmann
cyclical-monotonicity equivalence, `TauCeti.graphPlan` / `TauCeti.TransportMatrix` bridges, and
universal quantitative lattice lower bounds for `W₂²` and `W₁` between multidimensional partitions.

## Main declarations

1. **Discrete Kantorovich transportation plans and matrix-dimension erratum**:
   - `cellUniformPMF`, `cellUniformPMF_apply`, `PartitionTransportPlan`,
     `exists_optimal_partitionTransportPlan`, `isDiscreteCoupling_partitionTransportPlan`,
     `ncard_support_partitionMeasure`, `erratum_kantorovich_matrix_dim_mismatch`.
2. **$c$-Cyclical monotonicity and optimality**:
   - `kantorovich_optimal_support_cyclicallyMonotone`,
     `partitionTransportPlan_optimal_cyclicallyMonotone`.
3. **Euclidean costs, graph plans, and Birkhoff–von Neumann matching**:
   - `sqEuclidCost`, `sqEuclidCost_def`, `sqEuclidCost_apply`, `continuous_sqEuclidCost`,
     `euclidCost`, `euclidCost_def`, `euclidCost_apply`, `continuous_euclidCost`.
   - `inducedBijectionCoupling`, `inducedBijectionCoupling_def`,
     `isCoupling_inducedBijectionCoupling`, `lintegral_sqEuclidCost_inducedBijectionCoupling`,
     `lintegral_euclidCost_inducedBijectionCoupling`, `inducedBijectionCoupling_eq_graphPlan`.
   - `wassersteinEDist_partitionMeasure_sq_eq_iInf_bij`,
     `wassersteinEDist_partitionMeasure_one_eq_iInf_bij`,
     `isOptimalBijection_iff_cyclicallyMonotone`, `exists_optimalBijection_partitionMeasure`.
4. **Universal quantitative lattice lower bounds**:
   - `one_le_dist_sq_cellPoint_of_ne`, `two_le_dist_sq_cellPoint_of_sdiff`,
     `two_mul_card_sdiff_le_sum_dist_sq_of_equiv`, `sqrt_two_mul_card_sdiff_le_sum_dist_of_equiv`,
     `two_mul_card_sdiff_div_le_wassersteinEDist_sq`,
     `sqrt_two_mul_card_sdiff_div_le_wassersteinEDist_one`,
     `two_mul_card_sdiff_div_le_partitionTransportPlan_cost_sq`,
     `sqrt_two_mul_card_sdiff_div_le_partitionTransportPlan_cost_one`.

## Source correspondence

- Section 3 (`\label{sec:OT}`), Equations `\eqref{eq:into2}`–`\eqref{eq:begset2}`:
  `cellUniformPMF`, `PartitionTransportPlan`, `exists_optimal_partitionTransportPlan`,
  `erratum_kantorovich_matrix_dim_mismatch`.
- Section 3, Definition 3.1 & Theorem 3.1 (`\label{thm: CCM}`):
  `kantorovich_optimal_support_cyclicallyMonotone`,
  `partitionTransportPlan_optimal_cyclicallyMonotone`.
- Birkhoff–von Neumann empirical matching and Schachermayer–Teichmann optimality equivalence:
  `inducedBijectionCoupling`, `inducedBijectionCoupling_eq_graphPlan`,
  `wassersteinEDist_partitionMeasure_sq_eq_iInf_bij`,
  `wassersteinEDist_partitionMeasure_one_eq_iInf_bij`,
  `isOptimalBijection_iff_cyclicallyMonotone`, `exists_optimalBijection_partitionMeasure`.
- Quantitative lattice lower bounds:
  `one_le_dist_sq_cellPoint_of_ne`, `two_le_dist_sq_cellPoint_of_sdiff`,
  `two_mul_card_sdiff_le_sum_dist_sq_of_equiv`, `sqrt_two_mul_card_sdiff_le_sum_dist_of_equiv`,
  `two_mul_card_sdiff_div_le_wassersteinEDist_sq`,
  `sqrt_two_mul_card_sdiff_div_le_wassersteinEDist_one`,
  `two_mul_card_sdiff_div_le_partitionTransportPlan_cost_sq`,
  `sqrt_two_mul_card_sdiff_div_le_partitionTransportPlan_cost_one`.

## Design notes

- Section 3 (`\eqref{eq:begset2}`) writes the set of discrete transport plans
  $\Pi(\delta_\pi, \delta_{\mathrm{sym}_\sigma(\pi)})$ as matrices in
  $\mathbb{R}^{(m+1) \times (m+1)}$. However, for $\pi \in \mathcal{P}_m(n)$, the empirical
  measure $\delta_\pi$ is uniformly supported on the $n$ lattice cells of $\pi$ rather than on
  $m + 1$ points. On `fig3Partition : MultiDimPartition 2 6` ($m = 2$, $n = 6$), the support of
  `partitionMeasure fig3Partition` has cardinality $6 \neq 2 + 1$
  (`erratum_kantorovich_matrix_dim_mismatch`), so discrete transport plans are $n \times n$
  matrices (`PartitionTransportPlan π₁ π₂`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2310_10474

/-! ### 1. Discrete Kantorovich transportation plans and matrix-dimension erratum -/

/-- The uniform probability mass function on the `n` cells of `π : MultiDimPartition m n`,
assigning probability `n⁻¹` to each cell. -/
def cellUniformPMF {m n : ℕ} [NeZero n] (π : MultiDimPartition m n) :
    PMF π.diagram.cells :=
  PMF.ofFintype (fun _ ↦ (n : ℝ≥0∞)⁻¹) <| by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      ← MultidimYoungDiagram.volume_def, π.volume_eq, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 (NeZero.ne n)) (ENNReal.natCast_ne_top n)

/-- Evaluation of `cellUniformPMF` at a cell of `π`. -/
@[simp, grind =]
theorem cellUniformPMF_apply {m n : ℕ} [NeZero n] (π : MultiDimPartition m n)
    (c : π.diagram.cells) :
    cellUniformPMF π c = (n : ℝ≥0∞)⁻¹ :=
  rfl

/-- A discrete Kantorovich transportation plan between two `m`-dimensional partitions `π₁` and
`π₂` of `n`, represented as an `n × n` nonnegative transportation matrix with uniform marginals
`cellUniformPMF π₁` and `cellUniformPMF π₂`. -/
abbrev PartitionTransportPlan {m n : ℕ} [NeZero n] (π₁ π₂ : MultiDimPartition m n) :=
  TauCeti.TransportMatrix (cellUniformPMF π₁) (cellUniformPMF π₂)

/-- Existence of an optimal discrete transportation plan in `PartitionTransportPlan π₁ π₂` for
any real-valued ground cost on cell pairs. -/
theorem exists_optimal_partitionTransportPlan {m n : ℕ} [NeZero n]
    (π₁ π₂ : MultiDimPartition m n) (c : π₁.diagram.cells × π₂.diagram.cells → ℝ) :
    ∃ A : PartitionTransportPlan π₁ π₂, ∀ B : PartitionTransportPlan π₁ π₂,
      A.cost c ≤ B.cost c :=
  TauCeti.TransportMatrix.exists_forall_cost_le c (cellUniformPMF π₁) (cellUniformPMF π₂)

/-- Every `PartitionTransportPlan π₁ π₂` yields a `MeasureTheory.IsDiscreteCoupling` with uniform
weights `n⁻¹`. -/
theorem isDiscreteCoupling_partitionTransportPlan {m n : ℕ} [NeZero n]
    {π₁ π₂ : MultiDimPartition m n} (A : PartitionTransportPlan π₁ π₂) :
    MeasureTheory.IsDiscreteCoupling
      (fun _ : π₁.diagram.cells ↦ (n : ℝ)⁻¹)
      (fun _ : π₂.diagram.cells ↦ (n : ℝ)⁻¹)
      (fun c₁ c₂ ↦ A.toRealFun (c₁, c₂)) := by
  refine ⟨fun c₁ c₂ ↦ A.toRealFun_nonneg (c₁, c₂), fun c₁ ↦ ?_, fun c₂ ↦ ?_⟩
  · simpa [cellUniformPMF_apply] using A.sum_toRealFun_row c₁
  · simpa [cellUniformPMF_apply] using A.sum_toRealFun_col c₂

/-- For `[NeZero n]`, the topological support of `partitionMeasure π` has cardinality `n`. -/
theorem ncard_support_partitionMeasure {m n : ℕ} [NeZero n] (π : MultiDimPartition m n) :
    (partitionMeasure π).support.ncard = n := by
  rw [support_partitionMeasure, Set.ncard_image_of_injective _ cellPoint_injective,
    Set.ncard_coe_finset, ← MultidimYoungDiagram.volume_def, π.volume_eq]

/-- Erratum witness for the discrete Kantorovich matrix dimension: for `fig3Partition` with
`m = 2` and `n = 6`, the support of `partitionMeasure fig3Partition` has cardinality `6 ≠ 2 + 1`,
so discrete transport plans live in `ℝ^{n × n}` rather than `ℝ^{(m + 1) × (m + 1)}`. -/
theorem erratum_kantorovich_matrix_dim_mismatch :
    (partitionMeasure fig3Partition).support.ncard = 6 ∧
      (partitionMeasure fig3Partition).support.ncard ≠ 2 + 1 := by
  have hcard : (partitionMeasure fig3Partition).support.ncard = 6 :=
    ncard_support_partitionMeasure fig3Partition
  exact ⟨hcard, by omega⟩

/-! ### 2. Cyclical monotonicity of optimal transport plans -/

/-- Every optimal Kantorovich coupling of finite total cost for a continuous extended-nonnegative
cost on a Polish space has `c`-cyclically monotone topological support. -/
theorem kantorovich_optimal_support_cyclicallyMonotone {X : Type*}
    [PseudoEMetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {c : X × X → ℝ≥0∞} (hc : Continuous c) {μ ν : Measure X} [IsFiniteMeasure μ]
    {γ : Measure (X × X)} (hfin : TauCeti.transportCost c μ ν ≠ ∞)
    (hopt : TauCeti.IsOptimalCoupling c γ μ ν) :
    TauCeti.IsCyclicallyMonotone c γ.support :=
  hopt.isCyclicallyMonotone_support hc hfin

/-- Every cost-minimizing discrete transport plan `A : PartitionTransportPlan π₁ π₂` for a
nonnegative real cost `c` has `c`-cyclically monotone support. -/
theorem partitionTransportPlan_optimal_cyclicallyMonotone {m n : ℕ} [NeZero n]
    {π₁ π₂ : MultiDimPartition m n} (A : PartitionTransportPlan π₁ π₂)
    (c : π₁.diagram.cells × π₂.diagram.cells → ℝ) (hc : ∀ q, 0 ≤ c q)
    (hA : ∀ B : PartitionTransportPlan π₁ π₂, A.cost c ≤ B.cost c) :
    TauCeti.IsCyclicallyMonotone (fun q ↦ ENNReal.ofReal (c q)) A.toPMF.support :=
  A.isCyclicallyMonotone_toPMF_support_of_forall_cost_le c hc hA

/-! ### 3. Euclidean costs, graph plans, and Birkhoff–von Neumann matching -/

/-- Squared Euclidean ground cost `(x, y) ↦ edist x y ^ 2` on `ℝ^d × ℝ^d`. -/
def sqEuclidCost (d : ℕ) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
  fun z ↦ edist z.1 z.2 ^ 2

/-- Definitional equation for `sqEuclidCost`. -/
theorem sqEuclidCost_def (d : ℕ) :
    sqEuclidCost d =
      fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ edist z.1 z.2 ^ 2 :=
  rfl

/-- Evaluation of `sqEuclidCost`. -/
@[simp, grind =]
theorem sqEuclidCost_apply (d : ℕ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    sqEuclidCost d z = edist z.1 z.2 ^ 2 :=
  rfl

/-- Continuity of `sqEuclidCost d`. -/
theorem continuous_sqEuclidCost (d : ℕ) : Continuous (sqEuclidCost d) := by
  have heq : sqEuclidCost d =
      fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        edist z.1 z.2 ^ (2 : ℝ) := by
    ext z
    simp
  rw [heq]
  exact ENNReal.continuous_rpow_const.comp continuous_edist

/-- Euclidean ground cost `(x, y) ↦ edist x y` on `ℝ^d × ℝ^d`. -/
def euclidCost (d : ℕ) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
  fun z ↦ edist z.1 z.2

/-- Definitional equation for `euclidCost`. -/
theorem euclidCost_def (d : ℕ) :
    euclidCost d =
      fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ edist z.1 z.2 :=
  rfl

/-- Evaluation of `euclidCost`. -/
@[simp, grind =]
theorem euclidCost_apply (d : ℕ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    euclidCost d z = edist z.1 z.2 :=
  rfl

/-- Continuity of `euclidCost d`. -/
theorem continuous_euclidCost (d : ℕ) : Continuous (euclidCost d) :=
  continuous_edist

/-- The uniform coupling measure on `ℝ^{m+1} × ℝ^{m+1}` induced by a bijection
`τ : π₁.diagram.cells ≃ π₂.diagram.cells` between the cells of two partitions of `n`. -/
def inducedBijectionCoupling {m n : ℕ} (π₁ π₂ : MultiDimPartition m n)
    (τ : π₁.diagram.cells ≃ π₂.diagram.cells) :
    Measure (EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1))) :=
  MeasureTheory.uniformProbMeasure
    (fun c : π₁.diagram.cells ↦ (cellPoint c.1, cellPoint (τ c).1))

/-- Definitional equation for `inducedBijectionCoupling`. -/
theorem inducedBijectionCoupling_def {m n : ℕ} (π₁ π₂ : MultiDimPartition m n)
    (τ : π₁.diagram.cells ≃ π₂.diagram.cells) :
    inducedBijectionCoupling π₁ π₂ τ =
      MeasureTheory.uniformProbMeasure
        (fun c : π₁.diagram.cells ↦ (cellPoint c.1, cellPoint (τ c).1)) :=
  rfl

private lemma card_cells_eq {m n : ℕ} (π : MultiDimPartition m n) :
    Fintype.card π.diagram.cells = n := by
  rw [Fintype.card_coe, ← MultidimYoungDiagram.volume_def, π.volume_eq]

private lemma inv_natCast_eq_ofReal (n : ℕ) [NeZero n] :
    (n : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((n : ℝ)⁻¹) := by
  rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 (NeZero.pos n)), ENNReal.ofReal_natCast]

private lemma inducedBijectionCoupling_eq_sum_dirac {m n : ℕ}
    (π₁ π₂ : MultiDimPartition m n) (τ : π₁.diagram.cells ≃ π₂.diagram.cells) :
    inducedBijectionCoupling π₁ π₂ τ =
      ∑ c : π₁.diagram.cells,
        ENNReal.ofReal ((n : ℝ)⁻¹) • Measure.dirac (cellPoint c.1, cellPoint (τ c).1) := by
  rw [inducedBijectionCoupling_def, MeasureTheory.uniformProbMeasure_def,
    MeasureTheory.finiteProbMeasure_def, card_cells_eq π₁]

private lemma map_finset_sum_smul_dirac {α X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (s : Finset α) (w : α → ℝ) (x : α → X) {f : X → Y} (hf : Measurable f) :
    (∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (x i)).map f =
      ∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (f (x i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
      have hfin : IsFiniteMeasure (∑ j ∈ t, ENNReal.ofReal (w j) • Measure.dirac (x j)) :=
        ⟨by simp [ENNReal.sum_lt_top]⟩
      rw [Finset.sum_insert hi, Finset.sum_insert hi, Measure.map_add _ _ hf,
        Measure.map_smul _ hf.aemeasurable, Measure.map_dirac' hf, ih]

/-- Every cell bijection `τ : π₁.diagram.cells ≃ π₂.diagram.cells` induces a coupling of
`partitionMeasure π₁` and `partitionMeasure π₂`. -/
theorem isCoupling_inducedBijectionCoupling {m n : ℕ} (π₁ π₂ : MultiDimPartition m n)
    (τ : π₁.diagram.cells ≃ π₂.diagram.cells) :
    TauCeti.IsCoupling (inducedBijectionCoupling π₁ π₂ τ)
      (partitionMeasure π₁) (partitionMeasure π₂) := by
  constructor
  · rw [Measure.fst, inducedBijectionCoupling_eq_sum_dirac, partitionMeasure_eq_sum_dirac,
      ← Finset.sum_coe_sort π₁.diagram.cells
        (fun c ↦ ENNReal.ofReal ((n : ℝ)⁻¹) • Measure.dirac (cellPoint c))]
    simpa using map_finset_sum_smul_dirac Finset.univ (fun _ ↦ (n : ℝ)⁻¹)
      (fun c : π₁.diagram.cells ↦ (cellPoint c.1, cellPoint (τ c).1)) measurable_fst
  · rw [Measure.snd, inducedBijectionCoupling_eq_sum_dirac, partitionMeasure_eq_sum_dirac,
      ← Finset.sum_coe_sort π₂.diagram.cells
        (fun c ↦ ENNReal.ofReal ((n : ℝ)⁻¹) • Measure.dirac (cellPoint c))]
    refine (map_finset_sum_smul_dirac Finset.univ (fun _ ↦ (n : ℝ)⁻¹)
      (fun c : π₁.diagram.cells ↦ (cellPoint c.1, cellPoint (τ c).1)) measurable_snd).trans ?_
    exact τ.sum_comp (fun c : π₂.diagram.cells ↦
      ENNReal.ofReal ((n : ℝ)⁻¹) • Measure.dirac (cellPoint c.1))

private lemma lintegral_inducedBijectionCoupling {m n : ℕ}
    (π₁ π₂ : MultiDimPartition m n) (τ : π₁.diagram.cells ≃ π₂.diagram.cells)
    (g : EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1)) → ℝ≥0∞) :
    ∫⁻ z, g z ∂(inducedBijectionCoupling π₁ π₂ τ) =
      (n : ℝ≥0∞)⁻¹ * ∑ c : π₁.diagram.cells, g (cellPoint c.1, cellPoint (τ c).1) := by
  rw [inducedBijectionCoupling_def, MeasureTheory.uniformProbMeasure_def,
    MeasureTheory.lintegral_finiteProbMeasure, card_cells_eq π₁, ← Finset.mul_sum]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hempty : IsEmpty π₁.diagram.cells := Fintype.card_eq_zero_iff.1 (card_cells_eq π₁)
    simp
  · rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 hn), ENNReal.ofReal_natCast]

/-- Exact Lebesgue integral of `sqEuclidCost (m + 1)` against `inducedBijectionCoupling π₁ π₂ τ`. -/
theorem lintegral_sqEuclidCost_inducedBijectionCoupling {m n : ℕ}
    (π₁ π₂ : MultiDimPartition m n) (τ : π₁.diagram.cells ≃ π₂.diagram.cells) :
    ∫⁻ z, sqEuclidCost (m + 1) z ∂(inducedBijectionCoupling π₁ π₂ τ) =
      (n : ℝ≥0∞)⁻¹ * ∑ c : π₁.diagram.cells, edist (cellPoint c.1) (cellPoint (τ c).1) ^ 2 :=
  lintegral_inducedBijectionCoupling π₁ π₂ τ (sqEuclidCost (m + 1))

/-- Exact Lebesgue integral of `euclidCost (m + 1)` against `inducedBijectionCoupling π₁ π₂ τ`. -/
theorem lintegral_euclidCost_inducedBijectionCoupling {m n : ℕ}
    (π₁ π₂ : MultiDimPartition m n) (τ : π₁.diagram.cells ≃ π₂.diagram.cells) :
    ∫⁻ z, euclidCost (m + 1) z ∂(inducedBijectionCoupling π₁ π₂ τ) =
      (n : ℝ≥0∞)⁻¹ * ∑ c : π₁.diagram.cells, edist (cellPoint c.1) (cellPoint (τ c).1) :=
  lintegral_inducedBijectionCoupling π₁ π₂ τ (euclidCost (m + 1))

/-- Whenever a measurable map `f` agrees with `cellPoint ∘ τ` on the cells of `π₁`,
`inducedBijectionCoupling π₁ π₂ τ` coincides with `TauCeti.graphPlan f (partitionMeasure π₁)`. -/
theorem inducedBijectionCoupling_eq_graphPlan {m n : ℕ}
    (π₁ π₂ : MultiDimPartition m n) (τ : π₁.diagram.cells ≃ π₂.diagram.cells)
    {f : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    (hf_meas : Measurable f)
    (hf_eq : ∀ c : π₁.diagram.cells, f (cellPoint c.1) = cellPoint (τ c).1) :
    inducedBijectionCoupling π₁ π₂ τ =
      TauCeti.graphPlan f (partitionMeasure π₁) := by
  rw [TauCeti.graphPlan_def, inducedBijectionCoupling_eq_sum_dirac, partitionMeasure_eq_sum_dirac,
    ← Finset.sum_coe_sort π₁.diagram.cells
      (fun c ↦ ENNReal.ofReal ((n : ℝ)⁻¹) • Measure.dirac (cellPoint c)),
    map_finset_sum_smul_dirac (f := fun x ↦ (x, f x)) Finset.univ (fun _ ↦ (n : ℝ)⁻¹)
      (fun c : π₁.diagram.cells ↦ cellPoint c.1) (measurable_id.prodMk hf_meas)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp [hf_eq c]

private def permEquivCellEquiv {α β : Type*} {n : ℕ} (e₁ : Fin n ≃ α) (e₂ : Fin n ≃ β) :
    Equiv.Perm (Fin n) ≃ (α ≃ β) where
  toFun σ := (e₁.symm.trans σ).trans e₂
  invFun τ := (e₁.trans τ).trans e₂.symm
  left_inv σ := by ext i; simp
  right_inv τ := by ext a; simp

private lemma partitionMeasure_eq_empiricalMeasure {m n : ℕ} [NeZero n]
    (π : MultiDimPartition m n) (e : Fin n ≃ π.diagram.cells) :
    partitionMeasure π =
      (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin n ↦ cellPoint (e i).1) :
        Measure (EuclideanSpace ℝ (Fin (m + 1)))) := by
  rw [TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, partitionMeasure_eq_sum_dirac,
    ← Finset.sum_coe_sort π.diagram.cells
      (fun c ↦ ENNReal.ofReal ((n : ℝ)⁻¹) • Measure.dirac (cellPoint c))]
  refine (e.sum_comp (fun c : π.diagram.cells ↦
    ENNReal.ofReal ((n : ℝ)⁻¹) • Measure.dirac (cellPoint c.1))).symm.trans ?_
  exact Finset.sum_congr rfl fun i _ ↦ by simp [← inv_natCast_eq_ofReal n]

private lemma iInf_perm_le_sum_of_isDiscreteCoupling {n : ℕ} [NeZero n]
    (costFn : Fin n → Fin n → ℝ≥0∞) {W : Fin n → Fin n → ℝ}
    (hW : MeasureTheory.IsDiscreteCoupling (fun _ ↦ (n : ℝ)⁻¹) (fun _ ↦ (n : ℝ)⁻¹) W) :
    (⨅ σ : Equiv.Perm (Fin n), (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, costFn i (σ i)) ≤
      ∑ i : Fin n, ∑ j : Fin n, ENNReal.ofReal (W i j) * costFn i j := by
  classical
  have hNpos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ (n : ℝ) * W i j
  have hM : M ∈ doublyStochastic ℝ (Fin n) := by
    rw [mem_doublyStochastic_iff_sum]
    exact ⟨fun i j ↦ mul_nonneg hNpos.le (hW.nonneg i j),
      fun i ↦ by simp [M, ← Finset.mul_sum, hW.sum_snd i, mul_inv_cancel₀ hNpos.ne'],
      fun j ↦ by simp [M, ← Finset.mul_sum, hW.sum_fst j, mul_inv_cancel₀ hNpos.ne']⟩
  obtain ⟨c, hc_nonneg, hc_sum, hc_eq⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM
  have hW_eq : ∀ i j, W i j = ∑ σ : Equiv.Perm (Fin n),
      c σ * (if σ i = j then (n : ℝ)⁻¹ else 0) := fun i j ↦ by
    have hij := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ ↦ (n : ℝ)⁻¹ * A i j) hc_eq.symm
    simp only [M, Matrix.of_apply, inv_mul_cancel_left₀ hNpos.ne',
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, PEquiv.toMatrix_apply,
      Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, Finset.mul_sum] at hij
    rw [hij]
    exact Finset.sum_congr rfl fun σ _ ↦ by split_ifs <;> ring
  have hterm : ∀ i j, ENNReal.ofReal (W i j) * costFn i j =
      ∑ σ : Equiv.Perm (Fin n), ENNReal.ofReal (c σ) *
        ((n : ℝ≥0∞)⁻¹ * (if σ i = j then costFn i j else 0)) := fun i j ↦ by
    rw [hW_eq i j, ENNReal.ofReal_sum_of_nonneg (fun σ _ ↦
      mul_nonneg (hc_nonneg σ) (by split_ifs <;> positivity)), Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    split_ifs
    · rw [ENNReal.ofReal_mul (hc_nonneg σ), ← inv_natCast_eq_ofReal n, mul_assoc]
    · simp
  have hdecomp :
      (∑ i : Fin n, ∑ j : Fin n, ENNReal.ofReal (W i j) * costFn i j) =
        ∑ σ : Equiv.Perm (Fin n),
          ENNReal.ofReal (c σ) * ((n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, costFn i (σ i)) := by
    simp_rw [hterm]
    trans ∑ i : Fin n, ∑ σ : Equiv.Perm (Fin n), ∑ j : Fin n,
        ENNReal.ofReal (c σ) * ((n : ℝ≥0∞)⁻¹ * (if σ i = j then costFn i j else 0))
    · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single (σ i) (fun j _ hj ↦ by simp [hj.symm])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp
  rw [hdecomp]
  calc
    ⨅ τ : Equiv.Perm (Fin n), (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, costFn i (τ i)
        = (∑ σ : Equiv.Perm (Fin n), ENNReal.ofReal (c σ)) *
            ⨅ τ : Equiv.Perm (Fin n), (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, costFn i (τ i) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun σ _ ↦ hc_nonneg σ), hc_sum, ENNReal.ofReal_one,
            one_mul]
    _ = ∑ σ : Equiv.Perm (Fin n), ENNReal.ofReal (c σ) *
          ⨅ τ : Equiv.Perm (Fin n), (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, costFn i (τ i) :=
        Finset.sum_mul _ _ _
    _ ≤ ∑ σ : Equiv.Perm (Fin n),
          ENNReal.ofReal (c σ) * ((n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, costFn i (σ i)) :=
        Finset.sum_le_sum fun σ _ ↦ mul_le_mul_right (iInf_le _ σ) _

/-- **Birkhoff–von Neumann squared `2`-Wasserstein matching identity**: for `n ≥ 1`, the
squared `2`-Wasserstein distance between `partitionMeasure π₁` and `partitionMeasure π₂` equals
the minimum average squared Euclidean distance over bijections between their cells. -/
theorem wassersteinEDist_partitionMeasure_sq_eq_iInf_bij {m n : ℕ} [NeZero n]
    (π₁ π₂ : MultiDimPartition m n) :
    TauCeti.wassersteinEDist 2 (partitionMeasure π₁) (partitionMeasure π₂) ^ 2 =
      ⨅ τ : π₁.diagram.cells ≃ π₂.diagram.cells,
        (n : ℝ≥0∞)⁻¹ * ∑ c : π₁.diagram.cells, edist (cellPoint c.1) (cellPoint (τ c).1) ^ 2 := by
  let e₁ : Fin n ≃ π₁.diagram.cells := (Fintype.equivFinOfCardEq (card_cells_eq π₁)).symm
  let e₂ : Fin n ≃ π₂.diagram.cells := (Fintype.equivFinOfCardEq (card_cells_eq π₂)).symm
  rw [partitionMeasure_eq_empiricalMeasure π₁ e₁, partitionMeasure_eq_empiricalMeasure π₂ e₂,
    MeasureTheory.wassersteinEDist_two_empiricalMeasureOfFintype_sq]
  refine Equiv.iInf_congr (permEquivCellEquiv e₁ e₂) fun σ ↦ ?_
  congr 1
  simpa [permEquivCellEquiv] using (e₁.sum_comp (fun c : π₁.diagram.cells ↦
    edist (cellPoint c.1) (cellPoint (permEquivCellEquiv e₁ e₂ σ c).1) ^ 2)).symm

/-- **Birkhoff–von Neumann `1`-Wasserstein matching identity**: for `n ≥ 1`, the `1`-Wasserstein
distance between `partitionMeasure π₁` and `partitionMeasure π₂` equals the minimum average
Euclidean distance over bijections between their cells. -/
theorem wassersteinEDist_partitionMeasure_one_eq_iInf_bij {m n : ℕ} [NeZero n]
    (π₁ π₂ : MultiDimPartition m n) :
    TauCeti.wassersteinEDist 1 (partitionMeasure π₁) (partitionMeasure π₂) =
      ⨅ τ : π₁.diagram.cells ≃ π₂.diagram.cells,
        (n : ℝ≥0∞)⁻¹ * ∑ c : π₁.diagram.cells, edist (cellPoint c.1) (cellPoint (τ c).1) := by
  refine le_antisymm (le_iInf fun τ ↦ ?_) ?_
  · have hle := TauCeti.wassersteinEDist_rpow_le_lintegral
      (X := EuclideanSpace ℝ (Fin (m + 1))) measurable_edist one_ne_zero ENNReal.one_ne_top
      (isCoupling_inducedBijectionCoupling π₁ π₂ τ)
    have hle' : TauCeti.wassersteinEDist 1 (partitionMeasure π₁) (partitionMeasure π₂) ≤
        ∫⁻ z, euclidCost (m + 1) z ∂(inducedBijectionCoupling π₁ π₂ τ) := by
      simpa using hle
    exact hle'.trans_eq (lintegral_euclidCost_inducedBijectionCoupling π₁ π₂ τ)
  · let e₁ : Fin n ≃ π₁.diagram.cells := (Fintype.equivFinOfCardEq (card_cells_eq π₁)).symm
    let e₂ : Fin n ≃ π₂.diagram.cells := (Fintype.equivFinOfCardEq (card_cells_eq π₂)).symm
    let x : Fin n → EuclideanSpace ℝ (Fin (m + 1)) := fun i ↦ cellPoint (e₁ i).1
    let y : Fin n → EuclideanSpace ℝ (Fin (m + 1)) := fun j ↦ cellPoint (e₂ j).1
    have hemp : ∀ z : Fin n → EuclideanSpace ℝ (Fin (m + 1)),
        (TauCeti.Probability.empiricalMeasureOfFintype z :
          Measure (EuclideanSpace ℝ (Fin (m + 1)))) =
          MeasureTheory.finiteProbMeasure z (fun _ ↦ (n : ℝ)⁻¹) := fun z ↦ by
      rw [TauCeti.Probability.empiricalMeasureOfFintype_toMeasure,
        MeasureTheory.finiteProbMeasure_def]
      simp [← inv_natCast_eq_ofReal n]
    have hw : MeasureTheory.IsWeightVec (fun _ : Fin n ↦ (n : ℝ)⁻¹) := by
      simp
    obtain ⟨W, hW, hWeq⟩ := MeasureTheory.exists_isDiscreteCoupling_wassersteinEDist_rpow_eq
      one_ne_zero ENNReal.one_ne_top x y hw hw
    simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hWeq
    rw [partitionMeasure_eq_empiricalMeasure π₁ e₁, partitionMeasure_eq_empiricalMeasure π₂ e₂,
      hemp x, hemp y, hWeq]
    refine (Equiv.iInf_congr (permEquivCellEquiv e₁ e₂) fun σ ↦ ?_).symm.trans_le
      (iInf_perm_le_sum_of_isDiscreteCoupling (fun i j ↦ edist (x i) (y j)) hW)
    congr 1
    simpa [permEquivCellEquiv, x, y] using (e₁.sum_comp (fun c : π₁.diagram.cells ↦
      edist (cellPoint c.1) (cellPoint (permEquivCellEquiv e₁ e₂ σ c).1))).symm

/-- A cell bijection `τ : π₁.diagram.cells ≃ π₂.diagram.cells` induces an optimal coupling for
`sqEuclidCost (m + 1)` if and only if the support of `inducedBijectionCoupling π₁ π₂ τ` is
`sqEuclidCost (m + 1)`-cyclically monotone. -/
theorem isOptimalBijection_iff_cyclicallyMonotone {m n : ℕ} [NeZero n]
    (π₁ π₂ : MultiDimPartition m n) (τ : π₁.diagram.cells ≃ π₂.diagram.cells) :
    TauCeti.IsOptimalCoupling (sqEuclidCost (m + 1))
        (inducedBijectionCoupling π₁ π₂ τ) (partitionMeasure π₁) (partitionMeasure π₂) ↔
      TauCeti.IsCyclicallyMonotone (sqEuclidCost (m + 1))
        (inducedBijectionCoupling π₁ π₂ τ).support := by
  have : IsProbabilityMeasure (partitionMeasure π₁) := isProbabilityMeasure_partitionMeasure π₁
  have : IsProbabilityMeasure (partitionMeasure π₂) := isProbabilityMeasure_partitionMeasure π₂
  constructor
  · intro hopt
    have hfin : TauCeti.transportCost (sqEuclidCost (m + 1))
        (partitionMeasure π₁) (partitionMeasure π₂) ≠ ∞ := by
      rw [← hopt.lintegral_eq, lintegral_sqEuclidCost_inducedBijectionCoupling]
      refine ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 (NeZero.ne n))) ?_
      exact ne_top_of_lt (ENNReal.sum_lt_top.2 fun c _ ↦ ENNReal.pow_lt_top (edist_lt_top _ _))
    exact kantorovich_optimal_support_cyclicallyMonotone (continuous_sqEuclidCost (m + 1)) hfin hopt
  · intro hcm
    exact (isCoupling_inducedBijectionCoupling π₁ π₂ τ).isOptimalCoupling_of_isCyclicallyMonotone
      (continuous_sqEuclidCost (m + 1)).measurable
      (fun z ↦ (ENNReal.pow_lt_top (edist_lt_top z.1 z.2)).ne) hcm
      (Measure.support_mem_ae (μ := inducedBijectionCoupling π₁ π₂ τ))

/-- For `n ≥ 1`, there exists a bijection `τ : π₁.diagram.cells ≃ π₂.diagram.cells` whose induced
coupling is optimal for `sqEuclidCost (m + 1)` and has `sqEuclidCost (m + 1)`-cyclically monotone
support. -/
theorem exists_optimalBijection_partitionMeasure {m n : ℕ} [NeZero n]
    (π₁ π₂ : MultiDimPartition m n) :
    ∃ τ : π₁.diagram.cells ≃ π₂.diagram.cells,
      TauCeti.IsOptimalCoupling (sqEuclidCost (m + 1))
        (inducedBijectionCoupling π₁ π₂ τ) (partitionMeasure π₁) (partitionMeasure π₂) ∧
      TauCeti.IsCyclicallyMonotone (sqEuclidCost (m + 1))
        (inducedBijectionCoupling π₁ π₂ τ).support := by
  classical
  have hcard : Fintype.card π₁.diagram.cells = Fintype.card π₂.diagram.cells := by
    rw [card_cells_eq π₁, card_cells_eq π₂]
  have hne : (Finset.univ : Finset (π₁.diagram.cells ≃ π₂.diagram.cells)).Nonempty :=
    ⟨Fintype.equivOfCardEq hcard, Finset.mem_univ _⟩
  let cost : (π₁.diagram.cells ≃ π₂.diagram.cells) → ℝ≥0∞ :=
    fun τ ↦ (n : ℝ≥0∞)⁻¹ * ∑ c : π₁.diagram.cells, edist (cellPoint c.1) (cellPoint (τ c).1) ^ 2
  obtain ⟨τ, _, hmin⟩ := Finset.exists_min_image Finset.univ cost hne
  have hcost : cost τ = ⨅ τ', cost τ' :=
    le_antisymm (le_iInf fun τ' ↦ hmin τ' (Finset.mem_univ _)) (iInf_le _ τ)
  have hbridge : TauCeti.transportCost (sqEuclidCost (m + 1))
      (partitionMeasure π₁) (partitionMeasure π₂) =
      TauCeti.wassersteinEDist 2 (partitionMeasure π₁) (partitionMeasure π₂) ^ 2 := by
    have h := TauCeti.wassersteinEDist_rpow_eq_transportCost
      (X := EuclideanSpace ℝ (Fin (m + 1))) measurable_edist two_ne_zero ENNReal.ofNat_ne_top
      (partitionMeasure π₁) (partitionMeasure π₂)
    have hcost_eq : (fun z : EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1)) ↦
        edist z.1 z.2 ^ (2 : ℝ≥0∞).toReal) = sqEuclidCost (m + 1) := by
      ext z
      simp
    rw [hcost_eq, ENNReal.toReal_ofNat, ENNReal.rpow_two] at h
    exact h.symm
  have hopt : TauCeti.IsOptimalCoupling (sqEuclidCost (m + 1))
      (inducedBijectionCoupling π₁ π₂ τ) (partitionMeasure π₁) (partitionMeasure π₂) := by
    refine ⟨isCoupling_inducedBijectionCoupling π₁ π₂ τ, ?_⟩
    rw [lintegral_sqEuclidCost_inducedBijectionCoupling, hbridge,
      wassersteinEDist_partitionMeasure_sq_eq_iInf_bij]
    exact hcost
  exact ⟨τ, hopt, (isOptimalBijection_iff_cyclicallyMonotone π₁ π₂ τ).1 hopt⟩

/-! ### 4. Universal quantitative lattice lower bounds -/

private lemma dist_sq_cellPoint_eq_sum {m : ℕ} (c₁ c₂ : Fin (m + 1) → ℕ) :
    dist (cellPoint c₁) (cellPoint c₂) ^ 2 =
      ∑ i : Fin (m + 1), ((c₁ i : ℝ) - (c₂ i : ℝ)) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.dist_eq, sq_abs, cellPoint_apply, cellPoint_apply]

private lemma one_le_coord_diff_sq_of_ne {a b : ℕ} (hne : a ≠ b) :
    (1 : ℝ) ≤ ((a : ℝ) - (b : ℝ)) ^ 2 := by
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have h1 : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hlt
    nlinarith
  · have h1 : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hlt
    nlinarith

/-- Distinct lattice cells `c₁ ≠ c₂` in `ℕ^{m+1}` have `cellPoint`s at squared Euclidean distance
at least `1` and Euclidean distance at least `1`. -/
theorem one_le_dist_sq_cellPoint_of_ne {m : ℕ} {c₁ c₂ : Fin (m + 1) → ℕ} (hne : c₁ ≠ c₂) :
    (1 : ℝ) ≤ dist (cellPoint c₁) (cellPoint c₂) ^ 2 ∧
      (1 : ℝ) ≤ dist (cellPoint c₁) (cellPoint c₂) := by
  obtain ⟨i, hi⟩ : ∃ i : Fin (m + 1), c₁ i ≠ c₂ i := by
    by_contra h
    push Not at h
    exact hne (funext h)
  have hsq : (1 : ℝ) ≤ dist (cellPoint c₁) (cellPoint c₂) ^ 2 := by
    rw [dist_sq_cellPoint_eq_sum]
    calc
      (1 : ℝ) ≤ ((c₁ i : ℝ) - (c₂ i : ℝ)) ^ 2 := one_le_coord_diff_sq_of_ne hi
      _ ≤ ∑ j : Fin (m + 1), ((c₁ j : ℝ) - (c₂ j : ℝ)) ^ 2 :=
          Finset.single_le_sum (f := fun j : Fin (m + 1) ↦ ((c₁ j : ℝ) - (c₂ j : ℝ)) ^ 2)
            (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  refine ⟨hsq, ?_⟩
  nlinarith [dist_nonneg (x := cellPoint c₁) (y := cellPoint c₂)]

/-- If `c₁ ∈ π₁ \ π₂` and `c₂ ∈ π₂ \ π₁` for two `m`-dimensional partitions `π₁` and `π₂` of
`n`, then `cellPoint c₁` and `cellPoint c₂` differ in at least two coordinates, hence lie at
squared Euclidean distance at least `2` and Euclidean distance at least `√2`. -/
theorem two_le_dist_sq_cellPoint_of_sdiff {m n : ℕ} (π₁ π₂ : MultiDimPartition m n)
    {c₁ c₂ : Fin (m + 1) → ℕ} (hc₁ : c₁ ∈ π₁) (hc₁' : c₁ ∉ π₂)
    (hc₂ : c₂ ∈ π₂) (hc₂' : c₂ ∉ π₁) :
    (2 : ℝ) ≤ dist (cellPoint c₁) (cellPoint c₂) ^ 2 ∧
      Real.sqrt 2 ≤ dist (cellPoint c₁) (cellPoint c₂) := by
  obtain ⟨i₁, hi₁⟩ : ∃ i₁ : Fin (m + 1), c₂ i₁ < c₁ i₁ := by
    by_contra h
    push Not at h
    exact hc₁' (π₂.mem_of_le h hc₂)
  obtain ⟨i₂, hi₂⟩ : ∃ i₂ : Fin (m + 1), c₁ i₂ < c₂ i₂ := by
    by_contra h
    push Not at h
    exact hc₂' (π₁.mem_of_le h hc₁)
  have hne : i₁ ≠ i₂ := fun heq ↦ by subst heq; omega
  have h1 : (1 : ℝ) ≤ ((c₁ i₁ : ℝ) - (c₂ i₁ : ℝ)) ^ 2 :=
    one_le_coord_diff_sq_of_ne hi₁.ne'
  have h2 : (1 : ℝ) ≤ ((c₁ i₂ : ℝ) - (c₂ i₂ : ℝ)) ^ 2 :=
    one_le_coord_diff_sq_of_ne hi₂.ne
  have hsq : (2 : ℝ) ≤ dist (cellPoint c₁) (cellPoint c₂) ^ 2 := by
    rw [dist_sq_cellPoint_eq_sum]
    have hsub : ({i₁, i₂} : Finset (Fin (m + 1))) ⊆ Finset.univ := Finset.subset_univ _
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun j _ _ ↦ sq_nonneg ((c₁ j : ℝ) - (c₂ j : ℝ)))
    rw [Finset.sum_pair hne] at hsum
    linarith
  refine ⟨hsq, ?_⟩
  rw [← Real.sqrt_sq (dist_nonneg (x := cellPoint c₁) (y := cellPoint c₂))]
  exact Real.sqrt_le_sqrt hsq

private lemma card_sdiff_lower_bound_of_equiv {m n : ℕ}
    (π₁ π₂ : MultiDimPartition m n) (τ : π₁.diagram.cells ≃ π₂.diagram.cells)
    (f : π₁.diagram.cells → ℝ) (hf_nonneg : ∀ c, 0 ≤ f c) {α : ℝ}
    (hA_bound : ∀ c : π₁.diagram.cells, c.1 ∉ π₂ → (τ c).1 ∉ π₁ → α ≤ f c)
    (hB_bound : ∀ c : π₁.diagram.cells, c.1 ∉ π₂ → (τ c).1 ∈ π₁ → 1 ≤ f c)
    (hC_bound : ∀ c : π₁.diagram.cells, c.1 ∈ π₂ → (τ c).1 ∉ π₁ → 1 ≤ f c) :
    (Finset.univ.filter fun c : π₁.diagram.cells ↦ c.1 ∉ π₂ ∧ (τ c).1 ∉ π₁).card * α +
      (Finset.univ.filter fun c : π₁.diagram.cells ↦ c.1 ∉ π₂ ∧ (τ c).1 ∈ π₁).card * 2 ≤
      ∑ c : π₁.diagram.cells, f c := by
  classical
  let A := Finset.univ.filter fun c : π₁.diagram.cells ↦ c.1 ∉ π₂ ∧ (τ c).1 ∉ π₁
  let B := Finset.univ.filter fun c : π₁.diagram.cells ↦ c.1 ∉ π₂ ∧ (τ c).1 ∈ π₁
  let C := Finset.univ.filter fun c : π₁.diagram.cells ↦ c.1 ∈ π₂ ∧ (τ c).1 ∉ π₁
  have hAB_disj : Disjoint A B := Finset.disjoint_left.2 fun c hcA hcB ↦
    (Finset.mem_filter.1 hcA).2.2 (Finset.mem_filter.1 hcB).2.2
  have hAC_disj : Disjoint A C := Finset.disjoint_left.2 fun c hcA hcC ↦
    (Finset.mem_filter.1 hcA).2.1 (Finset.mem_filter.1 hcC).2.1
  have hBC_disj : Disjoint B C := Finset.disjoint_left.2 fun c hcB hcC ↦
    (Finset.mem_filter.1 hcB).2.1 (Finset.mem_filter.1 hcC).2.1
  have hAB_eq : A ∪ B = Finset.univ.filter fun c : π₁.diagram.cells ↦ c.1 ∉ π₂ := by
    ext c
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hAC_eq : A ∪ C = Finset.univ.filter fun c : π₁.diagram.cells ↦ (τ c).1 ∉ π₁ := by
    ext c
    simp only [A, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hcard_AB : A.card + B.card = (π₁.diagram.cells \ π₂.diagram.cells).card := by
    rw [← Finset.card_union_of_disjoint hAB_disj, hAB_eq]
    refine Finset.card_bij (fun c _ ↦ c.1) ?_ ?_ ?_
    · intro c hc
      exact Finset.mem_sdiff.2 ⟨c.2, (Finset.mem_filter.1 hc).2⟩
    · intro c₁ _ c₂ _ h
      exact Subtype.ext h
    · intro x hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.1 hx
      exact ⟨⟨x, hx1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx2⟩, rfl⟩
  have hcard_AC : A.card + C.card = (π₂.diagram.cells \ π₁.diagram.cells).card := by
    rw [← Finset.card_union_of_disjoint hAC_disj, hAC_eq]
    refine Finset.card_bij (fun c _ ↦ (τ c).1) ?_ ?_ ?_
    · intro c hc
      exact Finset.mem_sdiff.2 ⟨(τ c).2, (Finset.mem_filter.1 hc).2⟩
    · intro c₁ _ c₂ _ h
      exact τ.injective (Subtype.ext h)
    · intro x hx
      obtain ⟨hx2, hx1⟩ := Finset.mem_sdiff.1 hx
      refine ⟨τ.symm ⟨x, hx2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · simpa using hx1
      · simp
  have hsdiff_eq : (π₁.diagram.cells \ π₂.diagram.cells).card =
      (π₂.diagram.cells \ π₁.diagram.cells).card := by
    have h1 := Finset.card_sdiff_add_card_inter π₁.diagram.cells π₂.diagram.cells
    have h2 := Finset.card_sdiff_add_card_inter π₂.diagram.cells π₁.diagram.cells
    have hvol : π₁.diagram.cells.card = π₂.diagram.cells.card := by
      rw [← MultidimYoungDiagram.volume_def, π₁.volume_eq,
        ← MultidimYoungDiagram.volume_def, π₂.volume_eq]
    rw [Finset.inter_comm π₂.diagram.cells] at h2
    omega
  have hBC_card : C.card = B.card := by omega
  have hsum_le : ∑ c ∈ (A ∪ B) ∪ C, f c ≤ ∑ c : π₁.diagram.cells, f c :=
    Finset.sum_le_univ_sum_of_nonneg hf_nonneg
  rw [Finset.sum_union (Finset.disjoint_union_left.2 ⟨hAC_disj, hBC_disj⟩),
    Finset.sum_union hAB_disj] at hsum_le
  have hsumA : (A.card : ℝ) * α ≤ ∑ c ∈ A, f c := by
    calc
      (A.card : ℝ) * α = ∑ _ ∈ A, α := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ c ∈ A, f c := Finset.sum_le_sum fun c hc ↦
          hA_bound c (Finset.mem_filter.1 hc).2.1 (Finset.mem_filter.1 hc).2.2
  have hsumB : (B.card : ℝ) ≤ ∑ c ∈ B, f c := by
    calc
      (B.card : ℝ) = ∑ _ ∈ B, (1 : ℝ) := by simp [Finset.sum_const]
      _ ≤ ∑ c ∈ B, f c := Finset.sum_le_sum fun c hc ↦
          hB_bound c (Finset.mem_filter.1 hc).2.1 (Finset.mem_filter.1 hc).2.2
  have hsumC : (C.card : ℝ) ≤ ∑ c ∈ C, f c := by
    calc
      (C.card : ℝ) = ∑ _ ∈ C, (1 : ℝ) := by simp [Finset.sum_const]
      _ ≤ ∑ c ∈ C, f c := Finset.sum_le_sum fun c hc ↦
          hC_bound c (Finset.mem_filter.1 hc).2.1 (Finset.mem_filter.1 hc).2.2
  have hBC_real : (C.card : ℝ) = (B.card : ℝ) := congrArg Nat.cast hBC_card
  linarith

private lemma card_sdiff_eq_add_filter {m n : ℕ}
    (π₁ π₂ : MultiDimPartition m n) (τ : π₁.diagram.cells ≃ π₂.diagram.cells) :
    ((π₁.diagram.cells \ π₂.diagram.cells).card : ℝ) =
      ((Finset.univ.filter fun c : π₁.diagram.cells ↦ c.1 ∉ π₂ ∧ (τ c).1 ∉ π₁).card : ℝ) +
      ((Finset.univ.filter fun c : π₁.diagram.cells ↦ c.1 ∉ π₂ ∧ (τ c).1 ∈ π₁).card : ℝ) := by
  let A := Finset.univ.filter fun c : π₁.diagram.cells ↦ c.1 ∉ π₂ ∧ (τ c).1 ∉ π₁
  let B := Finset.univ.filter fun c : π₁.diagram.cells ↦ c.1 ∉ π₂ ∧ (τ c).1 ∈ π₁
  have hAB_disj : Disjoint A B := Finset.disjoint_left.2 fun c hcA hcB ↦
    (Finset.mem_filter.1 hcA).2.2 (Finset.mem_filter.1 hcB).2.2
  have hAB_eq : A ∪ B = Finset.univ.filter fun c : π₁.diagram.cells ↦ c.1 ∉ π₂ := by
    ext c
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hcard : (π₁.diagram.cells \ π₂.diagram.cells).card = A.card + B.card := by
    rw [← Finset.card_union_of_disjoint hAB_disj, hAB_eq]
    refine (Finset.card_bij (fun c _ ↦ c.1) ?_ ?_ ?_).symm
    · intro c hc
      exact Finset.mem_sdiff.2 ⟨c.2, (Finset.mem_filter.1 hc).2⟩
    · intro c₁ _ c₂ _ h
      exact Subtype.ext h
    · intro x hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.1 hx
      exact ⟨⟨x, hx1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx2⟩, rfl⟩
  exact_mod_cast hcard

/-- For any bijection `τ : π₁.diagram.cells ≃ π₂.diagram.cells`, the total squared Euclidean
displacement is at least `2 * #(π₁ \ π₂)`. -/
theorem two_mul_card_sdiff_le_sum_dist_sq_of_equiv {m n : ℕ}
    (π₁ π₂ : MultiDimPartition m n) (τ : π₁.diagram.cells ≃ π₂.diagram.cells) :
    2 * ((π₁.diagram.cells \ π₂.diagram.cells).card : ℝ) ≤
      ∑ c : π₁.diagram.cells, dist (cellPoint c.1) (cellPoint (τ c).1) ^ 2 := by
  have h := card_sdiff_lower_bound_of_equiv π₁ π₂ τ
    (fun c ↦ dist (cellPoint c.1) (cellPoint (τ c).1) ^ 2)
    (fun _ ↦ sq_nonneg _) (α := 2)
    (fun c hc1 hc2 ↦ (two_le_dist_sq_cellPoint_of_sdiff π₁ π₂ c.2 hc1 (τ c).2 hc2).1)
    (fun c hc1 _ ↦ (one_le_dist_sq_cellPoint_of_ne (fun (heq : c.1 = (τ c).1) ↦
      hc1 (heq ▸ (τ c).2))).1)
    (fun c _ hc2 ↦ (one_le_dist_sq_cellPoint_of_ne (fun (heq : c.1 = (τ c).1) ↦
      hc2 (heq ▸ c.2))).1)
  rw [card_sdiff_eq_add_filter π₁ π₂ τ]
  linarith

/-- For any bijection `τ : π₁.diagram.cells ≃ π₂.diagram.cells`, the total Euclidean displacement
is at least `√2 * #(π₁ \ π₂)`. -/
theorem sqrt_two_mul_card_sdiff_le_sum_dist_of_equiv {m n : ℕ}
    (π₁ π₂ : MultiDimPartition m n) (τ : π₁.diagram.cells ≃ π₂.diagram.cells) :
    Real.sqrt 2 * ((π₁.diagram.cells \ π₂.diagram.cells).card : ℝ) ≤
      ∑ c : π₁.diagram.cells, dist (cellPoint c.1) (cellPoint (τ c).1) := by
  have h := card_sdiff_lower_bound_of_equiv π₁ π₂ τ
    (fun c ↦ dist (cellPoint c.1) (cellPoint (τ c).1))
    (fun _ ↦ dist_nonneg) (α := Real.sqrt 2)
    (fun c hc1 hc2 ↦ (two_le_dist_sq_cellPoint_of_sdiff π₁ π₂ c.2 hc1 (τ c).2 hc2).2)
    (fun c hc1 _ ↦ (one_le_dist_sq_cellPoint_of_ne (fun (heq : c.1 = (τ c).1) ↦
      hc1 (heq ▸ (τ c).2))).2)
    (fun c _ hc2 ↦ (one_le_dist_sq_cellPoint_of_ne (fun (heq : c.1 = (τ c).1) ↦
      hc2 (heq ▸ c.2))).2)
  have hsqrt : Real.sqrt 2 ≤ 2 := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    calc
      Real.sqrt 2 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
      _ = 2 := by rw [h4, Real.sqrt_sq (by norm_num)]
  have hB : ((Finset.univ.filter fun c : π₁.diagram.cells ↦ c.1 ∉ π₂ ∧ (τ c).1 ∈ π₁).card : ℝ) *
      Real.sqrt 2 ≤
      ((Finset.univ.filter fun c : π₁.diagram.cells ↦ c.1 ∉ π₂ ∧ (τ c).1 ∈ π₁).card : ℝ) * 2 :=
    mul_le_mul_of_nonneg_left hsqrt (Nat.cast_nonneg _)
  rw [card_sdiff_eq_add_filter π₁ π₂ τ]
  linarith

/-- **Universal squared `2`-Wasserstein lattice lower bound**: for any two `m`-dimensional
partitions `π₁` and `π₂` of `n ≥ 1`, `W₂(δ_{π₁}, δ_{π₂})² ≥ 2 * #(π₁ \ π₂) / n`. -/
theorem two_mul_card_sdiff_div_le_wassersteinEDist_sq {m n : ℕ} [NeZero n]
    (π₁ π₂ : MultiDimPartition m n) :
    ENNReal.ofReal ((2 * ((π₁.diagram.cells \ π₂.diagram.cells).card : ℝ)) / n) ≤
      TauCeti.wassersteinEDist 2 (partitionMeasure π₁) (partitionMeasure π₂) ^ 2 := by
  rw [wassersteinEDist_partitionMeasure_sq_eq_iInf_bij]
  refine le_iInf fun τ ↦ ?_
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg n)
  have hsum : (∑ c : π₁.diagram.cells, edist (cellPoint c.1) (cellPoint (τ c).1) ^ 2) =
      ENNReal.ofReal (∑ c : π₁.diagram.cells, dist (cellPoint c.1) (cellPoint (τ c).1) ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [edist_dist, ENNReal.ofReal_pow dist_nonneg 2]
  rw [inv_natCast_eq_ofReal n, hsum, ← ENNReal.ofReal_mul hn_nonneg, div_eq_inv_mul]
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (two_mul_card_sdiff_le_sum_dist_sq_of_equiv π₁ π₂ τ) hn_nonneg)

/-- **Universal `1`-Wasserstein lattice lower bound**: for any two `m`-dimensional partitions `π₁`
and `π₂` of `n ≥ 1`, `W₁(δ_{π₁}, δ_{π₂}) ≥ √2 * #(π₁ \ π₂) / n`. -/
theorem sqrt_two_mul_card_sdiff_div_le_wassersteinEDist_one {m n : ℕ} [NeZero n]
    (π₁ π₂ : MultiDimPartition m n) :
    ENNReal.ofReal ((Real.sqrt 2 * ((π₁.diagram.cells \ π₂.diagram.cells).card : ℝ)) / n) ≤
      TauCeti.wassersteinEDist 1 (partitionMeasure π₁) (partitionMeasure π₂) := by
  rw [wassersteinEDist_partitionMeasure_one_eq_iInf_bij]
  refine le_iInf fun τ ↦ ?_
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg n)
  have hsum : (∑ c : π₁.diagram.cells, edist (cellPoint c.1) (cellPoint (τ c).1)) =
      ENNReal.ofReal (∑ c : π₁.diagram.cells, dist (cellPoint c.1) (cellPoint (τ c).1)) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ dist_nonneg)]
    refine Finset.sum_congr rfl fun c _ ↦ edist_dist _ _
  rw [inv_natCast_eq_ofReal n, hsum, ← ENNReal.ofReal_mul hn_nonneg, div_eq_inv_mul]
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (sqrt_two_mul_card_sdiff_le_sum_dist_of_equiv π₁ π₂ τ) hn_nonneg)

/-- Discrete-plan squared Euclidean lower bound: every `A : PartitionTransportPlan π₁ π₂` has
squared Euclidean transport cost at least `2 * #(π₁ \ π₂) / n`. -/
theorem two_mul_card_sdiff_div_le_partitionTransportPlan_cost_sq {m n : ℕ} [NeZero n]
    {π₁ π₂ : MultiDimPartition m n} (A : PartitionTransportPlan π₁ π₂) :
    (2 * ((π₁.diagram.cells \ π₂.diagram.cells).card : ℝ)) / n ≤
      A.cost (fun q ↦ dist (cellPoint q.1.1) (cellPoint q.2.1) ^ 2) := by
  let x : π₁.diagram.cells → EuclideanSpace ℝ (Fin (m + 1)) := fun c ↦ cellPoint c.1
  let y : π₂.diagram.cells → EuclideanSpace ℝ (Fin (m + 1)) := fun c ↦ cellPoint c.1
  let W : π₁.diagram.cells → π₂.diagram.cells → ℝ := fun c₁ c₂ ↦ A.toRealFun (c₁, c₂)
  let γ := MeasureTheory.discreteCouplingMeasure x y W
  have hγ : TauCeti.IsCoupling γ (partitionMeasure π₁) (partitionMeasure π₂) := by
    have h1 : partitionMeasure π₁ =
        MeasureTheory.finiteProbMeasure x (fun _ ↦ (n : ℝ)⁻¹) := by
      rw [partitionMeasure_def, MeasureTheory.uniformProbMeasure_def, card_cells_eq π₁]
    have h2 : partitionMeasure π₂ =
        MeasureTheory.finiteProbMeasure y (fun _ ↦ (n : ℝ)⁻¹) := by
      rw [partitionMeasure_def, MeasureTheory.uniformProbMeasure_def, card_cells_eq π₂]
    rw [h1, h2]
    exact MeasureTheory.isCoupling_discreteCouplingMeasure x y
      (isDiscreteCoupling_partitionTransportPlan A)
  have hlint : ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ≥0∞).toReal ∂γ =
      ENNReal.ofReal (A.cost (fun q ↦ dist (cellPoint q.1.1) (cellPoint q.2.1) ^ 2)) := by
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, γ,
      MeasureTheory.lintegral_discreteCouplingMeasure]
    rw [A.cost_def, Fintype.sum_prod_type, ENNReal.ofReal_sum_of_nonneg
      (fun c₁ _ ↦ Finset.sum_nonneg fun c₂ _ ↦ mul_nonneg (sq_nonneg _) (A.toRealFun_nonneg _))]
    refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
    rw [ENNReal.ofReal_sum_of_nonneg
      (fun c₂ _ ↦ mul_nonneg (sq_nonneg _) (A.toRealFun_nonneg _))]
    refine Finset.sum_congr rfl fun c₂ _ ↦ ?_
    rw [mul_comm (dist _ _ ^ 2), ENNReal.ofReal_mul (A.toRealFun_nonneg _),
      edist_dist, ENNReal.ofReal_pow dist_nonneg 2]
  have hw := TauCeti.wassersteinEDist_rpow_le_lintegral
    (X := EuclideanSpace ℝ (Fin (m + 1))) measurable_edist two_ne_zero ENNReal.ofNat_ne_top hγ
  rw [ENNReal.toReal_ofNat, ENNReal.rpow_two] at hw
  have hof : ENNReal.ofReal ((2 * ((π₁.diagram.cells \ π₂.diagram.cells).card : ℝ)) / n) ≤
      ENNReal.ofReal (A.cost (fun q ↦ dist (cellPoint q.1.1) (cellPoint q.2.1) ^ 2)) :=
    (two_mul_card_sdiff_div_le_wassersteinEDist_sq π₁ π₂).trans (hw.trans_eq hlint)
  have hnonneg : 0 ≤ A.cost (fun q ↦ dist (cellPoint q.1.1) (cellPoint q.2.1) ^ 2) := by
    rw [A.cost_def]
    exact Finset.sum_nonneg fun q _ ↦ mul_nonneg (sq_nonneg _) (A.toRealFun_nonneg q)
  exact (ENNReal.ofReal_le_ofReal_iff hnonneg).1 hof

/-- Discrete-plan Euclidean distance lower bound: every `A : PartitionTransportPlan π₁ π₂` has
Euclidean transport cost at least `√2 * #(π₁ \ π₂) / n`. -/
theorem sqrt_two_mul_card_sdiff_div_le_partitionTransportPlan_cost_one {m n : ℕ} [NeZero n]
    {π₁ π₂ : MultiDimPartition m n} (A : PartitionTransportPlan π₁ π₂) :
    (Real.sqrt 2 * ((π₁.diagram.cells \ π₂.diagram.cells).card : ℝ)) / n ≤
      A.cost (fun q ↦ dist (cellPoint q.1.1) (cellPoint q.2.1)) := by
  let x : π₁.diagram.cells → EuclideanSpace ℝ (Fin (m + 1)) := fun c ↦ cellPoint c.1
  let y : π₂.diagram.cells → EuclideanSpace ℝ (Fin (m + 1)) := fun c ↦ cellPoint c.1
  let W : π₁.diagram.cells → π₂.diagram.cells → ℝ := fun c₁ c₂ ↦ A.toRealFun (c₁, c₂)
  let γ := MeasureTheory.discreteCouplingMeasure x y W
  have hγ : TauCeti.IsCoupling γ (partitionMeasure π₁) (partitionMeasure π₂) := by
    have h1 : partitionMeasure π₁ =
        MeasureTheory.finiteProbMeasure x (fun _ ↦ (n : ℝ)⁻¹) := by
      rw [partitionMeasure_def, MeasureTheory.uniformProbMeasure_def, card_cells_eq π₁]
    have h2 : partitionMeasure π₂ =
        MeasureTheory.finiteProbMeasure y (fun _ ↦ (n : ℝ)⁻¹) := by
      rw [partitionMeasure_def, MeasureTheory.uniformProbMeasure_def, card_cells_eq π₂]
    rw [h1, h2]
    exact MeasureTheory.isCoupling_discreteCouplingMeasure x y
      (isDiscreteCoupling_partitionTransportPlan A)
  have hlint : ∫⁻ z, edist z.1 z.2 ^ (1 : ℝ≥0∞).toReal ∂γ =
      ENNReal.ofReal (A.cost (fun q ↦ dist (cellPoint q.1.1) (cellPoint q.2.1))) := by
    simp only [ENNReal.toReal_one, ENNReal.rpow_one, γ,
      MeasureTheory.lintegral_discreteCouplingMeasure]
    rw [A.cost_def, Fintype.sum_prod_type, ENNReal.ofReal_sum_of_nonneg
      (fun c₁ _ ↦ Finset.sum_nonneg fun c₂ _ ↦ mul_nonneg dist_nonneg (A.toRealFun_nonneg _))]
    refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
    rw [ENNReal.ofReal_sum_of_nonneg
      (fun c₂ _ ↦ mul_nonneg dist_nonneg (A.toRealFun_nonneg _))]
    refine Finset.sum_congr rfl fun c₂ _ ↦ ?_
    rw [mul_comm (dist _ _), ENNReal.ofReal_mul (A.toRealFun_nonneg _), edist_dist]
  have hw := TauCeti.wassersteinEDist_rpow_le_lintegral
    (X := EuclideanSpace ℝ (Fin (m + 1))) measurable_edist one_ne_zero ENNReal.one_ne_top hγ
  rw [ENNReal.toReal_one, ENNReal.rpow_one] at hw
  have hof : ENNReal.ofReal ((Real.sqrt 2 * ((π₁.diagram.cells \ π₂.diagram.cells).card : ℝ)) / n) ≤
      ENNReal.ofReal (A.cost (fun q ↦ dist (cellPoint q.1.1) (cellPoint q.2.1))) :=
    (sqrt_two_mul_card_sdiff_div_le_wassersteinEDist_one π₁ π₂).trans (hw.trans_eq hlint)
  have hnonneg : 0 ≤ A.cost (fun q ↦ dist (cellPoint q.1.1) (cellPoint q.2.1)) := by
    rw [A.cost_def]
    exact Finset.sum_nonneg fun q _ ↦ mul_nonneg dist_nonneg (A.toRealFun_nonneg q)
  exact (ENNReal.ofReal_le_ofReal_iff hnonneg).1 hof

end Papers.arxiv_2310_10474
