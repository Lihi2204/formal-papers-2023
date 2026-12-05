module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Apostolos I. Rikos, Wei Jiang, Themistoklis Charalambous, and Karl H. Johansson,
"Asynchronous Distributed Optimization via ADMM with Efficient Communication", arXiv:2309.04585
(staged 2023-09-08), https://arxiv.org/abs/2309.04585. Original paper copyright (c) 2023 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Optimization.ADMM.Basic
public import PaperLib.Optimization.ADMM.Convergence
public import Papers.arxiv_2309_04585.Coordination

import Mathlib.Algebra.Order.Star.Real

/-!
# Quantized Asynchronous Distributed ADMM Algorithm and Convergence

Formalization of Algorithm 1 (`QuAsyADMM`), its nodewise-to-global ADMM reformulation, repaired
ergodic $O(1/N)$ convergence theorems, and the Section 6 quadratic simulation model for
`arXiv:2309.04585`:

1. **Nodewise-to-global ADMM bridge**: `IsNodewiseXMin` and its equivalence
   `isNodewiseXMin_iff_isAdmmXMin` with `ADMM.IsAdmmXMin`, dual update equivalence
   `isAdmmDualUpdate_iff_nodewise`, Lagrangian and saddle-point equivalences
   `distLagrangian_eq_admmLagrangian` and `isDistSaddlePoint_iff_isAdmmSaddlePoint`, network
   error norm bounds `nodewise_err_norm_le` and `nodewise_err_norm_le_euclidean`, and trajectory
   predicates `IsQuAsyADMMConsensusTraj` and `IsQuAsyADMMToleranceTraj`.
2. **Repaired convergence theorems for Algorithm 1**: exact projection convergence
   `converge_alg1_exact`, bounded-error tolerance projection convergence
   `converge_alg1_bounded_inexact_tolerance`, QuAsAvCo exact-consensus convergence and tolerance
   membership `converge_alg1_consensus_quasavco`, dynamically refined summable-error convergence
   `converge_alg1_summable_refinement` (and consensus counterpart
   `converge_alg1_consensus_summable_refinement`), and strong-to-ordinary convexity bridge
   `stronglyConvexOn_implies_convexOn`.
3. **Section 6 quadratic model and joint witness**: `simQuadCost`, quadratic form identity
   `simQuadCost_eq_quadratic_form`, convexity `convexOn_simQuadCost`, normalized optimal distance
   `relOptDist`, and concrete 3-node directed-cycle witnesses `cycle3_simQuad_joint_witness` and
   `cycle3_simQuad_nonzero_summable_witness`.

## Main declarations

- `Papers.arxiv_2309_04585.IsNodewiseXMin`, `Papers.arxiv_2309_04585.isNodewiseXMin_iff_isAdmmXMin`,
  `Papers.arxiv_2309_04585.isAdmmDualUpdate_iff_nodewise`,
  `Papers.arxiv_2309_04585.distLagrangian_eq_admmLagrangian`,
  `Papers.arxiv_2309_04585.isDistSaddlePoint_iff_isAdmmSaddlePoint`,
  `Papers.arxiv_2309_04585.isDistSaddlePoint_zero_iff_exactConsensus`,
  `Papers.arxiv_2309_04585.nodewise_err_norm_le`,
  `Papers.arxiv_2309_04585.nodewise_err_norm_le_euclidean`,
  `Papers.arxiv_2309_04585.nodewise_err_norm_le_euclidean_one`.
- `Papers.arxiv_2309_04585.IsQuAsyADMMConsensusTraj`,
  `Papers.arxiv_2309_04585.IsQuAsyADMMConsensusTraj.isInexactAdmmTraj`,
  `Papers.arxiv_2309_04585.IsQuAsyADMMToleranceTraj`,
  `Papers.arxiv_2309_04585.IsQuAsyADMMToleranceTraj.isInexactAdmmTraj`.
- `Papers.arxiv_2309_04585.stronglyConvexOn_implies_convexOn`,
  `Papers.arxiv_2309_04585.converge_alg1_exact`,
  `Papers.arxiv_2309_04585.converge_alg1_bounded_inexact_tolerance`,
  `Papers.arxiv_2309_04585.mem_consensusToleranceSet_of_common_quasavco_stop`,
  `Papers.arxiv_2309_04585.converge_alg1_consensus_quasavco`,
  `Papers.arxiv_2309_04585.summable_norm_err_of_summable_quant`,
  `Papers.arxiv_2309_04585.converge_alg1_summable_refinement`,
  `Papers.arxiv_2309_04585.converge_alg1_consensus_summable_refinement`.
- `Papers.arxiv_2309_04585.simQuadCost`, `Papers.arxiv_2309_04585.simQuadCost_eq_quadratic_form`,
  `Papers.arxiv_2309_04585.convexOn_simQuadCost`, `Papers.arxiv_2309_04585.relOptDist`,
  `Papers.arxiv_2309_04585.relOptDist_eq_sqrt_sum`,
  `Papers.arxiv_2309_04585.cycle3_simQuad_joint_witness`,
  `Papers.arxiv_2309_04585.cycle3_simQuad_nonzero_summable_witness`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2309.04585`):

- Section 5 (`\label{assup_convex}`, `\label{assup_saddel_point}`, `\label{dadmm_x}`,
  `\label{dadmm_z}`, `\label{dadmm_lamda}`, `\label{alg1}`):
  `Papers.arxiv_2309_04585.IsNodewiseXMin`, `Papers.arxiv_2309_04585.isNodewiseXMin_iff_isAdmmXMin`,
  `Papers.arxiv_2309_04585.isAdmmDualUpdate_iff_nodewise`,
  `Papers.arxiv_2309_04585.IsQuAsyADMMConsensusTraj`,
  `Papers.arxiv_2309_04585.IsQuAsyADMMToleranceTraj`,
  `Papers.arxiv_2309_04585.stronglyConvexOn_implies_convexOn`.
- Section 5 (`\label{converge_Alg1}`):
  `Papers.arxiv_2309_04585.nodewise_err_norm_le`,
  `Papers.arxiv_2309_04585.nodewise_err_norm_le_euclidean`,
  `Papers.arxiv_2309_04585.converge_alg1_exact`,
  `Papers.arxiv_2309_04585.converge_alg1_bounded_inexact_tolerance`,
  `Papers.arxiv_2309_04585.converge_alg1_consensus_quasavco`,
  `Papers.arxiv_2309_04585.converge_alg1_summable_refinement`,
  `Papers.arxiv_2309_04585.converge_alg1_consensus_summable_refinement`.
- Section 6 (`\label{sec:results}`, `\label{eq:distance_optimal}`):
  `Papers.arxiv_2309_04585.simQuadCost`, `Papers.arxiv_2309_04585.simQuadCost_eq_quadratic_form`,
  `Papers.arxiv_2309_04585.convexOn_simQuadCost`, `Papers.arxiv_2309_04585.relOptDist`,
  `Papers.arxiv_2309_04585.relOptDist_eq_sqrt_sum`,
  `Papers.arxiv_2309_04585.cycle3_simQuad_joint_witness`,
  `Papers.arxiv_2309_04585.cycle3_simQuad_nonzero_summable_witness`.
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2309_04585

/-! ### Nodewise-to-Global ADMM Bridge -/

section NodewiseBridge

/-- Nodewise `x`-subproblem minimizer condition: each node `i : V` minimizes
`u ↦ f i u + ⟪lam i, u⟫_ℝ + (ρ / 2) * ‖u - z i‖ ^ 2` at `X i`. -/
def IsNodewiseXMin {V E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : V → E → ℝ) (ρ : ℝ) (z lam X : NetworkVec V E) : Prop :=
  ∀ i : V, ∀ u : E,
    f i (X i) + ⟪lam i, X i⟫_ℝ + (ρ / 2) * ‖X i - z i‖ ^ 2 ≤
      f i u + ⟪lam i, u⟫_ℝ + (ρ / 2) * ‖u - z i‖ ^ 2

/-- Definitional unfolding of `DistributedADMM.IsNodewiseXMin`. -/
theorem isNodewiseXMin_def {V E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : V → E → ℝ) (ρ : ℝ) (z lam X : NetworkVec V E) :
    IsNodewiseXMin f ρ z lam X =
      (∀ i : V, ∀ u : E,
        f i (X i) + ⟪lam i, X i⟫_ℝ + (ρ / 2) * ‖X i - z i‖ ^ 2 ≤
          f i u + ⟪lam i, u⟫_ℝ + (ρ / 2) * ‖u - z i‖ ^ 2) := rfl

/-- Membership characterization of `DistributedADMM.IsNodewiseXMin`. -/
@[simp, grind =]
theorem isNodewiseXMin_iff {V E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : V → E → ℝ} {ρ : ℝ} {z lam X : NetworkVec V E} :
    IsNodewiseXMin f ρ z lam X ↔
      ∀ i : V, ∀ u : E,
        f i (X i) + ⟪lam i, X i⟫_ℝ + (ρ / 2) * ‖X i - z i‖ ^ 2 ≤
          f i u + ⟪lam i, u⟫_ℝ + (ρ / 2) * ‖u - z i‖ ^ 2 := Iff.rfl

private lemma admm_x_obj_eq_sum {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : V → E → ℝ) (ρ : ℝ) (z lam U : NetworkVec V E) :
    sumLocalCost f U + ⟪lam, (ContinuousLinearMap.id ℝ (NetworkVec V E)) U⟫_ℝ +
        (ρ / 2) *
          ‖(ContinuousLinearMap.id ℝ (NetworkVec V E)) U +
              (-ContinuousLinearMap.id ℝ (NetworkVec V E)) z - 0‖ ^ 2 =
      ∑ i : V, (f i (U i) + ⟪lam i, U i⟫_ℝ + (ρ / 2) * ‖U i - z i‖ ^ 2) := by
  have hdiff : (ContinuousLinearMap.id ℝ (NetworkVec V E)) U +
      (-ContinuousLinearMap.id ℝ (NetworkVec V E)) z - 0 = U - z := by
    simp [sub_eq_add_neg]
  rw [hdiff]
  simp only [ContinuousLinearMap.id_apply, sumLocalCost_def, PiLp.inner_apply,
    PiLp.norm_sq_eq_of_L2, PiLp.sub_apply, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]

/-- Equivalence between nodewise `x`-subproblem minimization `IsNodewiseXMin` and the global
ADMM `x`-subproblem `ADMM.IsAdmmXMin` with `A = id`, `B = -id`, and `c = 0`. -/
theorem isNodewiseXMin_iff_isAdmmXMin {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : V → E → ℝ) (ρ : ℝ) (z lam X : NetworkVec V E) :
    IsNodewiseXMin f ρ z lam X ↔
      ADMM.IsAdmmXMin (sumLocalCost f) (ContinuousLinearMap.id ℝ (NetworkVec V E))
        (-ContinuousLinearMap.id ℝ (NetworkVec V E)) 0 ρ z lam X := by
  classical
  rw [isNodewiseXMin_iff, ADMM.isAdmmXMin_iff]
  constructor
  · intro hmin Y
    rw [admm_x_obj_eq_sum, admm_x_obj_eq_sum]
    exact Finset.sum_le_sum fun i _ ↦ hmin i (Y i)
  · intro hmin i u
    let Y : NetworkVec V E := WithLp.toLp 2 (Function.update (fun j ↦ X j) i u)
    have hY := hmin Y
    rw [admm_x_obj_eq_sum, admm_x_obj_eq_sum] at hY
    set Φ : V → E → ℝ := fun j v ↦ f j v + ⟪lam j, v⟫_ℝ + (ρ / 2) * ‖v - z j‖ ^ 2
    have hsplitX : ∑ j : V, Φ j (X j) =
        Φ i (X i) + ∑ j ∈ Finset.univ.erase i, Φ j (X j) :=
      (Finset.add_sum_erase Finset.univ (fun j ↦ Φ j (X j)) (Finset.mem_univ i)).symm
    have hsplitY : ∑ j : V, Φ j (Y j) =
        Φ i u + ∑ j ∈ Finset.univ.erase i, Φ j (X j) := by
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ Φ j (Y j)) (Finset.mem_univ i)]
      have hYi : Y i = u := by simp [Y]
      have hsum_rest : ∑ j ∈ Finset.univ.erase i, Φ j (Y j) =
          ∑ j ∈ Finset.univ.erase i, Φ j (X j) :=
        Finset.sum_congr rfl fun j hj ↦ by
          have hYj : Y j = X j := by simp [Y, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          rw [hYj]
      rw [hYi, hsum_rest]
    change ∑ j : V, Φ j (X j) ≤ ∑ j : V, Φ j (Y j) at hY
    rw [hsplitX, hsplitY] at hY
    exact le_of_add_le_add_right hY

/-- Equivalence between the global ADMM dual update `ADMM.admmDualUpdate` (`A = id`, `B = -id`,
`c = 0`) and the nodewise dual update `lam' i = lam i + ρ • (X i - z i)`. -/
theorem isAdmmDualUpdate_iff_nodewise {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ρ : ℝ) (X z lam lam' : NetworkVec V E) :
    lam' = ADMM.admmDualUpdate (ContinuousLinearMap.id ℝ (NetworkVec V E))
        (-ContinuousLinearMap.id ℝ (NetworkVec V E)) 0 ρ X z lam ↔
      ∀ i : V, lam' i = lam i + ρ • (X i - z i) := by
  rw [ADMM.admmDualUpdate_def]
  have hdiff : (ContinuousLinearMap.id ℝ (NetworkVec V E)) X +
      (-ContinuousLinearMap.id ℝ (NetworkVec V E)) z - 0 = X - z := by
    simp [sub_eq_add_neg]
  rw [hdiff]
  exact ⟨fun h i ↦ by rw [h, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply],
    fun h ↦ by ext i; rw [h i, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]⟩

/-- Identification of `DistributedADMM.distLagrangian` with `ADMM.admmLagrangian` for
`A = id`, `B = -id`, `c = 0`. -/
theorem distLagrangian_eq_admmLagrangian {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : V → E → ℝ) (ε : ℝ) (X z lam : NetworkVec V E) :
    distLagrangian f ε X z lam =
      ADMM.admmLagrangian (fun u ↦ (sumLocalCost f u : EReal)) (consensusIndicator ε)
        (ContinuousLinearMap.id ℝ (NetworkVec V E))
        (-ContinuousLinearMap.id ℝ (NetworkVec V E)) 0 X z lam := by
  have hdiff : (ContinuousLinearMap.id ℝ (NetworkVec V E)) X +
      (-ContinuousLinearMap.id ℝ (NetworkVec V E)) z - 0 = X - z := by
    simp [sub_eq_add_neg]
  rw [distLagrangian_def, ADMM.admmLagrangian_def, hdiff]

/-- Equivalence between `DistributedADMM.IsDistSaddlePoint` and `ADMM.IsAdmmSaddlePoint`. -/
theorem isDistSaddlePoint_iff_isAdmmSaddlePoint {V E : Type*} [Fintype V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : V → E → ℝ} {ε : ℝ}
    {XStar zStar lamStar : NetworkVec V E} :
    IsDistSaddlePoint f ε XStar zStar lamStar ↔
      ADMM.IsAdmmSaddlePoint (fun u ↦ (sumLocalCost f u : EReal)) (consensusIndicator ε)
        (ContinuousLinearMap.id ℝ (NetworkVec V E))
        (-ContinuousLinearMap.id ℝ (NetworkVec V E)) 0 XStar zStar lamStar := by
  rw [isDistSaddlePoint_iff, ADMM.isAdmmSaddlePoint_iff]
  simp only [distLagrangian_eq_admmLagrangian]

/-- Equivalence between `IsDistSaddlePoint f 0` and an `ADMM.IsAdmmSaddlePoint` over the exact
consensus subspace indicator `VariationalAnalysis.charIndicator (exactConsensusSet V E)`. -/
theorem isDistSaddlePoint_zero_iff_exactConsensus {V E : Type*} [Fintype V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : V → E → ℝ}
    {XStar zStar lamStar : NetworkVec V E} :
    IsDistSaddlePoint f 0 XStar zStar lamStar ↔
      ADMM.IsAdmmSaddlePoint (fun u ↦ (sumLocalCost f u : EReal))
        (VariationalAnalysis.charIndicator (exactConsensusSet V E))
        (ContinuousLinearMap.id ℝ (NetworkVec V E))
        (-ContinuousLinearMap.id ℝ (NetworkVec V E)) 0 XStar zStar lamStar := by
  rw [isDistSaddlePoint_iff_isAdmmSaddlePoint, consensusIndicator_def,
    consensusToleranceSet_zero_eq]

/-- Nodewise `L²` norm aggregation bound: if `‖e i‖ ≤ δ` for every `i : V` (`0 ≤ δ`), then
`‖e‖ ≤ δ * √|V|`. -/
theorem nodewise_err_norm_le {V E : Type*} [Fintype V] [SeminormedAddCommGroup E]
    {e : NetworkVec V E} {δ : ℝ} (hδ : 0 ≤ δ) (he : ∀ i : V, ‖e i‖ ≤ δ) :
    ‖e‖ ≤ δ * Real.sqrt (Fintype.card V) := by
  have hsq : ‖e‖ ^ 2 ≤ (δ * Real.sqrt (Fintype.card V)) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc
      ∑ i : V, ‖e i‖ ^ 2 ≤ ∑ _i : V, δ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦
          sq_le_sq' (by linarith [norm_nonneg (e i), he i]) (he i)
      _ = (Fintype.card V : ℝ) * δ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (δ * Real.sqrt (Fintype.card V)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_comm]
  exact le_of_sq_le_sq hsq (mul_nonneg hδ (Real.sqrt_nonneg _))

/-- Euclidean vector specialization of `nodewise_err_norm_le` for QuAsAvCo stopping errors: if
`‖e i‖ ≤ 2 * Δ * √p` for every `i : V` (`0 ≤ Δ`), then `‖e‖ ≤ 2 * Δ * √(|V| * p)`. -/
theorem nodewise_err_norm_le_euclidean {V : Type*} [Fintype V] {p : ℕ}
    {e : NetworkVec V (EuclideanSpace ℝ (Fin p))} {Δ : ℚ} (hΔ : 0 ≤ Δ)
    (he : ∀ i : V, ‖e i‖ ≤ 2 * (Δ : ℝ) * Real.sqrt p) :
    ‖e‖ ≤ 2 * (Δ : ℝ) * Real.sqrt (Fintype.card V * p) := by
  have hΔR : (0 : ℝ) ≤ (Δ : ℝ) := Rat.cast_nonneg.mpr hΔ
  have hδ : 0 ≤ 2 * (Δ : ℝ) * Real.sqrt p := by positivity
  have hbd := nodewise_err_norm_le hδ he
  have hsqrt : (2 * (Δ : ℝ) * Real.sqrt p) * Real.sqrt (Fintype.card V) =
      2 * (Δ : ℝ) * Real.sqrt (Fintype.card V * p) := by
    rw [mul_assoc, ← Real.sqrt_mul (Nat.cast_nonneg p), mul_comm (p : ℝ)]
  exact hbd.trans_eq hsqrt

/-- Scalar (`p = 1`) specialization of `nodewise_err_norm_le_euclidean`: if
`‖e i‖ ≤ 2 * Δ` for every `i : V` (`0 ≤ Δ`), then `‖e‖ ≤ 2 * Δ * √|V|`. -/
theorem nodewise_err_norm_le_euclidean_one {V : Type*} [Fintype V]
    {e : NetworkVec V (EuclideanSpace ℝ (Fin 1))} {Δ : ℚ} (hΔ : 0 ≤ Δ)
    (he : ∀ i : V, ‖e i‖ ≤ 2 * (Δ : ℝ)) :
    ‖e‖ ≤ 2 * (Δ : ℝ) * Real.sqrt (Fintype.card V) :=
  nodewise_err_norm_le (mul_nonneg (by norm_num) (Rat.cast_nonneg.mpr hΔ)) he

/-- Distributed ADMM trajectory using exact-consensus projection
`Metric.nearestPointProj (exactConsensusSet V E) (X (k + 1) + ρ⁻¹ • lam k)` as the reference
`zTilde (k + 1)` (the exact network average target of quantized splitting consensus). -/
def IsQuAsyADMMConsensusTraj {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : V → E → ℝ) (ρ : ℝ)
    (X zTilde z e lam : ℕ → NetworkVec V E) : Prop :=
  ∀ k : ℕ,
    IsNodewiseXMin f ρ (z k) (lam k) (X (k + 1)) ∧
      zTilde (k + 1) =
        Metric.nearestPointProj (exactConsensusSet V E) (X (k + 1) + ρ⁻¹ • lam k) ∧
      z (k + 1) = zTilde (k + 1) + e (k + 1) ∧
      ∀ i : V, lam (k + 1) i = lam k i + ρ • (X (k + 1) i - z (k + 1) i)

/-- Definitional unfolding of `DistributedADMM.IsQuAsyADMMConsensusTraj`. -/
theorem isQuAsyADMMConsensusTraj_def {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : V → E → ℝ) (ρ : ℝ)
    (X zTilde z e lam : ℕ → NetworkVec V E) :
    IsQuAsyADMMConsensusTraj f ρ X zTilde z e lam =
      (∀ k : ℕ,
        IsNodewiseXMin f ρ (z k) (lam k) (X (k + 1)) ∧
          zTilde (k + 1) =
            Metric.nearestPointProj (exactConsensusSet V E) (X (k + 1) + ρ⁻¹ • lam k) ∧
          z (k + 1) = zTilde (k + 1) + e (k + 1) ∧
          ∀ i : V, lam (k + 1) i = lam k i + ρ • (X (k + 1) i - z (k + 1) i)) := rfl

/-- Characterization of `DistributedADMM.IsQuAsyADMMConsensusTraj`. -/
@[simp, grind =]
theorem isQuAsyADMMConsensusTraj_iff {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : V → E → ℝ} {ρ : ℝ}
    {X zTilde z e lam : ℕ → NetworkVec V E} :
    IsQuAsyADMMConsensusTraj f ρ X zTilde z e lam ↔
      ∀ k : ℕ,
        IsNodewiseXMin f ρ (z k) (lam k) (X (k + 1)) ∧
          zTilde (k + 1) =
            Metric.nearestPointProj (exactConsensusSet V E) (X (k + 1) + ρ⁻¹ • lam k) ∧
          z (k + 1) = zTilde (k + 1) + e (k + 1) ∧
          ∀ i : V, lam (k + 1) i = lam k i + ρ • (X (k + 1) i - z (k + 1) i) := Iff.rfl

section ConsensusExtractors

variable {V E : Type*} [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {f : V → E → ℝ} {ρ : ℝ} {X zTilde z e lam : ℕ → NetworkVec V E}

/-- Extract the nodewise `x`-subproblem optimality at step `k` from `IsQuAsyADMMConsensusTraj`. -/
theorem IsQuAsyADMMConsensusTraj.isNodewiseXMin
    (htraj : IsQuAsyADMMConsensusTraj f ρ X zTilde z e lam) (k : ℕ) :
    IsNodewiseXMin f ρ (z k) (lam k) (X (k + 1)) := (htraj k).1

/-- Extract the exact-consensus reference `zTilde (k + 1)` from `IsQuAsyADMMConsensusTraj`. -/
theorem IsQuAsyADMMConsensusTraj.zTilde_succ_eq
    (htraj : IsQuAsyADMMConsensusTraj f ρ X zTilde z e lam) (k : ℕ) :
    zTilde (k + 1) =
      Metric.nearestPointProj (exactConsensusSet V E) (X (k + 1) + ρ⁻¹ • lam k) := (htraj k).2.1

/-- Explicit average formula for `zTilde (k + 1)` along `IsQuAsyADMMConsensusTraj`. -/
theorem IsQuAsyADMMConsensusTraj.zTilde_succ_eq_avg [Nonempty V] [CompleteSpace E]
    (htraj : IsQuAsyADMMConsensusTraj f ρ X zTilde z e lam) (k : ℕ) :
    zTilde (k + 1) =
      constNetworkVec V (((Fintype.card V : ℝ)⁻¹) • ∑ i : V, (X (k + 1) i + ρ⁻¹ • lam k i)) := by
  rw [htraj.zTilde_succ_eq k, nearestPointProj_exactConsensusSet_eq]; rfl

/-- Extract the perturbation relation `z (k + 1) = zTilde (k + 1) + e (k + 1)`. -/
theorem IsQuAsyADMMConsensusTraj.z_succ_eq
    (htraj : IsQuAsyADMMConsensusTraj f ρ X zTilde z e lam) (k : ℕ) :
    z (k + 1) = zTilde (k + 1) + e (k + 1) := (htraj k).2.2.1

/-- Extract the nodewise dual update from `IsQuAsyADMMConsensusTraj`. -/
theorem IsQuAsyADMMConsensusTraj.lam_succ_eq
    (htraj : IsQuAsyADMMConsensusTraj f ρ X zTilde z e lam) (k : ℕ) (i : V) :
    lam (k + 1) i = lam k i + ρ • (X (k + 1) i - z (k + 1) i) := (htraj k).2.2.2 i

/-- Every `IsQuAsyADMMConsensusTraj` with `0 < ρ` and complete `E` is an `ADMM.IsInexactAdmmTraj`
for `g = VariationalAnalysis.charIndicator (exactConsensusSet V E)`. -/
theorem isQuAsyADMMConsensusTraj_iff_isInexactAdmmTraj [CompleteSpace E] (hρ : 0 < ρ) :
    IsQuAsyADMMConsensusTraj f ρ X zTilde z e lam ↔
      ADMM.IsInexactAdmmTraj (sumLocalCost f)
        (VariationalAnalysis.charIndicator (exactConsensusSet V E))
        (ContinuousLinearMap.id ℝ (NetworkVec V E))
        (-ContinuousLinearMap.id ℝ (NetworkVec V E)) 0 ρ X zTilde z e lam := by
  rw [isQuAsyADMMConsensusTraj_iff, ADMM.isInexactAdmmTraj_iff]
  refine forall_congr' fun k ↦ and_congr (isNodewiseXMin_iff_isAdmmXMin f ρ _ _ _) ?_
  rw [ADMM.isInexactZUpdate_iff, ADMM.isAdmmZMin_charIndicator_iff_nearestPointProj
    (nonempty_exactConsensusSet V E) (isClosed_exactConsensusSet V E)
    (convex_exactConsensusSet V E) hρ, ContinuousLinearMap.id_apply]
  exact ⟨fun ⟨hzT, hze, hlam⟩ ↦ ⟨⟨hzT, hze⟩,
      (isAdmmDualUpdate_iff_nodewise ρ (X (k + 1)) (z (k + 1)) (lam k) (lam (k + 1))).mpr hlam⟩,
    fun ⟨⟨hzT, hze⟩, hlam⟩ ↦ ⟨hzT, hze,
      (isAdmmDualUpdate_iff_nodewise ρ (X (k + 1)) (z (k + 1)) (lam k) (lam (k + 1))).mp hlam⟩⟩

/-- Projection onto `ADMM.IsInexactAdmmTraj` for `IsQuAsyADMMConsensusTraj`. -/
theorem IsQuAsyADMMConsensusTraj.isInexactAdmmTraj [CompleteSpace E] (hρ : 0 < ρ)
    (htraj : IsQuAsyADMMConsensusTraj f ρ X zTilde z e lam) :
    ADMM.IsInexactAdmmTraj (sumLocalCost f)
      (VariationalAnalysis.charIndicator (exactConsensusSet V E))
      (ContinuousLinearMap.id ℝ (NetworkVec V E))
      (-ContinuousLinearMap.id ℝ (NetworkVec V E)) 0 ρ X zTilde z e lam :=
  (isQuAsyADMMConsensusTraj_iff_isInexactAdmmTraj hρ).mp htraj

end ConsensusExtractors

/-- Distributed ADMM trajectory using tolerance-set projection
`Metric.nearestPointProj (consensusToleranceSet V E ε) (X (k + 1) + ρ⁻¹ • lam k)` as the
exact reference `zTilde (k + 1)`. -/
def IsQuAsyADMMToleranceTraj {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : V → E → ℝ) (ε ρ : ℝ)
    (X zTilde z e lam : ℕ → NetworkVec V E) : Prop :=
  ∀ k : ℕ,
    IsNodewiseXMin f ρ (z k) (lam k) (X (k + 1)) ∧
      zTilde (k + 1) =
        Metric.nearestPointProj (consensusToleranceSet V E ε) (X (k + 1) + ρ⁻¹ • lam k) ∧
      z (k + 1) = zTilde (k + 1) + e (k + 1) ∧
      ∀ i : V, lam (k + 1) i = lam k i + ρ • (X (k + 1) i - z (k + 1) i)

/-- Definitional unfolding of `DistributedADMM.IsQuAsyADMMToleranceTraj`. -/
theorem isQuAsyADMMToleranceTraj_def {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : V → E → ℝ) (ε ρ : ℝ)
    (X zTilde z e lam : ℕ → NetworkVec V E) :
    IsQuAsyADMMToleranceTraj f ε ρ X zTilde z e lam =
      (∀ k : ℕ,
        IsNodewiseXMin f ρ (z k) (lam k) (X (k + 1)) ∧
          zTilde (k + 1) =
            Metric.nearestPointProj (consensusToleranceSet V E ε) (X (k + 1) + ρ⁻¹ • lam k) ∧
          z (k + 1) = zTilde (k + 1) + e (k + 1) ∧
          ∀ i : V, lam (k + 1) i = lam k i + ρ • (X (k + 1) i - z (k + 1) i)) := rfl

/-- Characterization of `DistributedADMM.IsQuAsyADMMToleranceTraj`. -/
@[simp, grind =]
theorem isQuAsyADMMToleranceTraj_iff {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : V → E → ℝ} {ε ρ : ℝ}
    {X zTilde z e lam : ℕ → NetworkVec V E} :
    IsQuAsyADMMToleranceTraj f ε ρ X zTilde z e lam ↔
      ∀ k : ℕ,
        IsNodewiseXMin f ρ (z k) (lam k) (X (k + 1)) ∧
          zTilde (k + 1) =
            Metric.nearestPointProj (consensusToleranceSet V E ε) (X (k + 1) + ρ⁻¹ • lam k) ∧
          z (k + 1) = zTilde (k + 1) + e (k + 1) ∧
          ∀ i : V, lam (k + 1) i = lam k i + ρ • (X (k + 1) i - z (k + 1) i) := Iff.rfl

section ToleranceExtractors

variable {V E : Type*} [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {f : V → E → ℝ} {ε ρ : ℝ} {X zTilde z e lam : ℕ → NetworkVec V E}

/-- Extract the nodewise `x`-subproblem optimality at step `k` from `IsQuAsyADMMToleranceTraj`. -/
theorem IsQuAsyADMMToleranceTraj.isNodewiseXMin
    (htraj : IsQuAsyADMMToleranceTraj f ε ρ X zTilde z e lam) (k : ℕ) :
    IsNodewiseXMin f ρ (z k) (lam k) (X (k + 1)) := (htraj k).1

/-- Extract the tolerance-projection reference `zTilde (k + 1)` from
`IsQuAsyADMMToleranceTraj`. -/
theorem IsQuAsyADMMToleranceTraj.zTilde_succ_eq
    (htraj : IsQuAsyADMMToleranceTraj f ε ρ X zTilde z e lam) (k : ℕ) :
    zTilde (k + 1) =
      Metric.nearestPointProj (consensusToleranceSet V E ε) (X (k + 1) + ρ⁻¹ • lam k) :=
  (htraj k).2.1

/-- Extract the perturbation relation `z (k + 1) = zTilde (k + 1) + e (k + 1)`. -/
theorem IsQuAsyADMMToleranceTraj.z_succ_eq
    (htraj : IsQuAsyADMMToleranceTraj f ε ρ X zTilde z e lam) (k : ℕ) :
    z (k + 1) = zTilde (k + 1) + e (k + 1) := (htraj k).2.2.1

/-- Extract the nodewise dual update from `IsQuAsyADMMToleranceTraj`. -/
theorem IsQuAsyADMMToleranceTraj.lam_succ_eq
    (htraj : IsQuAsyADMMToleranceTraj f ε ρ X zTilde z e lam) (k : ℕ) (i : V) :
    lam (k + 1) i = lam k i + ρ • (X (k + 1) i - z (k + 1) i) := (htraj k).2.2.2 i

/-- Every `IsQuAsyADMMToleranceTraj` with `0 ≤ ε`, `0 < ρ`, and complete `E` is an
`ADMM.IsInexactAdmmTraj` for `g = consensusIndicator ε`. -/
theorem isQuAsyADMMToleranceTraj_iff_isInexactAdmmTraj [CompleteSpace E]
    (hε : 0 ≤ ε) (hρ : 0 < ρ) :
    IsQuAsyADMMToleranceTraj f ε ρ X zTilde z e lam ↔
      ADMM.IsInexactAdmmTraj (sumLocalCost f) (consensusIndicator ε)
        (ContinuousLinearMap.id ℝ (NetworkVec V E))
        (-ContinuousLinearMap.id ℝ (NetworkVec V E)) 0 ρ X zTilde z e lam := by
  rw [isQuAsyADMMToleranceTraj_iff, ADMM.isInexactAdmmTraj_iff, consensusIndicator_def]
  refine forall_congr' fun k ↦ and_congr (isNodewiseXMin_iff_isAdmmXMin f ρ _ _ _) ?_
  rw [ADMM.isInexactZUpdate_iff, ADMM.isAdmmZMin_charIndicator_iff_nearestPointProj
    (nonempty_consensusToleranceSet V E hε) (isClosed_consensusToleranceSet V E ε)
    (convex_consensusToleranceSet V E ε) hρ, ContinuousLinearMap.id_apply]
  exact ⟨fun ⟨hzT, hze, hlam⟩ ↦ ⟨⟨hzT, hze⟩,
      (isAdmmDualUpdate_iff_nodewise ρ (X (k + 1)) (z (k + 1)) (lam k) (lam (k + 1))).mpr hlam⟩,
    fun ⟨⟨hzT, hze⟩, hlam⟩ ↦ ⟨hzT, hze,
      (isAdmmDualUpdate_iff_nodewise ρ (X (k + 1)) (z (k + 1)) (lam k) (lam (k + 1))).mp hlam⟩⟩

/-- Projection onto `ADMM.IsInexactAdmmTraj` for `IsQuAsyADMMToleranceTraj`. -/
theorem IsQuAsyADMMToleranceTraj.isInexactAdmmTraj [CompleteSpace E]
    (hε : 0 ≤ ε) (hρ : 0 < ρ) (htraj : IsQuAsyADMMToleranceTraj f ε ρ X zTilde z e lam) :
    ADMM.IsInexactAdmmTraj (sumLocalCost f) (consensusIndicator ε)
      (ContinuousLinearMap.id ℝ (NetworkVec V E))
      (-ContinuousLinearMap.id ℝ (NetworkVec V E)) 0 ρ X zTilde z e lam :=
  (isQuAsyADMMToleranceTraj_iff_isInexactAdmmTraj hε hρ).mp htraj

end ToleranceExtractors

end NodewiseBridge

/-! ### Repaired Convergence Theorems for Algorithm 1 -/

section RepairedConvergence

/-- Nonnegative strong convexity `StrongConvexOn Set.univ (m i) (f i)` (`0 ≤ m i`) implies
ordinary convexity `ConvexOn ℝ Set.univ (f i)` for every node `i : V`. -/
theorem stronglyConvexOn_implies_convexOn {V E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : V → E → ℝ} {m : V → ℝ} (hm : ∀ i : V, 0 ≤ m i)
    (hf : ∀ i : V, StrongConvexOn Set.univ (m i) (f i)) :
    ∀ i : V, ConvexOn ℝ Set.univ (f i) := fun i ↦
  (hf i).convexOn fun r ↦ mul_nonneg (div_nonneg (hm i) (by norm_num)) (sq_nonneg r)

private lemma id_neg_id_sub {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (u v : H) :
    (ContinuousLinearMap.id ℝ H) u + (-ContinuousLinearMap.id ℝ H) v - 0 = u - v := by
  simp [sub_eq_add_neg]

private lemma neg_id_norm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (u : H) :
    ‖(-ContinuousLinearMap.id ℝ H) u‖ = ‖u‖ := by
  rw [neg_apply, ContinuousLinearMap.id_apply, norm_neg]

private lemma exactConsensus_epigraph_convex {V E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    Convex ℝ {p : NetworkVec V E × ℝ |
      VariationalAnalysis.charIndicator (exactConsensusSet V E) p.1 ≤ (p.2 : EReal)} :=
  VariationalAnalysis.convex_epigraph_charIndicator_iff.mpr (convex_exactConsensusSet V E)

/-- **Ergodic $O(1/N)$ convergence under exact tolerance projection**: when `z (k + 1)` equals the
exact Euclidean projection onto `consensusToleranceSet V E ε` (`∀ k, e (k + 1) = 0`),
`IsQuAsyADMMToleranceTraj` achieves exact $O(1/N)$ ergodic convergence on `distLagrangian f ε`,
primal consensus residual, and objective value gap. -/
theorem converge_alg1_exact {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : V → E → ℝ}
    (hf : ∀ i : V, ConvexOn ℝ Set.univ (f i)) {ε ρ : ℝ} (hε : 0 ≤ ε) (hρ : 0 < ρ)
    {X zTilde z e lam : ℕ → NetworkVec V E}
    (htraj : IsQuAsyADMMToleranceTraj f ε ρ X zTilde z e lam) (he : ∀ k : ℕ, e (k + 1) = 0)
    {XStar zStar lamStar : NetworkVec V E} (hsad : IsDistSaddlePoint f ε XStar zStar lamStar)
    {N : ℕ} (hN : 0 < N) :
    let D₀ : ℝ := (1 / (2 * ρ)) * ‖lam 0 - lamStar‖ ^ 2 + (ρ / 2) * ‖z 0 - zStar‖ ^ 2
    let D₀Plus : ℝ :=
      (1 / (2 * ρ)) * (‖lam 0 - lamStar‖ + 1) ^ 2 + (ρ / 2) * ‖z 0 - zStar‖ ^ 2
    let gap : ℝ :=
      sumLocalCost f (ADMM.ergodicAvg X N) +
        ⟪lamStar, ADMM.ergodicAvg X N - ADMM.ergodicAvg z N⟫_ℝ - sumLocalCost f XStar
    ADMM.ergodicAvg z N ∈ consensusToleranceSet V E ε ∧
      (0 ≤ gap ∧ gap ≤ D₀ / (N : ℝ)) ∧
      distLagrangian f ε XStar zStar lamStar ≤
        distLagrangian f ε (ADMM.ergodicAvg X N) (ADMM.ergodicAvg z N) lamStar ∧
      distLagrangian f ε (ADMM.ergodicAvg X N) (ADMM.ergodicAvg z N) lamStar ≤
        distLagrangian f ε XStar zStar lamStar + ((D₀ / (N : ℝ) : ℝ) : EReal) ∧
      ‖ADMM.ergodicAvg X N - ADMM.ergodicAvg z N‖ ≤ D₀Plus / (N : ℝ) ∧
      |sumLocalCost f (ADMM.ergodicAvg X N) - sumLocalCost f XStar| ≤
        (D₀ + ‖lamStar‖ * D₀Plus) / (N : ℝ) := by
  dsimp only
  have hF_conv := convexOn_sumLocalCost (V := V) hf
  have htraj' := htraj.isInexactAdmmTraj hε hρ
  have hsad' := isDistSaddlePoint_iff_isAdmmSaddlePoint.mp hsad
  have hg_dom : ∃ z₀ : NetworkVec V E, consensusIndicator ε z₀ ≠ ⊤ :=
    let ⟨z₀, hz₀⟩ := nonempty_consensusToleranceSet V E hε
    ⟨z₀, by simp [hz₀]⟩
  have hrate := ADMM.exact_admm_ergodic_rate hρ hF_conv (convex_epigraph_consensusIndicator ε)
    (consensusIndicator_ne_bot ε) hg_dom htraj' he hsad' hN
  dsimp only at hrate
  have hz_mem : ADMM.ergodicAvg z N ∈ consensusToleranceSet V E ε :=
    by_contra fun hz_not ↦ hrate.1 (consensusIndicator_of_notMem hz_not)
  have hzStar_mem : zStar ∈ consensusToleranceSet V E ε :=
    mem_consensusToleranceSet_of_isDistSaddlePoint hε hsad
  have hXStar_eq : XStar = zStar := eq_of_isDistSaddlePoint hε hsad
  rw [id_neg_id_sub, neg_id_norm, consensusIndicator_of_mem hz_mem,
    consensusIndicator_of_mem hzStar_mem, EReal.toReal_zero] at hrate
  simp only [add_zero, sub_zero] at hrate
  refine ⟨hz_mem, hrate.2.1, (isDistSaddlePoint_iff.mp hsad).2 _ _, ?_, hrate.2.2.1,
    hrate.2.2.2⟩
  have hlag_star : distLagrangian f ε XStar zStar lamStar = ((sumLocalCost f XStar : ℝ) : EReal) :=
    by rw [distLagrangian_eq_of_mem f XStar lamStar hzStar_mem, ← hXStar_eq, sub_self,
      inner_zero_right, add_zero]
  rw [distLagrangian_eq_of_mem f _ lamStar hz_mem, hlag_star, ← EReal.coe_add,
    EReal.coe_le_coe_iff]
  linarith [hrate.2.1.2]

/-- **Ergodic convergence under bounded-error inexact tolerance projection**: if `z (k + 1)`
remains in `consensusToleranceSet V _ ε`, the perturbation norms satisfy
`‖e (k + 1)‖ ≤ 2 * Δ * √(|V| * p)`, and the primal-dual iterates remain bounded by `R`, then the
actual ergodic averages achieve `O(1/N) + (R + ‖lamStar‖) * (2 * Δ * √(|V| * p))` optimality gap on
`distLagrangian f ε`. -/
theorem converge_alg1_bounded_inexact_tolerance {V : Type*} [Fintype V] {p : ℕ}
    {f : V → EuclideanSpace ℝ (Fin p) → ℝ}
    (hf : ∀ i : V, ConvexOn ℝ Set.univ (f i)) {ε ρ : ℝ} (hε : 0 ≤ ε) (hρ : 0 < ρ)
    {Δ : ℚ} {R : ℝ}
    {X zTilde z e lam : ℕ → NetworkVec V (EuclideanSpace ℝ (Fin p))}
    (htraj : IsQuAsyADMMToleranceTraj f ε ρ X zTilde z e lam)
    (hz_mem : ∀ k : ℕ, z (k + 1) ∈ consensusToleranceSet V (EuclideanSpace ℝ (Fin p)) ε)
    (herr : ∀ k : ℕ, ‖e (k + 1)‖ ≤ 2 * (Δ : ℝ) * Real.sqrt (Fintype.card V * p))
    {XStar zStar lamStar : NetworkVec V (EuclideanSpace ℝ (Fin p))}
    (hbdd : ∀ k : ℕ, ‖lam (k + 1) - lamStar‖ + ρ * ‖z (k + 1) - zStar‖ ≤ R)
    (hsad : IsDistSaddlePoint f ε XStar zStar lamStar)
    {N : ℕ} (hN : 0 < N) :
    let D₀ : ℝ := (1 / (2 * ρ)) * ‖lam 0 - lamStar‖ ^ 2 + (ρ / 2) * ‖z 0 - zStar‖ ^ 2
    let err : ℝ := 2 * (Δ : ℝ) * Real.sqrt (Fintype.card V * p)
    let gap : ℝ :=
      sumLocalCost f (ADMM.ergodicAvg X N) +
        ⟪lamStar, ADMM.ergodicAvg X N - ADMM.ergodicAvg z N⟫_ℝ - sumLocalCost f XStar
    ADMM.ergodicAvg z N ∈ consensusToleranceSet V (EuclideanSpace ℝ (Fin p)) ε ∧
      (0 ≤ gap ∧ gap ≤ D₀ / (N : ℝ) + (R + ‖lamStar‖) * err) ∧
      distLagrangian f ε XStar zStar lamStar ≤
        distLagrangian f ε (ADMM.ergodicAvg X N) (ADMM.ergodicAvg z N) lamStar ∧
      distLagrangian f ε (ADMM.ergodicAvg X N) (ADMM.ergodicAvg z N) lamStar ≤
        distLagrangian f ε XStar zStar lamStar +
          ((D₀ / (N : ℝ) + (R + ‖lamStar‖) * err : ℝ) : EReal) := by
  dsimp only
  have hF_conv := convexOn_sumLocalCost (V := V) hf
  have htraj' := htraj.isInexactAdmmTraj hε hρ
  have hsad' := isDistSaddlePoint_iff_isAdmmSaddlePoint.mp hsad
  have hg_dom : ∃ z₀ : NetworkVec V (EuclideanSpace ℝ (Fin p)), consensusIndicator ε z₀ ≠ ⊤ :=
    let ⟨z₀, hz₀⟩ := nonempty_consensusToleranceSet V (EuclideanSpace ℝ (Fin p)) hε
    ⟨z₀, by simp [hz₀]⟩
  have hgz_le : ∀ k : ℕ, consensusIndicator ε (z (k + 1)) ≤
      consensusIndicator ε (zTilde (k + 1)) := fun k ↦ by
    rw [consensusIndicator_of_mem (hz_mem k)]; exact consensusIndicator_nonneg ε _
  have hR : 0 ≤ R :=
    le_trans (add_nonneg (norm_nonneg _) (mul_nonneg hρ.le (norm_nonneg _))) (hbdd 0)
  have hact := ADMM.inexact_admm_actual_lagrangian_le hρ hF_conv
    (convex_epigraph_consensusIndicator ε) (consensusIndicator_ne_bot ε) hg_dom htraj' hgz_le
    hsad' hR (fun k ↦ by rw [neg_id_norm]; exact herr k)
    (fun k ↦ by rw [neg_id_norm]; exact hbdd k) hN
  dsimp only at hact
  have hz_avg_mem : ADMM.ergodicAvg z N ∈ consensusToleranceSet V (EuclideanSpace ℝ (Fin p)) ε :=
    by_contra fun hz_not ↦ hact.1 (consensusIndicator_of_notMem hz_not)
  have hzStar_mem : zStar ∈ consensusToleranceSet V (EuclideanSpace ℝ (Fin p)) ε :=
    mem_consensusToleranceSet_of_isDistSaddlePoint hε hsad
  have hXStar_eq : XStar = zStar := eq_of_isDistSaddlePoint hε hsad
  rw [id_neg_id_sub, neg_id_norm, consensusIndicator_of_mem hz_avg_mem,
    consensusIndicator_of_mem hzStar_mem, EReal.toReal_zero, add_zero, add_zero] at hact
  refine ⟨hz_avg_mem, ⟨hact.2.1, hact.2.2⟩, (isDistSaddlePoint_iff.mp hsad).2 _ _, ?_⟩
  have hlag_star : distLagrangian f ε XStar zStar lamStar = ((sumLocalCost f XStar : ℝ) : EReal) :=
    by rw [distLagrangian_eq_of_mem f XStar lamStar hzStar_mem, ← hXStar_eq, sub_self,
      inner_zero_right, add_zero]
  rw [distLagrangian_eq_of_mem f _ lamStar hz_avg_mem, hlag_star, ← EReal.coe_add,
    EReal.coe_le_coe_iff]
  linarith [hact.2.2]

/-- If every node stops quantized splitting consensus with a common quantized vector `m * Δ`, then
the constant network iterate belongs to `consensusToleranceSet V _ ε` for every `0 ≤ ε`. -/
theorem mem_consensusToleranceSet_of_common_quasavco_stop (V : Type*) {p : ℕ} (Δ : ℚ)
    (m : Fin p → ℤ) {ε : ℝ} (hε : 0 ≤ ε) :
    constNetworkVec V ((Δ : ℝ) • WithLp.toLp 2 (fun k ↦ (m k : ℝ))) ∈
      consensusToleranceSet V (EuclideanSpace ℝ (Fin p)) ε :=
  constNetworkVec_mem_consensusToleranceSet_of_quasavco V Δ m hε

/-- **Ergodic convergence under quantized consensus averaging (`IsDistSaddlePoint f 0`)**: when
`IsQuAsyADMMConsensusTraj` runs with exact-average target
`zTilde (k + 1) = Π_{C_0}(X (k + 1) + ρ⁻¹ • lam k)`, nodewise quantized-averaging error
`‖z (k + 1) i - zTilde (k + 1) i‖ ≤ 2 * Δ * √p`, and bounded iterates relative to an
exact-consensus saddle point `(XStar, zStar, lamStar)` (`IsDistSaddlePoint f 0`),
1. `(ergodicAvg X N, ergodicAvg zTilde N)` satisfies
   `0 ≤ gapTilde ≤ D₀ / N + R * (2 * Δ * √(|V| * p))`,
   and actual `(ergodicAvg X N, ergodicAvg z N)` satisfies
   `-(‖lamStar‖ * err) ≤ gapActual ≤ D₀ / N + (R + ‖lamStar‖) * err`;
2. whenever `4 * Δ * √p ≤ ε`, every `z (k + 1)` and `ergodicAvg z N` belong to
   `consensusToleranceSet V _ ε`. -/
theorem converge_alg1_consensus_quasavco {V : Type*} [Fintype V] {p : ℕ}
    {f : V → EuclideanSpace ℝ (Fin p) → ℝ}
    (hf : ∀ i : V, ConvexOn ℝ Set.univ (f i)) {ρ : ℝ} (hρ : 0 < ρ)
    {Δ : ℚ} (hΔ : 0 ≤ Δ) {R ε : ℝ}
    {X zTilde z e lam : ℕ → NetworkVec V (EuclideanSpace ℝ (Fin p))}
    (htraj : IsQuAsyADMMConsensusTraj f ρ X zTilde z e lam)
    (herr_node : ∀ k : ℕ, ∀ i : V,
      ‖z (k + 1) i - zTilde (k + 1) i‖ ≤ 2 * (Δ : ℝ) * Real.sqrt p)
    {XStar zStar lamStar : NetworkVec V (EuclideanSpace ℝ (Fin p))}
    (hbdd : ∀ k : ℕ, ‖lam (k + 1) - lamStar‖ + ρ * ‖z (k + 1) - zStar‖ ≤ R)
    (hsad : IsDistSaddlePoint f 0 XStar zStar lamStar)
    {N : ℕ} (hN : 0 < N) :
    let D₀ : ℝ := (1 / (2 * ρ)) * ‖lam 0 - lamStar‖ ^ 2 + (ρ / 2) * ‖z 0 - zStar‖ ^ 2
    let err : ℝ := 2 * (Δ : ℝ) * Real.sqrt (Fintype.card V * p)
    let gapTilde : ℝ :=
      sumLocalCost f (ADMM.ergodicAvg X N) +
        ⟪lamStar, ADMM.ergodicAvg X N - ADMM.ergodicAvg zTilde N⟫_ℝ - sumLocalCost f XStar
    let gapActual : ℝ :=
      sumLocalCost f (ADMM.ergodicAvg X N) +
        ⟪lamStar, ADMM.ergodicAvg X N - ADMM.ergodicAvg z N⟫_ℝ - sumLocalCost f XStar
    ADMM.ergodicAvg zTilde N ∈ exactConsensusSet V (EuclideanSpace ℝ (Fin p)) ∧
      (0 ≤ gapTilde ∧ gapTilde ≤ D₀ / (N : ℝ) + R * err) ∧
      (-(‖lamStar‖ * err) ≤ gapActual ∧ gapActual ≤ D₀ / (N : ℝ) + (R + ‖lamStar‖) * err) ∧
      (4 * (Δ : ℝ) * Real.sqrt p ≤ ε →
        (∀ k : ℕ, z (k + 1) ∈ consensusToleranceSet V (EuclideanSpace ℝ (Fin p)) ε) ∧
          ADMM.ergodicAvg z N ∈ consensusToleranceSet V (EuclideanSpace ℝ (Fin p)) ε) := by
  dsimp only
  have hF_conv := convexOn_sumLocalCost (V := V) hf
  have htraj' := htraj.isInexactAdmmTraj hρ
  have hsad' := isDistSaddlePoint_zero_iff_exactConsensus.mp hsad
  have hg_dom : ∃ z₀ : NetworkVec V (EuclideanSpace ℝ (Fin p)),
      VariationalAnalysis.charIndicator (exactConsensusSet V (EuclideanSpace ℝ (Fin p))) z₀ ≠ ⊤ :=
    let ⟨z₀, hz₀⟩ := nonempty_exactConsensusSet V (EuclideanSpace ℝ (Fin p))
    ⟨z₀, by simp [hz₀]⟩
  have he_node : ∀ k : ℕ, ∀ i : V, ‖e (k + 1) i‖ ≤ 2 * (Δ : ℝ) * Real.sqrt p := fun k i ↦ by
    have hzi : z (k + 1) i - zTilde (k + 1) i = e (k + 1) i := by
      rw [htraj.z_succ_eq k, PiLp.add_apply, add_sub_cancel_left]
    rw [← hzi]
    exact herr_node k i
  have herr_net : ∀ k : ℕ, ‖e (k + 1)‖ ≤ 2 * (Δ : ℝ) * Real.sqrt (Fintype.card V * p) :=
    fun k ↦ nodewise_err_norm_le_euclidean hΔ (he_node k)
  have herr_nn : 0 ≤ 2 * (Δ : ℝ) * Real.sqrt (Fintype.card V * p) :=
    mul_nonneg (mul_nonneg (by norm_num) (Rat.cast_nonneg.mpr hΔ)) (Real.sqrt_nonneg _)
  have hR : 0 ≤ R :=
    le_trans (add_nonneg (norm_nonneg _) (mul_nonneg hρ.le (norm_nonneg _))) (hbdd 0)
  have hrate := ADMM.inexact_admm_bounded_rate hρ hF_conv exactConsensus_epigraph_convex
    (VariationalAnalysis.charIndicator_ne_bot _) hg_dom htraj' hsad' herr_nn hR
    (fun k ↦ by rw [neg_id_norm]; exact herr_net k)
    (fun k ↦ by rw [neg_id_norm]; exact hbdd k) hN
  dsimp only at hrate
  have hz_tilde_mem : ADMM.ergodicAvg zTilde N ∈ exactConsensusSet V (EuclideanSpace ℝ (Fin p)) :=
    by_contra fun hz_not ↦ hrate.1 (VariationalAnalysis.charIndicator_of_notMem hz_not)
  have hzStar_mem : zStar ∈ exactConsensusSet V (EuclideanSpace ℝ (Fin p)) := by
    rw [← consensusToleranceSet_zero_eq]
    exact mem_consensusToleranceSet_of_isDistSaddlePoint le_rfl hsad
  rw [id_neg_id_sub, neg_id_norm, VariationalAnalysis.charIndicator_of_mem hz_tilde_mem,
    VariationalAnalysis.charIndicator_of_mem hzStar_mem, EReal.toReal_zero] at hrate
  simp only [add_zero, sub_zero] at hrate
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have he_avg_norm : ‖ADMM.ergodicAvg e N‖ ≤ 2 * (Δ : ℝ) * Real.sqrt (Fintype.card V * p) := by
    rw [ADMM.ergodicAvg_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN_pos.le)]
    calc (N : ℝ)⁻¹ * ‖∑ k ∈ Finset.range N, e (k + 1)‖
        ≤ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ‖e (k + 1)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hN_pos.le)
      _ ≤ (N : ℝ)⁻¹ * ∑ _k ∈ Finset.range N, 2 * (Δ : ℝ) * Real.sqrt (Fintype.card V * p) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ herr_net k)
            (inv_nonneg.mpr hN_pos.le)
      _ = 2 * (Δ : ℝ) * Real.sqrt (Fintype.card V * p) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hN_pos.ne', one_mul]
  have hz_avg_split : ADMM.ergodicAvg z N = ADMM.ergodicAvg zTilde N + ADMM.ergodicAvg e N := by
    rw [← ADMM.ergodicAvg_add]
    exact ADMM.ergodicAvg_congr fun k _ ↦ htraj.z_succ_eq k
  have hgap_split :
      sumLocalCost f (ADMM.ergodicAvg X N) +
          ⟪lamStar, ADMM.ergodicAvg X N - ADMM.ergodicAvg z N⟫_ℝ - sumLocalCost f XStar =
        (sumLocalCost f (ADMM.ergodicAvg X N) +
            ⟪lamStar, ADMM.ergodicAvg X N - ADMM.ergodicAvg zTilde N⟫_ℝ - sumLocalCost f XStar) -
          ⟪lamStar, ADMM.ergodicAvg e N⟫_ℝ := by
    rw [hz_avg_split, show ADMM.ergodicAvg X N - (ADMM.ergodicAvg zTilde N + ADMM.ergodicAvg e N) =
      (ADMM.ergodicAvg X N - ADMM.ergodicAvg zTilde N) - ADMM.ergodicAvg e N by abel,
      inner_sub_right]
    ring
  have hcs_abs : |⟪lamStar, ADMM.ergodicAvg e N⟫_ℝ| ≤
      ‖lamStar‖ * (2 * (Δ : ℝ) * Real.sqrt (Fintype.card V * p)) :=
    (abs_real_inner_le_norm lamStar (ADMM.ergodicAvg e N)).trans
      (mul_le_mul_of_nonneg_left he_avg_norm (norm_nonneg lamStar))
  obtain ⟨habs_low, habs_high⟩ := abs_le.mp hcs_abs
  refine ⟨hz_tilde_mem, hrate.2.1, ⟨?_, ?_⟩, fun h4 ↦ ?_⟩
  · rw [hgap_split]; linarith [hrate.2.1.1]
  · rw [hgap_split]; linarith [hrate.2.1.2]
  · have hz_tol : ∀ k : ℕ, z (k + 1) ∈ consensusToleranceSet V (EuclideanSpace ℝ (Fin p)) ε := by
      intro k i j
      have hzt_mem : zTilde (k + 1) ∈ exactConsensusSet V (EuclideanSpace ℝ (Fin p)) := by
        rw [htraj.zTilde_succ_eq k]
        refine Metric.nearestPointProj_mem_of_mem_unpSet ?_
        rw [Metric.unpSet_eq_univ_of_isClosed_convex
          (nonempty_exactConsensusSet V (EuclideanSpace ℝ (Fin p)))
          (isClosed_exactConsensusSet V (EuclideanSpace ℝ (Fin p)))
          (convex_exactConsensusSet V (EuclideanSpace ℝ (Fin p)))]
        exact Set.mem_univ _
      have hij : zTilde (k + 1) i = zTilde (k + 1) j := hzt_mem i j
      calc ‖z (k + 1) i - z (k + 1) j‖
          = ‖(z (k + 1) i - zTilde (k + 1) i) + (zTilde (k + 1) j - z (k + 1) j)‖ := by
            rw [hij]; congr 1; abel
        _ ≤ ‖z (k + 1) i - zTilde (k + 1) i‖ + ‖zTilde (k + 1) j - z (k + 1) j‖ :=
            norm_add_le _ _
        _ = ‖z (k + 1) i - zTilde (k + 1) i‖ + ‖z (k + 1) j - zTilde (k + 1) j‖ := by
            rw [norm_sub_rev (zTilde (k + 1) j) (z (k + 1) j)]
        _ ≤ 2 * (Δ : ℝ) * Real.sqrt p + 2 * (Δ : ℝ) * Real.sqrt p :=
            add_le_add (herr_node k i) (herr_node k j)
        _ = 4 * (Δ : ℝ) * Real.sqrt p := by ring
        _ ≤ ε := h4
    exact ⟨hz_tol, ADMM.ergodicAvg_mem_of_convex (convex_consensusToleranceSet V _ ε) hN
      fun k _ ↦ hz_tol k⟩

/-- Dynamically refined quantization levels `Δ : ℕ → ℚ` with `0 ≤ Δ k` and
`Summable (fun k ↦ (Δ k : ℝ))` guarantee `Summable (fun k ↦ ‖e (k + 1)‖)` whenever nodewise errors
satisfy `‖e (k + 1) i‖ ≤ 2 * (Δ k : ℝ) * √p`. -/
theorem summable_norm_err_of_summable_quant {V : Type*} [Fintype V] {p : ℕ}
    {e : ℕ → NetworkVec V (EuclideanSpace ℝ (Fin p))} {Δ : ℕ → ℚ}
    (hΔ : ∀ k : ℕ, 0 ≤ Δ k) (hsum : Summable (fun k : ℕ ↦ (Δ k : ℝ)))
    (he : ∀ k : ℕ, ∀ i : V, ‖e (k + 1) i‖ ≤ 2 * (Δ k : ℝ) * Real.sqrt p) :
    Summable (fun k : ℕ ↦ ‖e (k + 1)‖) := by
  have hdom : Summable (fun k : ℕ ↦ (2 * Real.sqrt (Fintype.card V * p)) * (Δ k : ℝ)) :=
    hsum.mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hdom
  exact (nodewise_err_norm_le_euclidean (hΔ k) (he k)).trans_eq (by ring)

private lemma actual_ergodic_residual_le_of_summable {V E : Type*} [Fintype V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {zTilde z e : ℕ → NetworkVec V E} (hz : ∀ k, z (k + 1) = zTilde (k + 1) + e (k + 1))
    (hsum : Summable (fun k : ℕ ↦ ‖e (k + 1)‖)) {X : ℕ → NetworkVec V E} {N : ℕ} (hN : 0 < N)
    {C : ℝ}
    (htilde : ‖ADMM.ergodicAvg X N - ADMM.ergodicAvg zTilde N‖ ≤ C / (N : ℝ)) :
    ‖ADMM.ergodicAvg X N - ADMM.ergodicAvg z N‖ ≤ (C + ∑' k : ℕ, ‖e (k + 1)‖) / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have he_avg_norm : ‖ADMM.ergodicAvg e N‖ ≤ (∑' k : ℕ, ‖e (k + 1)‖) / (N : ℝ) := by
    rw [ADMM.ergodicAvg_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN_pos.le),
      div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hN_pos.le)
    exact (norm_sum_le _ _).trans (hsum.sum_le_tsum (Finset.range N) fun _ _ ↦ norm_nonneg _)
  have hz_split : ADMM.ergodicAvg X N - ADMM.ergodicAvg z N =
      (ADMM.ergodicAvg X N - ADMM.ergodicAvg zTilde N) - ADMM.ergodicAvg e N := by
    have hsum_z : ADMM.ergodicAvg z N = ADMM.ergodicAvg zTilde N + ADMM.ergodicAvg e N := by
      rw [← ADMM.ergodicAvg_add]
      exact ADMM.ergodicAvg_congr fun k _ ↦ hz k
    rw [hsum_z]; abel
  rw [hz_split, add_div]
  exact (norm_sub_le _ _).trans (add_le_add htilde he_avg_norm)

/-- **Ergodic $O(1/N)$ convergence under summable tolerance-projection perturbations**: under
`Summable (fun k ↦ ‖e (k + 1)‖)` along `IsQuAsyADMMToleranceTraj`, the Lyapunov energy remains
uniformly bounded for all `k` and the ergodic iterates achieve unconditional $O(1/N)$
convergence. -/
theorem converge_alg1_summable_refinement {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : V → E → ℝ}
    (hf : ∀ i : V, ConvexOn ℝ Set.univ (f i)) {ε ρ : ℝ} (hε : 0 ≤ ε) (hρ : 0 < ρ)
    {X zTilde z e lam : ℕ → NetworkVec V E}
    (htraj : IsQuAsyADMMToleranceTraj f ε ρ X zTilde z e lam)
    {XStar zStar lamStar : NetworkVec V E} (hsad : IsDistSaddlePoint f ε XStar zStar lamStar)
    (hsum : Summable (fun k : ℕ ↦ ‖e (k + 1)‖)) :
    let S : ℝ := ∑' k : ℕ, ‖e (k + 1)‖
    let V_lyap : ℕ → ℝ := fun k ↦ (1 / ρ) * ‖lam k - lamStar‖ ^ 2 + ρ * ‖z k - zStar‖ ^ 2
    let M : ℝ := √(V_lyap 0) + 2 * √(2 * ρ) * S
    let D₀ : ℝ := (1 / (2 * ρ)) * ‖lam 0 - lamStar‖ ^ 2 + (ρ / 2) * ‖z 0 - zStar‖ ^ 2
    let D₀Plus : ℝ :=
      (1 / (2 * ρ)) * (‖lam 0 - lamStar‖ + 1) ^ 2 + (ρ / 2) * ‖z 0 - zStar‖ ^ 2
    (∀ k : ℕ, √(V_lyap k) ≤ M ∧ ‖lam k - lamStar‖ + ρ * ‖z k - zStar‖ ≤ √(2 * ρ) * M) ∧
      (∀ {N : ℕ}, 0 < N →
        let gap : ℝ :=
          sumLocalCost f (ADMM.ergodicAvg X N) +
            ⟪lamStar, ADMM.ergodicAvg X N - ADMM.ergodicAvg zTilde N⟫_ℝ - sumLocalCost f XStar
        ADMM.ergodicAvg zTilde N ∈ consensusToleranceSet V E ε ∧
          (0 ≤ gap ∧ gap ≤ (D₀ + √(2 * ρ) * M * S) / (N : ℝ)) ∧
          distLagrangian f ε XStar zStar lamStar ≤
            distLagrangian f ε (ADMM.ergodicAvg X N) (ADMM.ergodicAvg zTilde N) lamStar ∧
          distLagrangian f ε (ADMM.ergodicAvg X N) (ADMM.ergodicAvg zTilde N) lamStar ≤
            distLagrangian f ε XStar zStar lamStar +
              (((D₀ + √(2 * ρ) * M * S) / (N : ℝ) : ℝ) : EReal) ∧
          ‖ADMM.ergodicAvg X N - ADMM.ergodicAvg zTilde N‖ ≤
            (D₀Plus + (√(2 * ρ) * M + 1) * S) / (N : ℝ) ∧
          ‖ADMM.ergodicAvg X N - ADMM.ergodicAvg z N‖ ≤
            (D₀Plus + (√(2 * ρ) * M + 2) * S) / (N : ℝ) ∧
          |sumLocalCost f (ADMM.ergodicAvg X N) - sumLocalCost f XStar| ≤
            (D₀ + √(2 * ρ) * M * S + ‖lamStar‖ * (D₀Plus + (√(2 * ρ) * M + 1) * S)) /
              (N : ℝ)) := by
  dsimp only
  have hF_conv := convexOn_sumLocalCost (V := V) hf
  have htraj' := htraj.isInexactAdmmTraj hε hρ
  have hsad' := isDistSaddlePoint_iff_isAdmmSaddlePoint.mp hsad
  have hg_dom : ∃ z₀ : NetworkVec V E, consensusIndicator ε z₀ ≠ ⊤ :=
    let ⟨z₀, hz₀⟩ := nonempty_consensusToleranceSet V E hε
    ⟨z₀, by simp [hz₀]⟩
  have hsum' : Summable (fun k : ℕ ↦ ‖(-ContinuousLinearMap.id ℝ (NetworkVec V E)) (e (k + 1))‖) :=
    by simpa only [neg_id_norm] using hsum
  have hrate := ADMM.summable_inexact_admm_rate hρ hF_conv (convex_epigraph_consensusIndicator ε)
    (consensusIndicator_ne_bot ε) hg_dom htraj' hsad' hsum'
  dsimp only at hrate
  have hzStar_mem : zStar ∈ consensusToleranceSet V E ε :=
    mem_consensusToleranceSet_of_isDistSaddlePoint hε hsad
  have hXStar_eq : XStar = zStar := eq_of_isDistSaddlePoint hε hsad
  simp only [ADMM.admmLyapunovEnergy_def, neg_id_norm] at hrate
  refine ⟨hrate.1, fun {N} hN ↦ ?_⟩
  have hN_rate := hrate.2 hN
  have hz_mem : ADMM.ergodicAvg zTilde N ∈ consensusToleranceSet V E ε :=
    by_contra fun hz_not ↦ hN_rate.1 (consensusIndicator_of_notMem hz_not)
  rw [id_neg_id_sub, consensusIndicator_of_mem hz_mem, consensusIndicator_of_mem hzStar_mem,
    EReal.toReal_zero] at hN_rate
  simp only [add_zero, sub_zero] at hN_rate
  refine ⟨hz_mem, hN_rate.2.1, (isDistSaddlePoint_iff.mp hsad).2 _ _, ?_, hN_rate.2.2.1, ?_,
    hN_rate.2.2.2⟩
  · have hlag_star :
        distLagrangian f ε XStar zStar lamStar = ((sumLocalCost f XStar : ℝ) : EReal) := by
      rw [distLagrangian_eq_of_mem f XStar lamStar hzStar_mem, ← hXStar_eq, sub_self,
        inner_zero_right, add_zero]
    rw [distLagrangian_eq_of_mem f _ lamStar hz_mem, hlag_star, ← EReal.coe_add,
      EReal.coe_le_coe_iff]
    linarith [hN_rate.2.1.2]
  · exact (actual_ergodic_residual_le_of_summable htraj.z_succ_eq hsum hN hN_rate.2.2.1).trans_eq
      (by congr 1; ring)

/-- **Ergodic $O(1/N)$ convergence under summable exact-consensus perturbations**: under
`Summable (fun k ↦ ‖e (k + 1)‖)` along `IsQuAsyADMMConsensusTraj`, the Lyapunov energy remains
uniformly bounded for all `k` and the ergodic iterates achieve unconditional $O(1/N)$ convergence
relative to an exact-consensus saddle point (`IsDistSaddlePoint f 0`). -/
theorem converge_alg1_consensus_summable_refinement {V E : Type*} [Fintype V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {f : V → E → ℝ}
    (hf : ∀ i : V, ConvexOn ℝ Set.univ (f i)) {ρ : ℝ} (hρ : 0 < ρ)
    {X zTilde z e lam : ℕ → NetworkVec V E}
    (htraj : IsQuAsyADMMConsensusTraj f ρ X zTilde z e lam)
    {XStar zStar lamStar : NetworkVec V E} (hsad : IsDistSaddlePoint f 0 XStar zStar lamStar)
    (hsum : Summable (fun k : ℕ ↦ ‖e (k + 1)‖)) :
    let S : ℝ := ∑' k : ℕ, ‖e (k + 1)‖
    let V_lyap : ℕ → ℝ := fun k ↦ (1 / ρ) * ‖lam k - lamStar‖ ^ 2 + ρ * ‖z k - zStar‖ ^ 2
    let M : ℝ := √(V_lyap 0) + 2 * √(2 * ρ) * S
    let D₀ : ℝ := (1 / (2 * ρ)) * ‖lam 0 - lamStar‖ ^ 2 + (ρ / 2) * ‖z 0 - zStar‖ ^ 2
    let D₀Plus : ℝ :=
      (1 / (2 * ρ)) * (‖lam 0 - lamStar‖ + 1) ^ 2 + (ρ / 2) * ‖z 0 - zStar‖ ^ 2
    (∀ k : ℕ, √(V_lyap k) ≤ M ∧ ‖lam k - lamStar‖ + ρ * ‖z k - zStar‖ ≤ √(2 * ρ) * M) ∧
      (∀ {N : ℕ}, 0 < N →
        let gap : ℝ :=
          sumLocalCost f (ADMM.ergodicAvg X N) +
            ⟪lamStar, ADMM.ergodicAvg X N - ADMM.ergodicAvg zTilde N⟫_ℝ - sumLocalCost f XStar
        ADMM.ergodicAvg zTilde N ∈ exactConsensusSet V E ∧
          (0 ≤ gap ∧ gap ≤ (D₀ + √(2 * ρ) * M * S) / (N : ℝ)) ∧
          ‖ADMM.ergodicAvg X N - ADMM.ergodicAvg zTilde N‖ ≤
            (D₀Plus + (√(2 * ρ) * M + 1) * S) / (N : ℝ) ∧
          ‖ADMM.ergodicAvg X N - ADMM.ergodicAvg z N‖ ≤
            (D₀Plus + (√(2 * ρ) * M + 2) * S) / (N : ℝ) ∧
          |sumLocalCost f (ADMM.ergodicAvg X N) - sumLocalCost f XStar| ≤
            (D₀ + √(2 * ρ) * M * S + ‖lamStar‖ * (D₀Plus + (√(2 * ρ) * M + 1) * S)) /
              (N : ℝ)) := by
  dsimp only
  have hF_conv := convexOn_sumLocalCost (V := V) hf
  have htraj' := htraj.isInexactAdmmTraj hρ
  have hsad' := isDistSaddlePoint_zero_iff_exactConsensus.mp hsad
  have hg_dom : ∃ z₀ : NetworkVec V E,
      VariationalAnalysis.charIndicator (exactConsensusSet V E) z₀ ≠ ⊤ :=
    let ⟨z₀, hz₀⟩ := nonempty_exactConsensusSet V E
    ⟨z₀, by simp [hz₀]⟩
  have hsum' : Summable (fun k : ℕ ↦ ‖(-ContinuousLinearMap.id ℝ (NetworkVec V E)) (e (k + 1))‖) :=
    by simpa only [neg_id_norm] using hsum
  have hrate := ADMM.summable_inexact_admm_rate hρ hF_conv exactConsensus_epigraph_convex
    (VariationalAnalysis.charIndicator_ne_bot _) hg_dom htraj' hsad' hsum'
  dsimp only at hrate
  have hzStar_mem : zStar ∈ exactConsensusSet V E := by
    rw [← consensusToleranceSet_zero_eq]
    exact mem_consensusToleranceSet_of_isDistSaddlePoint le_rfl hsad
  simp only [ADMM.admmLyapunovEnergy_def, neg_id_norm] at hrate
  refine ⟨hrate.1, fun {N} hN ↦ ?_⟩
  have hN_rate := hrate.2 hN
  have hz_mem : ADMM.ergodicAvg zTilde N ∈ exactConsensusSet V E :=
    by_contra fun hz_not ↦ hN_rate.1 (VariationalAnalysis.charIndicator_of_notMem hz_not)
  rw [id_neg_id_sub, VariationalAnalysis.charIndicator_of_mem hz_mem,
    VariationalAnalysis.charIndicator_of_mem hzStar_mem, EReal.toReal_zero] at hN_rate
  simp only [add_zero, sub_zero] at hN_rate
  refine ⟨hz_mem, hN_rate.2.1, hN_rate.2.2.1, ?_, hN_rate.2.2.2⟩
  exact (actual_ergodic_residual_le_of_summable htraj.z_succ_eq hsum hN hN_rate.2.2.1).trans_eq
    (by congr 1; ring)

end RepairedConvergence

/-! ### Quadratic Simulation Model & Joint Intended-Domain Witness -/

section SimulationQuadratic

/-- Least-squares quadratic local cost function
`simQuadCost A b x = (1 / 2) * ‖A.toEuclideanLin x - b‖ ^ 2` on `EuclideanSpace ℝ (Fin p)`. -/
noncomputable def simQuadCost {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ)
    (b : EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (1 / 2 : ℝ) * ‖A.toEuclideanLin x - b‖ ^ 2

/-- Definitional unfolding of `DistributedADMM.simQuadCost`. -/
theorem simQuadCost_def {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ)
    (b x : EuclideanSpace ℝ (Fin p)) :
    simQuadCost A b x = (1 / 2 : ℝ) * ‖A.toEuclideanLin x - b‖ ^ 2 := rfl

/-- `simQuadCost` is everywhere nonnegative. -/
theorem simQuadCost_nonneg {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ)
    (b x : EuclideanSpace ℝ (Fin p)) : 0 ≤ simQuadCost A b x := by
  rw [simQuadCost_def]; positivity

/-- Evaluation of `simQuadCost A b` at `0`. -/
@[simp, grind =]
theorem simQuadCost_zero {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) (b : EuclideanSpace ℝ (Fin p)) :
    simQuadCost A b 0 = (1 / 2 : ℝ) * ‖b‖ ^ 2 := by simp [simQuadCost_def]

/-- Quadratic-form expansion of `simQuadCost A b x` when `A` is symmetric (`Aᵀ = A`):
`simQuadCost A b x = (1 / 2) * ⟪x, (A * A).toEuclideanLin x⟫_ℝ + ⟪-(A.toEuclideanLin b), x⟫_ℝ +
  (1 / 2) * ‖b‖ ^ 2`. -/
theorem simQuadCost_eq_quadratic_form {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : Aᵀ = A)
    (b x : EuclideanSpace ℝ (Fin p)) :
    simQuadCost A b x =
      (1 / 2 : ℝ) * ⟪x, (A * A).toEuclideanLin x⟫_ℝ + ⟪-(A.toEuclideanLin b), x⟫_ℝ +
        (1 / 2 : ℝ) * ‖b‖ ^ 2 := by
  have hadj := Optimization.isAdjointPair_toEuclideanLin_transpose A
  rw [hA] at hadj
  have hmul : (A * A).toEuclideanLin x = A.toEuclideanLin (A.toEuclideanLin x) := by
    rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]; rfl
  have hnorm_sq : ‖A.toEuclideanLin x‖ ^ 2 = ⟪x, (A * A).toEuclideanLin x⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, hmul, hadj x (A.toEuclideanLin x)]
  have hcross : ⟪A.toEuclideanLin x, b⟫_ℝ = -⟪-(A.toEuclideanLin b), x⟫_ℝ := by
    rw [inner_neg_left, neg_neg, hadj x b, real_inner_comm]
  rw [simQuadCost_def, norm_sub_sq_real, hnorm_sq, hcross]; ring

/-- Global convexity of `simQuadCost A b` on `Set.univ`. -/
theorem convexOn_simQuadCost {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ)
    (b : EuclideanSpace ℝ (Fin p)) : ConvexOn ℝ Set.univ (simQuadCost A b) := by
  have heq : simQuadCost A b = Optimization.linearRegObj (fun _ ↦ 0) A.toEuclideanLin b := by
    ext x; simp [simQuadCost_def, Optimization.linearRegObj_def]
  rw [heq]
  exact Optimization.convexOn_linearRegObj A.toEuclideanLin b (convexOn_const 0 convex_univ)

/-- Normalized distance to the optimal solution
`relOptDist X XStar k = ‖X k - XStar‖ / ‖X 0 - XStar‖`. -/
noncomputable def relOptDist {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    (X : ℕ → NetworkVec V E) (XStar : NetworkVec V E) (k : ℕ) : ℝ :=
  ‖X k - XStar‖ / ‖X 0 - XStar‖

/-- Definitional unfolding of `DistributedADMM.relOptDist`. -/
theorem relOptDist_def {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    (X : ℕ → NetworkVec V E) (XStar : NetworkVec V E) (k : ℕ) :
    relOptDist X XStar k = ‖X k - XStar‖ / ‖X 0 - XStar‖ := rfl

/-- `relOptDist` is everywhere nonnegative. -/
theorem relOptDist_nonneg {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    (X : ℕ → NetworkVec V E) (XStar : NetworkVec V E) (k : ℕ) :
    0 ≤ relOptDist X XStar k := div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- At `k = 0`, `relOptDist X XStar 0 = 1` whenever `X 0 ≠ XStar`. -/
theorem relOptDist_zero {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    {X : ℕ → NetworkVec V E} {XStar : NetworkVec V E} (h0 : X 0 ≠ XStar) :
    relOptDist X XStar 0 = 1 := div_self (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h0))

/-- Nodewise square-root representation of `relOptDist`. -/
theorem relOptDist_eq_sqrt_sum {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    (X : ℕ → NetworkVec V E) (XStar : NetworkVec V E) (k : ℕ) :
    relOptDist X XStar k =
      Real.sqrt (∑ j : V, ‖X k j - XStar j‖ ^ 2) /
        Real.sqrt (∑ j : V, ‖X 0 j - XStar j‖ ^ 2) := by
  rw [relOptDist_def]; congr 1
  · rw [← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2]; rfl
  · rw [← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2]; rfl

private noncomputable def cycle3Mat : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![Matrix.diagonal ![1, (1 : ℝ)], Matrix.diagonal ![1, (2 : ℝ)], Matrix.diagonal ![2, (1 : ℝ)]]

private noncomputable def cycle3Diag : Fin 3 → Fin 2 → ℝ :=
  ![![1, (1 : ℝ)], ![1, (2 : ℝ)], ![2, (1 : ℝ)]]

private noncomputable def cycle3Target : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[-3 / 200, 2], !₂[403 / 200, 4], !₂[2, 2]]

private noncomputable def cycle3StepX (z lam : NetworkVec (Fin 3) (EuclideanSpace ℝ (Fin 2))) :
    NetworkVec (Fin 3) (EuclideanSpace ℝ (Fin 2)) :=
  WithLp.toLp 2 fun i : Fin 3 ↦ WithLp.toLp 2 fun r : Fin 2 ↦
    (cycle3Diag i r * (cycle3Target i) r - (lam i) r + (z i) r) / (cycle3Diag i r ^ 2 + 1)

private lemma cycle3_simQuadCost_coord (i : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) :
    simQuadCost (cycle3Mat i) (cycle3Target i) x =
      (1 / 2 : ℝ) * ∑ r : Fin 2, (cycle3Diag i r * x r - (cycle3Target i) r) ^ 2 := by
  rw [simQuadCost_def, EuclideanSpace.real_norm_sq_eq]; congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hlin : ((cycle3Mat i).toEuclideanLin x) r = cycle3Diag i r * x r := by
    rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp]
    fin_cases i <;> fin_cases r <;> simp [cycle3Mat, cycle3Diag, Matrix.mulVec_diagonal]
  rw [PiLp.sub_apply, hlin]

private lemma cycle3StepX_isNodewiseXMin (z lam : NetworkVec (Fin 3) (EuclideanSpace ℝ (Fin 2))) :
    IsNodewiseXMin (fun i x ↦ simQuadCost (cycle3Mat i) (cycle3Target i) x) 1 z lam
      (cycle3StepX z lam) := by
  intro i u; dsimp only
  rw [cycle3_simQuadCost_coord, cycle3_simQuadCost_coord, PiLp.inner_apply, PiLp.inner_apply,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp only [Finset.mul_sum, PiLp.sub_apply, Real.inner_apply]
  have hsplit : ∀ v : EuclideanSpace ℝ (Fin 2),
      (∑ r : Fin 2, (1 / 2 : ℝ) * (cycle3Diag i r * v r - (cycle3Target i) r) ^ 2) +
          (∑ r : Fin 2, (lam i) r * v r) +
          ∑ r : Fin 2, ((1 : ℝ) / 2) * (v r - (z i) r) ^ 2 =
        ∑ r : Fin 2, ((1 / 2 : ℝ) * (cycle3Diag i r * v r - (cycle3Target i) r) ^ 2 +
          (lam i) r * v r + (1 / 2 : ℝ) * (v r - (z i) r) ^ 2) := fun v ↦ by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  rw [hsplit (cycle3StepX z lam i), hsplit u]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  set d := cycle3Diag i r; set b := (cycle3Target i) r; set l := (lam i) r
  set zv := (z i) r; set x0 := (cycle3StepX z lam i) r
  have hden : d ^ 2 + 1 ≠ 0 := by positivity
  have hx0_eq : (d ^ 2 + 1) * x0 = d * b - l + zv := mul_div_cancel₀ _ hden
  have hid :
      ((1 / 2 : ℝ) * (d * u r - b) ^ 2 + l * u r + (1 / 2 : ℝ) * (u r - zv) ^ 2) -
          ((1 / 2 : ℝ) * (d * x0 - b) ^ 2 + l * x0 + (1 / 2 : ℝ) * (x0 - zv) ^ 2) =
        ((d ^ 2 + 1) / 2) * (u r - x0) ^ 2 := by
    linear_combination (u r - x0) * hx0_eq
  linarith [show 0 ≤ ((d ^ 2 + 1) / 2) * (u r - x0) ^ 2 by positivity]

private lemma cycle3_saddle_node_ineq (i : Fin 3) (x xStar lamStarI : EuclideanSpace ℝ (Fin 2))
    (hgrad : ∀ r : Fin 2, cycle3Diag i r * (cycle3Diag i r * xStar r - (cycle3Target i) r) =
      -lamStarI r) :
    simQuadCost (cycle3Mat i) (cycle3Target i) xStar + ⟪lamStarI, xStar⟫_ℝ ≤
      simQuadCost (cycle3Mat i) (cycle3Target i) x + ⟪lamStarI, x⟫_ℝ := by
  rw [cycle3_simQuadCost_coord, cycle3_simQuadCost_coord, PiLp.inner_apply, PiLp.inner_apply]
  simp only [Finset.mul_sum, Real.inner_apply]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  have hr := hgrad r
  have hid :
      ((1 / 2 : ℝ) * (cycle3Diag i r * x r - (cycle3Target i) r) ^ 2 + lamStarI r * x r) -
          ((1 / 2 : ℝ) * (cycle3Diag i r * xStar r - (cycle3Target i) r) ^ 2 +
            lamStarI r * xStar r) =
        (1 / 2 : ℝ) * (cycle3Diag i r * (x r - xStar r)) ^ 2 := by
    linear_combination (x r - xStar r) * hr
  linarith [show 0 ≤ (1 / 2 : ℝ) * (cycle3Diag i r * (x r - xStar r)) ^ 2 by positivity]

private noncomputable def cycle3ExactStep
    (p : NetworkVec (Fin 3) (EuclideanSpace ℝ (Fin 2)) ×
      NetworkVec (Fin 3) (EuclideanSpace ℝ (Fin 2))) :
    NetworkVec (Fin 3) (EuclideanSpace ℝ (Fin 2)) ×
      NetworkVec (Fin 3) (EuclideanSpace ℝ (Fin 2)) :=
  let xNext := cycle3StepX p.1 p.2
  let zNext := Metric.nearestPointProj
    (consensusToleranceSet (Fin 3) (EuclideanSpace ℝ (Fin 2)) (3 / 100)) (xNext + p.2)
  (zNext, p.2 + (xNext - zNext))

private noncomputable def cycle3Perturb (k : ℕ) :
    NetworkVec (Fin 3) (EuclideanSpace ℝ (Fin 2)) :=
  constNetworkVec (Fin 3) (((2⁻¹ : ℝ) ^ k / 100) • !₂[1, (0 : ℝ)])

private noncomputable def cycle3SummableState :
    ℕ → NetworkVec (Fin 3) (EuclideanSpace ℝ (Fin 2)) ×
      NetworkVec (Fin 3) (EuclideanSpace ℝ (Fin 2))
  | 0 => (0, 0)
  | k + 1 =>
    let prev := cycle3SummableState k
    let xNext := cycle3StepX prev.1 prev.2
    let zTildeNext := Metric.nearestPointProj
      (consensusToleranceSet (Fin 3) (EuclideanSpace ℝ (Fin 2)) (3 / 100)) (xNext + prev.2)
    let zNext := zTildeNext + cycle3Perturb (k + 1)
    (zNext, prev.2 + (xNext - zNext))

private lemma cycle3_mat_props :
    (∀ i : Fin 3, (cycle3Mat i)ᵀ = cycle3Mat i ∧ (cycle3Mat i).PosDef) ∧
      Pairwise (fun i j : Fin 3 ↦ cycle3Mat i ≠ cycle3Mat j) ∧
      Pairwise (fun i j : Fin 3 ↦ cycle3Target i ≠ cycle3Target j) := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases i <;>
      exact ⟨by simp [cycle3Mat],
        Matrix.posDef_diagonal_iff.mpr fun r ↦ by fin_cases r <;> norm_num⟩
  · fin_cases i <;> fin_cases j <;> (try exact absurd rfl hij) <;> intro hEq <;> dsimp only at hEq
    · have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) hEq
      norm_num [cycle3Mat] at h
    · have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hEq
      norm_num [cycle3Mat] at h
    · have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) hEq
      norm_num [cycle3Mat] at h
    · have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hEq
      norm_num [cycle3Mat] at h
    · have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hEq
      norm_num [cycle3Mat] at h
    · have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hEq
      norm_num [cycle3Mat] at h
  · fin_cases i <;> fin_cases j <;> (try exact absurd rfl hij) <;> intro hEq <;> dsimp only at hEq
    · have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hEq
      norm_num [cycle3Target] at h
    · have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hEq
      norm_num [cycle3Target] at h
    · have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hEq
      norm_num [cycle3Target] at h
    · have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hEq
      norm_num [cycle3Target] at h
    · have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hEq
      norm_num [cycle3Target] at h
    · have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hEq
      norm_num [cycle3Target] at h

private lemma cycle3_saddle_sum_le
    {X XStar lamStar : NetworkVec (Fin 3) (EuclideanSpace ℝ (Fin 2))}
    (hgrad : ∀ i : Fin 3, ∀ r : Fin 2,
      cycle3Diag i r * (cycle3Diag i r * (XStar i) r - (cycle3Target i) r) = -(lamStar i) r) :
    sumLocalCost (fun i x ↦ simQuadCost (cycle3Mat i) (cycle3Target i) x) XStar +
        ⟪lamStar, XStar⟫_ℝ ≤
      sumLocalCost (fun i x ↦ simQuadCost (cycle3Mat i) (cycle3Target i) x) X + ⟪lamStar, X⟫_ℝ := by
  rw [sumLocalCost_def, sumLocalCost_def, PiLp.inner_apply, PiLp.inner_apply,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦
    cycle3_saddle_node_ineq i (X i) (XStar i) (lamStar i) (hgrad i)

private lemma cycle3_saddle_tol_aux :
    let E := EuclideanSpace ℝ (Fin 2)
    let f : Fin 3 → E → ℝ := fun i x ↦ simQuadCost (cycle3Mat i) (cycle3Target i) x
    let XStarTol : NetworkVec (Fin 3) E :=
      WithLp.toLp 2 ![!₂[197 / 200, 2], !₂[203 / 200, 2], !₂[1, 2]]
    let lamStarTol : NetworkVec (Fin 3) E :=
      WithLp.toLp 2 ![!₂[-1, 0], !₂[1, 0], !₂[0, 0]]
    XStarTol ∈ consensusToleranceSet (Fin 3) E (3 / 100) ∧
      XStarTol ∉ exactConsensusSet (Fin 3) E ∧ lamStarTol ≠ 0 ∧
      IsDistSaddlePoint f (3 / 100) XStarTol XStarTol lamStarTol := by
  dsimp only
  set E := EuclideanSpace ℝ (Fin 2)
  set f : Fin 3 → E → ℝ := fun i x ↦ simQuadCost (cycle3Mat i) (cycle3Target i) x
  set XStarTol : NetworkVec (Fin 3) E :=
    WithLp.toLp 2 ![!₂[197 / 200, 2], !₂[203 / 200, 2], !₂[1, 2]]
  set lamStarTol : NetworkVec (Fin 3) E := WithLp.toLp 2 ![!₂[-1, 0], !₂[1, 0], !₂[0, 0]]
  have hTol_mem : XStarTol ∈ consensusToleranceSet (Fin 3) E (3 / 100) := fun i j ↦ by
    have hsq : ‖XStarTol i - XStarTol j‖ ^ 2 ≤ (3 / 100 : ℝ) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply, PiLp.sub_apply]
      fin_cases i <;> fin_cases j <;> norm_num [XStarTol]
    exact le_of_sq_le_sq hsq (by norm_num)
  have hTol_not_exact : XStarTol ∉ exactConsensusSet (Fin 3) E := fun hex ↦
    absurd (congrArg (fun v : E ↦ v 0) (hex 0 1)) (by norm_num [XStarTol])
  have hlamTol_ne : lamStarTol ≠ 0 := fun h0 ↦
    absurd (congrArg (fun w : NetworkVec (Fin 3) E ↦ (w 0) 0) h0) (by norm_num [lamStarTol])
  refine ⟨hTol_mem, hTol_not_exact, hlamTol_ne, ?_⟩
  rw [isDistSaddlePoint_iff]
  refine ⟨fun lam ↦ ?_, fun X z ↦ ?_⟩
  · rw [distLagrangian_eq_of_mem f XStarTol lam hTol_mem,
      distLagrangian_eq_of_mem f XStarTol lamStarTol hTol_mem, sub_self, inner_zero_right,
      inner_zero_right]
  · by_cases hz : z ∈ consensusToleranceSet (Fin 3) E (3 / 100)
    · rw [distLagrangian_eq_of_mem f XStarTol lamStarTol hTol_mem,
        distLagrangian_eq_of_mem f X lamStarTol hz, EReal.coe_le_coe_iff, sub_self,
        inner_zero_right, add_zero]
      have hsumX := cycle3_saddle_sum_le (X := X) (XStar := XStarTol) (lamStar := lamStarTol)
        fun i r ↦ by fin_cases i <;> fin_cases r <;>
          norm_num [cycle3Diag, cycle3Target, XStarTol, lamStarTol]
      have htermZ : ⟪lamStarTol, z - XStarTol⟫_ℝ ≤ 0 := by
        have hcoord : (z 1) 0 - (z 0) 0 ≤ 3 / 100 := by
          have hsq : ((z 1) 0 - (z 0) 0) ^ 2 ≤ ‖z 1 - z 0‖ ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply, PiLp.sub_apply]
            linarith [sq_nonneg ((z 1) 1 - (z 0) 1)]
          nlinarith [norm_nonneg (z 1 - z 0), hz 1 0]
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        have hin0 : ⟪lamStarTol 0, (z - XStarTol) 0⟫_ℝ = -((z 0) 0 - 197 / 200) := by
          rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [lamStarTol, XStarTol, PiLp.sub_apply]
        have hin1 : ⟪lamStarTol 1, (z - XStarTol) 1⟫_ℝ = (z 1) 0 - 203 / 200 := by
          rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [lamStarTol, XStarTol, PiLp.sub_apply]
        have hin2 : ⟪lamStarTol 2, (z - XStarTol) 2⟫_ℝ = 0 := by
          rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [lamStarTol]
        rw [hin0, hin1, hin2]; linarith
      have hsplit : ⟪lamStarTol, X - z⟫_ℝ =
          ⟪lamStarTol, X⟫_ℝ - ⟪lamStarTol, XStarTol⟫_ℝ - ⟪lamStarTol, z - XStarTol⟫_ℝ := by
        rw [inner_sub_right, inner_sub_right]; ring
      linarith
    · rw [distLagrangian_of_notMem f X lamStarTol hz]; exact le_top

private lemma cycle3_saddle_exact_aux :
    let E := EuclideanSpace ℝ (Fin 2)
    let f : Fin 3 → E → ℝ := fun i x ↦ simQuadCost (cycle3Mat i) (cycle3Target i) x
    let xAvgStar : E := !₂[1, 2]
    let XStarExact : NetworkVec (Fin 3) E := constNetworkVec (Fin 3) xAvgStar
    let lamStarExact : NetworkVec (Fin 3) E :=
      WithLp.toLp 2 ![!₂[-203 / 200, 0], !₂[203 / 200, 0], !₂[0, 0]]
    xAvgStar ≠ 0 ∧ lamStarExact ≠ 0 ∧ IsDistSaddlePoint f 0 XStarExact XStarExact lamStarExact := by
  dsimp only
  set E := EuclideanSpace ℝ (Fin 2)
  set f : Fin 3 → E → ℝ := fun i x ↦ simQuadCost (cycle3Mat i) (cycle3Target i) x
  set xAvgStar : E := !₂[1, 2]
  set XStarExact : NetworkVec (Fin 3) E := constNetworkVec (Fin 3) xAvgStar
  set lamStarExact : NetworkVec (Fin 3) E :=
    WithLp.toLp 2 ![!₂[-203 / 200, 0], !₂[203 / 200, 0], !₂[0, 0]]
  have hxAvg_ne : xAvgStar ≠ 0 := fun h0 ↦
    absurd (congrArg (fun v : E ↦ v 0) h0) (by norm_num [xAvgStar])
  have hlamEx_ne : lamStarExact ≠ 0 := fun h0 ↦
    absurd (congrArg (fun w : NetworkVec (Fin 3) E ↦ (w 0) 0) h0) (by norm_num [lamStarExact])
  have hEx_mem : XStarExact ∈ consensusToleranceSet (Fin 3) E 0 :=
    constNetworkVec_mem_consensusToleranceSet (Fin 3) xAvgStar le_rfl
  refine ⟨hxAvg_ne, hlamEx_ne, isDistSaddlePoint_iff.mpr ⟨fun lam ↦ ?_, fun X z ↦ ?_⟩⟩
  · rw [distLagrangian_eq_of_mem f XStarExact lam hEx_mem,
      distLagrangian_eq_of_mem f XStarExact lamStarExact hEx_mem, sub_self, inner_zero_right,
      inner_zero_right]
  · by_cases hz : z ∈ consensusToleranceSet (Fin 3) E 0
    · rw [distLagrangian_eq_of_mem f XStarExact lamStarExact hEx_mem,
        distLagrangian_eq_of_mem f X lamStarExact hz, EReal.coe_le_coe_iff, sub_self,
        inner_zero_right, add_zero]
      have hz_ex : z ∈ exactConsensusSet (Fin 3) E := by rwa [← consensusToleranceSet_zero_eq]
      obtain ⟨c, rfl⟩ := (mem_exactConsensusSet_iff_exists_constNetworkVec (Fin 3)).mp hz_ex
      have hlam_sum : ∑ i : Fin 3, lamStarExact i = 0 := by
        ext r; rw [WithLp.ofLp_sum, Finset.sum_apply, Fin.sum_univ_three]
        fin_cases r <;> norm_num [lamStarExact]
      have hconst_zero : ∀ u : E, ⟪lamStarExact, constNetworkVec (Fin 3) u⟫_ℝ = 0 := fun u ↦ by
        rw [inner_constNetworkVec_right, hlam_sum, inner_zero_left]
      have hsumX := cycle3_saddle_sum_le (X := X) (XStar := XStarExact) (lamStar := lamStarExact)
        fun i r ↦ by fin_cases i <;> fin_cases r <;>
          norm_num [cycle3Diag, cycle3Target, XStarExact, xAvgStar, lamStarExact]
      rw [hconst_zero xAvgStar, add_zero] at hsumX
      rw [inner_sub_right, hconst_zero c, sub_zero]
      exact hsumX
    · rw [distLagrangian_of_notMem f X lamStarExact hz]; exact le_top

/-- **Joint intended-domain witness on `Fin 3` and `EuclideanSpace ℝ (Fin 2)`**:
on the strongly connected 3-cycle `Digraph.cycleFinThree` (`diam = 2`) with `ε = 3 / 100`,
`Δ = 1 / 100 = ε / 3`, `ρ = 1`, three distinct diagonal positive definite matrices `A₀, A₁, A₂`,
and three distinct targets `b₀, b₁, b₂`, we prove simultaneously:
1. nontrivial `IsDistSaddlePoint` for `ε = 3 / 100` (`XStarTol ∉ exactConsensusSet`,
   `lamStarTol ≠ 0`);
2. nontrivial exact-consensus saddle point (`xAvgStar ≠ 0`, `lamStarExact ≠ 0`, `IsDistSaddlePoint`
   at `ε = 0` and `ADMM.IsAdmmSaddlePoint` for `exactConsensusSet`);
3. a concrete infinite exact-projection ADMM trajectory (`e = 0`) starting from `(0, 0)` with
   `D₀ > 0` satisfying every hypothesis of `converge_alg1_exact` and
   `converge_alg1_summable_refinement` jointly. -/
theorem cycle3_simQuad_joint_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let ε : ℚ := 3 / 100
    let Δ : ℚ := 1 / 100
    let ρ : ℝ := 1
    let A : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ :=
      ![Matrix.diagonal ![1, (1 : ℝ)],
        Matrix.diagonal ![1, (2 : ℝ)],
        Matrix.diagonal ![2, (1 : ℝ)]]
    let b : Fin 3 → E := ![!₂[-3 / 200, 2], !₂[403 / 200, 4], !₂[2, 2]]
    let f : Fin 3 → E → ℝ := fun i x ↦ simQuadCost (A i) (b i) x
    let XStarTol : NetworkVec (Fin 3) E :=
      WithLp.toLp 2 ![!₂[197 / 200, 2], !₂[203 / 200, 2], !₂[1, 2]]
    let lamStarTol : NetworkVec (Fin 3) E :=
      WithLp.toLp 2 ![!₂[-1, 0], !₂[1, 0], !₂[0, 0]]
    let xAvgStar : E := !₂[1, 2]
    let XStarExact : NetworkVec (Fin 3) E := constNetworkVec (Fin 3) xAvgStar
    let lamStarExact : NetworkVec (Fin 3) E :=
      WithLp.toLp 2 ![!₂[-203 / 200, 0], !₂[203 / 200, 0], !₂[0, 0]]
    Digraph.cycleFinThree.IsStronglyConnected ∧
      Digraph.cycleFinThree.diam = 2 ∧
      (0 : ℝ) < (ε : ℝ) ∧ Δ = ε / 3 ∧ 2 * (Δ : ℝ) < (ε : ℝ) ∧
      (∀ i : Fin 3, (A i)ᵀ = A i ∧ (A i).PosDef) ∧
      Pairwise (fun i j : Fin 3 ↦ A i ≠ A j) ∧
      Pairwise (fun i j : Fin 3 ↦ b i ≠ b j) ∧
      (∀ i : Fin 3, ConvexOn ℝ Set.univ (f i)) ∧
      XStarTol ∈ consensusToleranceSet (Fin 3) E (ε : ℝ) ∧
      XStarTol ∉ exactConsensusSet (Fin 3) E ∧
      lamStarTol ≠ 0 ∧
      IsDistSaddlePoint f (ε : ℝ) XStarTol XStarTol lamStarTol ∧
      xAvgStar ≠ 0 ∧
      lamStarExact ≠ 0 ∧
      IsDistSaddlePoint f 0 XStarExact XStarExact lamStarExact ∧
      ADMM.IsAdmmSaddlePoint (fun u ↦ (sumLocalCost f u : EReal))
        (VariationalAnalysis.charIndicator (exactConsensusSet (Fin 3) E))
        (ContinuousLinearMap.id ℝ (NetworkVec (Fin 3) E))
        (-ContinuousLinearMap.id ℝ (NetworkVec (Fin 3) E)) 0
        XStarExact XStarExact lamStarExact ∧
      ∃ (X z lam : ℕ → NetworkVec (Fin 3) E),
        z 0 = 0 ∧ lam 0 = 0 ∧
        z 0 ≠ XStarTol ∧ lam 0 ≠ lamStarTol ∧
        relOptDist X XStarTol 0 = 1 ∧
        IsQuAsyADMMToleranceTraj f (ε : ℝ) ρ X z z (fun _ ↦ 0) lam ∧
        Summable (fun _ : ℕ ↦ ‖(0 : NetworkVec (Fin 3) E)‖) ∧
        (∀ k : ℕ, (1 / ρ) * ‖lam k - lamStarTol‖ ^ 2 + ρ * ‖z k - XStarTol‖ ^ 2 ≤
          (1 / ρ) * ‖lam 0 - lamStarTol‖ ^ 2 + ρ * ‖z 0 - XStarTol‖ ^ 2) ∧
        (∀ {N : ℕ}, 0 < N →
          ADMM.ergodicAvg z N ∈ consensusToleranceSet (Fin 3) E (ε : ℝ) ∧
          ‖ADMM.ergodicAvg X N - ADMM.ergodicAvg z N‖ ≤
            ((1 / (2 * ρ)) * (‖lam 0 - lamStarTol‖ + 1) ^ 2 +
              (ρ / 2) * ‖z 0 - XStarTol‖ ^ 2) / (N : ℝ) ∧
          |sumLocalCost f (ADMM.ergodicAvg X N) - sumLocalCost f XStarTol| ≤
            ((1 / (2 * ρ)) * ‖lam 0 - lamStarTol‖ ^ 2 + (ρ / 2) * ‖z 0 - XStarTol‖ ^ 2 +
              ‖lamStarTol‖ * ((1 / (2 * ρ)) * (‖lam 0 - lamStarTol‖ + 1) ^ 2 +
                (ρ / 2) * ‖z 0 - XStarTol‖ ^ 2)) / (N : ℝ)) := by
  dsimp only
  set E := EuclideanSpace ℝ (Fin 2)
  have hε_eq : ((3 / 100 : ℚ) : ℝ) = (3 / 100 : ℝ) := by norm_num
  have hA_eq :
      (![Matrix.diagonal ![1, (1 : ℝ)], Matrix.diagonal ![1, (2 : ℝ)],
        Matrix.diagonal ![2, (1 : ℝ)]] : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ) = cycle3Mat := rfl
  have hb_eq : (![!₂[-3 / 200, 2], !₂[403 / 200, 4], !₂[2, 2]] : Fin 3 → E) = cycle3Target := rfl
  rw [hε_eq, hA_eq, hb_eq]
  set XStarTol : NetworkVec (Fin 3) E :=
    WithLp.toLp 2 ![!₂[197 / 200, 2], !₂[203 / 200, 2], !₂[1, 2]]
  set lamStarTol : NetworkVec (Fin 3) E := WithLp.toLp 2 ![!₂[-1, 0], !₂[1, 0], !₂[0, 0]]
  set xAvgStar : E := !₂[1, 2]
  set XStarExact : NetworkVec (Fin 3) E := constNetworkVec (Fin 3) xAvgStar
  set lamStarExact : NetworkVec (Fin 3) E :=
    WithLp.toLp 2 ![!₂[-203 / 200, 0], !₂[203 / 200, 0], !₂[0, 0]]
  set f : Fin 3 → E → ℝ := fun i x ↦ simQuadCost (cycle3Mat i) (cycle3Target i) x
  obtain ⟨hmat, hA_pw, hb_pw⟩ := cycle3_mat_props
  have hconv : ∀ i : Fin 3, ConvexOn ℝ Set.univ (f i) :=
    fun i ↦ convexOn_simQuadCost (cycle3Mat i) (cycle3Target i)
  obtain ⟨hTol_mem, hTol_not_exact, hlamTol_ne, hsp_tol⟩ := cycle3_saddle_tol_aux
  obtain ⟨hxAvg_ne, hlamEx_ne, hsp_exact⟩ := cycle3_saddle_exact_aux
  let state : ℕ → NetworkVec (Fin 3) E × NetworkVec (Fin 3) E :=
    fun k ↦ cycle3ExactStep^[k] (0, 0)
  let X : ℕ → NetworkVec (Fin 3) E := fun k ↦ match k with
    | 0 => 0
    | k + 1 => cycle3StepX (state k).1 (state k).2
  let z : ℕ → NetworkVec (Fin 3) E := fun k ↦ (state k).1
  let lam : ℕ → NetworkVec (Fin 3) E := fun k ↦ (state k).2
  have htraj : IsQuAsyADMMToleranceTraj f (3 / 100) 1 X z z (fun _ ↦ 0) lam := fun k ↦ by
    have hsucc : state (k + 1) = cycle3ExactStep (state k) :=
      Function.iterate_succ_apply' cycle3ExactStep k (0, 0)
    have hz_succ : z (k + 1) =
        Metric.nearestPointProj (consensusToleranceSet (Fin 3) E (3 / 100))
          (X (k + 1) + (1 : ℝ)⁻¹ • lam k) := by
      simpa [cycle3ExactStep, X, lam, z] using congrArg Prod.fst hsucc
    have hlam_succ : ∀ i : Fin 3,
        lam (k + 1) i = lam k i + (1 : ℝ) • (X (k + 1) i - z (k + 1) i) := fun i ↦ by
      have hlam1 : lam (k + 1) = lam k + (X (k + 1) - z (k + 1)) := by
        simpa [cycle3ExactStep, X, z, lam, hz_succ] using congrArg Prod.snd hsucc
      rw [hlam1, PiLp.add_apply, PiLp.sub_apply, one_smul]
    exact ⟨cycle3StepX_isNodewiseXMin (z k) (lam k), hz_succ, by simp, hlam_succ⟩
  have hz0_ne : z 0 ≠ XStarTol := fun h0 ↦
    absurd (congrArg (fun w : NetworkVec (Fin 3) E ↦ (w 2) 0) h0) (by norm_num [z, state, XStarTol])
  have hlam0_ne : lam 0 ≠ lamStarTol := fun h0 ↦
    absurd (congrArg (fun w : NetworkVec (Fin 3) E ↦ (w 0) 0) h0)
      (by norm_num [lam, state, lamStarTol])
  have hX0_ne : X 0 ≠ XStarTol := fun h0 ↦
    absurd (congrArg (fun w : NetworkVec (Fin 3) E ↦ (w 2) 0) h0) (by norm_num [X, XStarTol])
  have hsum0 : Summable (fun _ : ℕ ↦ ‖(0 : NetworkVec (Fin 3) E)‖) := by simp [summable_zero]
  have href := converge_alg1_summable_refinement hconv (by norm_num : (0 : ℝ) ≤ 3 / 100)
    one_pos htraj hsp_tol hsum0
  have hlyap : ∀ k : ℕ,
      (1 / (1 : ℝ)) * ‖lam k - lamStarTol‖ ^ 2 + (1 : ℝ) * ‖z k - XStarTol‖ ^ 2 ≤
        (1 / (1 : ℝ)) * ‖lam 0 - lamStarTol‖ ^ 2 + (1 : ℝ) * ‖z 0 - XStarTol‖ ^ 2 := fun k ↦ by
    have hk := (href.1 k).1
    have hS0 : (∑' _ : ℕ, ‖(0 : NetworkVec (Fin 3) E)‖) = 0 := by simp
    simp only [hS0, mul_zero, add_zero] at hk
    have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hk
    rwa [Real.mul_self_sqrt (by positivity), Real.mul_self_sqrt (by positivity)] at hsq
  refine ⟨Digraph.isStronglyConnected_cycleFinThree, Digraph.cycleFinThree_metric_witness.2.2.1,
    by norm_num, by norm_num, by norm_num, hmat, hA_pw, hb_pw, hconv,
    hTol_mem, hTol_not_exact, hlamTol_ne, hsp_tol,
    hxAvg_ne, hlamEx_ne, hsp_exact, isDistSaddlePoint_zero_iff_exactConsensus.mp hsp_exact,
    X, z, lam, rfl, rfl, hz0_ne, hlam0_ne, relOptDist_zero hX0_ne, htraj, hsum0, hlyap,
    fun {N} hN ↦ ?_⟩
  have hex := converge_alg1_exact hconv (by norm_num : (0 : ℝ) ≤ 3 / 100) one_pos
    htraj (fun _ ↦ rfl) hsp_tol hN
  exact ⟨hex.1, hex.2.2.2.2.1, hex.2.2.2.2.2⟩

/-- Companion witness with strictly nonzero summable dynamic quantization error
`e (k + 1) = constNetworkVec (Fin 3) (((2⁻¹ : ℝ) ^ k / 100) • !₂[1, 0])`: satisfies
`IsQuAsyADMMToleranceTraj`, `∀ k, e (k + 1) ≠ 0`, `Summable (fun k ↦ ‖e (k + 1)‖)`,
`0 < ∑' k, ‖e (k + 1)‖`, `z (k + 1) ∈ consensusToleranceSet`, and the $O(1/N)$ rate of
`converge_alg1_summable_refinement`. -/
theorem cycle3_simQuad_nonzero_summable_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let ε : ℝ := 3 / 100
    let A : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ :=
      ![Matrix.diagonal ![1, (1 : ℝ)],
        Matrix.diagonal ![1, (2 : ℝ)],
        Matrix.diagonal ![2, (1 : ℝ)]]
    let b : Fin 3 → E := ![!₂[-3 / 200, 2], !₂[403 / 200, 4], !₂[2, 2]]
    let f : Fin 3 → E → ℝ := fun i x ↦ simQuadCost (A i) (b i) x
    let XStarTol : NetworkVec (Fin 3) E :=
      WithLp.toLp 2 ![!₂[197 / 200, 2], !₂[203 / 200, 2], !₂[1, 2]]
    let lamStarTol : NetworkVec (Fin 3) E :=
      WithLp.toLp 2 ![!₂[-1, 0], !₂[1, 0], !₂[0, 0]]
    ∃ (X zTilde z e lam : ℕ → NetworkVec (Fin 3) E),
      z 0 = 0 ∧ lam 0 = 0 ∧
      (∀ k : ℕ, e (k + 1) ≠ 0) ∧
      (∀ k : ℕ, z (k + 1) ∈ consensusToleranceSet (Fin 3) E ε) ∧
      IsQuAsyADMMToleranceTraj f ε 1 X zTilde z e lam ∧
      Summable (fun k : ℕ ↦ ‖e (k + 1)‖) ∧
      0 < (∑' k : ℕ, ‖e (k + 1)‖) ∧
      IsDistSaddlePoint f ε XStarTol XStarTol lamStarTol ∧
      (∀ {N : ℕ}, 0 < N →
        let S := ∑' k : ℕ, ‖e (k + 1)‖
        let M := √(‖lam 0 - lamStarTol‖ ^ 2 + ‖z 0 - XStarTol‖ ^ 2) + 2 * √2 * S
        let D₀Plus := (1 / 2) * (‖lam 0 - lamStarTol‖ + 1) ^ 2 + (1 / 2) * ‖z 0 - XStarTol‖ ^ 2
        ADMM.ergodicAvg zTilde N ∈ consensusToleranceSet (Fin 3) E ε ∧
          ADMM.ergodicAvg z N ∈ consensusToleranceSet (Fin 3) E ε ∧
          ‖ADMM.ergodicAvg X N - ADMM.ergodicAvg z N‖ ≤
            (D₀Plus + (√2 * M + 2) * S) / (N : ℝ)) := by
  dsimp only
  set E := EuclideanSpace ℝ (Fin 2)
  have hA_eq :
      (![Matrix.diagonal ![1, (1 : ℝ)], Matrix.diagonal ![1, (2 : ℝ)],
        Matrix.diagonal ![2, (1 : ℝ)]] : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ) = cycle3Mat := rfl
  have hb_eq : (![!₂[-3 / 200, 2], !₂[403 / 200, 4], !₂[2, 2]] : Fin 3 → E) = cycle3Target := rfl
  rw [hA_eq, hb_eq]
  set XStarTol : NetworkVec (Fin 3) E :=
    WithLp.toLp 2 ![!₂[197 / 200, 2], !₂[203 / 200, 2], !₂[1, 2]]
  set lamStarTol : NetworkVec (Fin 3) E := WithLp.toLp 2 ![!₂[-1, 0], !₂[1, 0], !₂[0, 0]]
  set f : Fin 3 → E → ℝ := fun i x ↦ simQuadCost (cycle3Mat i) (cycle3Target i) x
  have hconv : ∀ i : Fin 3, ConvexOn ℝ Set.univ (f i) :=
    fun i ↦ convexOn_simQuadCost (cycle3Mat i) (cycle3Target i)
  have hsp : IsDistSaddlePoint f (3 / 100) XStarTol XStarTol lamStarTol :=
    cycle3_saddle_tol_aux.2.2.2
  let X : ℕ → NetworkVec (Fin 3) E := fun k ↦ match k with
    | 0 => 0
    | k + 1 => cycle3StepX (cycle3SummableState k).1 (cycle3SummableState k).2
  let zTilde : ℕ → NetworkVec (Fin 3) E := fun k ↦ match k with
    | 0 => 0
    | k + 1 => Metric.nearestPointProj (consensusToleranceSet (Fin 3) E (3 / 100))
        (X (k + 1) + (cycle3SummableState k).2)
  let z : ℕ → NetworkVec (Fin 3) E := fun k ↦ (cycle3SummableState k).1
  let e : ℕ → NetworkVec (Fin 3) E := fun k ↦ cycle3Perturb k
  let lam : ℕ → NetworkVec (Fin 3) E := fun k ↦ (cycle3SummableState k).2
  have he_ne : ∀ k : ℕ, e (k + 1) ≠ 0 := fun k h0 ↦ by
    have h00 := congrArg (fun w : NetworkVec (Fin 3) E ↦ (w 0) 0) h0
    have hpos : (0 : ℝ) < (2⁻¹ : ℝ) ^ (k + 1) / 100 := by positivity
    simp only [e, cycle3Perturb, constNetworkVec_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, mul_one, PiLp.zero_apply] at h00
    linarith
  have hzT_mem : ∀ k : ℕ, zTilde (k + 1) ∈ consensusToleranceSet (Fin 3) E (3 / 100) := fun k ↦ by
    refine Metric.nearestPointProj_mem_of_mem_unpSet ?_
    rw [Metric.unpSet_eq_univ_of_isClosed_convex
      (nonempty_consensusToleranceSet (Fin 3) E (by norm_num))
      (isClosed_consensusToleranceSet (Fin 3) E (3 / 100))
      (convex_consensusToleranceSet (Fin 3) E (3 / 100))]
    exact Set.mem_univ _
  have hz_mem : ∀ k : ℕ, z (k + 1) ∈ consensusToleranceSet (Fin 3) E (3 / 100) := fun k i j ↦ by
    have he_eq : e (k + 1) i = e (k + 1) j := rfl
    rw [show z (k + 1) = zTilde (k + 1) + e (k + 1) from rfl, PiLp.add_apply, PiLp.add_apply,
      he_eq, add_sub_add_right_eq_sub]
    exact hzT_mem k i j
  have htraj : IsQuAsyADMMToleranceTraj f (3 / 100) 1 X zTilde z e lam := fun k ↦
    ⟨cycle3StepX_isNodewiseXMin (z k) (lam k), by simp [zTilde, lam], rfl, fun i ↦ by
      rw [show lam (k + 1) = lam k + (X (k + 1) - z (k + 1)) from rfl, PiLp.add_apply,
        PiLp.sub_apply, one_smul]⟩
  have he_norm : ∀ k : ℕ, ‖e (k + 1)‖ = (Real.sqrt 3 / 200) * (2⁻¹ : ℝ) ^ k := fun k ↦ by
    have hvec : ‖((2⁻¹ : ℝ) ^ (k + 1) / 100) • !₂[1, (0 : ℝ)]‖ =
        (2⁻¹ : ℝ) ^ (k + 1) / 100 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have h1 : ‖(!₂[1, (0 : ℝ)] : E)‖ = 1 := by
        have hsq : ‖(!₂[1, (0 : ℝ)] : E)‖ ^ 2 = 1 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num
        nlinarith [norm_nonneg (!₂[1, (0 : ℝ)] : E)]
      rw [h1, mul_one]
    rw [show e (k + 1) = cycle3Perturb (k + 1) from rfl, cycle3Perturb, norm_constNetworkVec,
      Fintype.card_fin, Nat.cast_ofNat, hvec, pow_succ']
    ring
  have hsum : Summable (fun k : ℕ ↦ ‖e (k + 1)‖) := by
    simp_rw [he_norm]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hS_pos : 0 < ∑' k : ℕ, ‖e (k + 1)‖ :=
    lt_of_lt_of_le (norm_pos_iff.mpr (he_ne 0)) (hsum.le_tsum 0 fun _ _ ↦ norm_nonneg _)
  have href := converge_alg1_summable_refinement hconv (by norm_num : (0 : ℝ) ≤ 3 / 100)
    one_pos htraj hsp hsum
  refine ⟨X, zTilde, z, e, lam, rfl, rfl, he_ne, hz_mem, htraj, hsum, hS_pos, hsp, fun {N} hN ↦ ?_⟩
  have hN_rate := href.2 hN
  refine ⟨hN_rate.1, ADMM.ergodicAvg_mem_of_convex (convex_consensusToleranceSet (Fin 3) E _) hN
    fun k _ ↦ hz_mem k, ?_⟩
  have hres := hN_rate.2.2.2.2.2.1
  dsimp only at hres
  have h1 : (1 : ℝ) / (2 * (1 : ℝ)) = 1 / 2 := by norm_num
  have h2 : (1 : ℝ) / (1 : ℝ) = 1 := by norm_num
  have h3 : (2 : ℝ) * (1 : ℝ) = 2 := by norm_num
  rw [h1, h2, h3, one_mul, one_mul] at hres
  exact hres

end SimulationQuadratic

end Papers.arxiv_2309_04585
