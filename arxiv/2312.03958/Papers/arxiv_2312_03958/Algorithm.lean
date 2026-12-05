module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Behnam Mafakheri, Jonathan H. Manton, Iman
   Shames, "On Distributed Nonconvex Optimisation Via Modified ADMM", arXiv:2312.03958,
   https://arxiv.org/abs/2312.03958. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.ConsensusProjection
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2312_03958.Preliminaries

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Section 3: Problem Formulation, Consensus Inner Loop, and Distributed ADMM (`arXiv:2312.03958`)

Formalization of problem `(my_P)` and Section 3 (`Algorithm And The Main Results`) of Behnam
Mafakheri, Jonathan H. Manton, and Iman Shames, *"On Distributed Nonconvex Optimisation Via Modified
ADMM"* (`arXiv:2312.03958`).

## Main declarations

- **Problem & assumptions**: `totalObj`, `SmoothLocalObjectives`, `ProperAndLowerBounded`,
  `ConvexRegularizer`, `isProperLscConvex_of_assumptions`.
- **Consensus inner loop**: `nodeAvg`, `consensusStep`, `consensusRun`, `consensusRun_eq_kronIdMap`,
  `norm_kronIdMap_le_l2OpNorm_mul_norm`, `consensusRun_sub_nodeAvg_norm_le`,
  `exists_consensusRun_dist_le`.
- **Centralized & distributed ADMM**: `nnrealParam`, `centralAvg`, `IsCentralizedAdmmSeq`,
  `distAdmmY0`, `distAdmmEps`, `IsDistributedAdmmTraj`, `grad_add_dual_eq_zero_of_isMinOn`,
  `existsUnique_isMinOn_subproblem`, `exists_isDistributedAdmmTraj`, `exists_isCentralizedAdmmSeq`.
- **Logarithmic consensus schedule (Remark 8)**: `IsLogConsensusSchedule`,
  `summable_norm_distAdmmEps_of_bounded`, `tendsto_norm_distAdmmEps_zero_of_bounded`,
  `sum_log_schedule_le`, `exists_comm_bound_of_log_schedule`.
- **KKT stationarity & dual residual bound (Remark 10)**: `IsKKTPoint`,
  `isKKTPoint_iff_sum_dual_mem`, `kkt_dual_residual_bound`.

## Source correspondence

Corresponds to `root.tex`, problem `\eqref{my_P}` (lines 27–32) and
Section `\label{main_results}` (lines 129–234):

- `\eqref{my_P}`: `totalObj`.
- `\ref{smotthnes_f_i}`, `\ref{proper_f_i}`, `\ref{g_X_assump}`: `SmoothLocalObjectives`,
  `ProperAndLowerBounded`, `ConvexRegularizer`, `isProperLscConvex_of_assumptions`.
- `\label{alg:concensus}` / `\label{simple_consensus_Alg}`: `nodeAvg`, `consensusStep`,
  `consensusRun`, `consensusRun_sub_nodeAvg_norm_le`, `exists_consensusRun_dist_le`.
- `\eqref{eq:ADMM_updates}` (`\eqref{eq: central step}`–`\eqref{dual_update}`): `nnrealParam`,
  `centralAvg`, `IsCentralizedAdmmSeq`, `exists_isCentralizedAdmmSeq`.
- `\label{distributed_admm}`: `distAdmmY0`, `distAdmmEps`, `IsDistributedAdmmTraj`,
  `grad_add_dual_eq_zero_of_isMinOn`, `existsUnique_isMinOn_subproblem`,
  `exists_isDistributedAdmmTraj`.
- Remark 8 (lines 222–227): `IsLogConsensusSchedule`, `summable_norm_distAdmmEps_of_bounded`,
  `tendsto_norm_distAdmmEps_zero_of_bounded`, `sum_log_schedule_le`,
  `exists_comm_bound_of_log_schedule`.
- `\eqref{KKT1}`–`\eqref{KKT3}` and Remark 10 (lines 213–220, 232–234):
  `IsKKTPoint`, `isKKTPoint_iff_sum_dual_mem`, `kkt_dual_residual_bound`.

## Formalization Notes

See `README.md#formalization-notes` for the missing hypotheses in Theorem 7, which are tracked
separately with the Section 4 convergence proofs.
Assumption `(A3)` (`ConvexRegularizer`) is formalized faithfully without bundling
`LowerSemicontinuous g`, `isProperLscConvex_of_assumptions` bridges to `IsProperLscConvex` when
lower semicontinuity is supplied, and `kkt_dual_residual_bound` bounds the KKT2 stopping residual
directly without Remark 10's unproved `‖\widetilde{\vlambda}_i^r - \bar{\vlambda}^r‖ ≤ ‖\veps_i^r‖`.
-/

@[expose] public section

open Filter Set
open scoped Matrix NNReal Topology InnerProductSpace RealInnerProductSpace
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2312_03958

/-! ### 1. Problem Formulation and Standing Assumptions -/

section ProblemAndAssumptions

/-- Total composite objective `∑ i, fᵢ i x + g x` for consensus optimization. -/
noncomputable def totalObj {V E : Type*} [Fintype V]
    (fᵢ : V → E → ℝ) (g : E → EReal) (x : E) : EReal :=
  ((∑ i : V, fᵢ i x : ℝ) : EReal) + g x

/-- Definitional unfolding of `totalObj`. -/
theorem totalObj_def {V E : Type*} [Fintype V] (fᵢ : V → E → ℝ) (g : E → EReal) :
    totalObj fᵢ g = fun x ↦ ((∑ i : V, fᵢ i x : ℝ) : EReal) + g x := rfl

/-- Evaluation formula for `totalObj`. -/
@[simp, grind =]
theorem totalObj_apply {V E : Type*} [Fintype V]
    (fᵢ : V → E → ℝ) (g : E → EReal) (x : E) :
    totalObj fᵢ g x = ((∑ i : V, fᵢ i x : ℝ) : EReal) + g x := rfl

/-- The total objective never takes the value `⊥` wherever `g x ≠ ⊥`. -/
theorem totalObj_ne_bot {V E : Type*} [Fintype V]
    (fᵢ : V → E → ℝ) {g : E → EReal} {x : E} (hg : g x ≠ ⊥) :
    totalObj fᵢ g x ≠ ⊥ := by
  simp [totalObj, hg]

/-- Uniform `L`-smoothness of all local objective functions `fᵢ`. -/
def SmoothLocalObjectives {V E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L : ℝ) (fᵢ : V → E → ℝ) : Prop :=
  ∀ i : V, TauCeti.HasLipschitzGrad L (fᵢ i) (gradient (fᵢ i))

/-- Definitional unfolding of `SmoothLocalObjectives`. -/
theorem smoothLocalObjectives_def {V E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L : ℝ) (fᵢ : V → E → ℝ) :
    SmoothLocalObjectives L fᵢ =
      ∀ i : V, TauCeti.HasLipschitzGrad L (fᵢ i) (gradient (fᵢ i)) := rfl

/-- Logical equivalence characterizing `SmoothLocalObjectives`. -/
@[simp, grind =]
theorem smoothLocalObjectives_iff {V E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {L : ℝ} {fᵢ : V → E → ℝ} :
    SmoothLocalObjectives L fᵢ ↔
      ∀ i : V, TauCeti.HasLipschitzGrad L (fᵢ i) (gradient (fᵢ i)) := Iff.rfl

/-- Componentwise `L`-smoothness from `SmoothLocalObjectives`. -/
theorem SmoothLocalObjectives.hasLipschitzGrad {V E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {L : ℝ} {fᵢ : V → E → ℝ}
    (h : SmoothLocalObjectives L fᵢ) (i : V) :
    TauCeti.HasLipschitzGrad L (fᵢ i) (gradient (fᵢ i)) := h i

/-- When `V` is nonempty, the smoothness constant `L` is nonnegative. -/
theorem SmoothLocalObjectives.nonneg {V E : Type*} [Nonempty V] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {L : ℝ} {fᵢ : V → E → ℝ}
    (h : SmoothLocalObjectives L fᵢ) : 0 ≤ L :=
  let ⟨i⟩ := ‹Nonempty V›
  (h i).nonneg

/-- Properness of `g` together with global lower boundedness of `totalObj fᵢ g`. -/
def ProperAndLowerBounded {V E : Type*} [Fintype V]
    (fᵢ : V → E → ℝ) (g : E → EReal) : Prop :=
  VariationalAnalysis.IsProperPotential g ∧
    ∃ m : ℝ, ∀ x : E, (m : EReal) ≤ totalObj fᵢ g x

/-- Definitional unfolding of `ProperAndLowerBounded`. -/
theorem properAndLowerBounded_def {V E : Type*} [Fintype V]
    (fᵢ : V → E → ℝ) (g : E → EReal) :
    ProperAndLowerBounded fᵢ g =
      (VariationalAnalysis.IsProperPotential g ∧
        ∃ m : ℝ, ∀ x : E, (m : EReal) ≤ totalObj fᵢ g x) := rfl

/-- Logical equivalence characterizing `ProperAndLowerBounded`. -/
@[simp, grind =]
theorem properAndLowerBounded_iff {V E : Type*} [Fintype V]
    {fᵢ : V → E → ℝ} {g : E → EReal} :
    ProperAndLowerBounded fᵢ g ↔
      VariationalAnalysis.IsProperPotential g ∧
        ∃ m : ℝ, ∀ x : E, (m : EReal) ≤ totalObj fᵢ g x := Iff.rfl

/-- Properness of `g` extracted from `ProperAndLowerBounded`. -/
theorem ProperAndLowerBounded.isProperPotential_g {V E : Type*} [Fintype V]
    {fᵢ : V → E → ℝ} {g : E → EReal} (h : ProperAndLowerBounded fᵢ g) :
    VariationalAnalysis.IsProperPotential g := h.1

/-- Global real lower bound extracted from `ProperAndLowerBounded`. -/
theorem ProperAndLowerBounded.exists_lowerBound {V E : Type*} [Fintype V]
    {fᵢ : V → E → ℝ} {g : E → EReal} (h : ProperAndLowerBounded fᵢ g) :
    ∃ m : ℝ, ∀ x : E, (m : EReal) ≤ totalObj fᵢ g x := h.2

/-- Epigraphical convexity of the regularizer `g : E → EReal`. -/
def ConvexRegularizer {E : Type*} [AddCommMonoid E] [Module ℝ E] (g : E → EReal) : Prop :=
  Convex ℝ {q : E × ℝ | g q.1 ≤ (q.2 : EReal)}

/-- Definitional unfolding of `ConvexRegularizer`. -/
theorem convexRegularizer_def {E : Type*} [AddCommMonoid E] [Module ℝ E] (g : E → EReal) :
    ConvexRegularizer g = Convex ℝ {q : E × ℝ | g q.1 ≤ (q.2 : EReal)} := rfl

/-- Logical equivalence characterizing `ConvexRegularizer`. -/
@[simp, grind =]
theorem convexRegularizer_iff {E : Type*} [AddCommMonoid E] [Module ℝ E] {g : E → EReal} :
    ConvexRegularizer g ↔ Convex ℝ {q : E × ℝ | g q.1 ≤ (q.2 : EReal)} := Iff.rfl

/-- Epigraphical convexity extracted from `ConvexRegularizer`. -/
theorem ConvexRegularizer.convex_epigraph {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {g : E → EReal} (h : ConvexRegularizer g) :
    Convex ℝ {q : E × ℝ | g q.1 ≤ (q.2 : EReal)} := h

/-- Combining properness, convexity, and lower semicontinuity of `g` yields
`IsProperLscConvex g`. -/
theorem isProperLscConvex_of_assumptions {V E : Type*} [Fintype V]
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {fᵢ : V → E → ℝ} {g : E → EReal}
    (hproper : ProperAndLowerBounded fᵢ g) (hconv : ConvexRegularizer g)
    (hlsc : LowerSemicontinuous g) :
    IsProperLscConvex g :=
  ⟨hproper.isProperPotential_g, hconv.convex_epigraph, hlsc⟩

end ProblemAndAssumptions

/-! ### 2. Consensus Inner Loop -/

section ConsensusAlgorithm

/-- Network average `(card V)⁻¹ • ∑ j, v j` of node states `v : V → E`. -/
noncomputable def nodeAvg {V E : Type*} [Fintype V] [AddCommMonoid E] [Module ℝ E]
    (v : V → E) : E :=
  (Fintype.card V : ℝ)⁻¹ • ∑ j : V, v j

/-- Definitional unfolding of `nodeAvg`. -/
theorem nodeAvg_def {V E : Type*} [Fintype V] [AddCommMonoid E] [Module ℝ E] :
    nodeAvg (V := V) (E := E) = fun v ↦ (Fintype.card V : ℝ)⁻¹ • ∑ j : V, v j := rfl

/-- On a nonempty network, the average of a constant state is that constant. -/
theorem nodeAvg_const {V E : Type*} [Fintype V] [Nonempty V]
    [AddCommMonoid E] [Module ℝ E] (z : E) :
    nodeAvg (fun _ : V ↦ z) = z := by
  have hne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [nodeAvg, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ hne, one_smul]

/-- One synchronous weighted consensus step `(W ⊗ I_E) v` at node `i`. -/
noncomputable def consensusStep {V E : Type*} [Fintype V] [AddCommMonoid E] [Module ℝ E]
    (W : Matrix V V ℝ) (v : V → E) (i : V) : E :=
  ∑ j : V, W i j • v j

/-- Definitional unfolding of `consensusStep`. -/
theorem consensusStep_def {V E : Type*} [Fintype V] [AddCommMonoid E] [Module ℝ E]
    (W : Matrix V V ℝ) (v : V → E) :
    consensusStep W v = fun i ↦ ∑ j : V, W i j • v j := rfl

/-- Entrywise evaluation of `consensusStep`. -/
@[simp, grind =]
theorem consensusStep_apply {V E : Type*} [Fintype V] [AddCommMonoid E] [Module ℝ E]
    (W : Matrix V V ℝ) (v : V → E) (i : V) :
    consensusStep W v i = ∑ j : V, W i j • v j := rfl

/-- Result of running `t` iterations of weighted consensus with weight matrix `W` from `v`. -/
noncomputable def consensusRun {V E : Type*} [Fintype V] [AddCommMonoid E] [Module ℝ E]
    (W : Matrix V V ℝ) (t : ℕ) (v : V → E) : V → E :=
  (consensusStep W)^[t] v

/-- Definitional unfolding of `consensusRun`. -/
theorem consensusRun_def {V E : Type*} [Fintype V] [AddCommMonoid E] [Module ℝ E]
    (W : Matrix V V ℝ) (t : ℕ) (v : V → E) :
    consensusRun W t v = (consensusStep W)^[t] v := rfl

/-- Zero iterations of consensus return the initial vector. -/
@[simp]
theorem consensusRun_zero {V E : Type*} [Fintype V] [AddCommMonoid E] [Module ℝ E]
    (W : Matrix V V ℝ) (v : V → E) :
    consensusRun W 0 v = v := rfl

/-- Successor identity for `consensusRun`. -/
theorem consensusRun_succ {V E : Type*} [Fintype V] [AddCommMonoid E] [Module ℝ E]
    (W : Matrix V V ℝ) (t : ℕ) (v : V → E) :
    consensusRun W (t + 1) v = consensusStep W (consensusRun W t v) :=
  Function.iterate_succ_apply' (consensusStep W) t v

/-- `t` steps of weighted consensus act via the Kronecker lift `Matrix.kronIdMap (W ^ t)`. -/
theorem consensusRun_eq_kronIdMap {V E : Type*} [Fintype V] [DecidableEq V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (W : Matrix V V ℝ) (t : ℕ) (v : V → E) :
    WithLp.toLp 2 (consensusRun W t v) = Matrix.kronIdMap (W ^ t) (WithLp.toLp 2 v) := by
  induction t with
  | zero =>
    rw [consensusRun_zero, pow_zero, Matrix.kronIdMap_id, LinearMap.id_apply]
  | succ t ih =>
    rw [consensusRun_succ, pow_succ', Matrix.kronIdMap_mul, LinearMap.comp_apply, ← ih]
    ext i
    simp [consensusStep_apply]

private lemma posSemidef_l2OpNorm_sq_smul_one_sub_transpose_mul {V : Type*}
    [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) :
    (‖A‖ ^ 2 • (1 : Matrix V V ℝ) - Aᵀ * A).PosSemidef := by
  have hHerm : (‖A‖ ^ 2 • (1 : Matrix V V ℝ) - Aᵀ * A).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    simp [Matrix.one_apply, Matrix.mul_apply, eq_comm, mul_comm]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun y ↦ ?_
  have hmul : ‖WithLp.toLp 2 (A *ᵥ y)‖ ≤ ‖A‖ * ‖WithLp.toLp 2 y‖ := by
    simpa using Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 y)
  have hsq : ‖WithLp.toLp 2 (A *ᵥ y)‖ ^ 2 ≤ (‖A‖ * ‖WithLp.toLp 2 y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hmul 2
  have hAy : (A *ᵥ y) ⬝ᵥ (A *ᵥ y) = ‖WithLp.toLp 2 (A *ᵥ y)‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [dotProduct, sq]
  have hy : y ⬝ᵥ y = ‖WithLp.toLp 2 y‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [dotProduct, sq]
  have hquad : star y ⬝ᵥ ((‖A‖ ^ 2 • (1 : Matrix V V ℝ) - Aᵀ * A) *ᵥ y) =
      ‖A‖ ^ 2 * (y ⬝ᵥ y) - (A *ᵥ y) ⬝ᵥ (A *ᵥ y) := by
    rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      ← Matrix.mulVec_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
  rw [hquad, hy, hAy]
  nlinarith

/-- Lifted operator-norm bound `‖kronIdMap A x‖ ≤ ‖A‖ * ‖x‖` in the spectral norm. -/
theorem norm_kronIdMap_le_l2OpNorm_mul_norm {V E : Type*} [Fintype V] [DecidableEq V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Matrix V V ℝ) (x : PiLp 2 fun _ : V ↦ E) :
    ‖Matrix.kronIdMap A x‖ ≤ ‖A‖ * ‖x‖ :=
  Matrix.norm_kronIdMap_le_of_mul_transpose (norm_nonneg A)
    (posSemidef_l2OpNorm_sq_smul_one_sub_transpose_mul A) x

private lemma kronIdMap_completeConsensus_apply {V E : Type*} [Fintype V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : V → E) (i : V) :
    Matrix.kronIdMap (Matrix.completeConsensus V) (WithLp.toLp 2 v) i = nodeAvg v := by
  simp [Matrix.kronIdMap_apply, Matrix.completeConsensus_apply, nodeAvg, Finset.smul_sum]

private lemma consensusRun_sub_nodeAvg_norm_le_opNorm {V E : Type*} [Fintype V] [DecidableEq V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (W : Matrix V V ℝ) (t : ℕ) (v : V → E) (i : V) :
    ‖consensusRun W t v i - nodeAvg v‖ ≤
      ‖W ^ t - Matrix.completeConsensus V‖ * ‖WithLp.toLp 2 v‖ := by
  have hdiff : consensusRun W t v i - nodeAvg v =
      (Matrix.kronIdMap (W ^ t - Matrix.completeConsensus V) (WithLp.toLp 2 v)) i := by
    rw [Matrix.kronIdMap_sub, LinearMap.sub_apply, PiLp.sub_apply,
      kronIdMap_completeConsensus_apply, ← consensusRun_eq_kronIdMap]
  rw [hdiff]
  exact (PiLp.norm_apply_le _ i).trans (norm_kronIdMap_le_l2OpNorm_mul_norm _ _)

/-- Exponential decay of the consensus error `‖consensusRun W t v i - nodeAvg v‖` for a doubly
stochastic weight matrix `W` associated with a connected graph `G`. -/
theorem consensusRun_sub_nodeAvg_norm_le {V E : Type*} [Fintype V] [DecidableEq V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {G : SimpleGraph V} (hG : G.Connected) {W : Matrix V V ℝ}
    (hW_ds : W ∈ doublyStochastic ℝ V) (hW_wt : IsGraphWeightMatrix G W) :
    ∃ c > (0 : ℝ), ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ t ≥ 1, ∀ (v : V → E) (i : V),
      ‖consensusRun W t v i - nodeAvg v‖ ≤ c * ρ ^ t * ‖WithLp.toLp 2 v‖ := by
  obtain ⟨c, hc, ρ, hρ, hrate⟩ := fix_graph_consensus_rate hG hW_ds hW_wt
  refine ⟨c, hc, ρ, hρ, fun t ht v i ↦ ?_⟩
  exact (consensusRun_sub_nodeAvg_norm_le_opNorm W t v i).trans
    (mul_le_mul_of_nonneg_right (hrate t ht) (norm_nonneg _))

/-- Existence of a threshold `t₀` after which `consensusRun W t v i` stays within `ε` of
`nodeAvg v` at every node `i`. -/
theorem exists_consensusRun_dist_le {V E : Type*} [Fintype V] [DecidableEq V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {G : SimpleGraph V} (hG : G.Connected) {W : Matrix V V ℝ}
    (hW_ds : W ∈ doublyStochastic ℝ V) (hW_wt : IsGraphWeightMatrix G W)
    {ε : ℝ} (hε : 0 < ε) (v : V → E) :
    ∃ t₀ : ℕ, ∀ t > t₀, ∀ i : V, ‖consensusRun W t v i - nodeAvg v‖ ≤ ε := by
  obtain ⟨c, hc, ρ, hρ, hbound⟩ := consensusRun_sub_nodeAvg_norm_le (E := E) hG hW_ds hW_wt
  have hlim : Tendsto (fun t : ℕ ↦ c * ρ ^ t * ‖WithLp.toLp 2 v‖) atTop (𝓝 0) := by
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.1.le hρ.2).const_mul c
    simpa [mul_zero] using hpow.mul_const ‖WithLp.toLp 2 v‖
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (Iic_mem_nhds hε))
  refine ⟨max N 1, fun t ht i ↦ ?_⟩
  have ht1 : 1 ≤ t := (le_max_right N 1).trans ht.le
  have htN : N ≤ t := (le_max_left N 1).trans ht.le
  exact (hbound t ht1 v i).trans (hN t htN)

end ConsensusAlgorithm

/-! ### 3. Centralized and Distributed ADMM Algorithms -/

section AdmmAlgorithms

/-- Nonnegative real scaling parameter `(card V : ℝ) * β` used to form the proximal step size
`(nnrealParam V β)⁻¹ = 1 / (n * β)`. -/
noncomputable def nnrealParam (V : Type*) [Fintype V] (β : ℝ) : ℝ≥0 :=
  ((Fintype.card V : ℝ) * β).toNNReal

/-- Definitional unfolding of `nnrealParam`. -/
theorem nnrealParam_def (V : Type*) [Fintype V] (β : ℝ) :
    nnrealParam V β = ((Fintype.card V : ℝ) * β).toNNReal := rfl

/-- Positivity of `nnrealParam V β` when `V` is nonempty and `0 < β`. -/
theorem nnrealParam_pos {V : Type*} [Fintype V] [Nonempty V] {β : ℝ} (hβ : 0 < β) :
    0 < nnrealParam V β := by
  rw [nnrealParam, Real.toNNReal_pos]
  exact mul_pos (Nat.cast_pos.mpr Fintype.card_pos) hβ

/-- Real-number coercion of `nnrealParam V β` when `0 ≤ β`. -/
theorem coe_nnrealParam {V : Type*} [Fintype V] {β : ℝ} (hβ : 0 ≤ β) :
    (nnrealParam V β : ℝ) = (Fintype.card V : ℝ) * β :=
  Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg _) hβ)

/-- Exact centralized averaging term `x̄ + β⁻¹ • λ̄` used in the centralized `x₀` update. -/
noncomputable def centralAvg {V E : Type*} [Fintype V] [AddCommMonoid E] [Module ℝ E]
    (x lam : V → E) (β : ℝ) : E :=
  nodeAvg x + β⁻¹ • nodeAvg lam

/-- Definitional unfolding of `centralAvg`. -/
theorem centralAvg_def {V E : Type*} [Fintype V] [AddCommMonoid E] [Module ℝ E]
    (x lam : V → E) (β : ℝ) :
    centralAvg x lam β = nodeAvg x + β⁻¹ • nodeAvg lam := rfl

/-- Sum-of-pairs form `n⁻¹ • ∑ j, (x j + β⁻¹ • lam j)` of `centralAvg`. -/
theorem centralAvg_eq_inv_card_smul_sum {V E : Type*} [Fintype V] [AddCommMonoid E] [Module ℝ E]
    (x lam : V → E) (β : ℝ) :
    centralAvg x lam β = (Fintype.card V : ℝ)⁻¹ • ∑ j : V, (x j + β⁻¹ • lam j) := by
  simp only [centralAvg, nodeAvg, Finset.sum_add_distrib, ← Finset.smul_sum, smul_add,
    smul_comm (Fintype.card V : ℝ)⁻¹ β⁻¹]

/-- Centralized ADMM trajectory predicate relating `x`, `lam`, and the shared auxiliary variable
`x0` via the proximal update, local primal minimization, and dual ascent step. -/
def IsCentralizedAdmmSeq {V E : Type*} [Fintype V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (fᵢ : V → E → ℝ) (g : E → EReal) (β : ℝ)
    (x lam : ℕ → V → E) (x0 : ℕ → E) : Prop :=
  ∀ r : ℕ,
    x0 (r + 1) ∈ TauCeti.moreauYosidaResolvent g (nnrealParam V β)⁻¹
        (centralAvg (x r) (lam r) β) ∧
      ∀ i : V,
        IsMinOn (fun z : E ↦ fᵢ i z + ⟪z, lam r i⟫_ℝ + (β / 2) * ‖z - x0 (r + 1)‖ ^ 2)
          univ (x (r + 1) i) ∧
        lam (r + 1) i = lam r i + β • (x (r + 1) i - x0 (r + 1))

/-- Definitional unfolding of `IsCentralizedAdmmSeq`. -/
theorem isCentralizedAdmmSeq_def {V E : Type*} [Fintype V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (fᵢ : V → E → ℝ) (g : E → EReal) (β : ℝ)
    (x lam : ℕ → V → E) (x0 : ℕ → E) :
    IsCentralizedAdmmSeq fᵢ g β x lam x0 =
      ∀ r : ℕ,
        x0 (r + 1) ∈ TauCeti.moreauYosidaResolvent g (nnrealParam V β)⁻¹
            (centralAvg (x r) (lam r) β) ∧
          ∀ i : V,
            IsMinOn (fun z : E ↦ fᵢ i z + ⟪z, lam r i⟫_ℝ + (β / 2) * ‖z - x0 (r + 1)‖ ^ 2)
              univ (x (r + 1) i) ∧
            lam (r + 1) i = lam r i + β • (x (r + 1) i - x0 (r + 1)) := rfl

/-- Logical equivalence characterizing `IsCentralizedAdmmSeq`. -/
@[simp, grind =]
theorem isCentralizedAdmmSeq_iff {V E : Type*} [Fintype V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {fᵢ : V → E → ℝ} {g : E → EReal} {β : ℝ}
    {x lam : ℕ → V → E} {x0 : ℕ → E} :
    IsCentralizedAdmmSeq fᵢ g β x lam x0 ↔
      ∀ r : ℕ,
        x0 (r + 1) ∈ TauCeti.moreauYosidaResolvent g (nnrealParam V β)⁻¹
            (centralAvg (x r) (lam r) β) ∧
          ∀ i : V,
            IsMinOn (fun z : E ↦ fᵢ i z + ⟪z, lam r i⟫_ℝ + (β / 2) * ‖z - x0 (r + 1)‖ ^ 2)
              univ (x (r + 1) i) ∧
            lam (r + 1) i = lam r i + β • (x (r + 1) i - x0 (r + 1)) := Iff.rfl

/-- Resolvent update of `IsCentralizedAdmmSeq`. -/
theorem IsCentralizedAdmmSeq.x0_mem_resolvent {V E : Type*} [Fintype V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {fᵢ : V → E → ℝ} {g : E → EReal} {β : ℝ} {x lam : ℕ → V → E} {x0 : ℕ → E}
    (h : IsCentralizedAdmmSeq fᵢ g β x lam x0) (r : ℕ) :
    x0 (r + 1) ∈ TauCeti.moreauYosidaResolvent g (nnrealParam V β)⁻¹
      (centralAvg (x r) (lam r) β) :=
  (h r).1

/-- Primal minimization update of `IsCentralizedAdmmSeq`. -/
theorem IsCentralizedAdmmSeq.x_isMinOn {V E : Type*} [Fintype V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {fᵢ : V → E → ℝ} {g : E → EReal} {β : ℝ} {x lam : ℕ → V → E} {x0 : ℕ → E}
    (h : IsCentralizedAdmmSeq fᵢ g β x lam x0) (r : ℕ) (i : V) :
    IsMinOn (fun z : E ↦ fᵢ i z + ⟪z, lam r i⟫_ℝ + (β / 2) * ‖z - x0 (r + 1)‖ ^ 2)
      univ (x (r + 1) i) :=
  ((h r).2 i).1

/-- Dual ascent update of `IsCentralizedAdmmSeq`. -/
theorem IsCentralizedAdmmSeq.dual_update {V E : Type*} [Fintype V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {fᵢ : V → E → ℝ} {g : E → EReal} {β : ℝ} {x lam : ℕ → V → E} {x0 : ℕ → E}
    (h : IsCentralizedAdmmSeq fᵢ g β x lam x0) (r : ℕ) (i : V) :
    lam (r + 1) i = lam r i + β • (x (r + 1) i - x0 (r + 1)) :=
  ((h r).2 i).2

/-- Local consensus-based estimate `y_{0,i}^{r+1} = x̃_i^{r+1} + β⁻¹ • λ̃_i^{r+1}` used in the
distributed proximal step. -/
noncomputable def distAdmmY0 {V E : Type*} [Fintype V] [AddCommMonoid E] [Module ℝ E]
    (W : Matrix V V ℝ) (t : ℕ → ℕ) (β : ℝ) (x lam : ℕ → V → E) (r : ℕ) (i : V) : E :=
  consensusRun W (t r) (x r) i + β⁻¹ • consensusRun W (t r) (lam r) i

/-- Definitional unfolding of `distAdmmY0`. -/
theorem distAdmmY0_def {V E : Type*} [Fintype V] [AddCommMonoid E] [Module ℝ E]
    (W : Matrix V V ℝ) (t : ℕ → ℕ) (β : ℝ) (x lam : ℕ → V → E) (r : ℕ) :
    distAdmmY0 W t β x lam r =
      fun i ↦ consensusRun W (t r) (x r) i + β⁻¹ • consensusRun W (t r) (lam r) i := rfl

/-- Entrywise evaluation of `distAdmmY0`. -/
@[simp, grind =]
theorem distAdmmY0_apply {V E : Type*} [Fintype V] [AddCommMonoid E] [Module ℝ E]
    (W : Matrix V V ℝ) (t : ℕ → ℕ) (β : ℝ) (x lam : ℕ → V → E) (r : ℕ) (i : V) :
    distAdmmY0 W t β x lam r i =
      consensusRun W (t r) (x r) i + β⁻¹ • consensusRun W (t r) (lam r) i := rfl

/-- Consensus approximation error `ε_i^{r+1} = y_{0,i}^{r+1} - x̃^{r+1}` in Distributed ADMM. -/
noncomputable def distAdmmEps {V E : Type*} [Fintype V] [AddCommGroup E] [Module ℝ E]
    (W : Matrix V V ℝ) (t : ℕ → ℕ) (β : ℝ) (x lam : ℕ → V → E) (r : ℕ) (i : V) : E :=
  distAdmmY0 W t β x lam r i - centralAvg (x r) (lam r) β

/-- Definitional unfolding of `distAdmmEps`. -/
theorem distAdmmEps_def {V E : Type*} [Fintype V] [AddCommGroup E] [Module ℝ E]
    (W : Matrix V V ℝ) (t : ℕ → ℕ) (β : ℝ) (x lam : ℕ → V → E) (r : ℕ) :
    distAdmmEps W t β x lam r =
      fun i ↦ distAdmmY0 W t β x lam r i - centralAvg (x r) (lam r) β := rfl

/-- Entrywise evaluation of `distAdmmEps`. -/
@[simp, grind =]
theorem distAdmmEps_apply {V E : Type*} [Fintype V] [AddCommGroup E] [Module ℝ E]
    (W : Matrix V V ℝ) (t : ℕ → ℕ) (β : ℝ) (x lam : ℕ → V → E) (r : ℕ) (i : V) :
    distAdmmEps W t β x lam r i = distAdmmY0 W t β x lam r i - centralAvg (x r) (lam r) β := rfl

/-- Decomposition of `distAdmmEps` into primal and scaled dual consensus errors. -/
theorem distAdmmEps_eq_add {V E : Type*} [Fintype V] [AddCommGroup E] [Module ℝ E]
    (W : Matrix V V ℝ) (t : ℕ → ℕ) (β : ℝ) (x lam : ℕ → V → E) (r : ℕ) (i : V) :
    distAdmmEps W t β x lam r i =
      (consensusRun W (t r) (x r) i - nodeAvg (x r)) +
        β⁻¹ • (consensusRun W (t r) (lam r) i - nodeAvg (lam r)) := by
  simp only [distAdmmEps_apply, distAdmmY0_apply, centralAvg_def, smul_sub]
  abel

/-- Distributed ADMM trajectory predicate encoding the local consensus-proximal update for `x0`,
local primal subproblem minimization for `x`, and dual ascent update for `lam`. -/
def IsDistributedAdmmTraj {V E : Type*} [Fintype V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (W : Matrix V V ℝ) (t : ℕ → ℕ) (fᵢ : V → E → ℝ) (g : E → EReal) (β : ℝ)
    (x lam x0 : ℕ → V → E) : Prop :=
  ∀ (r : ℕ) (i : V),
    x0 (r + 1) i ∈ TauCeti.moreauYosidaResolvent g (nnrealParam V β)⁻¹
        (distAdmmY0 W t β x lam r i) ∧
      IsMinOn (fun z : E ↦ fᵢ i z + ⟪z, lam r i⟫_ℝ + (β / 2) * ‖z - x0 (r + 1) i‖ ^ 2)
        univ (x (r + 1) i) ∧
      lam (r + 1) i = lam r i + β • (x (r + 1) i - x0 (r + 1) i)

/-- Definitional unfolding of `IsDistributedAdmmTraj`. -/
theorem isDistributedAdmmTraj_def {V E : Type*} [Fintype V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (W : Matrix V V ℝ) (t : ℕ → ℕ) (fᵢ : V → E → ℝ) (g : E → EReal) (β : ℝ)
    (x lam x0 : ℕ → V → E) :
    IsDistributedAdmmTraj W t fᵢ g β x lam x0 =
      ∀ (r : ℕ) (i : V),
        x0 (r + 1) i ∈ TauCeti.moreauYosidaResolvent g (nnrealParam V β)⁻¹
            (distAdmmY0 W t β x lam r i) ∧
          IsMinOn (fun z : E ↦ fᵢ i z + ⟪z, lam r i⟫_ℝ + (β / 2) * ‖z - x0 (r + 1) i‖ ^ 2)
            univ (x (r + 1) i) ∧
          lam (r + 1) i = lam r i + β • (x (r + 1) i - x0 (r + 1) i) := rfl

/-- Logical equivalence characterizing `IsDistributedAdmmTraj`. -/
@[simp, grind =]
theorem isDistributedAdmmTraj_iff {V E : Type*} [Fintype V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W : Matrix V V ℝ} {t : ℕ → ℕ} {fᵢ : V → E → ℝ} {g : E → EReal} {β : ℝ}
    {x lam x0 : ℕ → V → E} :
    IsDistributedAdmmTraj W t fᵢ g β x lam x0 ↔
      ∀ (r : ℕ) (i : V),
        x0 (r + 1) i ∈ TauCeti.moreauYosidaResolvent g (nnrealParam V β)⁻¹
            (distAdmmY0 W t β x lam r i) ∧
          IsMinOn (fun z : E ↦ fᵢ i z + ⟪z, lam r i⟫_ℝ + (β / 2) * ‖z - x0 (r + 1) i‖ ^ 2)
            univ (x (r + 1) i) ∧
          lam (r + 1) i = lam r i + β • (x (r + 1) i - x0 (r + 1) i) := Iff.rfl

/-- Local resolvent update extracted from `IsDistributedAdmmTraj`. -/
theorem IsDistributedAdmmTraj.x0_mem_resolvent {V E : Type*} [Fintype V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W : Matrix V V ℝ} {t : ℕ → ℕ} {fᵢ : V → E → ℝ} {g : E → EReal} {β : ℝ}
    {x lam x0 : ℕ → V → E} (h : IsDistributedAdmmTraj W t fᵢ g β x lam x0)
    (r : ℕ) (i : V) :
    x0 (r + 1) i ∈ TauCeti.moreauYosidaResolvent g (nnrealParam V β)⁻¹
      (distAdmmY0 W t β x lam r i) :=
  (h r i).1

/-- Local primal minimization update extracted from `IsDistributedAdmmTraj`. -/
theorem IsDistributedAdmmTraj.x_isMinOn {V E : Type*} [Fintype V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W : Matrix V V ℝ} {t : ℕ → ℕ} {fᵢ : V → E → ℝ} {g : E → EReal} {β : ℝ}
    {x lam x0 : ℕ → V → E} (h : IsDistributedAdmmTraj W t fᵢ g β x lam x0)
    (r : ℕ) (i : V) :
    IsMinOn (fun z : E ↦ fᵢ i z + ⟪z, lam r i⟫_ℝ + (β / 2) * ‖z - x0 (r + 1) i‖ ^ 2)
      univ (x (r + 1) i) :=
  (h r i).2.1

/-- Local dual update extracted from `IsDistributedAdmmTraj`. -/
theorem IsDistributedAdmmTraj.dual_update {V E : Type*} [Fintype V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W : Matrix V V ℝ} {t : ℕ → ℕ} {fᵢ : V → E → ℝ} {g : E → EReal} {β : ℝ}
    {x lam x0 : ℕ → V → E} (h : IsDistributedAdmmTraj W t fᵢ g β x lam x0)
    (r : ℕ) (i : V) :
    lam (r + 1) i = lam r i + β • (x (r + 1) i - x0 (r + 1) i) :=
  (h r i).2.2

/-- First-order optimality of the primal ADMM subproblem yields `gradient f xNext + lamNext = 0`.
-/
theorem grad_add_dual_eq_zero_of_isMinOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {L β : ℝ} {f : E → ℝ} {lam0 u xNext lamNext : E}
    (hL : TauCeti.HasLipschitzGrad L f (gradient f))
    (hmin : IsMinOn (fun z : E ↦ f z + ⟪z, lam0⟫_ℝ + (β / 2) * ‖z - u‖ ^ 2) univ xNext)
    (hdual : lamNext = lam0 + β • (xNext - u)) :
    gradient f xNext + lamNext = 0 := by
  let F : E → ℝ := fun z ↦ f z + ⟪z, lam0⟫_ℝ + (β / 2) * ‖z - u‖ ^ 2
  have hd_f : HasFDerivAt f (innerSL ℝ (gradient f xNext)) xNext := hL.hasFDerivAt xNext
  have hd_lin : HasFDerivAt (fun z : E ↦ ⟪z, lam0⟫_ℝ) (innerSL ℝ lam0) xNext := by
    have heq : (fun z : E ↦ ⟪z, lam0⟫_ℝ) = innerSL ℝ lam0 := by
      ext z; simp [real_inner_comm]
    rw [heq]
    exact (innerSL ℝ lam0).hasFDerivAt
  have hd_sq : HasFDerivAt (fun z : E ↦ (β / 2) * ‖z - u‖ ^ 2)
      (innerSL ℝ (β • (xNext - u))) xNext := by
    have hnorm := ((hasStrictFDerivAt_norm_sq (xNext - u)).hasFDerivAt.comp xNext
      ((hasFDerivAt_id xNext).sub_const u)).const_mul (β / 2)
    refine hnorm.congr_fderiv ?_
    ext v
    simp
    ring
  have hd_F : HasFDerivAt F (innerSL ℝ (gradient f xNext + lamNext)) xNext := by
    have hsum := (hd_f.add hd_lin).add hd_sq
    refine hsum.congr_fderiv ?_
    ext v
    simp [hdual, add_assoc]
  have hloc : IsLocalMin F xNext :=
    Eventually.of_forall fun z ↦ hmin (mem_univ z)
  have hfderiv0 : innerSL ℝ (gradient f xNext + lamNext) = 0 := by
    rw [← hd_F.fderiv]
    exact hloc.fderiv_eq_zero
  have hin := congrArg (· (gradient f xNext + lamNext)) hfderiv0
  simp only [innerSL_apply_apply, real_inner_self_eq_norm_sq, zero_apply,
    sq_eq_zero_iff, norm_eq_zero] at hin
  exact hin

/-- Along any distributed ADMM trajectory, `gradient (fᵢ i) (x (r + 1) i) + lam (r + 1) i = 0`
holds for all `r : ℕ` and `i : V`. -/
theorem IsDistributedAdmmTraj.grad_add_dual_eq_zero {V E : Type*} [Fintype V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {W : Matrix V V ℝ} {t : ℕ → ℕ} {L β : ℝ} {fᵢ : V → E → ℝ} {g : E → EReal}
    {x lam x0 : ℕ → V → E} (hL : SmoothLocalObjectives L fᵢ)
    (htraj : IsDistributedAdmmTraj W t fᵢ g β x lam x0) (r : ℕ) (i : V) :
    gradient (fᵢ i) (x (r + 1) i) + lam (r + 1) i = 0 :=
  grad_add_dual_eq_zero_of_isMinOn (hL.hasLipschitzGrad i)
    (htraj.x_isMinOn r i) (htraj.dual_update r i)

/-- Along any centralized ADMM sequence, `gradient (fᵢ i) (x (r + 1) i) + lam (r + 1) i = 0`
holds for all `r : ℕ` and `i : V`. -/
theorem IsCentralizedAdmmSeq.grad_add_dual_eq_zero {V E : Type*} [Fintype V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {L β : ℝ} {fᵢ : V → E → ℝ} {g : E → EReal} {x lam : ℕ → V → E} {x0 : ℕ → E}
    (hL : SmoothLocalObjectives L fᵢ)
    (hseq : IsCentralizedAdmmSeq fᵢ g β x lam x0) (r : ℕ) (i : V) :
    gradient (fᵢ i) (x (r + 1) i) + lam (r + 1) i = 0 :=
  grad_add_dual_eq_zero_of_isMinOn (hL.hasLipschitzGrad i)
    (hseq.x_isMinOn r i) (hseq.dual_update r i)

private lemma convexOn_add_half_mul_norm_sq_of_hasLipschitzGrad {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : ℝ} {f : E → ℝ} {g : E → E}
    (hL : TauCeti.HasLipschitzGrad L f g) :
    ConvexOn ℝ univ (fun z : E ↦ f z + (L / 2) * ‖z‖ ^ 2) := by
  let h : E → ℝ := fun z ↦ f z + (L / 2) * ‖z‖ ^ 2
  have hsupport : ∀ x y : E, h x + ⟪g x + L • x, y - x⟫_ℝ ≤ h y := fun x y ↦ by
    have hlow := (abs_le.1 (hL.abs_sub_sub_inner_le x y)).1
    have hnorm : ‖y‖ ^ 2 - ‖x‖ ^ 2 - 2 * ⟪x, y - x⟫_ℝ = ‖y - x‖ ^ 2 := by
      have hid0 := norm_add_sq_real x (y - x)
      rw [add_sub_cancel] at hid0
      linarith
    have hid : h y - h x - ⟪g x + L • x, y - x⟫_ℝ =
        (f y - f x - ⟪g x, y - x⟫_ℝ) + (L / 2) * ‖y - x‖ ^ 2 := by
      simp only [h, inner_add_left, real_inner_smul_left]
      linear_combination (L / 2) * hnorm
    linarith
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  set z : E := a • x + b • y
  have hx := mul_le_mul_of_nonneg_left (hsupport z x) ha
  have hy := mul_le_mul_of_nonneg_left (hsupport z y) hb
  have hlin : a * ⟪g z + L • z, x - z⟫_ℝ + b * ⟪g z + L • z, y - z⟫_ℝ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right]
    have hvec : a • (x - z) + b • (y - z) = 0 := by
      dsimp only [z]
      calc a • (x - (a • x + b • y)) + b • (y - (a • x + b • y))
          = (1 - (a + b)) • (a • x + b • y) := by module
        _ = 0 := by rw [hab, sub_self, zero_smul]
    rw [hvec, inner_zero_right]
  have hsum_z : a * h z + b * h z = f z + (L / 2) * ‖z‖ ^ 2 := by
    dsimp only [h]
    linear_combination (f z + (L / 2) * ‖z‖ ^ 2) * hab
  simp only [smul_eq_mul]
  change f z + (L / 2) * ‖z‖ ^ 2 ≤ a * h x + b * h y
  linarith

private lemma isProperLscConvex_coe_add_half_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L : ℝ} {f : E → ℝ} {g : E → E}
    (hL : TauCeti.HasLipschitzGrad L f g) :
    IsProperLscConvex (fun z : E ↦ ((f z + (L / 2) * ‖z‖ ^ 2 : ℝ) : EReal)) := by
  let h : E → ℝ := fun z ↦ f z + (L / 2) * ‖z‖ ^ 2
  have hconv : ConvexOn ℝ univ h := convexOn_add_half_mul_norm_sq_of_hasLipschitzGrad hL
  have hcont : Continuous h := hL.continuous.add (continuous_const.mul (continuous_norm.pow 2))
  refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩, ?_,
    continuous_coe_real_ereal.comp hcont |>.lowerSemicontinuous⟩
  convert hconv.convex_epigraph using 1
  ext ⟨z, r⟩
  simp only [h, Set.mem_ofPred_eq, Set.mem_univ, true_and, EReal.coe_le_coe_iff]

/-- Under `L`-smoothness of `f` and `L < β`, the primal ADMM subproblem
`z ↦ f z + ⟪z, lam0⟫_ℝ + (β / 2) * ‖z - u‖ ^ 2` admits a unique global minimizer. -/
theorem existsUnique_isMinOn_subproblem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {L β : ℝ} {f : E → ℝ}
    (hL : TauCeti.HasLipschitzGrad L f (gradient f)) (hLβ : L < β) (lam0 u : E) :
    ∃! z : E, IsMinOn (fun z : E ↦ f z + ⟪z, lam0⟫_ℝ + (β / 2) * ‖z - u‖ ^ 2) univ z := by
  let φ : E → EReal := fun z ↦ ((f z + (L / 2) * ‖z‖ ^ 2 : ℝ) : EReal)
  have hφ : IsProperLscConvex φ := isProperLscConvex_coe_add_half_norm_sq hL
  have hsub_pos : 0 < β - L := sub_pos.2 hLβ
  let γ : ℝ≥0 := ((β - L)⁻¹).toNNReal
  have hγ_pos : 0 < γ := Real.toNNReal_pos.2 (inv_pos.2 hsub_pos)
  have hγ_coe : (γ : ℝ) = (β - L)⁻¹ := Real.coe_toNNReal _ (inv_nonneg.2 hsub_pos.le)
  let w : E := (β - L)⁻¹ • (β • u - lam0)
  let C : ℝ := (β / 2) * ‖u‖ ^ 2 - ((β - L) / 2) * ‖w‖ ^ 2
  have hsq_id (z : E) :
      f z + ⟪z, lam0⟫_ℝ + (β / 2) * ‖z - u‖ ^ 2 =
        (f z + (L / 2) * ‖z‖ ^ 2) + ‖w - z‖ ^ 2 / (2 * (γ : ℝ)) + C := by
    have hzu : ‖z - u‖ ^ 2 = ‖z‖ ^ 2 - 2 * ⟪z, u⟫_ℝ + ‖u‖ ^ 2 := norm_sub_sq_real z u
    have hwz : ‖w - z‖ ^ 2 = ‖w‖ ^ 2 - 2 * ⟪w, z⟫_ℝ + ‖z‖ ^ 2 := norm_sub_sq_real w z
    have hw_inner : (β - L) * ⟪w, z⟫_ℝ = β * ⟪z, u⟫_ℝ - ⟪z, lam0⟫_ℝ := by
      dsimp only [w]
      rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hsub_pos.ne', one_mul,
        inner_sub_left, real_inner_smul_left, real_inner_comm u z, real_inner_comm lam0 z]
    have hdiv : ‖w - z‖ ^ 2 / (2 * (γ : ℝ)) = ((β - L) / 2) * ‖w - z‖ ^ 2 := by
      rw [hγ_coe, div_eq_mul_inv, mul_inv, inv_inv]
      ring
    rw [hdiv, hzu, hwz]
    dsimp only [C]
    linarith [hw_inner]
  have hiff (z : E) :
      IsMinOn (fun z : E ↦ f z + ⟪z, lam0⟫_ℝ + (β / 2) * ‖z - u‖ ^ 2) univ z ↔
        z ∈ TauCeti.moreauYosidaResolvent φ γ w := by
    rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff, isMinOn_univ_iff]
    refine forall_congr' fun y ↦ ?_
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hγ_pos,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hγ_pos, dist_eq_norm, dist_eq_norm]
    dsimp only [φ]
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, hsq_id z, hsq_id y]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  obtain ⟨zStar, hzStar, hzUniq⟩ :=
    existsUnique_mem_moreauYosidaResolvent_of_isProperLscConvex hφ hγ_pos w
  exact ⟨zStar, (hiff zStar).2 hzStar, fun z hz ↦ hzUniq z ((hiff z).1 hz)⟩

/-- Existence of a distributed ADMM trajectory starting from any initial
`(xInit, lamInit, x0Init)` whenever `g` is proper, lsc, and convex, each `fᵢ` is `L`-smooth, and
`L < β`. -/
theorem exists_isDistributedAdmmTraj {V E : Type*} [Fintype V] [Nonempty V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {L β : ℝ} {fᵢ : V → E → ℝ} {g : E → EReal}
    (hL : SmoothLocalObjectives L fᵢ) (hg : IsProperLscConvex g)
    (hLβ : L < β) (W : Matrix V V ℝ) (t : ℕ → ℕ)
    (xInit lamInit x0Init : V → E) :
    ∃ x lam x0 : ℕ → V → E,
      x 0 = xInit ∧ lam 0 = lamInit ∧ x0 0 = x0Init ∧
      IsDistributedAdmmTraj W t fᵢ g β x lam x0 := by
  classical
  have hβ : 0 < β := hL.nonneg.trans_lt hLβ
  have hparam : 0 < (nnrealParam V β)⁻¹ := inv_pos.2 (nnrealParam_pos hβ)
  let stepX0 : ℕ → (V → E) → (V → E) → (V → E) := fun r xr lr i ↦
    VariationalAnalysis.proximalOp g (nnrealParam V β)⁻¹
      (consensusRun W (t r) xr i + β⁻¹ • consensusRun W (t r) lr i)
  let stepX : (V → E) → (V → E) → (V → E) := fun lr x0next i ↦
    (existsUnique_isMinOn_subproblem (hL.hasLipschitzGrad i) hLβ (lr i) (x0next i)).choose
  let step : ℕ → (V → E) × (V → E) × (V → E) → (V → E) × (V → E) × (V → E) :=
    fun r s ↦
      let x0next := stepX0 r s.1 s.2.1
      let xnext := stepX s.2.1 x0next
      let lnext := fun i ↦ s.2.1 i + β • (xnext i - x0next i)
      (xnext, lnext, x0next)
  let seq : ℕ → (V → E) × (V → E) × (V → E) :=
    Nat.rec (xInit, lamInit, x0Init) step
  refine ⟨fun r ↦ (seq r).1, fun r ↦ (seq r).2.1, fun r ↦ (seq r).2.2,
    rfl, rfl, rfl, fun r i ↦ ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · change stepX0 r (seq r).1 (seq r).2.1 i ∈
      TauCeti.moreauYosidaResolvent g (nnrealParam V β)⁻¹ (distAdmmY0 W t β _ _ r i)
    rw [moreauYosidaResolvent_eq_singleton_of_isProperLscConvex hg hparam, mem_singleton_iff]
    rfl
  · exact (existsUnique_isMinOn_subproblem (hL.hasLipschitzGrad i) hLβ
      ((seq r).2.1 i) (stepX0 r (seq r).1 (seq r).2.1 i)).choose_spec.1
  · rfl

/-- Existence of a centralized ADMM sequence starting from any initial
`(xInit, lamInit, x0Init)` whenever `g` is proper, lsc, and convex, each `fᵢ` is `L`-smooth, and
`L < β`. -/
theorem exists_isCentralizedAdmmSeq {V E : Type*} [Fintype V] [Nonempty V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {L β : ℝ} {fᵢ : V → E → ℝ} {g : E → EReal}
    (hL : SmoothLocalObjectives L fᵢ) (hg : IsProperLscConvex g)
    (hLβ : L < β) (xInit lamInit : V → E) (x0Init : E) :
    ∃ (x lam : ℕ → V → E) (x0 : ℕ → E),
      x 0 = xInit ∧ lam 0 = lamInit ∧ x0 0 = x0Init ∧
      IsCentralizedAdmmSeq fᵢ g β x lam x0 := by
  classical
  have hβ : 0 < β := hL.nonneg.trans_lt hLβ
  have hparam : 0 < (nnrealParam V β)⁻¹ := inv_pos.2 (nnrealParam_pos hβ)
  let stepX : (V → E) → E → (V → E) := fun lr x0next i ↦
    (existsUnique_isMinOn_subproblem (hL.hasLipschitzGrad i) hLβ (lr i) x0next).choose
  let step : (V → E) × (V → E) × E → (V → E) × (V → E) × E := fun s ↦
    let x0next := VariationalAnalysis.proximalOp g (nnrealParam V β)⁻¹
      (centralAvg s.1 s.2.1 β)
    let xnext := stepX s.2.1 x0next
    let lnext := fun i ↦ s.2.1 i + β • (xnext i - x0next)
    (xnext, lnext, x0next)
  let seq : ℕ → (V → E) × (V → E) × E := Nat.rec (xInit, lamInit, x0Init) fun _ s ↦ step s
  refine ⟨fun r ↦ (seq r).1, fun r ↦ (seq r).2.1, fun r ↦ (seq r).2.2,
    rfl, rfl, rfl, fun r ↦ ⟨?_, fun i ↦ ⟨?_, ?_⟩⟩⟩
  · rw [moreauYosidaResolvent_eq_singleton_of_isProperLscConvex hg hparam, mem_singleton_iff]
  · exact (existsUnique_isMinOn_subproblem (hL.hasLipschitzGrad i) hLβ
      ((seq r).2.1 i) _).choose_spec.1
  · rfl

end AdmmAlgorithms

/-! ### 4. Logarithmic Consensus Schedule and Error Summability -/

section LogScheduleSummability

/-- Logarithmic inner-loop consensus iteration schedule
`((1 + ζ) / log ρ⁻¹) * log r + log c / log ρ⁻¹ ≤ t r` for all `r ≥ 1`. -/
def IsLogConsensusSchedule (c ρ ζ : ℝ) (t : ℕ → ℕ) : Prop :=
  ∀ r : ℕ, 1 ≤ r →
    ((1 + ζ) / Real.log ρ⁻¹) * Real.log r + Real.log c / Real.log ρ⁻¹ ≤ (t r : ℝ)

/-- Definitional unfolding of `IsLogConsensusSchedule`. -/
theorem isLogConsensusSchedule_def (c ρ ζ : ℝ) (t : ℕ → ℕ) :
    IsLogConsensusSchedule c ρ ζ t =
      ∀ r : ℕ, 1 ≤ r →
        ((1 + ζ) / Real.log ρ⁻¹) * Real.log r + Real.log c / Real.log ρ⁻¹ ≤ (t r : ℝ) := rfl

/-- Logical equivalence characterizing `IsLogConsensusSchedule`. -/
@[simp, grind =]
theorem isLogConsensusSchedule_iff {c ρ ζ : ℝ} {t : ℕ → ℕ} :
    IsLogConsensusSchedule c ρ ζ t ↔
      ∀ r : ℕ, 1 ≤ r →
        ((1 + ζ) / Real.log ρ⁻¹) * Real.log r + Real.log c / Real.log ρ⁻¹ ≤ (t r : ℝ) := Iff.rfl

private lemma pow_le_inv_rpow_of_log_schedule {c ρ ζ : ℝ} (hc : 0 < c)
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) {t : ℕ → ℕ}
    (ht : IsLogConsensusSchedule c ρ ζ t) {r : ℕ} (hr : 1 ≤ r) :
    c * ρ ^ (t r) ≤ ((r : ℝ) ^ (1 + ζ))⁻¹ := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have hinv_gt_one : 1 < ρ⁻¹ := one_lt_inv₀ hρ.1 |>.2 hρ.2
  have hlog_pos : 0 < Real.log ρ⁻¹ := Real.log_pos hinv_gt_one
  have hsched := mul_le_mul_of_nonneg_right (ht r hr) hlog_pos.le
  have hdiv1 : ((1 + ζ) / Real.log ρ⁻¹ * Real.log r + Real.log c / Real.log ρ⁻¹) *
      Real.log ρ⁻¹ = (1 + ζ) * Real.log r + Real.log c := by
    rw [add_mul, mul_assoc ((1 + ζ) / Real.log ρ⁻¹), mul_comm (Real.log r), ← mul_assoc,
      div_mul_cancel₀ _ hlog_pos.ne', div_mul_cancel₀ _ hlog_pos.ne']
  rw [hdiv1] at hsched
  have hexp_arg : (t r : ℝ) * Real.log ρ + Real.log c ≤ -(1 + ζ) * Real.log r := by
    rw [Real.log_inv] at hsched
    linarith
  have hpow_eq : ρ ^ (t r) = Real.exp ((t r : ℝ) * Real.log ρ) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hρ.1, mul_comm]
  have hrpow_eq : ((r : ℝ) ^ (1 + ζ))⁻¹ = Real.exp (-(1 + ζ) * Real.log r) := by
    rw [← Real.rpow_neg hr_pos.le, Real.rpow_def_of_pos hr_pos, mul_comm]
  calc c * ρ ^ (t r)
      = Real.exp (Real.log c) * Real.exp ((t r : ℝ) * Real.log ρ) := by
        rw [Real.exp_log hc, hpow_eq]
    _ = Real.exp ((t r : ℝ) * Real.log ρ + Real.log c) := by
        rw [← Real.exp_add, add_comm]
    _ ≤ Real.exp (-(1 + ζ) * Real.log r) := Real.exp_le_exp.mpr hexp_arg
    _ = ((r : ℝ) ^ (1 + ζ))⁻¹ := hrpow_eq.symm

/-- Under a logarithmic inner-loop schedule `t r` and bounded iterates `(x, lam)`, the consensus
approximation error `‖distAdmmEps W t β x lam r i‖` is summable over `r : ℕ`. -/
theorem summable_norm_distAdmmEps_of_bounded {V E : Type*} [Fintype V] [DecidableEq V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W : Matrix V V ℝ} {c ρ ζ β : ℝ} (hc : 0 < c) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (hW_rate : ∀ m ≥ 1, ‖W ^ m - Matrix.completeConsensus V‖ ≤ c * ρ ^ m)
    (hζ : 0 < ζ) {t : ℕ → ℕ} (ht : IsLogConsensusSchedule c ρ ζ t)
    (hβ : 0 < β) {x lam : ℕ → V → E}
    (hbdd : ∃ M : ℝ, ∀ r : ℕ, ‖WithLp.toLp 2 (x r)‖ ≤ M ∧ ‖WithLp.toLp 2 (lam r)‖ ≤ M)
    (i : V) :
    Summable (fun r : ℕ ↦ ‖distAdmmEps W t β x lam r i‖) := by
  obtain ⟨M, hM⟩ := hbdd
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM 0).1
  have hinv_gt_one : 1 < ρ⁻¹ := one_lt_inv₀ hρ.1 |>.2 hρ.2
  have hlog_pos : 0 < Real.log ρ⁻¹ := Real.log_pos hinv_gt_one
  have hcoeff_pos : 0 < (1 + ζ) / Real.log ρ⁻¹ := div_pos (by linarith) hlog_pos
  have ht_ge_one : ∃ R₀ : ℕ, 1 ≤ R₀ ∧ ∀ r ≥ R₀, 1 ≤ t r := by
    let target : ℝ := (1 - Real.log c / Real.log ρ⁻¹) / ((1 + ζ) / Real.log ρ⁻¹)
    obtain ⟨R₀, hR₀⟩ := exists_nat_gt (Real.exp target)
    refine ⟨max R₀ 1, le_max_right R₀ 1, fun r hr ↦ ?_⟩
    have hr1 : 1 ≤ r := (le_max_right R₀ 1).trans hr
    have hrR0 : Real.exp target < r := hR₀.trans_le (by exact_mod_cast (le_max_left R₀ 1).trans hr)
    have hlog_r : target < Real.log r := by
      rw [← Real.log_exp target]
      exact Real.log_lt_log (Real.exp_pos target) hrR0
    have hmul : 1 - Real.log c / Real.log ρ⁻¹ < ((1 + ζ) / Real.log ρ⁻¹) * Real.log r := by
      have h := mul_lt_mul_of_pos_left hlog_r hcoeff_pos
      dsimp only [target] at h
      rwa [mul_div_cancel₀ _ hcoeff_pos.ne'] at h
    have ht_real : (1 : ℝ) ≤ (t r : ℝ) := by linarith [ht r hr1]
    exact_mod_cast ht_real
  obtain ⟨R₀, hR₀_pos, ht_one⟩ := ht_ge_one
  have hp_sum : Summable (fun r : ℕ ↦ ((1 + β⁻¹) * M) * (((r + R₀ : ℕ) : ℝ) ^ (1 + ζ))⁻¹) := by
    have hbase : Summable (fun r : ℕ ↦ ((r : ℝ) ^ (1 + ζ))⁻¹) :=
      Real.summable_nat_rpow_inv.2 (by linarith)
    exact ((summable_nat_add_iff R₀).2 hbase).mul_left ((1 + β⁻¹) * M)
  rw [← summable_nat_add_iff R₀]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦ ?_) hp_sum
  have hr1 : 1 ≤ r + R₀ := hR₀_pos.trans (Nat.le_add_left R₀ r)
  have htr : 1 ≤ t (r + R₀) := ht_one (r + R₀) (Nat.le_add_left R₀ r)
  have hx_err : ‖consensusRun W (t (r + R₀)) (x (r + R₀)) i - nodeAvg (x (r + R₀))‖ ≤
      (c * ρ ^ (t (r + R₀))) * M := by
    refine (consensusRun_sub_nodeAvg_norm_le_opNorm W (t (r + R₀)) (x (r + R₀)) i).trans ?_
    exact mul_le_mul (hW_rate _ htr) (hM (r + R₀)).1 (norm_nonneg _)
      (mul_nonneg hc.le (pow_nonneg hρ.1.le _))
  have hlam_err : ‖consensusRun W (t (r + R₀)) (lam (r + R₀)) i - nodeAvg (lam (r + R₀))‖ ≤
      (c * ρ ^ (t (r + R₀))) * M := by
    refine (consensusRun_sub_nodeAvg_norm_le_opNorm W (t (r + R₀)) (lam (r + R₀)) i).trans ?_
    exact mul_le_mul (hW_rate _ htr) (hM (r + R₀)).2 (norm_nonneg _)
      (mul_nonneg hc.le (pow_nonneg hρ.1.le _))
  have heps : ‖distAdmmEps W t β x lam (r + R₀) i‖ ≤
      ((1 + β⁻¹) * M) * (c * ρ ^ (t (r + R₀))) := by
    rw [distAdmmEps_eq_add]
    calc ‖(consensusRun W (t (r + R₀)) (x (r + R₀)) i - nodeAvg (x (r + R₀))) +
            β⁻¹ • (consensusRun W (t (r + R₀)) (lam (r + R₀)) i - nodeAvg (lam (r + R₀)))‖
        ≤ ‖consensusRun W (t (r + R₀)) (x (r + R₀)) i - nodeAvg (x (r + R₀))‖ +
            ‖β⁻¹ • (consensusRun W (t (r + R₀)) (lam (r + R₀)) i - nodeAvg (lam (r + R₀)))‖ :=
          norm_add_le _ _
      _ = ‖consensusRun W (t (r + R₀)) (x (r + R₀)) i - nodeAvg (x (r + R₀))‖ +
            β⁻¹ * ‖consensusRun W (t (r + R₀)) (lam (r + R₀)) i - nodeAvg (lam (r + R₀))‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hβ.le)]
      _ ≤ (c * ρ ^ (t (r + R₀))) * M + β⁻¹ * ((c * ρ ^ (t (r + R₀))) * M) :=
          add_le_add hx_err (mul_le_mul_of_nonneg_left hlam_err (inv_nonneg.2 hβ.le))
      _ = ((1 + β⁻¹) * M) * (c * ρ ^ (t (r + R₀))) := by ring
  exact heps.trans (mul_le_mul_of_nonneg_left
    (pow_le_inv_rpow_of_log_schedule hc hρ ht hr1) (by positivity))

/-- Under a logarithmic inner-loop schedule `t r` and bounded iterates `(x, lam)`, the consensus
approximation error `‖distAdmmEps W t β x lam r i‖` converges to `0`. -/
theorem tendsto_norm_distAdmmEps_zero_of_bounded {V E : Type*} [Fintype V] [DecidableEq V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W : Matrix V V ℝ} {c ρ ζ β : ℝ} (hc : 0 < c) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (hW_rate : ∀ m ≥ 1, ‖W ^ m - Matrix.completeConsensus V‖ ≤ c * ρ ^ m)
    (hζ : 0 < ζ) {t : ℕ → ℕ} (ht : IsLogConsensusSchedule c ρ ζ t)
    (hβ : 0 < β) {x lam : ℕ → V → E}
    (hbdd : ∃ M : ℝ, ∀ r : ℕ, ‖WithLp.toLp 2 (x r)‖ ≤ M ∧ ‖WithLp.toLp 2 (lam r)‖ ≤ M)
    (i : V) :
    Tendsto (fun r : ℕ ↦ ‖distAdmmEps W t β x lam r i‖) atTop (𝓝 0) :=
  (summable_norm_distAdmmEps_of_bounded hc hρ hW_rate hζ ht hβ hbdd i).tendsto_atTop_zero

/-- Cumulative inner-loop communication complexity bound: if `t r ≤ A * log r + B` for all
`r ≥ 1` with `0 ≤ A` and `0 ≤ B`, then the cumulative number of inner consensus iterations over
steps `1, ..., T` (`T ≥ 2`) is bounded by `(A + B / log 2) * (T * log T)`. -/
theorem sum_log_schedule_le {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) {t : ℕ → ℕ}
    (ht : ∀ r : ℕ, 1 ≤ r → (t r : ℝ) ≤ A * Real.log r + B) :
    ∀ T : ℕ, 2 ≤ T →
      (∑ r ∈ Finset.Icc 1 T, (t r : ℝ)) ≤ (A + B / Real.log 2) * ((T : ℝ) * Real.log T) := by
  intro T hT
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2T : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hlog2_le : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) h2T
  have hterm : ∀ r ∈ Finset.Icc 1 T,
      (t r : ℝ) ≤ (A + B / Real.log 2) * Real.log T := fun r hr ↦ by
    rw [Finset.mem_Icc] at hr
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.2 hr.1
    have hrT : (r : ℝ) ≤ T := by exact_mod_cast hr.2
    have hlog_le : Real.log r ≤ Real.log T := Real.log_le_log hr_pos hrT
    have hA_le : A * Real.log r ≤ A * Real.log T := mul_le_mul_of_nonneg_left hlog_le hA
    have hB_le : B ≤ (B / Real.log 2) * Real.log T := by
      have h1 : 1 ≤ Real.log T / Real.log 2 := (one_le_div hlog2_pos).2 hlog2_le
      calc B = B * 1 := (mul_one B).symm
        _ ≤ B * (Real.log T / Real.log 2) := mul_le_mul_of_nonneg_left h1 hB
        _ = (B / Real.log 2) * Real.log T := by ring
    exact (ht r hr.1).trans (by linarith)
  calc ∑ r ∈ Finset.Icc 1 T, (t r : ℝ)
      ≤ ∑ _r ∈ Finset.Icc 1 T, (A + B / Real.log 2) * Real.log T := Finset.sum_le_sum hterm
    _ = (T : ℝ) * ((A + B / Real.log 2) * Real.log T) := by
        simp [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    _ = (A + B / Real.log 2) * ((T : ℝ) * Real.log T) := by ring

/-- Explicit ceiling logarithmic consensus schedule achieving `IsLogConsensusSchedule c ρ ζ`,
the polynomial consensus-decay bound `c * ρ ^ (t r) ≤ ((r : ℝ) ^ (1 + ζ))⁻¹`, and an
`O(T log T)` cumulative inner-loop iteration bound over `T ≥ 2` outer steps. -/
theorem exists_comm_bound_of_log_schedule {c ρ ζ : ℝ} (hc : 0 < c)
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hζ : 0 < ζ) :
    ∃ t : ℕ → ℕ, IsLogConsensusSchedule c ρ ζ t ∧
      (∀ r : ℕ, 1 ≤ r → c * ρ ^ (t r) ≤ ((r : ℝ) ^ (1 + ζ))⁻¹) ∧
      ∃ C > (0 : ℝ), ∀ T : ℕ, 2 ≤ T →
        (∑ r ∈ Finset.Icc 1 T, (t r : ℝ)) ≤ C * ((T : ℝ) * Real.log T) := by
  let A : ℝ := (1 + ζ) / Real.log ρ⁻¹
  let B : ℝ := max (Real.log c / Real.log ρ⁻¹) 0 + 2
  let t : ℕ → ℕ := fun r ↦ Nat.ceil (A * Real.log r + Real.log c / Real.log ρ⁻¹) + 1
  have hinv_gt_one : 1 < ρ⁻¹ := one_lt_inv₀ hρ.1 |>.2 hρ.2
  have hlog_pos : 0 < Real.log ρ⁻¹ := Real.log_pos hinv_gt_one
  have hA_pos : 0 < A := div_pos (by linarith) hlog_pos
  have hB_pos : 0 < B := by positivity
  have ht_sched : IsLogConsensusSchedule c ρ ζ t := fun r _ ↦ by
    dsimp only [t, A]
    exact (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
  refine ⟨t, ht_sched, fun r hr ↦ pow_le_inv_rpow_of_log_schedule hc hρ ht_sched hr,
    A + B / Real.log 2, by positivity, ?_⟩
  refine sum_log_schedule_le hA_pos.le hB_pos.le (fun r hr ↦ ?_)
  have hlog_r_nn : 0 ≤ Real.log r := Real.log_nonneg (by exact_mod_cast hr)
  have harg_nn : 0 ≤ A * Real.log r + B - 1 := by
    have hsub : 0 ≤ B - 1 := by
      dsimp only [B]
      linarith [le_max_right (Real.log c / Real.log ρ⁻¹) 0]
    nlinarith
  have hceil_lt : (Nat.ceil (A * Real.log r + Real.log c / Real.log ρ⁻¹) : ℝ) <
      A * Real.log r + max (Real.log c / Real.log ρ⁻¹) 0 + 1 := by
    rcases le_or_gt (A * Real.log r + Real.log c / Real.log ρ⁻¹) 0 with hle | hlt
    · rw [Nat.ceil_eq_zero.mpr hle, Nat.cast_zero]
      have hmx : 0 ≤ max (Real.log c / Real.log ρ⁻¹) 0 := le_max_right _ _
      nlinarith
    · exact (Nat.ceil_lt_add_one hlt.le).trans_le (by
        linarith [le_max_left (Real.log c / Real.log ρ⁻¹) 0])
  have ht_cast :
      (t r : ℝ) = (Nat.ceil (A * Real.log r + Real.log c / Real.log ρ⁻¹) : ℝ) + 1 := by
    simp [t]
  dsimp only [B]
  linarith

end LogScheduleSummability

/-! ### 5. KKT Stationarity Conditions and Dual Residual Bound -/

section KKTConditions

/-- First-order Karush–Kuhn–Tucker stationarity condition for the consensus optimization problem:
stationarity of each smooth component with dual multiplier, sum-of-multipliers inclusion in the
limiting subdifferential of `g`, and primal-auxiliary consensus across all nodes. -/
def IsKKTPoint {V E : Type*} [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (fᵢ : V → E → ℝ) (g : E → EReal)
    (xStar lamStar x0Star : V → E) : Prop :=
  (∀ i : V, gradient (fᵢ i) (xStar i) + lamStar i = 0) ∧
    (∃ s0Star : V → E,
      (∀ i : V, s0Star i ∈ VariationalAnalysis.innerLimitingSubdiff g (x0Star i)) ∧
      (∀ i : V, s0Star i - ∑ j : V, lamStar j = 0)) ∧
    (∀ i j : V, x0Star i = xStar i ∧ xStar i = xStar j)

/-- Definitional unfolding of `IsKKTPoint`. -/
theorem isKKTPoint_def {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (fᵢ : V → E → ℝ) (g : E → EReal)
    (xStar lamStar x0Star : V → E) :
    IsKKTPoint fᵢ g xStar lamStar x0Star =
      ((∀ i : V, gradient (fᵢ i) (xStar i) + lamStar i = 0) ∧
        (∃ s0Star : V → E,
          (∀ i : V, s0Star i ∈ VariationalAnalysis.innerLimitingSubdiff g (x0Star i)) ∧
          (∀ i : V, s0Star i - ∑ j : V, lamStar j = 0)) ∧
        (∀ i j : V, x0Star i = xStar i ∧ xStar i = xStar j)) := rfl

/-- Logical equivalence characterizing `IsKKTPoint`. -/
@[simp, grind =]
theorem isKKTPoint_iff {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {fᵢ : V → E → ℝ} {g : E → EReal}
    {xStar lamStar x0Star : V → E} :
    IsKKTPoint fᵢ g xStar lamStar x0Star ↔
      (∀ i : V, gradient (fᵢ i) (xStar i) + lamStar i = 0) ∧
        (∃ s0Star : V → E,
          (∀ i : V, s0Star i ∈ VariationalAnalysis.innerLimitingSubdiff g (x0Star i)) ∧
          (∀ i : V, s0Star i - ∑ j : V, lamStar j = 0)) ∧
        (∀ i j : V, x0Star i = xStar i ∧ xStar i = xStar j) := Iff.rfl

/-- Equivalent characterization of `IsKKTPoint` replacing the witness `s0Star` by direct
membership `∑ j, lamStar j ∈ innerLimitingSubdiff g (x0Star i)`. -/
theorem isKKTPoint_iff_sum_dual_mem {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {fᵢ : V → E → ℝ} {g : E → EReal}
    {xStar lamStar x0Star : V → E} :
    IsKKTPoint fᵢ g xStar lamStar x0Star ↔
      (∀ i : V, gradient (fᵢ i) (xStar i) + lamStar i = 0) ∧
      (∀ i : V, (∑ j : V, lamStar j) ∈ VariationalAnalysis.innerLimitingSubdiff g (x0Star i)) ∧
      (∀ i j : V, x0Star i = xStar i ∧ xStar i = xStar j) := by
  refine ⟨fun ⟨h1, ⟨s0, hs0_mem, hs0_eq⟩, h3⟩ ↦ ⟨h1, fun i ↦ ?_, h3⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, ⟨fun _ ↦ ∑ j : V, lamStar j, h2, fun _ ↦ sub_self _⟩, h3⟩⟩
  rw [← sub_eq_zero.mp (hs0_eq i)]
  exact hs0_mem i

/-- Distributed KKT2 stopping-criterion bound: the global dual residual
`‖s0 - ∑ j, lam (r + 1) j‖` is controlled by the local proxy residual
`‖s0 - (Fintype.card V : ℝ) • consensusRun W (t r) (lam r) i‖`, the consensus error
`‖consensusRun W (t r) (lam r) i - nodeAvg (lam r)‖`, and the primal-auxiliary discrepancy
`∑ j, β * ‖x (r + 1) j - x0 (r + 1) j‖`. -/
theorem kkt_dual_residual_bound {V E : Type*} [Fintype V] [Nonempty V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W : Matrix V V ℝ} {t : ℕ → ℕ} {fᵢ : V → E → ℝ} {g : E → EReal} {β : ℝ}
    (hβ : 0 ≤ β) {x lam x0 : ℕ → V → E}
    (htraj : IsDistributedAdmmTraj W t fᵢ g β x lam x0)
    (r : ℕ) (i : V) (s0 : E) :
    ‖s0 - ∑ j : V, lam (r + 1) j‖ ≤
      ‖s0 - (Fintype.card V : ℝ) • consensusRun W (t r) (lam r) i‖ +
      (Fintype.card V : ℝ) * ‖consensusRun W (t r) (lam r) i - nodeAvg (lam r)‖ +
      ∑ j : V, β * ‖x (r + 1) j - x0 (r + 1) j‖ := by
  have hne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcard_smul : (Fintype.card V : ℝ) • nodeAvg (lam r) = ∑ j : V, lam r j := by
    rw [nodeAvg, smul_smul, mul_inv_cancel₀ hne, one_smul]
  have hsum_dual : ∑ j : V, lam (r + 1) j =
      ∑ j : V, lam r j + ∑ j : V, β • (x (r + 1) j - x0 (r + 1) j) := by
    simp_rw [htraj.dual_update r, Finset.sum_add_distrib]
  have hdecomp : s0 - ∑ j : V, lam (r + 1) j =
      (s0 - (Fintype.card V : ℝ) • consensusRun W (t r) (lam r) i) +
      (Fintype.card V : ℝ) • (consensusRun W (t r) (lam r) i - nodeAvg (lam r)) -
      ∑ j : V, β • (x (r + 1) j - x0 (r + 1) j) := by
    rw [hsum_dual, ← hcard_smul, smul_sub]
    abel
  rw [hdecomp]
  have h1 := norm_sub_le
    ((s0 - (Fintype.card V : ℝ) • consensusRun W (t r) (lam r) i) +
      (Fintype.card V : ℝ) • (consensusRun W (t r) (lam r) i - nodeAvg (lam r)))
    (∑ j : V, β • (x (r + 1) j - x0 (r + 1) j))
  have h2 := norm_add_le
    (s0 - (Fintype.card V : ℝ) • consensusRun W (t r) (lam r) i)
    ((Fintype.card V : ℝ) • (consensusRun W (t r) (lam r) i - nodeAvg (lam r)))
  have h3 : ‖(Fintype.card V : ℝ) • (consensusRun W (t r) (lam r) i - nodeAvg (lam r))‖ =
      (Fintype.card V : ℝ) * ‖consensusRun W (t r) (lam r) i - nodeAvg (lam r)‖ := by
    rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have h4 : ‖∑ j : V, β • (x (r + 1) j - x0 (r + 1) j)‖ ≤
      ∑ j : V, β * ‖x (r + 1) j - x0 (r + 1) j‖ := by
    refine (norm_sum_le _ _).trans_eq ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg hβ]
  linarith

end KKTConditions

end Papers.arxiv_2312_03958
