module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luke S. Baker, Sachin Shivakumar, Dieter Armbruster, Rodrigo B. Platte, and Anatoly Zlotnik,
"Linear System Analysis and Optimal Control of Natural Gas Dynamics in Pipeline Networks",
arXiv:2305.06658 (v6), https://arxiv.org/abs/2305.06658. Original paper copyright
(c) 2023-2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5; see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2305_06658/README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Pipeline Network Graph Topology, Lumped-Element Discretization, and Adaptive Linearization

This module formalizes the directed pipeline network carrier, lumped-element spatial discretization
matrices, differential-algebraic equation (DAE) reduction, mass matrix invertibility analysis,
nonlinear network ODE dynamics, and adaptive Fréchet-linearized control dynamics for natural gas
transmission networks.

## Main declarations

* `GasNetwork`, `GasNetwork.underlyingGraph`, `GasNetwork.dstWithdrawal`, `GasNetwork.area`,
  `GasNetwork.incomingEdges`, `GasNetwork.outgoingEdges`, `GasNetwork.HasIncomingAtWithdrawals`,
  `GasNetwork.IsAdmissibleCompressor`, `GasNetwork.hasIncomingAtWithdrawals_of_pos_flux_balance`.
* `GasNetwork.lengthMatrix`, `GasNetwork.frictionMatrix`, `GasNetwork.areaMatrix`,
  `GasNetwork.weightedIncidence`, `GasNetwork.supplyIncidence`, `GasNetwork.withdrawalIncidence`,
  `GasNetwork.signedIncidence`, `GasNetwork.posIncidence`, `GasNetwork.negIncidence`,
  `GasNetwork.IsDiscretizedDAETrajectory`,
  `GasNetwork.isDiscretizedDAETrajectory_iff_componentwise`,
  `GasNetwork.posIncidence_transpose_area_length_posIncidence_mulVec`.
* `GasNetwork.massMatrix`, `GasNetwork.withdrawalVolume`, `GasNetwork.massMatrix_eq_diagonal`,
  `GasNetwork.exists_gasNetwork_massMatrix_diag_eq_zero`, `GasNetwork.withdrawalVolume_pos_iff`,
  `GasNetwork.posDef_massMatrix_iff`, `GasNetwork.HasIncomingAtWithdrawals.inv_massMatrix`,
  `GasNetwork.HasIncomingAtWithdrawals.posDef_inv_massMatrix`.
* `GasNetwork.norm_sumElim`, `GasNetwork.nonlinearDensityRhs`, `GasNetwork.nonlinearFluxRhs`,
  `GasNetwork.nonlinearStateRhs`, `GasNetwork.IsInertialNonlinearODESolution`,
  `GasNetwork.IsFrictionDominatedNonlinearODESolution`, `GasNetwork.nominalAlpha`,
  `GasNetwork.nominalBeta`, `GasNetwork.stateMatrix`, `GasNetwork.nominalOffset`,
  `GasNetwork.friction_nominal_cancel`, `GasNetwork.linearStateRhs`,
  `GasNetwork.IsInertialLinearODESolution`, `GasNetwork.nonlinearStateFDeriv`,
  `GasNetwork.hasFDerivAt_nonlinearStateRhs`, `GasNetwork.hasFDerivAt_nonlinearStateRhs_sumElim`.

## Source correspondence

* `sec:network`, `eq:boundary_conditions` (`eq:bc1`, `eq:bc2`, `eq:bc`): `GasNetwork`,
  `GasNetwork.IsAdmissibleCompressor`, `GasNetwork.incomingEdges`, `GasNetwork.outgoingEdges`.
* `sec:discretization`, `eq:dis_net`, `eq:xi`, `eq:Dis_net` (`eq:dDis1`, `eq:dDis2`, `eq:dDis3`),
  Proposition 1, and `eq:ode_system` (`eq:ode_system1`, `eq:ode_system2`): incidence matrices,
  `GasNetwork.IsDiscretizedDAETrajectory`, `GasNetwork.massMatrix`,
  `GasNetwork.massMatrix_eq_diagonal`, `GasNetwork.posDef_massMatrix_iff`,
  `GasNetwork.nonlinearStateRhs`.
* `sec:linear_ti`, `eq:alpha-beta-bar`, `eq:linsys`, `eq:state_matrix_A`, `eq:F`:
  `GasNetwork.nominalAlpha`, `GasNetwork.nominalBeta`, `GasNetwork.stateMatrix`,
  `GasNetwork.nominalOffset`, `GasNetwork.linearStateRhs`,
  `GasNetwork.hasFDerivAt_nonlinearStateRhs`.

## Formalization notes

* In `sec:discretization`, Proposition 1 states unconditionally for any connected loopless network
  satisfying the orientation conventions of `sec:network` that the diagonal entries
  $\Lambda_{(j - V_s),(j - V_s)} = \sum_{k \in {}_{\mapsto} j} \chi_k \ell_k$ of
  $\Lambda = Q_\ell^T X L Q_\ell$ are strictly positive. Under connectedness, looplessness, and
  supply-outgoing orientation alone, a withdrawal node may have only outgoing pipes to other
  withdrawal nodes (`GasNetwork.exists_gasNetwork_massMatrix_diag_eq_zero`). The diagonal formula
  `GasNetwork.massMatrix_eq_diagonal` holds unconditionally, and `GasNetwork.posDef_massMatrix_iff`
  shows $\Lambda \succ 0 \iff \text{every withdrawal node has an incoming pipe}$ (which follows
  automatically from positive inlet fluxes balancing nonnegative withdrawals via
  `GasNetwork.hasIncomingAtWithdrawals_of_pos_flux_balance`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2305_06658

/-- A directed natural gas pipeline network with supply node type `Vs`, withdrawal node type `Vw`,
and directed pipeline segment type `E`. -/
@[ext]
structure GasNetwork (Vs Vw E : Type*) where
  /-- Source node of each directed pipeline segment. -/
  src : E → Vs ⊕ Vw
  /-- Destination node of each directed pipeline segment. -/
  dst : E → Vs ⊕ Vw
  /-- Subset of pipeline edges equipped with an inlet compressor station. -/
  compressors : Set E
  /-- Axial length $\ell_k$ of each pipeline segment $k$. -/
  length : E → ℝ
  /-- Internal diameter $D_k$ of each pipeline segment $k$. -/
  diameter : E → ℝ
  /-- Darcy-Weisbach friction factor $\lambda_k$ of each pipeline segment $k$. -/
  friction : E → ℝ
  /-- Constant isothermal sound speed $\sigma$ of the gas across the network. -/
  soundSpeed : ℝ
  /-- Every pipeline segment connects two distinct nodes (no self-loops). -/
  loopless : ∀ k : E, src k ≠ dst k
  /-- Edges incident to supply nodes are directed away from them, so no edge enters `Vs`. -/
  supply_outgoing : ∀ (k : E) (i : Vs), dst k ≠ Sum.inl i
  /-- The underlying undirected graph of the pipeline network is connected. -/
  connected : (SimpleGraph.fromRel fun u v ↦ ∃ k : E, src k = u ∧ dst k = v).Connected
  /-- Every pipeline segment has strictly positive length. -/
  length_pos : ∀ k : E, 0 < length k
  /-- Every pipeline segment has strictly positive diameter. -/
  diameter_pos : ∀ k : E, 0 < diameter k
  /-- Every pipeline segment has strictly positive friction factor. -/
  friction_pos : ∀ k : E, 0 < friction k
  /-- The isothermal sound speed is strictly positive. -/
  soundSpeed_pos : 0 < soundSpeed

namespace GasNetwork

/-! ### Part 1: Network Topology, Orientation, and Compressor Admissibility -/

section TopologyBasic
variable {Vs Vw E : Type*} (G : GasNetwork Vs Vw E)

/-- The underlying undirected simple graph of a directed gas pipeline network on `Vs ⊕ Vw`. -/
def underlyingGraph : SimpleGraph (Vs ⊕ Vw) :=
  SimpleGraph.fromRel fun u v ↦ ∃ k : E, G.src k = u ∧ G.dst k = v

lemma underlyingGraph_def :
    G.underlyingGraph = SimpleGraph.fromRel fun u v ↦ ∃ k : E, G.src k = u ∧ G.dst k = v := rfl

@[simp, grind =] lemma underlyingGraph_adj {u v : Vs ⊕ Vw} :
    G.underlyingGraph.Adj u v ↔
      (∃ k : E, G.src k = u ∧ G.dst k = v) ∨ (∃ k : E, G.src k = v ∧ G.dst k = u) := by
  rw [underlyingGraph, SimpleGraph.fromRel_adj]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rintro rfl
  rcases h with ⟨k, hsrc, hdst⟩ | ⟨k, hsrc, hdst⟩ <;> exact G.loopless k (hsrc.trans hdst.symm)

/-- The underlying undirected simple graph of a gas pipeline network is connected. -/
theorem connected_underlyingGraph : G.underlyingGraph.Connected := G.connected

/-- Deterministic extraction of the destination withdrawal node of pipe `k`. -/
def dstWithdrawal (k : E) : Vw :=
  match h : G.dst k with
  | Sum.inl i => False.elim (G.supply_outgoing k i h)
  | Sum.inr j => j

lemma dstWithdrawal_def (k : E) :
    G.dstWithdrawal k = match h : G.dst k with
      | Sum.inl i => False.elim (G.supply_outgoing k i h)
      | Sum.inr j => j := rfl

@[simp, grind =] lemma dst_eq_inr_dstWithdrawal (k : E) :
    G.dst k = Sum.inr (G.dstWithdrawal k) := by
  unfold dstWithdrawal; split <;> rename_i h
  · exact False.elim (G.supply_outgoing k _ h)
  · exact h

lemma dstWithdrawal_eq_iff {k : E} {j : Vw} : G.dstWithdrawal k = j ↔ G.dst k = Sum.inr j := by
  rw [G.dst_eq_inr_dstWithdrawal k, Sum.inr.injEq]

/-- Because `G` has no self-loops, the source of pipe `k` never equals its destination node. -/
theorem src_ne_inr_dstWithdrawal (k : E) : G.src k ≠ Sum.inr (G.dstWithdrawal k) := by
  rw [← G.dst_eq_inr_dstWithdrawal k]; exact G.loopless k

/-- Cross-sectional area $\chi_k = \pi D_k^2 / 4$ of pipeline segment $k$. -/
noncomputable def area (k : E) : ℝ := Real.pi * (G.diameter k) ^ 2 / 4

lemma area_def (k : E) : G.area k = Real.pi * (G.diameter k) ^ 2 / 4 := rfl

/-- Every pipeline segment has strictly positive cross-sectional area. -/
theorem area_pos (k : E) : 0 < G.area k := by rw [area_def]; have := G.diameter_pos k; positivity

lemma length_ne_zero (k : E) : G.length k ≠ 0 := (G.length_pos k).ne'
lemma diameter_ne_zero (k : E) : G.diameter k ≠ 0 := (G.diameter_pos k).ne'

/-- Regularity condition stating that every withdrawal node in `Vw` has an incoming pipe. -/
def HasIncomingAtWithdrawals : Prop := ∀ j : Vw, ∃ k : E, G.dst k = Sum.inr j

lemma hasIncomingAtWithdrawals_def :
    G.HasIncomingAtWithdrawals = ∀ j : Vw, ∃ k : E, G.dst k = Sum.inr j := rfl

@[simp, grind =] lemma hasIncomingAtWithdrawals_iff :
    G.HasIncomingAtWithdrawals ↔ ∀ j : Vw, ∃ k : E, G.dst k = Sum.inr j := Iff.rfl

/-- `HasIncomingAtWithdrawals` is equivalent to surjectivity of `dstWithdrawal`. -/
theorem hasIncomingAtWithdrawals_iff_dstWithdrawal :
    G.HasIncomingAtWithdrawals ↔ ∀ j : Vw, ∃ k : E, G.dstWithdrawal k = j := by simp

/-- Admissibility of a compressor boost profile $\mu : E \to \mathbb{R}$: $\mu_k \ge 1$ on
$k \in \mathcal{C}$ and $\mu_k = 1$ on $k \notin \mathcal{C}$. -/
def IsAdmissibleCompressor (μ : E → ℝ) : Prop :=
  (∀ k ∈ G.compressors, 1 ≤ μ k) ∧ (∀ k ∉ G.compressors, μ k = 1)

lemma isAdmissibleCompressor_def (μ : E → ℝ) :
    G.IsAdmissibleCompressor μ =
      ((∀ k ∈ G.compressors, 1 ≤ μ k) ∧ (∀ k ∉ G.compressors, μ k = 1)) := rfl

@[simp, grind =] lemma isAdmissibleCompressor_iff (μ : E → ℝ) :
    G.IsAdmissibleCompressor μ ↔
      (∀ k ∈ G.compressors, 1 ≤ μ k) ∧ (∀ k ∉ G.compressors, μ k = 1) := Iff.rfl

/-- Bypassing all compressors ($\mu_k = 1$ for all $k$) yields an admissible compressor profile. -/
theorem isAdmissibleCompressor_one : G.IsAdmissibleCompressor (fun _ ↦ 1) :=
  ⟨fun _ _ ↦ le_rfl, fun _ _ ↦ rfl⟩

end TopologyBasic

/-- Any gas network with nonempty supply and withdrawal node sets has at least one pipe edge. -/
theorem nonempty_edges {Vs Vw E : Type*} [Nonempty Vs] [Nonempty Vw]
    (G : GasNetwork Vs Vw E) : Nonempty E := by
  obtain ⟨i₀⟩ := ‹Nonempty Vs›; obtain ⟨j₀⟩ := ‹Nonempty Vw›
  obtain ⟨p⟩ := G.connected_underlyingGraph (Sum.inl i₀) (Sum.inr j₀)
  cases p with
  | cons hadj _ =>
    rw [underlyingGraph_adj] at hadj
    rcases hadj with ⟨k, -, -⟩ | ⟨k, -, -⟩ <;> exact ⟨k⟩

/-- Every edge ratio of an admissible compressor profile is at least `1`. -/
theorem one_le_of_isAdmissibleCompressor {Vs Vw E : Type*} {G : GasNetwork Vs Vw E} {μ : E → ℝ}
    (hμ : G.IsAdmissibleCompressor μ) (k : E) : 1 ≤ μ k := by
  by_cases hk : k ∈ G.compressors; exacts [hμ.1 k hk, (hμ.2 k hk).ge]

/-- Every edge ratio of an admissible compressor profile is strictly positive. -/
theorem pos_of_isAdmissibleCompressor {Vs Vw E : Type*} {G : GasNetwork Vs Vw E} {μ : E → ℝ}
    (hμ : G.IsAdmissibleCompressor μ) (k : E) : 0 < μ k :=
  lt_of_lt_of_le zero_lt_one (G.one_le_of_isAdmissibleCompressor hμ k)

section TopologyFinite
variable {Vs Vw E : Type*} [Fintype E] [DecidableEq (Vs ⊕ Vw)] (G : GasNetwork Vs Vw E)

/-- Finite set of pipeline edges entering node `v` (${}_{\mapsto} v$). -/
def incomingEdges (v : Vs ⊕ Vw) : Finset E := Finset.univ.filter fun k ↦ G.dst k = v

/-- Finite set of pipeline edges leaving node `v` ($v_{\mapsto}$). -/
def outgoingEdges (v : Vs ⊕ Vw) : Finset E := Finset.univ.filter fun k ↦ G.src k = v

lemma incomingEdges_def (v : Vs ⊕ Vw) :
    G.incomingEdges v = Finset.univ.filter fun k ↦ G.dst k = v := rfl
lemma outgoingEdges_def (v : Vs ⊕ Vw) :
    G.outgoingEdges v = Finset.univ.filter fun k ↦ G.src k = v := rfl

@[simp, grind =] lemma mem_incomingEdges_iff {v : Vs ⊕ Vw} {k : E} :
    k ∈ G.incomingEdges v ↔ G.dst k = v := by simp [incomingEdges]

@[simp, grind =] lemma mem_outgoingEdges_iff {v : Vs ⊕ Vw} {k : E} :
    k ∈ G.outgoingEdges v ↔ G.src k = v := by simp [outgoingEdges]

@[simp, grind =] lemma incomingEdges_inl_eq_empty (i : Vs) :
    G.incomingEdges (Sum.inl i) = ∅ := by ext k; simp

/-- On a finite edge set, `HasIncomingAtWithdrawals` holds iff every withdrawal node has a nonempty
incoming edge set. -/
theorem hasIncomingAtWithdrawals_iff_incomingEdges_nonempty :
    G.HasIncomingAtWithdrawals ↔ ∀ j : Vw, (G.incomingEdges (Sum.inr j)).Nonempty := by
  simp [Finset.Nonempty]

end TopologyFinite

/-- If a connected gas network with at least one supply node admits strictly positive pipe inlet
mass fluxes $\varphi_{0,k} > 0$ and outlet fluxes $\varphi_{\ell,k}$ balancing nonnegative nodal
withdrawals $w_j \ge 0$, then every withdrawal node must have at least one incoming pipe. -/
theorem hasIncomingAtWithdrawals_of_pos_flux_balance {Vs Vw E : Type*} [Fintype E]
    [DecidableEq (Vs ⊕ Vw)] [Nonempty Vs] (G : GasNetwork Vs Vw E) {φ₀ φℓ : E → ℝ} {w : Vw → ℝ}
    (hφ₀ : ∀ k : E, 0 < φ₀ k) (hw : ∀ j : Vw, 0 ≤ w j)
    (hbal : ∀ j : Vw, w j = (∑ k ∈ G.incomingEdges (Sum.inr j), G.area k * φℓ k) -
      ∑ k ∈ G.outgoingEdges (Sum.inr j), G.area k * φ₀ k) :
    G.HasIncomingAtWithdrawals := by
  rw [G.hasIncomingAtWithdrawals_iff_incomingEdges_nonempty]; intro j; by_contra hEmpty
  rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
  have hsum_le : ∑ k ∈ G.outgoingEdges (Sum.inr j), G.area k * φ₀ k ≤ 0 := by
    have hbj := hbal j; rw [hEmpty, Finset.sum_empty, zero_sub] at hbj; linarith [hw j]
  have houtEmpty : G.outgoingEdges (Sum.inr j) = ∅ := by
    by_contra houtNe
    exact not_lt_of_ge hsum_le (Finset.sum_pos (fun k _ ↦ mul_pos (G.area_pos k) (hφ₀ k))
      (Finset.nonempty_iff_ne_empty.mpr houtNe))
  obtain ⟨i₀⟩ := ‹Nonempty Vs›
  obtain ⟨p⟩ := G.connected_underlyingGraph (Sum.inr j) (Sum.inl i₀)
  cases p with
  | cons hadj _ =>
    rw [underlyingGraph_adj] at hadj
    rcases hadj with ⟨k, hsrc, _⟩ | ⟨k, _, hdst⟩
    · exact Finset.notMem_empty k (houtEmpty ▸ G.mem_outgoingEdges_iff.mpr hsrc)
    · exact Finset.notMem_empty k (hEmpty ▸ G.mem_incomingEdges_iff.mpr hdst)

/-! ### Part 2: Lumped-Element Discretization Matrices and DAE Reduction -/

section DiagonalMatrices
variable {Vs Vw E : Type*} [DecidableEq E] (G : GasNetwork Vs Vw E)

/-- Diagonal $E \times E$ pipe length matrix $L = \mathrm{diag}(\ell_k)$. -/
def lengthMatrix : Matrix E E ℝ := Matrix.diagonal G.length
lemma lengthMatrix_def : G.lengthMatrix = Matrix.diagonal G.length := rfl
@[simp, grind =] lemma lengthMatrix_apply_self (k : E) : G.lengthMatrix k k = G.length k :=
  Matrix.diagonal_apply_eq G.length k
lemma lengthMatrix_apply (k₁ k₂ : E) :
    G.lengthMatrix k₁ k₂ = if k₁ = k₂ then G.length k₁ else 0 :=
  Matrix.diagonal_apply G.length k₁ k₂

/-- The diagonal pipe length matrix $L$ is positive definite. -/
theorem posDef_lengthMatrix : G.lengthMatrix.PosDef := Matrix.posDef_diagonal_iff.mpr G.length_pos

/-- Diagonal $E \times E$ friction matrix $K = \mathrm{diag}(\lambda_k / (2 D_k))$. -/
noncomputable def frictionMatrix : Matrix E E ℝ :=
  Matrix.diagonal fun k ↦ G.friction k / (2 * G.diameter k)
lemma frictionMatrix_def :
    G.frictionMatrix = Matrix.diagonal fun k ↦ G.friction k / (2 * G.diameter k) := rfl
@[simp, grind =] lemma frictionMatrix_apply_self (k : E) :
    G.frictionMatrix k k = G.friction k / (2 * G.diameter k) := Matrix.diagonal_apply_eq _ k
lemma frictionMatrix_apply (k₁ k₂ : E) :
    G.frictionMatrix k₁ k₂ = if k₁ = k₂ then G.friction k₁ / (2 * G.diameter k₁) else 0 :=
  Matrix.diagonal_apply _ k₁ k₂

/-- The diagonal pipe friction matrix $K$ is positive definite. -/
theorem posDef_frictionMatrix : G.frictionMatrix.PosDef :=
  Matrix.posDef_diagonal_iff.mpr fun k ↦
    div_pos (G.friction_pos k) (mul_pos zero_lt_two (G.diameter_pos k))

/-- Diagonal $E \times E$ cross-sectional area matrix $X = \mathrm{diag}(\chi_k)$. -/
noncomputable def areaMatrix : Matrix E E ℝ := Matrix.diagonal G.area
lemma areaMatrix_def : G.areaMatrix = Matrix.diagonal G.area := rfl
@[simp, grind =] lemma areaMatrix_apply_self (k : E) : G.areaMatrix k k = G.area k :=
  Matrix.diagonal_apply_eq G.area k
lemma areaMatrix_apply (k₁ k₂ : E) :
    G.areaMatrix k₁ k₂ = if k₁ = k₂ then G.area k₁ else 0 := Matrix.diagonal_apply G.area k₁ k₂

/-- The diagonal pipe cross-sectional area matrix $X$ is positive definite. -/
theorem posDef_areaMatrix : G.areaMatrix.PosDef := Matrix.posDef_diagonal_iff.mpr G.area_pos

end DiagonalMatrices

/-- The diagonal pipe length matrix $L$ is invertible. -/
theorem isUnit_lengthMatrix {Vs Vw E : Type*} [Fintype E] [DecidableEq E]
    (G : GasNetwork Vs Vw E) : IsUnit G.lengthMatrix := G.posDef_lengthMatrix.isUnit

/-- The inverse of $L$ is the diagonal matrix of reciprocal pipe lengths $\ell_k^{-1}$. -/
theorem inv_lengthMatrix {Vs Vw E : Type*} [Fintype E] [DecidableEq E]
    (G : GasNetwork Vs Vw E) : G.lengthMatrix⁻¹ = Matrix.diagonal fun k ↦ (G.length k)⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_; rw [lengthMatrix_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one (n := E) (α := ℝ) with k; exact mul_inv_cancel₀ (G.length_ne_zero k)

section IncidenceMatrices
variable {Vs Vw E : Type*}

/-- Compressor-weighted edge-node incidence matrix $\Xi(\mu)$ of size $E \times (V_s \oplus V_w)$,
with $\Xi_{k, v} = -\mu_k$ if $k$ leaves $v$, $1$ if $k$ enters $v$, and $0$ otherwise. -/
noncomputable def weightedIncidence (G : GasNetwork Vs Vw E) (μ : E → ℝ) :
    Matrix E (Vs ⊕ Vw) ℝ := by
  classical exact Matrix.of fun k v ↦ if G.src k = v then -μ k else if G.dst k = v then 1 else 0

lemma weightedIncidence_def [DecidableEq (Vs ⊕ Vw)] (G : GasNetwork Vs Vw E) (μ : E → ℝ) :
    G.weightedIncidence μ =
      Matrix.of fun k v ↦ if G.src k = v then -μ k else if G.dst k = v then 1 else 0 := by
  ext k v; unfold weightedIncidence; simp only [Matrix.of_apply]; split_ifs <;> rfl

@[simp] lemma weightedIncidence_apply [DecidableEq (Vs ⊕ Vw)] (G : GasNetwork Vs Vw E)
    (μ : E → ℝ) (k : E) (v : Vs ⊕ Vw) :
    G.weightedIncidence μ k v = if G.src k = v then -μ k else if G.dst k = v then 1 else 0 := by
  rw [G.weightedIncidence_def μ, Matrix.of_apply]

/-- At the source node of edge `k`, the weighted incidence entry equals `-μ k`. -/
theorem weightedIncidence_apply_src (G : GasNetwork Vs Vw E) (μ : E → ℝ) (k : E) :
    G.weightedIncidence μ k (G.src k) = -μ k := by classical simp

/-- At the destination node of edge `k`, the weighted incidence entry equals `1`. -/
theorem weightedIncidence_apply_dst (G : GasNetwork Vs Vw E) (μ : E → ℝ) (k : E) :
    G.weightedIncidence μ k (G.dst k) = 1 := by
  classical rw [G.weightedIncidence_apply, ite_eq_right (G.loopless k), ite_eq_left rfl]

lemma weightedIncidence_apply_inr_dstWithdrawal (G : GasNetwork Vs Vw E) (μ : E → ℝ) (k : E) :
    G.weightedIncidence μ k (Sum.inr (G.dstWithdrawal k)) = 1 := by
  rw [← G.dst_eq_inr_dstWithdrawal k]; exact G.weightedIncidence_apply_dst μ k

/-- Supply-column submatrix $N(\mu)$ of $\Xi(\mu)$ of size $E \times V_s$. -/
noncomputable def supplyIncidence (G : GasNetwork Vs Vw E) (μ : E → ℝ) : Matrix E Vs ℝ :=
  (G.weightedIncidence μ).submatrix id Sum.inl
lemma supplyIncidence_def (G : GasNetwork Vs Vw E) (μ : E → ℝ) :
    G.supplyIncidence μ = (G.weightedIncidence μ).submatrix id Sum.inl := rfl
@[simp] lemma supplyIncidence_apply [DecidableEq (Vs ⊕ Vw)] (G : GasNetwork Vs Vw E)
    (μ : E → ℝ) (k : E) (i : Vs) :
    G.supplyIncidence μ k i = if G.src k = Sum.inl i then -μ k else 0 := by simp [supplyIncidence]

/-- Withdrawal-column submatrix $M(\mu)$ of $\Xi(\mu)$ of size $E \times V_w$. -/
noncomputable def withdrawalIncidence (G : GasNetwork Vs Vw E) (μ : E → ℝ) : Matrix E Vw ℝ :=
  (G.weightedIncidence μ).submatrix id Sum.inr
lemma withdrawalIncidence_def (G : GasNetwork Vs Vw E) (μ : E → ℝ) :
    G.withdrawalIncidence μ = (G.weightedIncidence μ).submatrix id Sum.inr := rfl
@[simp] lemma withdrawalIncidence_apply [DecidableEq Vs] [DecidableEq Vw] (G : GasNetwork Vs Vw E)
    (μ : E → ℝ) (k : E) (j : Vw) :
    G.withdrawalIncidence μ k j =
      if G.src k = Sum.inr j then -μ k else if G.dstWithdrawal k = j then 1 else 0 := by
  simp [withdrawalIncidence]

/-- Evaluating $M(\mu)\rho + N(\mu)s$ at pipe $k$ gives
$\rho_{\mathrm{dst}(k)} - \mu_k (\bm{s} \oplus \bm{\rho})_{\mathrm{src}(k)}$. -/
theorem withdrawalIncidence_mulVec_add_supplyIncidence_mulVec_apply [Fintype Vs] [Fintype Vw]
    (G : GasNetwork Vs Vw E) (μ : E → ℝ) (ρ : Vw → ℝ) (s : Vs → ℝ) (k : E) :
    (G.withdrawalIncidence μ *ᵥ ρ + G.supplyIncidence μ *ᵥ s) k =
      ρ (G.dstWithdrawal k) - μ k * Sum.elim s ρ (G.src k) := by
  classical
  have hsum : (G.withdrawalIncidence μ *ᵥ ρ + G.supplyIncidence μ *ᵥ s) k =
      ∑ v : Vs ⊕ Vw, G.weightedIncidence μ k v * Sum.elim s ρ v := by
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, add_comm,
      supplyIncidence, withdrawalIncidence, Matrix.submatrix_apply, id_eq, Sum.elim_inl,
      Sum.elim_inr]
  rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (G.src k)),
    ← Finset.add_sum_erase _ _
      (Finset.mem_erase.mpr ⟨(G.src_ne_inr_dstWithdrawal k).symm, Finset.mem_univ _⟩)]
  have hrest : ∑ v ∈ (Finset.univ.erase (G.src k)).erase (Sum.inr (G.dstWithdrawal k)),
      G.weightedIncidence μ k v * Sum.elim s ρ v = 0 := by
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    have hv1 : v ≠ Sum.inr (G.dstWithdrawal k) := (Finset.mem_erase.mp hv).1
    have hv2 : v ≠ G.src k := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
    rw [G.weightedIncidence_apply, ite_eq_right hv2.symm, G.dst_eq_inr_dstWithdrawal,
      ite_eq_right hv1.symm, zero_mul]
  rw [hrest, add_zero, G.weightedIncidence_apply_src, G.weightedIncidence_apply_inr_dstWithdrawal]
  simp only [Sum.elim_inr]; ring

/-- Unweighted signed withdrawal incidence matrix $Q$ of size $E \times V_w$. -/
noncomputable def signedIncidence (G : GasNetwork Vs Vw E) : Matrix E Vw ℝ := by
  classical exact Matrix.of fun k j ↦
    if G.src k = Sum.inr j then -1 else if G.dst k = Sum.inr j then 1 else 0

lemma signedIncidence_def [DecidableEq (Vs ⊕ Vw)] (G : GasNetwork Vs Vw E) :
    G.signedIncidence = Matrix.of fun k j ↦
      if G.src k = Sum.inr j then -1 else if G.dst k = Sum.inr j then 1 else 0 := by
  ext k j; unfold signedIncidence; simp only [Matrix.of_apply]; split_ifs <;> rfl

@[simp] lemma signedIncidence_apply [DecidableEq Vs] [DecidableEq Vw] (G : GasNetwork Vs Vw E)
    (k : E) (j : Vw) :
    G.signedIncidence k j =
      if G.src k = Sum.inr j then -1 else if G.dstWithdrawal k = j then 1 else 0 := by
  simp [signedIncidence_def]

/-- Whenever $\mu_k > 0$ for all $k$, entrywise `Real.sign` of $M(\mu)$ yields $Q$. -/
theorem withdrawalIncidence_map_sign_eq_signedIncidence {G : GasNetwork Vs Vw E} {μ : E → ℝ}
    (hμ : ∀ k : E, 0 < μ k) :
    (G.withdrawalIncidence μ).map Real.sign = G.signedIncidence := by
  classical ext k j; simp only [Matrix.map_apply, withdrawalIncidence_apply, signedIncidence_apply]
  split_ifs
  · exact Real.sign_of_neg (neg_lt_zero.mpr (hμ k))
  · exact Real.sign_one
  · exact Real.sign_zero

/-- For any admissible compressor profile $\mu$, entrywise `Real.sign` of $M(\mu)$ equals $Q$. -/
theorem withdrawalIncidence_map_sign_of_isAdmissibleCompressor {G : GasNetwork Vs Vw E} {μ : E → ℝ}
    (hμ : G.IsAdmissibleCompressor μ) :
    (G.withdrawalIncidence μ).map Real.sign = G.signedIncidence :=
  G.withdrawalIncidence_map_sign_eq_signedIncidence (G.pos_of_isAdmissibleCompressor hμ)

/-- When all compressors are bypassed ($\mu_k = 1$), $M$ coincides with $Q$. -/
@[simp, grind =] theorem withdrawalIncidence_one_eq_signedIncidence (G : GasNetwork Vs Vw E) :
    G.withdrawalIncidence (fun _ ↦ 1) = G.signedIncidence := by classical ext k j; simp

/-- Positive part $Q_\ell = \max(Q, 0)$ of the signed withdrawal incidence matrix $Q$. -/
noncomputable def posIncidence (G : GasNetwork Vs Vw E) : Matrix E Vw ℝ :=
  G.signedIncidence.map (max · 0)

/-- Negative part $Q_0 = \min(Q, 0)$ of the signed withdrawal incidence matrix $Q$. -/
noncomputable def negIncidence (G : GasNetwork Vs Vw E) : Matrix E Vw ℝ :=
  G.signedIncidence.map (min · 0)

lemma posIncidence_def (G : GasNetwork Vs Vw E) :
    G.posIncidence = G.signedIncidence.map (max · 0) := rfl
lemma negIncidence_def (G : GasNetwork Vs Vw E) :
    G.negIncidence = G.signedIncidence.map (min · 0) := rfl

@[simp] lemma posIncidence_apply [DecidableEq Vw] (G : GasNetwork Vs Vw E) (k : E) (j : Vw) :
    G.posIncidence k j = if G.dstWithdrawal k = j then 1 else 0 := by
  classical
  simp only [posIncidence, Matrix.map_apply, signedIncidence_apply]
  by_cases hdst : G.dstWithdrawal k = j
  · subst hdst; rw [ite_eq_right (G.src_ne_inr_dstWithdrawal k), ite_eq_left rfl]; norm_num
  · rw [ite_eq_right hdst]; split_ifs <;> norm_num

@[simp] lemma negIncidence_apply [DecidableEq Vs] [DecidableEq Vw] (G : GasNetwork Vs Vw E)
    (k : E) (j : Vw) :
    G.negIncidence k j = if G.src k = Sum.inr j then -1 else 0 := by
  simp only [negIncidence, Matrix.map_apply, signedIncidence_apply]; split_ifs <;> norm_num

/-- Decomposition $Q_\ell + Q_0 = Q$ of the signed incidence matrix. -/
theorem posIncidence_add_negIncidence (G : GasNetwork Vs Vw E) :
    G.posIncidence + G.negIncidence = G.signedIncidence := by
  ext k j; simp [posIncidence, negIncidence, max_add_min]

/-- Decomposition $Q_\ell - Q_0 = |Q|$ of the entrywise absolute value of $Q$. -/
theorem posIncidence_sub_negIncidence (G : GasNetwork Vs Vw E) :
    G.posIncidence - G.negIncidence = G.signedIncidence.map abs := by
  ext k j; simp only [Matrix.sub_apply, posIncidence, negIncidence, Matrix.map_apply]
  rcases le_total 0 (G.signedIncidence k j) with hx | hx
  · rw [max_eq_left hx, min_eq_right hx, abs_of_nonneg hx, sub_zero]
  · rw [max_eq_right hx, min_eq_left hx, abs_of_nonpos hx, zero_sub]

@[simp, grind =] lemma posIncidence_mulVec_apply [Fintype Vw] (G : GasNetwork Vs Vw E)
    (ρ : Vw → ℝ) (k : E) : (G.posIncidence *ᵥ ρ) k = ρ (G.dstWithdrawal k) := by
  classical simp [Matrix.mulVec, dotProduct]

lemma posIncidence_transpose_mulVec_apply [Fintype E] [DecidableEq (Vs ⊕ Vw)]
    (G : GasNetwork Vs Vw E) (v : E → ℝ) (j : Vw) :
    (G.posIncidenceᵀ *ᵥ v) j = ∑ k ∈ G.incomingEdges (Sum.inr j), v k := by
  rw [incomingEdges_def, Finset.sum_filter, Matrix.mulVec, dotProduct]
  classical
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Matrix.transpose_apply, posIncidence_apply, G.dst_eq_inr_dstWithdrawal, Sum.inr.injEq]
  split_ifs <;> ring

lemma negIncidence_transpose_mulVec_apply [Fintype E] [DecidableEq (Vs ⊕ Vw)]
    (G : GasNetwork Vs Vw E) (v : E → ℝ) (j : Vw) :
    (G.negIncidenceᵀ *ᵥ v) j = -∑ k ∈ G.outgoingEdges (Sum.inr j), v k := by
  rw [outgoingEdges_def, Finset.sum_filter, ← Finset.sum_neg_distrib, Matrix.mulVec, dotProduct]
  classical
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Matrix.transpose_apply, negIncidence_apply]; split_ifs <;> ring

end IncidenceMatrices

section DAEReduction
variable {Vs Vw E : Type*} [Fintype Vs] [Fintype Vw] [Fintype E] [DecidableEq E]

/-- Trajectory predicate for the lumped-element differential-algebraic equation (DAE) system on `I`
with inertia parameter `δ` and strictly positive withdrawal densities. -/
def IsDiscretizedDAETrajectory (G : GasNetwork Vs Vw E) (δ : ℝ) (ρ : ℝ → Vw → ℝ)
    (φ₀ φℓ μ : ℝ → E → ℝ) (s : ℝ → Vs → ℝ) (w : ℝ → Vw → ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, (∀ j : Vw, 0 < ρ t j) ∧ ∃ (ρDot : Vw → ℝ) (φ₀Dot : E → ℝ),
    HasDerivAt ρ ρDot t ∧ (δ = 0 ∨ HasDerivAt φ₀ φ₀Dot t) ∧
    (G.lengthMatrix * G.posIncidence) *ᵥ ρDot = φ₀ t - φℓ t ∧
    G.lengthMatrix *ᵥ (δ • φ₀Dot) +
        G.soundSpeed ^ 2 • (G.withdrawalIncidence (μ t) *ᵥ ρ t + G.supplyIncidence (μ t) *ᵥ s t) =
      -(G.lengthMatrix * G.frictionMatrix) *ᵥ
        (fun k ↦ φ₀ t k * |φ₀ t k| / (G.posIncidence *ᵥ ρ t) k) ∧
    w t = (G.posIncidenceᵀ * G.areaMatrix) *ᵥ φℓ t + (G.negIncidenceᵀ * G.areaMatrix) *ᵥ φ₀ t

lemma isDiscretizedDAETrajectory_def (G : GasNetwork Vs Vw E) (δ : ℝ) (ρ : ℝ → Vw → ℝ)
    (φ₀ φℓ μ : ℝ → E → ℝ) (s : ℝ → Vs → ℝ) (w : ℝ → Vw → ℝ) (I : Set ℝ) :
    G.IsDiscretizedDAETrajectory δ ρ φ₀ φℓ μ s w I =
      ∀ t ∈ I, (∀ j : Vw, 0 < ρ t j) ∧ ∃ (ρDot : Vw → ℝ) (φ₀Dot : E → ℝ),
        HasDerivAt ρ ρDot t ∧ (δ = 0 ∨ HasDerivAt φ₀ φ₀Dot t) ∧
        (G.lengthMatrix * G.posIncidence) *ᵥ ρDot = φ₀ t - φℓ t ∧
        G.lengthMatrix *ᵥ (δ • φ₀Dot) + G.soundSpeed ^ 2 •
            (G.withdrawalIncidence (μ t) *ᵥ ρ t + G.supplyIncidence (μ t) *ᵥ s t) =
          -(G.lengthMatrix * G.frictionMatrix) *ᵥ
            (fun k ↦ φ₀ t k * |φ₀ t k| / (G.posIncidence *ᵥ ρ t) k) ∧
        w t = (G.posIncidenceᵀ * G.areaMatrix) *ᵥ φℓ t +
          (G.negIncidenceᵀ * G.areaMatrix) *ᵥ φ₀ t := rfl

@[simp, grind =] lemma isDiscretizedDAETrajectory_iff (G : GasNetwork Vs Vw E) (δ : ℝ)
    (ρ : ℝ → Vw → ℝ) (φ₀ φℓ μ : ℝ → E → ℝ) (s : ℝ → Vs → ℝ) (w : ℝ → Vw → ℝ) (I : Set ℝ) :
    G.IsDiscretizedDAETrajectory δ ρ φ₀ φℓ μ s w I ↔
      ∀ t ∈ I, (∀ j : Vw, 0 < ρ t j) ∧ ∃ (ρDot : Vw → ℝ) (φ₀Dot : E → ℝ),
        HasDerivAt ρ ρDot t ∧ (δ = 0 ∨ HasDerivAt φ₀ φ₀Dot t) ∧
        (G.lengthMatrix * G.posIncidence) *ᵥ ρDot = φ₀ t - φℓ t ∧
        G.lengthMatrix *ᵥ (δ • φ₀Dot) + G.soundSpeed ^ 2 •
            (G.withdrawalIncidence (μ t) *ᵥ ρ t + G.supplyIncidence (μ t) *ᵥ s t) =
          -(G.lengthMatrix * G.frictionMatrix) *ᵥ
            (fun k ↦ φ₀ t k * |φ₀ t k| / (G.posIncidence *ᵥ ρ t) k) ∧
        w t = (G.posIncidenceᵀ * G.areaMatrix) *ᵥ φℓ t +
          (G.negIncidenceᵀ * G.areaMatrix) *ᵥ φ₀ t := Iff.rfl

/-- Equivalence between the matrix-vector DAE formulation and the componentwise lumped-element
pipe conservation equations together with nodal mass-flow balance at every withdrawal node. -/
theorem isDiscretizedDAETrajectory_iff_componentwise [DecidableEq (Vs ⊕ Vw)]
    (G : GasNetwork Vs Vw E) (δ : ℝ) (ρ : ℝ → Vw → ℝ) (φ₀ φℓ μ : ℝ → E → ℝ)
    (s : ℝ → Vs → ℝ) (w : ℝ → Vw → ℝ) (I : Set ℝ) :
    G.IsDiscretizedDAETrajectory δ ρ φ₀ φℓ μ s w I ↔
      ∀ t ∈ I, (∀ j : Vw, 0 < ρ t j) ∧ ∃ (ρDot : Vw → ℝ) (φ₀Dot : E → ℝ),
        (∀ j : Vw, HasDerivAt (fun τ ↦ ρ τ j) (ρDot j) t) ∧
        (δ = 0 ∨ ∀ k : E, HasDerivAt (fun τ ↦ φ₀ τ k) (φ₀Dot k) t) ∧
        (∀ k : E, G.length k * ρDot (G.dstWithdrawal k) = φ₀ t k - φℓ t k) ∧
        (∀ k : E, G.length k * δ * φ₀Dot k +
            G.soundSpeed ^ 2 * (ρ t (G.dstWithdrawal k) - μ t k * Sum.elim (s t) (ρ t) (G.src k)) =
          -(G.friction k * G.length k / (2 * G.diameter k)) *
            (φ₀ t k * |φ₀ t k| / ρ t (G.dstWithdrawal k))) ∧
        (∀ j : Vw, w t j = (∑ k ∈ G.incomingEdges (Sum.inr j), G.area k * φℓ t k) -
          ∑ k ∈ G.outgoingEdges (Sum.inr j), G.area k * φ₀ t k) := by
  refine forall₂_congr fun t _ ↦ and_congr_right fun _ ↦
    exists_congr fun ρDot ↦ exists_congr fun φ₀Dot ↦ ?_
  rw [hasDerivAt_pi, hasDerivAt_pi]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨?_, ?_, ?_⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨?_, ?_, ?_⟩⟩
  · intro k; simpa [← Matrix.mulVec_mulVec, lengthMatrix_def, Matrix.mulVec_diagonal] using
      congr_fun h1 k
  · intro k; have hk := congr_fun h2 k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, lengthMatrix_def, frictionMatrix_def,
      G.withdrawalIncidence_mulVec_add_supplyIncidence_mulVec_apply, Matrix.neg_mulVec,
      Pi.neg_apply, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, posIncidence_mulVec_apply] at hk
    linear_combination hk
  · intro j; have hj := congr_fun h3 j
    simp only [Pi.add_apply, ← Matrix.mulVec_mulVec, areaMatrix_def, Matrix.mulVec_diagonal,
      G.posIncidence_transpose_mulVec_apply, G.negIncidence_transpose_mulVec_apply] at hj
    linarith
  · ext k; simpa [← Matrix.mulVec_mulVec, lengthMatrix_def, Matrix.mulVec_diagonal] using h1 k
  · ext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, lengthMatrix_def, frictionMatrix_def,
      G.withdrawalIncidence_mulVec_add_supplyIncidence_mulVec_apply, Matrix.neg_mulVec,
      Pi.neg_apply, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, posIncidence_mulVec_apply]
    linear_combination h2 k
  · ext j; have hj := h3 j
    simp only [Pi.add_apply, ← Matrix.mulVec_mulVec, areaMatrix_def, Matrix.mulVec_diagonal,
      G.posIncidence_transpose_mulVec_apply, G.negIncidence_transpose_mulVec_apply]
    linarith

end DAEReduction

/-- Algebraic elimination of the dependent outlet flux vector $\varphi_\ell$ from the discretized
DAE system, yielding $(Q_\ell^T X L Q_\ell)\dot{\bm{\rho}} = Q^T X \varphi_0 - \bm{w}$. -/
theorem posIncidence_transpose_area_length_posIncidence_mulVec {Vs Vw E : Type*}
    [Fintype Vw] [Fintype E] [DecidableEq E] (G : GasNetwork Vs Vw E)
    {ρDot : Vw → ℝ} {φ₀ φℓ : E → ℝ} {w : Vw → ℝ}
    (h1 : (G.lengthMatrix * G.posIncidence) *ᵥ ρDot = φ₀ - φℓ)
    (h3 : w = (G.posIncidenceᵀ * G.areaMatrix) *ᵥ φℓ + (G.negIncidenceᵀ * G.areaMatrix) *ᵥ φ₀) :
    (G.posIncidenceᵀ * G.areaMatrix * G.lengthMatrix * G.posIncidence) *ᵥ ρDot =
      (G.signedIncidenceᵀ * G.areaMatrix) *ᵥ φ₀ - w := by
  have hmul := congrArg ((G.posIncidenceᵀ * G.areaMatrix) *ᵥ ·) h1
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mulVec_sub] at hmul
  rw [hmul, h3, ← G.posIncidence_add_negIncidence, Matrix.transpose_add, Matrix.add_mul,
    Matrix.add_mulVec]; abel

/-! ### Part 3: Mass Matrix $\Lambda = Q_\ell^T X L Q_\ell$, Counterexample, and Sharp Positivity -/

section MassMatrix
variable {Vs Vw E : Type*} [Fintype E]

/-- Total cylindrical pipe volume $\sum_{k : \mathrm{dstWithdrawal}(k) = j} \chi_k \ell_k$. -/
noncomputable def withdrawalVolume (G : GasNetwork Vs Vw E) (j : Vw) : ℝ := by
  classical exact ∑ k : E, if G.dstWithdrawal k = j then G.area k * G.length k else 0

lemma withdrawalVolume_def [DecidableEq Vw] (G : GasNetwork Vs Vw E) (j : Vw) :
    G.withdrawalVolume j = ∑ k : E, if G.dstWithdrawal k = j then G.area k * G.length k else 0 := by
  unfold withdrawalVolume; congr 1; ext k; split_ifs <;> rfl

lemma withdrawalVolume_eq_sum_incomingEdges [DecidableEq (Vs ⊕ Vw)] (G : GasNetwork Vs Vw E)
    (j : Vw) :
    G.withdrawalVolume j = ∑ k ∈ G.incomingEdges (Sum.inr j), G.area k * G.length k := by
  classical rw [G.withdrawalVolume_def, incomingEdges_def, Finset.sum_filter]; congr 1; ext k; simp

/-- Unconditionally, the incoming pipe volume at every withdrawal node is nonnegative. -/
theorem withdrawalVolume_nonneg (G : GasNetwork Vs Vw E) (j : Vw) : 0 ≤ G.withdrawalVolume j := by
  classical
  rw [G.withdrawalVolume_def]; refine Finset.sum_nonneg fun k _ ↦ ?_
  split_ifs
  · exact mul_nonneg (G.area_pos k).le (G.length_pos k).le
  · exact le_rfl

/-- Sharp characterization: every withdrawal node has strictly positive cylindrical incoming volume
if and only if every withdrawal node has at least one incoming pipe. -/
theorem withdrawalVolume_pos_iff (G : GasNetwork Vs Vw E) :
    (∀ j : Vw, 0 < G.withdrawalVolume j) ↔ G.HasIncomingAtWithdrawals := by
  classical
  rw [G.hasIncomingAtWithdrawals_iff_dstWithdrawal]
  refine ⟨fun hpos j ↦ ?_, fun hinc j ↦ ?_⟩
  · by_contra hno; push Not at hno
    exact (hpos j).ne' ((G.withdrawalVolume_def j).trans
      (Finset.sum_eq_zero fun k _ ↦ ite_eq_right (hno k)))
  · obtain ⟨k₀, hk₀⟩ := hinc j; rw [G.withdrawalVolume_def]
    let f : E → ℝ := fun k ↦ if G.dstWithdrawal k = j then G.area k * G.length k else 0
    have hle : f k₀ ≤ ∑ k : E, f k := Finset.single_le_sum (fun k _ ↦ by
      dsimp only [f]; split_ifs
      · exact mul_nonneg (G.area_pos k).le (G.length_pos k).le
      · exact le_rfl) (Finset.mem_univ k₀)
    have hpos₀ : 0 < f k₀ := by
      dsimp only [f]; rw [ite_eq_left hk₀]; exact mul_pos (G.area_pos k₀) (G.length_pos k₀)
    exact lt_of_lt_of_le hpos₀ hle

/-- The $V_w \times V_w$ lumped-element mass matrix $\Lambda = Q_\ell^T X L Q_\ell$. -/
noncomputable def massMatrix [DecidableEq E] (G : GasNetwork Vs Vw E) : Matrix Vw Vw ℝ :=
  G.posIncidenceᵀ * G.areaMatrix * G.lengthMatrix * G.posIncidence

lemma massMatrix_def [DecidableEq E] (G : GasNetwork Vs Vw E) :
    G.massMatrix = G.posIncidenceᵀ * G.areaMatrix * G.lengthMatrix * G.posIncidence := rfl

/-- Unconditionally, the mass matrix $\Lambda = Q_\ell^T X L Q_\ell$ is diagonal with $(j, j)$
entry equal to `G.withdrawalVolume j`. -/
theorem massMatrix_eq_diagonal [DecidableEq Vw] [DecidableEq E] (G : GasNetwork Vs Vw E) :
    G.massMatrix = Matrix.diagonal G.withdrawalVolume := by
  have hXL : G.areaMatrix * G.lengthMatrix = Matrix.diagonal fun k ↦ G.area k * G.length k := by
    rw [areaMatrix_def, lengthMatrix_def, Matrix.diagonal_mul_diagonal]
  have hfactor : G.massMatrix =
      G.posIncidenceᵀ * ((Matrix.diagonal fun k ↦ G.area k * G.length k) * G.posIncidence) := by
    rw [massMatrix_def, Matrix.mul_assoc G.posIncidenceᵀ G.areaMatrix G.lengthMatrix, hXL,
      Matrix.mul_assoc]
  rw [hfactor]; ext j₁ j₂; rw [Matrix.mul_apply, Matrix.diagonal_apply, G.withdrawalVolume_def]
  by_cases hj : j₁ = j₂
  · subst hj; rw [ite_eq_left rfl]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.transpose_apply, Matrix.diagonal_mul, posIncidence_apply]; split_ifs <;> ring
  · rw [ite_eq_right hj]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [Matrix.transpose_apply, Matrix.diagonal_mul, posIncidence_apply, posIncidence_apply]
    by_cases hk : G.dstWithdrawal k = j₁
    · rw [ite_eq_left hk, ite_eq_right (fun h ↦ hj (hk.symm.trans h))]; ring
    · rw [ite_eq_right hk]; ring

/-- The mass matrix $\Lambda$ is a diagonal matrix. -/
theorem isDiag_massMatrix [DecidableEq E] (G : GasNetwork Vs Vw E) : G.massMatrix.IsDiag := by
  classical rw [G.massMatrix_eq_diagonal]; exact Matrix.isDiag_diagonal G.withdrawalVolume

/-- The mass matrix $\Lambda$ is symmetric. -/
theorem isSymm_massMatrix [DecidableEq E] (G : GasNetwork Vs Vw E) : G.massMatrix.IsSymm := by
  classical rw [G.massMatrix_eq_diagonal]; exact Matrix.isSymm_diagonal G.withdrawalVolume

/-- Sharp characterization: $\Lambda$ is positive definite iff `G.HasIncomingAtWithdrawals`. -/
theorem posDef_massMatrix_iff [DecidableEq E] (G : GasNetwork Vs Vw E) :
    G.massMatrix.PosDef ↔ G.HasIncomingAtWithdrawals := by
  classical rw [G.massMatrix_eq_diagonal, Matrix.posDef_diagonal_iff, G.withdrawalVolume_pos_iff]

/-- Under `HasIncomingAtWithdrawals`, $\Lambda^{-1}$ is the diagonal of reciprocal pipe volumes. -/
theorem HasIncomingAtWithdrawals.inv_massMatrix [Fintype Vw] [DecidableEq Vw] [DecidableEq E]
    {G : GasNetwork Vs Vw E} (h : G.HasIncomingAtWithdrawals) :
    G.massMatrix⁻¹ = Matrix.diagonal fun j ↦ (G.withdrawalVolume j)⁻¹ := by
  have hpos : ∀ j : Vw, 0 < G.withdrawalVolume j := G.withdrawalVolume_pos_iff.mpr h
  refine Matrix.inv_eq_right_inv ?_; rw [G.massMatrix_eq_diagonal, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one (n := Vw) (α := ℝ) with j; exact mul_inv_cancel₀ (hpos j).ne'

/-- Under `HasIncomingAtWithdrawals`, the inverse mass matrix $\Lambda^{-1}$ is positive
definite. -/
theorem HasIncomingAtWithdrawals.posDef_inv_massMatrix [Fintype Vw] [DecidableEq Vw] [DecidableEq E]
    {G : GasNetwork Vs Vw E} (h : G.HasIncomingAtWithdrawals) : G.massMatrix⁻¹.PosDef :=
  (G.posDef_massMatrix_iff.mpr h).inv

end MassMatrix

/-- Concrete connected, loopless 3-node, 2-pipe gas network (`0_s -> 0_w <- 1_w`) in which
withdrawal node `1` has an outgoing pipe to `0_w` and zero incoming pipes. -/
def sinkSourceWithdrawalNetwork : GasNetwork (Fin 1) (Fin 2) (Fin 2) where
  src k := if k = 0 then Sum.inl 0 else Sum.inr 1
  dst _ := Sum.inr 0
  compressors := ∅
  length _ := 1
  diameter _ := 1
  friction _ := 1
  soundSpeed := 1
  loopless k := by fin_cases k <;> decide
  supply_outgoing _ _ h := by cases h
  connected := (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    ⟨(Sum.inr 0 : Fin 1 ⊕ Fin 2), fun u ↦ by
      rcases u with i | j
      · fin_cases i; exact SimpleGraph.Adj.reachable (by simp [SimpleGraph.fromRel_adj])
      · fin_cases j
        · exact SimpleGraph.Reachable.refl _
        · exact SimpleGraph.Adj.reachable
            ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨by decide, Or.inr ⟨1, rfl, rfl⟩⟩)⟩
  length_pos _ := zero_lt_one
  diameter_pos _ := zero_lt_one
  friction_pos _ := zero_lt_one
  soundSpeed_pos := zero_lt_one

/-- Counterexample showing that under connectedness, looplessness, and supply-outgoing orientation
alone, a diagonal entry of the mass matrix $\Lambda$ can vanish so that $\Lambda$ is singular. -/
theorem exists_gasNetwork_massMatrix_diag_eq_zero :
    ∃ G : GasNetwork (Fin 1) (Fin 2) (Fin 2),
      G.massMatrix 1 1 = 0 ∧ ¬ IsUnit G.massMatrix.det := by
  have hvol : sinkSourceWithdrawalNetwork.withdrawalVolume 1 = 0 := by
    rw [withdrawalVolume_def]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hdst : sinkSourceWithdrawalNetwork.dstWithdrawal k = 0 :=
      (sinkSourceWithdrawalNetwork.dstWithdrawal_eq_iff (k := k) (j := 0)).mpr rfl
    rw [hdst]; simp
  refine ⟨sinkSourceWithdrawalNetwork, ?_, ?_⟩
  · rw [sinkSourceWithdrawalNetwork.massMatrix_eq_diagonal, Matrix.diagonal_apply_eq, hvol]
  · rw [sinkSourceWithdrawalNetwork.massMatrix_eq_diagonal, Matrix.det_diagonal, Fin.prod_univ_two,
      hvol, mul_zero]; exact not_isUnit_zero

/-! ### Part 4: Nonlinear Network ODE and Adaptive Fréchet-Linearized Control System -/

/-- The $L^\infty$ supremum norm of a joint nodal-density and pipe-flux vector `Sum.elim ρ φ` on
`Vw ⊕ E → ℝ` equals `max ‖ρ‖ ‖φ‖`. -/
theorem norm_sumElim {Vw E : Type*} [Fintype Vw] [Fintype E]
    (ρ : Vw → ℝ) (φ : E → ℝ) : ‖Sum.elim ρ φ‖ = max ‖ρ‖ ‖φ‖ := by
  simp only [← coe_nnNorm, ← NNReal.coe_max]; congr 1
  refine le_antisymm ?_ (max_le ?_ ?_)
  · rw [Pi.nnNorm_def]; refine Finset.sup_le fun u _ ↦ ?_
    rcases u with j | k
    · rw [Sum.elim_inl, Pi.nnNorm_def]
      exact le_trans (Finset.le_sup (f := fun b ↦ ‖ρ b‖₊) (Finset.mem_univ j)) (le_max_left _ _)
    · rw [Sum.elim_inr, Pi.nnNorm_def]
      exact le_trans (Finset.le_sup (f := fun b ↦ ‖φ b‖₊) (Finset.mem_univ k)) (le_max_right _ _)
  · rw [Pi.nnNorm_def, Pi.nnNorm_def]; exact Finset.sup_le fun j _ ↦
      Finset.le_sup (f := fun u ↦ ‖Sum.elim ρ φ u‖₊) (Finset.mem_univ (Sum.inl j))
  · rw [Pi.nnNorm_def, Pi.nnNorm_def]; exact Finset.sup_le fun k _ ↦
      Finset.le_sup (f := fun u ↦ ‖Sum.elim ρ φ u‖₊) (Finset.mem_univ (Sum.inr k))

section NominalJacobians
variable {Vs Vw E : Type*} [Fintype Vw] [Fintype E] [DecidableEq E] (G : GasNetwork Vs Vw E)

/-- Nominal diagonal friction-density Jacobian matrix
$\overline{\alpha} = K\,\mathrm{diag}((\overline{\varphi} \odot |\overline{\varphi}|) /
  (Q_\ell \overline{\bm{\rho}}^2))$. -/
noncomputable def nominalAlpha (ρBar : Vw → ℝ) (φBar : E → ℝ) : Matrix E E ℝ :=
  G.frictionMatrix *
    Matrix.diagonal fun k ↦ φBar k * |φBar k| / (G.posIncidence *ᵥ fun j ↦ ρBar j ^ 2) k

lemma nominalAlpha_def (ρBar : Vw → ℝ) (φBar : E → ℝ) :
    G.nominalAlpha ρBar φBar = G.frictionMatrix *
      Matrix.diagonal fun k ↦ φBar k * |φBar k| / (G.posIncidence *ᵥ fun j ↦ ρBar j ^ 2) k := rfl

/-- Explicit diagonal representation of $\overline{\alpha}$. -/
theorem nominalAlpha_eq_diagonal (ρBar : Vw → ℝ) (φBar : E → ℝ) :
    G.nominalAlpha ρBar φBar = Matrix.diagonal fun k ↦
      (G.friction k / (2 * G.diameter k)) * (φBar k * |φBar k| / ρBar (G.dstWithdrawal k) ^ 2) := by
  rw [nominalAlpha_def, frictionMatrix_def, Matrix.diagonal_mul_diagonal]; congr 1; ext k; simp

@[simp, grind =] lemma nominalAlpha_apply_self (ρBar : Vw → ℝ) (φBar : E → ℝ) (k : E) :
    G.nominalAlpha ρBar φBar k k =
      (G.friction k / (2 * G.diameter k)) * (φBar k * |φBar k| / ρBar (G.dstWithdrawal k) ^ 2) := by
  rw [G.nominalAlpha_eq_diagonal, Matrix.diagonal_apply_eq]

/-- Nominal diagonal friction-flux Jacobian matrix
$\overline{\beta} = 2 K\,\mathrm{diag}(|\overline{\varphi}| / (Q_\ell \overline{\bm{\rho}}))$. -/
noncomputable def nominalBeta (ρBar : Vw → ℝ) (φBar : E → ℝ) : Matrix E E ℝ :=
  (2 : ℝ) • G.frictionMatrix * Matrix.diagonal fun k ↦ |φBar k| / (G.posIncidence *ᵥ ρBar) k

lemma nominalBeta_def (ρBar : Vw → ℝ) (φBar : E → ℝ) :
    G.nominalBeta ρBar φBar =
      (2 : ℝ) • G.frictionMatrix * Matrix.diagonal fun k ↦ |φBar k| / (G.posIncidence *ᵥ ρBar) k :=
  rfl

/-- Explicit diagonal representation of $\overline{\beta}$. -/
theorem nominalBeta_eq_diagonal (ρBar : Vw → ℝ) (φBar : E → ℝ) :
    G.nominalBeta ρBar φBar = Matrix.diagonal fun k ↦
      G.friction k * |φBar k| / (G.diameter k * ρBar (G.dstWithdrawal k)) := by
  rw [nominalBeta_def, frictionMatrix_def, ← Matrix.diagonal_smul, Matrix.diagonal_mul_diagonal]
  congr 1; ext k; have := G.diameter_ne_zero k
  simp only [Pi.smul_apply, smul_eq_mul, posIncidence_mulVec_apply]; field_simp

@[simp, grind =] lemma nominalBeta_apply_self (ρBar : Vw → ℝ) (φBar : E → ℝ) (k : E) :
    G.nominalBeta ρBar φBar k k =
      G.friction k * |φBar k| / (G.diameter k * ρBar (G.dstWithdrawal k)) := by
  rw [G.nominalBeta_eq_diagonal, Matrix.diagonal_apply_eq]

lemma nominalBeta_apply_self_eq_two_mul_frictionMatrix (ρBar : Vw → ℝ) (φBar : E → ℝ) (k : E) :
    G.nominalBeta ρBar φBar k k =
      2 * G.frictionMatrix k k * (|φBar k| / ρBar (G.dstWithdrawal k)) := by
  have := G.diameter_ne_zero k; rw [G.nominalBeta_apply_self, G.frictionMatrix_apply_self]
  field_simp

/-- Euler homogeneous-degree-1 cancellation identity for the turbulent Darcy-Weisbach friction term:
whenever $\overline{\bm{\rho}}_j > 0$ for all $j$,
$-K (\overline{\varphi} \odot |\overline{\varphi}|) / (Q_\ell \overline{\bm{\rho}}) -
  \overline{\alpha} Q_\ell \overline{\bm{\rho}} + \overline{\beta} \overline{\varphi} = 0$. -/
theorem friction_nominal_cancel {ρBar : Vw → ℝ} (hρBar : ∀ j : Vw, 0 < ρBar j) (φBar : E → ℝ) :
    -G.frictionMatrix *ᵥ (fun k ↦ φBar k * |φBar k| / (G.posIncidence *ᵥ ρBar) k) -
      (G.nominalAlpha ρBar φBar * G.posIncidence) *ᵥ ρBar +
      G.nominalBeta ρBar φBar *ᵥ φBar = 0 := by
  ext k
  have hρk : ρBar (G.dstWithdrawal k) ≠ 0 := (hρBar (G.dstWithdrawal k)).ne'
  have hd : G.diameter k ≠ 0 := G.diameter_ne_zero k
  rw [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, Matrix.neg_mulVec, Pi.neg_apply,
    ← Matrix.mulVec_mulVec, frictionMatrix_def, G.nominalAlpha_eq_diagonal,
    G.nominalBeta_eq_diagonal, Matrix.mulVec_diagonal, Matrix.mulVec_diagonal,
    Matrix.mulVec_diagonal, posIncidence_mulVec_apply]
  field_simp; ring

end NominalJacobians

section StateMatrixAndDensity
variable {Vs Vw E : Type*} [Fintype Vw] [DecidableEq Vw] [Fintype E] [DecidableEq E]
  (G : GasNetwork Vs Vw E)

/-- Right-hand side $\Lambda^{-1} (Q^T X \varphi - \bm{w})$ of the withdrawal-node density ODE. -/
noncomputable def nonlinearDensityRhs (φ : E → ℝ) (w : Vw → ℝ) : Vw → ℝ :=
  G.massMatrix⁻¹ *ᵥ ((G.signedIncidenceᵀ * G.areaMatrix) *ᵥ φ - w)
lemma nonlinearDensityRhs_def (φ : E → ℝ) (w : Vw → ℝ) :
    G.nonlinearDensityRhs φ w =
      G.massMatrix⁻¹ *ᵥ ((G.signedIncidenceᵀ * G.areaMatrix) *ᵥ φ - w) := rfl

/-- Linearized block state matrix $\overline{A}$ of size $(V_w \oplus E) \times (V_w \oplus E)$
about nominal $(\overline{\bm{\rho}}, \overline{\varphi}, \overline{\mu})$. -/
noncomputable def stateMatrix (ρBar : Vw → ℝ) (φBar μBar : E → ℝ) : Matrix (Vw ⊕ E) (Vw ⊕ E) ℝ :=
  Matrix.fromBlocks 0 (G.massMatrix⁻¹ * G.signedIncidenceᵀ * G.areaMatrix)
    (G.nominalAlpha ρBar φBar * G.posIncidence -
      G.soundSpeed ^ 2 • (G.lengthMatrix⁻¹ * G.withdrawalIncidence μBar))
    (-G.nominalBeta ρBar φBar)

lemma stateMatrix_def (ρBar : Vw → ℝ) (φBar μBar : E → ℝ) :
    G.stateMatrix ρBar φBar μBar =
      Matrix.fromBlocks 0 (G.massMatrix⁻¹ * G.signedIncidenceᵀ * G.areaMatrix)
        (G.nominalAlpha ρBar φBar * G.posIncidence -
          G.soundSpeed ^ 2 • (G.lengthMatrix⁻¹ * G.withdrawalIncidence μBar))
        (-G.nominalBeta ρBar φBar) := rfl

@[simp, grind =] lemma stateMatrix_inl_inl (ρBar : Vw → ℝ) (φBar μBar : E → ℝ) (j₁ j₂ : Vw) :
    G.stateMatrix ρBar φBar μBar (Sum.inl j₁) (Sum.inl j₂) = 0 := rfl
@[simp, grind =] lemma stateMatrix_inl_inr (ρBar : Vw → ℝ) (φBar μBar : E → ℝ) (j : Vw) (k : E) :
    G.stateMatrix ρBar φBar μBar (Sum.inl j) (Sum.inr k) =
      (G.massMatrix⁻¹ * G.signedIncidenceᵀ * G.areaMatrix) j k := rfl
@[simp, grind =] lemma stateMatrix_inr_inl (ρBar : Vw → ℝ) (φBar μBar : E → ℝ) (k : E) (j : Vw) :
    G.stateMatrix ρBar φBar μBar (Sum.inr k) (Sum.inl j) =
      (G.nominalAlpha ρBar φBar * G.posIncidence -
        G.soundSpeed ^ 2 • (G.lengthMatrix⁻¹ * G.withdrawalIncidence μBar)) k j := rfl
@[simp, grind =] lemma stateMatrix_inr_inr (ρBar : Vw → ℝ) (φBar μBar : E → ℝ) (k₁ k₂ : E) :
    G.stateMatrix ρBar φBar μBar (Sum.inr k₁) (Sum.inr k₂) = -G.nominalBeta ρBar φBar k₁ k₂ := rfl

/-- Action of `stateMatrix` on a joint vector `Sum.elim ρ φ`. -/
theorem stateMatrix_mulVec_sumElim (ρBar : Vw → ℝ) (φBar μBar : E → ℝ) (ρ : Vw → ℝ) (φ : E → ℝ) :
    G.stateMatrix ρBar φBar μBar *ᵥ Sum.elim ρ φ =
      Sum.elim ((G.massMatrix⁻¹ * G.signedIncidenceᵀ * G.areaMatrix) *ᵥ φ)
        ((G.nominalAlpha ρBar φBar * G.posIncidence -
            G.soundSpeed ^ 2 • (G.lengthMatrix⁻¹ * G.withdrawalIncidence μBar)) *ᵥ ρ -
          G.nominalBeta ρBar φBar *ᵥ φ) := by
  rw [stateMatrix_def, Matrix.fromBlocks_mulVec]; simp [sub_eq_add_neg, Matrix.neg_mulVec]

end StateMatrixAndDensity

section FullDynamics
variable {Vs Vw E : Type*} [Fintype Vs] [Fintype Vw] [Fintype E] [DecidableEq E]
  (G : GasNetwork Vs Vw E)

/-- Right-hand side
$-\sigma^2 L^{-1} (M(\mu)\bm{\rho} + N(\mu)\bm{s}) -
  K (\varphi \odot |\varphi|) / (Q_\ell \bm{\rho})$
of the pipe inlet mass-flux equation. -/
noncomputable def nonlinearFluxRhs (ρ : Vw → ℝ) (φ μ : E → ℝ) (s : Vs → ℝ) : E → ℝ :=
  -(G.soundSpeed ^ 2) •
      (G.lengthMatrix⁻¹ *ᵥ (G.withdrawalIncidence μ *ᵥ ρ + G.supplyIncidence μ *ᵥ s)) -
    G.frictionMatrix *ᵥ (fun k ↦ φ k * |φ k| / (G.posIncidence *ᵥ ρ) k)

lemma nonlinearFluxRhs_def (ρ : Vw → ℝ) (φ μ : E → ℝ) (s : Vs → ℝ) :
    G.nonlinearFluxRhs ρ φ μ s = -(G.soundSpeed ^ 2) •
      (G.lengthMatrix⁻¹ *ᵥ (G.withdrawalIncidence μ *ᵥ ρ + G.supplyIncidence μ *ᵥ s)) -
      G.frictionMatrix *ᵥ (fun k ↦ φ k * |φ k| / (G.posIncidence *ᵥ ρ) k) := rfl

/-- Componentwise formula for `nonlinearFluxRhs` at pipeline edge `k`. -/
theorem nonlinearFluxRhs_apply (ρ : Vw → ℝ) (φ μ : E → ℝ) (s : Vs → ℝ) (k : E) :
    G.nonlinearFluxRhs ρ φ μ s k =
      -(G.soundSpeed ^ 2) * (ρ (G.dstWithdrawal k) - μ k * Sum.elim s ρ (G.src k)) / G.length k -
        (G.friction k / (2 * G.diameter k)) * (φ k * |φ k| / ρ (G.dstWithdrawal k)) := by
  rw [nonlinearFluxRhs_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, G.inv_lengthMatrix,
    frictionMatrix_def, Matrix.mulVec_diagonal, Matrix.mulVec_diagonal,
    G.withdrawalIncidence_mulVec_add_supplyIncidence_mulVec_apply, posIncidence_mulVec_apply]
  ring

/-- Additive nominal offset vector $\overline{F}$ in the adaptive linear system. -/
noncomputable def nominalOffset
    (ρBar : Vw → ℝ) (φBar μBar : E → ℝ) (sBar : Vs → ℝ) : Vw ⊕ E → ℝ :=
  Sum.elim (0 : Vw → ℝ)
    (G.soundSpeed ^ 2 • (G.lengthMatrix⁻¹ *ᵥ
        (G.withdrawalIncidence μBar *ᵥ ρBar + G.supplyIncidence μBar *ᵥ sBar)) -
      G.frictionMatrix *ᵥ (fun k ↦ φBar k * |φBar k| / (G.posIncidence *ᵥ ρBar) k) -
      (G.nominalAlpha ρBar φBar * G.posIncidence) *ᵥ ρBar + G.nominalBeta ρBar φBar *ᵥ φBar)

lemma nominalOffset_def (ρBar : Vw → ℝ) (φBar μBar : E → ℝ) (sBar : Vs → ℝ) :
    G.nominalOffset ρBar φBar μBar sBar = Sum.elim (0 : Vw → ℝ)
      (G.soundSpeed ^ 2 • (G.lengthMatrix⁻¹ *ᵥ
          (G.withdrawalIncidence μBar *ᵥ ρBar + G.supplyIncidence μBar *ᵥ sBar)) -
        G.frictionMatrix *ᵥ (fun k ↦ φBar k * |φBar k| / (G.posIncidence *ᵥ ρBar) k) -
        (G.nominalAlpha ρBar φBar * G.posIncidence) *ᵥ ρBar +
        G.nominalBeta ρBar φBar *ᵥ φBar) := rfl

@[simp, grind =] lemma nominalOffset_inl (ρBar : Vw → ℝ) (φBar μBar : E → ℝ) (sBar : Vs → ℝ)
    (j : Vw) : G.nominalOffset ρBar φBar μBar sBar (Sum.inl j) = 0 := rfl

/-- When $\overline{\bm{\rho}}_j > 0$ for all $j$, the friction contributions in `nominalOffset`
cancel identically, leaving only the nominal pressure-gradient term. -/
theorem nominalOffset_eq_of_pos {ρBar : Vw → ℝ} (hρBar : ∀ j : Vw, 0 < ρBar j)
    (φBar μBar : E → ℝ) (sBar : Vs → ℝ) :
    G.nominalOffset ρBar φBar μBar sBar = Sum.elim (0 : Vw → ℝ) (G.soundSpeed ^ 2 •
      (G.lengthMatrix⁻¹ *ᵥ
        (G.withdrawalIncidence μBar *ᵥ ρBar + G.supplyIncidence μBar *ᵥ sBar))) := by
  rw [nominalOffset_def]; congr 1
  have hcancel := G.friction_nominal_cancel hρBar φBar; rw [Matrix.neg_mulVec] at hcancel; ext k
  have hk := congr_fun hcancel k
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply] at hk ⊢; linarith

end FullDynamics

section StateSpaceSolutions
variable {Vs Vw E : Type*} [Fintype Vs] [Fintype Vw] [DecidableEq Vw] [Fintype E] [DecidableEq E]
  (G : GasNetwork Vs Vw E)

/-- Joint nonlinear state-space vector field on `Vw ⊕ E → ℝ`. -/
noncomputable def nonlinearStateRhs
    (ρ : Vw → ℝ) (φ μ : E → ℝ) (s : Vs → ℝ) (w : Vw → ℝ) : Vw ⊕ E → ℝ :=
  Sum.elim (G.nonlinearDensityRhs φ w) (G.nonlinearFluxRhs ρ φ μ s)
lemma nonlinearStateRhs_def (ρ : Vw → ℝ) (φ μ : E → ℝ) (s : Vs → ℝ) (w : Vw → ℝ) :
    G.nonlinearStateRhs ρ φ μ s w =
      Sum.elim (G.nonlinearDensityRhs φ w) (G.nonlinearFluxRhs ρ φ μ s) := rfl
@[simp, grind =] lemma nonlinearStateRhs_inl (ρ : Vw → ℝ) (φ μ : E → ℝ) (s : Vs → ℝ) (w : Vw → ℝ)
    (j : Vw) : G.nonlinearStateRhs ρ φ μ s w (Sum.inl j) = G.nonlinearDensityRhs φ w j := rfl
@[simp, grind =] lemma nonlinearStateRhs_inr (ρ : Vw → ℝ) (φ μ : E → ℝ) (s : Vs → ℝ) (w : Vw → ℝ)
    (k : E) : G.nonlinearStateRhs ρ φ μ s w (Sum.inr k) = G.nonlinearFluxRhs ρ φ μ s k := rfl

/-- Solution predicate for the inertial ($\delta = 1$) nonlinear network ODE system on `I`. -/
def IsInertialNonlinearODESolution (ρ : ℝ → Vw → ℝ) (φ μ : ℝ → E → ℝ) (s : ℝ → Vs → ℝ)
    (w : ℝ → Vw → ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, (∀ j : Vw, 0 < ρ t j) ∧
    HasDerivAt (fun τ ↦ Sum.elim (ρ τ) (φ τ)) (G.nonlinearStateRhs (ρ t) (φ t) (μ t) (s t) (w t)) t
lemma isInertialNonlinearODESolution_def (ρ : ℝ → Vw → ℝ) (φ μ : ℝ → E → ℝ) (s : ℝ → Vs → ℝ)
    (w : ℝ → Vw → ℝ) (I : Set ℝ) :
    G.IsInertialNonlinearODESolution ρ φ μ s w I = ∀ t ∈ I, (∀ j : Vw, 0 < ρ t j) ∧
      HasDerivAt (fun τ ↦ Sum.elim (ρ τ) (φ τ))
        (G.nonlinearStateRhs (ρ t) (φ t) (μ t) (s t) (w t)) t := rfl
@[simp, grind =] lemma isInertialNonlinearODESolution_iff (ρ : ℝ → Vw → ℝ) (φ μ : ℝ → E → ℝ)
    (s : ℝ → Vs → ℝ) (w : ℝ → Vw → ℝ) (I : Set ℝ) :
    G.IsInertialNonlinearODESolution ρ φ μ s w I ↔ ∀ t ∈ I, (∀ j : Vw, 0 < ρ t j) ∧
      HasDerivAt (fun τ ↦ Sum.elim (ρ τ) (φ τ))
        (G.nonlinearStateRhs (ρ t) (φ t) (μ t) (s t) (w t)) t := Iff.rfl

/-- Solution predicate for the friction-dominated ($\delta = 0$) network system on `I`. -/
def IsFrictionDominatedNonlinearODESolution (ρ : ℝ → Vw → ℝ) (φ μ : ℝ → E → ℝ) (s : ℝ → Vs → ℝ)
    (w : ℝ → Vw → ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, (∀ j : Vw, 0 < ρ t j) ∧ HasDerivAt ρ (G.nonlinearDensityRhs (φ t) (w t)) t ∧
    G.nonlinearFluxRhs (ρ t) (φ t) (μ t) (s t) = 0
lemma isFrictionDominatedNonlinearODESolution_def (ρ : ℝ → Vw → ℝ) (φ μ : ℝ → E → ℝ)
    (s : ℝ → Vs → ℝ) (w : ℝ → Vw → ℝ) (I : Set ℝ) :
    G.IsFrictionDominatedNonlinearODESolution ρ φ μ s w I = ∀ t ∈ I, (∀ j : Vw, 0 < ρ t j) ∧
      HasDerivAt ρ (G.nonlinearDensityRhs (φ t) (w t)) t ∧
      G.nonlinearFluxRhs (ρ t) (φ t) (μ t) (s t) = 0 := rfl
@[simp, grind =] lemma isFrictionDominatedNonlinearODESolution_iff (ρ : ℝ → Vw → ℝ)
    (φ μ : ℝ → E → ℝ) (s : ℝ → Vs → ℝ) (w : ℝ → Vw → ℝ) (I : Set ℝ) :
    G.IsFrictionDominatedNonlinearODESolution ρ φ μ s w I ↔ ∀ t ∈ I, (∀ j : Vw, 0 < ρ t j) ∧
      HasDerivAt ρ (G.nonlinearDensityRhs (φ t) (w t)) t ∧
      G.nonlinearFluxRhs (ρ t) (φ t) (μ t) (s t) = 0 := Iff.rfl

/-- Right-hand side of the adaptive linearized state-space control system about nominal
$(\overline{\bm{\rho}}, \overline{\varphi}, \overline{\mu}, \overline{\bm{s}})$. -/
noncomputable def linearStateRhs (ρBar : Vw → ℝ) (φBar μBar : E → ℝ) (sBar : Vs → ℝ)
    (ρ : Vw → ℝ) (φ μ : E → ℝ) (s : Vs → ℝ) (w : Vw → ℝ) : Vw ⊕ E → ℝ :=
  G.stateMatrix ρBar φBar μBar *ᵥ Sum.elim ρ φ -
    Sum.elim (G.massMatrix⁻¹ *ᵥ w) (G.soundSpeed ^ 2 • (G.lengthMatrix⁻¹ *ᵥ
      (G.supplyIncidence μ *ᵥ sBar + G.withdrawalIncidence μ *ᵥ ρBar +
        G.supplyIncidence μBar *ᵥ s))) + G.nominalOffset ρBar φBar μBar sBar

lemma linearStateRhs_def (ρBar : Vw → ℝ) (φBar μBar : E → ℝ) (sBar : Vs → ℝ)
    (ρ : Vw → ℝ) (φ μ : E → ℝ) (s : Vs → ℝ) (w : Vw → ℝ) :
    G.linearStateRhs ρBar φBar μBar sBar ρ φ μ s w =
      G.stateMatrix ρBar φBar μBar *ᵥ Sum.elim ρ φ -
        Sum.elim (G.massMatrix⁻¹ *ᵥ w) (G.soundSpeed ^ 2 • (G.lengthMatrix⁻¹ *ᵥ
          (G.supplyIncidence μ *ᵥ sBar + G.withdrawalIncidence μ *ᵥ ρBar +
            G.supplyIncidence μBar *ᵥ s))) + G.nominalOffset ρBar φBar μBar sBar := rfl

/-- Reduced form of `linearStateRhs` at fixed $(\overline{\mu}, \overline{\bm{s}})$. -/
theorem linearStateRhs_fixed_control (ρBar : Vw → ℝ) (φBar μBar : E → ℝ) (sBar : Vs → ℝ)
    (ρ : Vw → ℝ) (φ : E → ℝ) (w : Vw → ℝ) :
    G.linearStateRhs ρBar φBar μBar sBar ρ φ μBar sBar w =
      G.stateMatrix ρBar φBar μBar *ᵥ Sum.elim ρ φ +
        Sum.elim (-G.massMatrix⁻¹ *ᵥ w)
          (-(G.soundSpeed ^ 2) • (G.lengthMatrix⁻¹ *ᵥ (G.supplyIncidence μBar *ᵥ sBar)) -
            G.frictionMatrix *ᵥ (fun k ↦ φBar k * |φBar k| / (G.posIncidence *ᵥ ρBar) k) -
            (G.nominalAlpha ρBar φBar * G.posIncidence) *ᵥ ρBar +
            G.nominalBeta ρBar φBar *ᵥ φBar) := by
  ext u; rcases u with j | k
  · simp [linearStateRhs_def, Matrix.neg_mulVec, sub_eq_add_neg]
  · simp only [linearStateRhs_def, nominalOffset_def, Pi.add_apply, Pi.sub_apply, Sum.elim_inr,
      Pi.smul_apply, Matrix.mulVec_add, neg_smul, Pi.neg_apply]; ring

/-- Solution predicate for the inertial ($\delta = 1$) adaptive linearized ODE system on `I`. -/
def IsInertialLinearODESolution (ρBar : Vw → ℝ) (φBar μBar : E → ℝ) (sBar : Vs → ℝ)
    (ρ : ℝ → Vw → ℝ) (φ μ : ℝ → E → ℝ) (s : ℝ → Vs → ℝ) (w : ℝ → Vw → ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, HasDerivAt (fun τ ↦ Sum.elim (ρ τ) (φ τ))
    (G.linearStateRhs ρBar φBar μBar sBar (ρ t) (φ t) (μ t) (s t) (w t)) t
lemma isInertialLinearODESolution_def (ρBar : Vw → ℝ) (φBar μBar : E → ℝ) (sBar : Vs → ℝ)
    (ρ : ℝ → Vw → ℝ) (φ μ : ℝ → E → ℝ) (s : ℝ → Vs → ℝ) (w : ℝ → Vw → ℝ) (I : Set ℝ) :
    G.IsInertialLinearODESolution ρBar φBar μBar sBar ρ φ μ s w I =
      ∀ t ∈ I, HasDerivAt (fun τ ↦ Sum.elim (ρ τ) (φ τ))
        (G.linearStateRhs ρBar φBar μBar sBar (ρ t) (φ t) (μ t) (s t) (w t)) t := rfl
@[simp, grind =] lemma isInertialLinearODESolution_iff (ρBar : Vw → ℝ) (φBar μBar : E → ℝ)
    (sBar : Vs → ℝ) (ρ : ℝ → Vw → ℝ) (φ μ : ℝ → E → ℝ) (s : ℝ → Vs → ℝ) (w : ℝ → Vw → ℝ)
    (I : Set ℝ) :
    G.IsInertialLinearODESolution ρBar φBar μBar sBar ρ φ μ s w I ↔
      ∀ t ∈ I, HasDerivAt (fun τ ↦ Sum.elim (ρ τ) (φ τ))
        (G.linearStateRhs ρBar φBar μBar sBar (ρ t) (φ t) (μ t) (s t) (w t)) t := Iff.rfl

end StateSpaceSolutions

/-! ### Exact Fréchet Linearization of `nonlinearStateRhs` -/

private lemma hasDerivAt_self_mul_abs (x₀ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ x * |x|) (2 * |x₀|) x₀ := by
  rcases lt_trichotomy x₀ 0 with hx | rfl | hx
  · have hev : (fun x : ℝ ↦ x * |x|) =ᶠ[nhds x₀] fun x : ℝ ↦ -(x ^ 2) := by
      filter_upwards [Iio_mem_nhds hx] with x hx'; rw [abs_of_neg hx']; ring
    have hd : HasDerivAt (fun x : ℝ ↦ -(x ^ 2)) (2 * |x₀|) x₀ := by
      convert (hasDerivAt_pow 2 x₀).neg using 1; rw [abs_of_neg hx]; ring
    exact hd.congr_of_eventuallyEq hev
  · rw [abs_zero, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hcont : Filter.Tendsto (fun t : ℝ ↦ |t|) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      simpa only [abs_zero] using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    refine hcont.congr' ?_; filter_upwards [self_mem_nhdsWithin] with t ht
    simp [smul_eq_mul, inv_mul_cancel_left₀ (Set.mem_compl_singleton_iff.mp ht)]
  · have hev : (fun x : ℝ ↦ x * |x|) =ᶠ[nhds x₀] fun x : ℝ ↦ x ^ 2 := by
      filter_upwards [Ioi_mem_nhds hx] with x hx'; rw [abs_of_pos hx']; ring
    have hd : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * |x₀|) x₀ := by
      convert hasDerivAt_pow 2 x₀ using 1; rw [abs_of_pos hx]; ring
    exact hd.congr_of_eventuallyEq hev

section FrechetMap
variable {Vs Vw E : Type*} [Fintype Vw] [DecidableEq Vw] [Fintype E] [DecidableEq E]
  (G : GasNetwork Vs Vw E)

/-- Continuous linear map giving the total Fréchet derivative of `nonlinearStateRhs` at a nominal
state, control, and boundary tuple. -/
noncomputable def nonlinearStateFDeriv (ρBar : Vw → ℝ) (φBar μBar : E → ℝ) (sBar : Vs → ℝ) :
    ((Vw → ℝ) × (E → ℝ) × (E → ℝ) × (Vs → ℝ) × (Vw → ℝ)) →L[ℝ] (Vw ⊕ E → ℝ) :=
  let pρ := ContinuousLinearMap.fst ℝ (Vw → ℝ) ((E → ℝ) × (E → ℝ) × (Vs → ℝ) × (Vw → ℝ))
  let r1 := ContinuousLinearMap.snd ℝ (Vw → ℝ) ((E → ℝ) × (E → ℝ) × (Vs → ℝ) × (Vw → ℝ))
  let pφ := (ContinuousLinearMap.fst ℝ _ _).comp r1
  let r2 := (ContinuousLinearMap.snd ℝ _ _).comp r1
  let pμ := (ContinuousLinearMap.fst ℝ _ _).comp r2
  let r3 := (ContinuousLinearMap.snd ℝ _ _).comp r2
  let ps := (ContinuousLinearMap.fst ℝ _ _).comp r3
  let pw := (ContinuousLinearMap.snd ℝ _ _).comp r3
  let Mφ := LinearMap.toContinuousLinearMap
    (Matrix.mulVecLin (G.massMatrix⁻¹ * G.signedIncidenceᵀ * G.areaMatrix))
  let Mw := LinearMap.toContinuousLinearMap (Matrix.mulVecLin G.massMatrix⁻¹)
  ContinuousLinearMap.pi fun u ↦ match u with
    | Sum.inl j => (ContinuousLinearMap.proj j).comp (Mφ.comp pφ - Mw.comp pw)
    | Sum.inr k =>
      let psrc := match G.src k with
        | Sum.inl i => (ContinuousLinearMap.proj i).comp ps
        | Sum.inr j' => (ContinuousLinearMap.proj j').comp pρ
      let pdst := (ContinuousLinearMap.proj (G.dstWithdrawal k)).comp pρ
      (-(G.soundSpeed ^ 2 / G.length k)) •
          (pdst - Sum.elim sBar ρBar (G.src k) • ((ContinuousLinearMap.proj k).comp pμ) -
            μBar k • psrc) +
        G.nominalAlpha ρBar φBar k k • pdst -
        G.nominalBeta ρBar φBar k k • ((ContinuousLinearMap.proj k).comp pφ)

lemma nonlinearStateFDeriv_apply_inl (ρBar : Vw → ℝ) (φBar μBar : E → ℝ) (sBar : Vs → ℝ)
    (dρ : Vw → ℝ) (dφ dμ : E → ℝ) (ds : Vs → ℝ) (dw : Vw → ℝ) (j : Vw) :
    G.nonlinearStateFDeriv ρBar φBar μBar sBar (dρ, dφ, dμ, ds, dw) (Sum.inl j) =
      ((G.massMatrix⁻¹ * G.signedIncidenceᵀ * G.areaMatrix) *ᵥ dφ - G.massMatrix⁻¹ *ᵥ dw) j := by
  simp only [nonlinearStateFDeriv, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, sub_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.mulVecLin_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    Pi.sub_apply]

lemma nonlinearStateFDeriv_apply_inr (ρBar : Vw → ℝ) (φBar μBar : E → ℝ) (sBar : Vs → ℝ)
    (dρ : Vw → ℝ) (dφ dμ : E → ℝ) (ds : Vs → ℝ) (dw : Vw → ℝ) (k : E) :
    G.nonlinearStateFDeriv ρBar φBar μBar sBar (dρ, dφ, dμ, ds, dw) (Sum.inr k) =
      -(G.soundSpeed ^ 2 / G.length k) *
          (dρ (G.dstWithdrawal k) - Sum.elim sBar ρBar (G.src k) * dμ k -
            μBar k * Sum.elim ds dρ (G.src k)) +
        G.nominalAlpha ρBar φBar k k * dρ (G.dstWithdrawal k) -
        G.nominalBeta ρBar φBar k k * dφ k := by
  unfold nonlinearStateFDeriv
  rcases h : G.src k with i | j' <;> simp [h, sub_apply, add_apply, smul_apply, smul_eq_mul]

private lemma stateMatrix_mulVec_sumElim_inr
    (ρBar : Vw → ℝ) (φBar μBar : E → ℝ) (ρ : Vw → ℝ) (φ : E → ℝ) (k : E) :
    (G.stateMatrix ρBar φBar μBar *ᵥ Sum.elim ρ φ) (Sum.inr k) =
      G.nominalAlpha ρBar φBar k k * ρ (G.dstWithdrawal k) -
        G.soundSpeed ^ 2 *
          (ρ (G.dstWithdrawal k) - μBar k * Sum.elim (0 : Vs → ℝ) ρ (G.src k)) / G.length k -
        G.nominalBeta ρBar φBar k k * φ k := by
  have hα : ((G.nominalAlpha ρBar φBar * G.posIncidence) *ᵥ ρ) k =
      G.nominalAlpha ρBar φBar k k * ρ (G.dstWithdrawal k) := by
    rw [← Matrix.mulVec_mulVec]; nth_rw 1 [G.nominalAlpha_eq_diagonal]
    rw [Matrix.mulVec_diagonal, G.nominalAlpha_apply_self, posIncidence_mulVec_apply]
  have hβ : (G.nominalBeta ρBar φBar *ᵥ φ) k = G.nominalBeta ρBar φBar k k * φ k := by
    nth_rw 1 [G.nominalBeta_eq_diagonal]; rw [Matrix.mulVec_diagonal, G.nominalBeta_apply_self]
  have hM : (G.withdrawalIncidence μBar *ᵥ ρ) k =
      ρ (G.dstWithdrawal k) - μBar k * Sum.elim (0 : Vs → ℝ) ρ (G.src k) := by
    classical
    rw [Matrix.mulVec, dotProduct]; rcases hsrc : G.src k with i | j₀
    · simp [withdrawalIncidence_apply, hsrc]
    · have hj₀ : j₀ ≠ G.dstWithdrawal k := fun h ↦
        G.src_ne_inr_dstWithdrawal k (hsrc.trans (congrArg Sum.inr h))
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj₀.symm, Finset.mem_univ _⟩)]
      have h0 : ∑ x ∈ (Finset.univ.erase j₀).erase (G.dstWithdrawal k),
          G.withdrawalIncidence μBar k x * ρ x = 0 := Finset.sum_eq_zero fun x hx ↦ by
        simp [withdrawalIncidence_apply, hsrc, (Finset.mem_erase.mp hx).1.symm,
          (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1.symm]
      rw [h0, add_zero, withdrawalIncidence_apply, withdrawalIncidence_apply, hsrc]
      simp only [Sum.inr.injEq, ite_true, ite_eq_right hj₀, Sum.elim_inr]; ring
  rw [G.stateMatrix_mulVec_sumElim, Sum.elim_inr, Pi.sub_apply, Matrix.sub_mulVec, Pi.sub_apply,
    hα, hβ, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, ← Matrix.mulVec_mulVec,
    G.inv_lengthMatrix, Matrix.mulVec_diagonal, hM]; ring

end FrechetMap

section FrechetLinearization
variable {Vs Vw E : Type*} [Fintype Vs] [Fintype Vw] [DecidableEq Vw] [Fintype E] [DecidableEq E]
  (G : GasNetwork Vs Vw E)

private lemma hasFDerivAt_nonlinearStateRhs_inr {ρBar : Vw → ℝ} (hρBar : ∀ j : Vw, 0 < ρBar j)
    (φBar μBar : E → ℝ) (sBar : Vs → ℝ) (wBar : Vw → ℝ) (k : E) :
    HasFDerivAt
      (fun z : (Vw → ℝ) × (E → ℝ) × (E → ℝ) × (Vs → ℝ) × (Vw → ℝ) ↦
        G.nonlinearStateRhs z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (Sum.inr k))
      ((ContinuousLinearMap.proj (Sum.inr k)).comp (G.nonlinearStateFDeriv ρBar φBar μBar sBar))
      (ρBar, φBar, μBar, sBar, wBar) := by
  let Z := (Vw → ℝ) × (E → ℝ) × (E → ℝ) × (Vs → ℝ) × (Vw → ℝ)
  let zBar : Z := (ρBar, φBar, μBar, sBar, wBar)
  let pρ := ContinuousLinearMap.fst ℝ (Vw → ℝ) ((E → ℝ) × (E → ℝ) × (Vs → ℝ) × (Vw → ℝ))
  let r1 := ContinuousLinearMap.snd ℝ (Vw → ℝ) ((E → ℝ) × (E → ℝ) × (Vs → ℝ) × (Vw → ℝ))
  let pφ : Z →L[ℝ] (E → ℝ) := (ContinuousLinearMap.fst ℝ _ _).comp r1
  let r2 := (ContinuousLinearMap.snd ℝ _ _).comp r1
  let pμ : Z →L[ℝ] (E → ℝ) := (ContinuousLinearMap.fst ℝ _ _).comp r2
  let ps : Z →L[ℝ] (Vs → ℝ) := (ContinuousLinearMap.fst ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp r2)
  let j := G.dstWithdrawal k
  let pdst : Z →L[ℝ] ℝ := (ContinuousLinearMap.proj j).comp pρ
  let pμk : Z →L[ℝ] ℝ := (ContinuousLinearMap.proj k).comp pμ
  let pφk : Z →L[ℝ] ℝ := (ContinuousLinearMap.proj k).comp pφ
  let psrc : Z →L[ℝ] ℝ := match G.src k with
    | Sum.inl i => (ContinuousLinearMap.proj i).comp ps
    | Sum.inr j' => (ContinuousLinearMap.proj j').comp pρ
  have hpsrc : ∀ z : Z, psrc z = Sum.elim z.2.2.2.1 z.1 (G.src k) := by
    intro z; dsimp only [psrc]; rcases h : G.src k with i | j' <;> rfl
  have hpress := ((pdst.hasFDerivAt (x := zBar)).sub
    ((pμk.hasFDerivAt (x := zBar)).mul (psrc.hasFDerivAt (x := zBar)))).const_mul
    (-(G.soundSpeed ^ 2 / G.length k))
  have hquad := HasDerivAt.comp_hasFDerivAt zBar (hasDerivAt_self_mul_abs (pφk zBar))
    (pφk.hasFDerivAt (x := zBar))
  have hinv := HasDerivAt.comp_hasFDerivAt zBar (hasDerivAt_inv (x := pdst zBar) (hρBar j).ne')
    (pdst.hasFDerivAt (x := zBar))
  have htot := hpress.sub ((hquad.mul hinv).const_mul (G.friction k / (2 * G.diameter k)))
  have hfun : (fun z : Z ↦ G.nonlinearStateRhs z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (Sum.inr k)) =
      fun z : Z ↦ -(G.soundSpeed ^ 2 / G.length k) * (pdst z - pμk z * psrc z) -
        (G.friction k / (2 * G.diameter k)) * ((pφk z * |pφk z|) * (pdst z)⁻¹) := by
    ext z; rw [nonlinearStateRhs_inr, G.nonlinearFluxRhs_apply, ← hpsrc z]
    change _ = -(G.soundSpeed ^ 2 / G.length k) * (z.1 j - z.2.2.1 k * psrc z) -
      (G.friction k / (2 * G.diameter k)) * ((z.2.1 k * |z.2.1 k|) * (z.1 j)⁻¹); ring
  rw [hfun]; refine htot.congr_fderiv (ContinuousLinearMap.ext fun ⟨dρ, dφ, dμ, ds, dw⟩ ↦ ?_)
  change _ = G.nonlinearStateFDeriv ρBar φBar μBar sBar (dρ, dφ, dμ, ds, dw) (Sum.inr k)
  rw [G.nonlinearStateFDeriv_apply_inr]
  have hd : G.diameter k ≠ 0 := G.diameter_ne_zero k
  have hρk : ρBar j ≠ 0 := (hρBar j).ne'
  simp only [FunLike.coe_sub, FunLike.coe_add, FunLike.coe_smul, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, hpsrc (dρ, dφ, dμ, ds, dw), hpsrc zBar, nominalAlpha_apply_self,
    nominalBeta_apply_self]
  change -(G.soundSpeed ^ 2 / G.length k) * (dρ j - (μBar k * (ds ⊕ᵥ dρ) (G.src k) +
      (sBar ⊕ᵥ ρBar) (G.src k) * dμ k)) - G.friction k / (2 * G.diameter k) *
      (φBar k * |φBar k| * (-(ρBar j ^ 2)⁻¹ * dρ j) + (ρBar j)⁻¹ * (2 * |φBar k| * dφ k)) = _
  dsimp only [j] at hρk ⊢
  field_simp; ring

/-- Exact Fréchet linearization theorem: at any nominal tuple
$(\overline{\bm{\rho}}, \overline{\varphi}, \overline{\mu}, \overline{\bm{s}}, \overline{\bm{w}})$
with $\overline{\bm{\rho}}_j > 0$, `G.nonlinearStateRhs` has Fréchet derivative
`G.nonlinearStateFDeriv ρBar φBar μBar sBar` and its first-order Taylor expansion equals
`G.linearStateRhs ρBar φBar μBar sBar ρ φ μ s w` identically. -/
theorem hasFDerivAt_nonlinearStateRhs {ρBar : Vw → ℝ} (hρBar : ∀ j : Vw, 0 < ρBar j)
    (φBar μBar : E → ℝ) (sBar : Vs → ℝ) (wBar : Vw → ℝ) :
    HasFDerivAt
        (fun z : (Vw → ℝ) × (E → ℝ) × (E → ℝ) × (Vs → ℝ) × (Vw → ℝ) ↦
          G.nonlinearStateRhs z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
        (G.nonlinearStateFDeriv ρBar φBar μBar sBar) (ρBar, φBar, μBar, sBar, wBar) ∧
      ∀ (ρ : Vw → ℝ) (φ μ : E → ℝ) (s : Vs → ℝ) (w : Vw → ℝ),
        G.nonlinearStateRhs ρBar φBar μBar sBar wBar +
          G.nonlinearStateFDeriv ρBar φBar μBar sBar
            ((ρ, φ, μ, s, w) - (ρBar, φBar, μBar, sBar, wBar)) =
        G.linearStateRhs ρBar φBar μBar sBar ρ φ μ s w := by
  refine ⟨hasFDerivAt_pi'' fun u ↦ ?_, fun ρ φ μ s w ↦ ?_⟩
  · rcases u with j | k
    · let L₁ :=
        (ContinuousLinearMap.proj (Sum.inl j)).comp (G.nonlinearStateFDeriv ρBar φBar μBar sBar)
      have hfun : (fun z : (Vw → ℝ) × (E → ℝ) × (E → ℝ) × (Vs → ℝ) × (Vw → ℝ) ↦
          G.nonlinearStateRhs z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (Sum.inl j)) = L₁ := by
        ext ⟨dρ, dφ, dμ, ds, dw⟩
        change G.nonlinearDensityRhs dφ dw j =
          G.nonlinearStateFDeriv ρBar φBar μBar sBar (dρ, dφ, dμ, ds, dw) (Sum.inl j)
        rw [G.nonlinearStateFDeriv_apply_inl, nonlinearDensityRhs_def, Matrix.mulVec_sub,
          Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [hfun]; exact L₁.hasFDerivAt
    · exact G.hasFDerivAt_nonlinearStateRhs_inr hρBar φBar μBar sBar wBar k
  · ext u; rcases u with j | k
    · change G.nonlinearDensityRhs φBar wBar j + G.nonlinearStateFDeriv ρBar φBar μBar sBar
          (ρ - ρBar, φ - φBar, μ - μBar, s - sBar, w - wBar) (Sum.inl j) =
        G.linearStateRhs ρBar φBar μBar sBar ρ φ μ s w (Sum.inl j)
      rw [G.nonlinearStateFDeriv_apply_inl, linearStateRhs_def, G.stateMatrix_mulVec_sumElim]
      simp only [nonlinearDensityRhs_def, nominalOffset_inl, Pi.add_apply, Pi.sub_apply,
        Sum.elim_inl, Matrix.mulVec_sub, ← Matrix.mulVec_mulVec, add_zero]; ring
    · change G.nonlinearFluxRhs ρBar φBar μBar sBar k + G.nonlinearStateFDeriv ρBar φBar μBar sBar
          (ρ - ρBar, φ - φBar, μ - μBar, s - sBar, w - wBar) (Sum.inr k) =
        G.linearStateRhs ρBar φBar μBar sBar ρ φ μ s w (Sum.inr k)
      have hαBar : ((G.nominalAlpha ρBar φBar * G.posIncidence) *ᵥ ρBar) k =
          G.nominalAlpha ρBar φBar k k * ρBar (G.dstWithdrawal k) := by
        rw [← Matrix.mulVec_mulVec]; nth_rw 1 [G.nominalAlpha_eq_diagonal]
        rw [Matrix.mulVec_diagonal, G.nominalAlpha_apply_self, posIncidence_mulVec_apply]
      have hβBar : (G.nominalBeta ρBar φBar *ᵥ φBar) k = G.nominalBeta ρBar φBar k k * φBar k := by
        nth_rw 1 [G.nominalBeta_eq_diagonal]; rw [Matrix.mulVec_diagonal, G.nominalBeta_apply_self]
      have hKBar :
          (G.frictionMatrix *ᵥ (fun k' ↦ φBar k' * |φBar k'| / (G.posIncidence *ᵥ ρBar) k')) k =
            (G.friction k / (2 * G.diameter k)) *
              (φBar k * |φBar k| / ρBar (G.dstWithdrawal k)) := by
        rw [frictionMatrix_def, Matrix.mulVec_diagonal, posIncidence_mulVec_apply]
      have hsrc_sub : Sum.elim (s - sBar) (ρ - ρBar) (G.src k) =
          Sum.elim s ρ (G.src k) - Sum.elim sBar ρBar (G.src k) := by cases G.src k <;> rfl
      have hsub_in : (G.lengthMatrix⁻¹ *ᵥ (G.supplyIncidence μ *ᵥ sBar +
            G.withdrawalIncidence μ *ᵥ ρBar + G.supplyIncidence μBar *ᵥ s)) k =
          (ρBar (G.dstWithdrawal k) - μ k * Sum.elim sBar ρBar (G.src k) -
            μBar k * (Sum.elim s ρ (G.src k) - Sum.elim (0 : Vs → ℝ) ρ (G.src k))) /
            G.length k := by
        rw [G.inv_lengthMatrix, Matrix.mulVec_diagonal, div_eq_inv_mul]; congr 1
        have h1 := G.withdrawalIncidence_mulVec_add_supplyIncidence_mulVec_apply μ ρBar sBar k
        have h2 := G.withdrawalIncidence_mulVec_add_supplyIncidence_mulVec_apply μBar ρ s k
        have h3 := G.withdrawalIncidence_mulVec_add_supplyIncidence_mulVec_apply μBar ρ 0 k
        simp only [Matrix.mulVec_zero, add_zero] at h3; simp only [Pi.add_apply] at h1 h2 ⊢
        linarith
      have hBar_in : (G.lengthMatrix⁻¹ *ᵥ
            (G.withdrawalIncidence μBar *ᵥ ρBar + G.supplyIncidence μBar *ᵥ sBar)) k =
          (ρBar (G.dstWithdrawal k) - μBar k * Sum.elim sBar ρBar (G.src k)) / G.length k := by
        rw [G.inv_lengthMatrix, Matrix.mulVec_diagonal,
          G.withdrawalIncidence_mulVec_add_supplyIncidence_mulVec_apply]; ring
      rw [G.nonlinearFluxRhs_apply, G.nonlinearStateFDeriv_apply_inr, linearStateRhs_def,
        nominalOffset_def]
      simp only [Pi.add_apply, Pi.sub_apply, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
      rw [G.stateMatrix_mulVec_sumElim_inr, hsub_in, hBar_in, hKBar, hαBar, hβBar, hsrc_sub]
      have hl : G.length k ≠ 0 := G.length_ne_zero k
      field_simp; ring

/-- At fixed $(\overline{\mu}, \overline{\bm{s}}, \bm{w})$, the Fréchet derivative of the joint
state vector field at any positive-density nominal state `Sum.elim ρBar φBar` is multiplication by
`G.stateMatrix ρBar φBar μBar`. -/
theorem hasFDerivAt_nonlinearStateRhs_sumElim {ρBar : Vw → ℝ} (hρBar : ∀ j : Vw, 0 < ρBar j)
    (φBar μBar : E → ℝ) (sBar : Vs → ℝ) (w : Vw → ℝ) :
    HasFDerivAt
      (fun x : Vw ⊕ E → ℝ ↦
        G.nonlinearStateRhs (fun j ↦ x (Sum.inl j)) (fun k ↦ x (Sum.inr k)) μBar sBar w)
      (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (G.stateMatrix ρBar φBar μBar)))
      (Sum.elim ρBar φBar) := by
  let inlMap : (Vw ⊕ E → ℝ) →L[ℝ] (Vw → ℝ) :=
    ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.proj (Sum.inl j)
  let inrMap : (Vw ⊕ E → ℝ) →L[ℝ] (E → ℝ) :=
    ContinuousLinearMap.pi fun k ↦ ContinuousLinearMap.proj (Sum.inr k)
  let embed : (Vw ⊕ E → ℝ) → (Vw → ℝ) × (E → ℝ) × (E → ℝ) × (Vs → ℝ) × (Vw → ℝ) :=
    fun x ↦ (inlMap x, inrMap x, μBar, sBar, w)
  let embedDeriv : (Vw ⊕ E → ℝ) →L[ℝ] (Vw → ℝ) × (E → ℝ) × (E → ℝ) × (Vs → ℝ) × (Vw → ℝ) :=
    inlMap.prod (inrMap.prod (0 : (Vw ⊕ E → ℝ) →L[ℝ] (E → ℝ) × (Vs → ℝ) × (Vw → ℝ)))
  have hembed : HasFDerivAt embed embedDeriv (Sum.elim ρBar φBar) :=
    inlMap.hasFDerivAt.prodMk (inrMap.hasFDerivAt.prodMk
      (hasFDerivAt_const (μBar, sBar, w) (Sum.elim ρBar φBar)))
  have hembed_pt : embed (Sum.elim ρBar φBar) = (ρBar, φBar, μBar, sBar, w) := by ext <;> rfl
  have hmain := (G.hasFDerivAt_nonlinearStateRhs hρBar φBar μBar sBar w).1
  rw [← hembed_pt] at hmain
  refine (hmain.comp (Sum.elim ρBar φBar) hembed).congr_fderiv (ContinuousLinearMap.ext fun x ↦ ?_)
  have hrhs : G.stateMatrix ρBar φBar μBar *ᵥ x =
      G.stateMatrix ρBar φBar μBar *ᵥ Sum.elim (inlMap x) (inrMap x) := by
    congr 1; ext v; rcases v with j | k <;> rfl
  ext u; rcases u with j | k
  · change G.nonlinearStateFDeriv ρBar φBar μBar sBar (inlMap x, inrMap x, 0, 0, 0) (Sum.inl j) =
      (G.stateMatrix ρBar φBar μBar *ᵥ x) (Sum.inl j)
    rw [hrhs, G.nonlinearStateFDeriv_apply_inl, G.stateMatrix_mulVec_sumElim]; simp
  · change G.nonlinearStateFDeriv ρBar φBar μBar sBar (inlMap x, inrMap x, 0, 0, 0) (Sum.inr k) =
      (G.stateMatrix ρBar φBar μBar *ᵥ x) (Sum.inr k)
    rw [hrhs, G.nonlinearStateFDeriv_apply_inr, G.stateMatrix_mulVec_sumElim_inr, Pi.zero_apply]
    have hl : G.length k ≠ 0 := G.length_ne_zero k
    field_simp; ring

end FrechetLinearization

end GasNetwork

end Papers.arxiv_2305_06658
