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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2305_06658.Defs
public import Papers.arxiv_2305_06658.TransferMatrix

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuous Network IBVP, Lumped-Element Spatial Integration, and Graph Refinement

This module formalizes the continuous initial-boundary-value problem (IBVP) for isothermal natural
gas flow on a directed pipeline network, constructs a steady-state subsonic continuous PDE
counterexample with positive nodal withdrawals on which the lumped-element mass matrix is singular,
derives the lumped-element semi-discretization from spatial Fundamental-Theorem-of-Calculus
integration along each pipe segment, formalizes topological edge-subdivision refinement of a
`GasNetwork`, and verifies the 5-node cyclic benchmark network and its $95 \times 95$ spatially
refined state-space dimension from Baker, Shivakumar, Armbruster, Platte, and Zlotnik,
*Linear System Analysis and Optimal Control of Natural Gas Dynamics in Pipeline Networks*
(`arXiv:2305.06658v6`).

## Main declarations

* `GasNetwork.pipeParams`, `GasNetwork.inletNodeDensity`, `GasNetwork.IsContinuousNetworkIBVP`,
  `GasNetwork.IsSubsonicContinuousNetworkIBVP`,
  `GasNetwork.hasIncomingAtWithdrawals_of_isContinuousNetworkIBVP_pos_inlet_flux`.
* `GasNetwork.steadyCounterexampleNet`, `GasNetwork.steadyCounterexampleNodeDensity`,
  `GasNetwork.steadyCounterexampleEdgeFlux`, `GasNetwork.steadyCounterexampleEdgeDensity`,
  `GasNetwork.steadyCounterexampleWithdrawal`,
  `GasNetwork.steadyCounterexampleNet_isSubsonicContinuousNetworkIBVP`,
  `GasNetwork.steadyCounterexampleNet_massMatrix_diag_eq_zero`,
  `GasNetwork.exists_subsonic_steady_ibvp_massMatrix_diag_eq_zero`.
* `GasNetwork.spatial_integral_simplified_pde`,
  `GasNetwork.isDiscretizedDAETrajectory_of_lumped_quadrature`.
* `GasNetwork.RefinedVw`, `GasNetwork.RefinedEdge`, `GasNetwork.refinedSrc`,
  `GasNetwork.refinedDst`, `GasNetwork.refineGasNetwork`, `GasNetwork.refineGasNetwork_length_le`,
  `GasNetwork.uniformSubdiv`, `GasNetwork.refineGasNetwork_uniformSubdiv_length_le`,
  `GasNetwork.hasIncomingAtWithdrawals_refineGasNetwork_iff`,
  `GasNetwork.card_refinedVw_and_edge_singlePipe`.
* `GasNetwork.fiveNodeCyclicNetwork`, `GasNetwork.fiveNodeCyclicSubdiv`,
  `GasNetwork.fiveNodeCyclicRefined`, `GasNetwork.fiveNodeCyclicRefined_length`,
  `GasNetwork.card_fiveNodeCyclic_refinedEdge`, `GasNetwork.card_fiveNodeCyclic_refinedVw`,
  `GasNetwork.card_fiveNodeCyclic_stateSpace`,
  `GasNetwork.hasIncomingAtWithdrawals_fiveNodeCyclicRefined`.

## Source correspondence

* Section 3 (`sec:network`), `eq:net_flow`, `eq:boundary_conditions` (`eq:bc1`, `eq:bc2`, `eq:bc`),
  `ic`: `GasNetwork.pipeParams`, `GasNetwork.inletNodeDensity`,
  `GasNetwork.IsContinuousNetworkIBVP`, `GasNetwork.IsSubsonicContinuousNetworkIBVP`.
* Section 4 (`sec:discretization`), `eq:lumped_integration`, `eq:dis_net` (`eq:dis1`, `eq:dis2`),
  Proposition 1: `GasNetwork.exists_subsonic_steady_ibvp_massMatrix_diag_eq_zero`,
  `GasNetwork.spatial_integral_simplified_pde`,
  `GasNetwork.isDiscretizedDAETrajectory_of_lumped_quadrature`, `GasNetwork.refineGasNetwork`,
  `GasNetwork.uniformSubdiv`, `GasNetwork.hasIncomingAtWithdrawals_refineGasNetwork_iff`.
* Section 6.2 (Proposition 3) and Section 9.1 (`sec:results`, `fig:mpc_cyclic`):
  `GasNetwork.card_refinedVw_and_edge_singlePipe`, `GasNetwork.fiveNodeCyclicNetwork`,
  `GasNetwork.fiveNodeCyclicRefined`, `GasNetwork.card_fiveNodeCyclic_stateSpace`.

## Formalization notes

* In Section 4 (`sec:discretization`), Proposition 1 asserts for any connected, loopless directed
  network satisfying the supply-outgoing convention of `sec:network` that every diagonal entry of
  $\Lambda = Q_\ell^T X L Q_\ell$ is positive. Even when the network admits an exact subsonic
  steady-state classical solution of `eq:net_flow`--`ic` with $\mu \equiv 1$ and $w_j > 0$ at every
  withdrawal node, a withdrawal node with only outgoing pipes (carrying negative signed flux) has
  $\Lambda_{j,j} = 0$ (`GasNetwork.exists_subsonic_steady_ibvp_massMatrix_diag_eq_zero`). By
  `GasNetwork.hasIncomingAtWithdrawals_refineGasNetwork_iff`, spatial edge refinement preserves
  `GasNetwork.HasIncomingAtWithdrawals` in both directions.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2305_06658

namespace GasNetwork

/-! ### Part 1: Pipe Parameter Bridge and Continuous Network IBVP -/

section ContinuousIBVP
variable {Vs Vw E : Type*}

/-- Extraction of the single-pipe physical parameter bundle `PipeParams` for edge `k` of `G`. -/
def pipeParams (G : GasNetwork Vs Vw E) (k : E) : PipeParams :=
  ⟨G.length k, G.diameter k, G.friction k, G.soundSpeed,
    G.length_pos k, G.diameter_pos k, G.friction_pos k, G.soundSpeed_pos⟩

lemma pipeParams_def (G : GasNetwork Vs Vw E) (k : E) :
    G.pipeParams k = ⟨G.length k, G.diameter k, G.friction k, G.soundSpeed,
      G.length_pos k, G.diameter_pos k, G.friction_pos k, G.soundSpeed_pos⟩ := rfl
@[simp, grind =] lemma pipeParams_length (G : GasNetwork Vs Vw E) (k : E) :
    (G.pipeParams k).length = G.length k := rfl
@[simp, grind =] lemma pipeParams_diameter (G : GasNetwork Vs Vw E) (k : E) :
    (G.pipeParams k).diameter = G.diameter k := rfl
@[simp, grind =] lemma pipeParams_friction (G : GasNetwork Vs Vw E) (k : E) :
    (G.pipeParams k).friction = G.friction k := rfl
@[simp, grind =] lemma pipeParams_soundSpeed (G : GasNetwork Vs Vw E) (k : E) :
    (G.pipeParams k).soundSpeed = G.soundSpeed := rfl
/-- Cross-sectional area of `G.pipeParams k` equals `G.area k`. -/
@[grind =] lemma pipeParams_area (G : GasNetwork Vs Vw E) (k : E) :
    (G.pipeParams k).area = G.area k := by rw [PipeParams.area_def, area_def, pipeParams_diameter]
@[simp, grind =] lemma pipeParams_darcyCoeff (G : GasNetwork Vs Vw E) (k : E) :
    (G.pipeParams k).darcyCoeff = G.friction k / (2 * G.diameter k) := by
  rw [PipeParams.darcyCoeff_def, pipeParams_friction, pipeParams_diameter]

/-- Evaluation of `darcyFriction` on `G.pipeParams k` in terms of edge parameters of `G`. -/
theorem darcyFriction_pipeParams (G : GasNetwork Vs Vw E) (k : E) (ρ φ : ℝ) :
    darcyFriction (G.pipeParams k) ρ φ =
      -(G.friction k / (2 * G.diameter k)) * (φ * |φ| / ρ) := by
  rw [darcyFriction_def, pipeParams_friction, pipeParams_diameter]

/-- Suction-side nodal density $(\bm{s} \oplus \bm{\rho})_{\mathrm{src}(k)}$ at the inlet node of
directed pipeline edge `k`. -/
def inletNodeDensity (G : GasNetwork Vs Vw E) (s : Vs → ℝ) (ρNode : Vw → ℝ) (k : E) : ℝ :=
  Sum.elim s ρNode (G.src k)

lemma inletNodeDensity_def (G : GasNetwork Vs Vw E) (s : Vs → ℝ) (ρNode : Vw → ℝ) (k : E) :
    G.inletNodeDensity s ρNode k = Sum.elim s ρNode (G.src k) := rfl
@[simp] lemma inletNodeDensity_of_src_eq_inl {G : GasNetwork Vs Vw E} {s : Vs → ℝ}
    {ρNode : Vw → ℝ} {k : E} {i : Vs} (h : G.src k = Sum.inl i) :
    G.inletNodeDensity s ρNode k = s i := by rw [inletNodeDensity_def, h, Sum.elim_inl]
@[simp] lemma inletNodeDensity_of_src_eq_inr {G : GasNetwork Vs Vw E} {s : Vs → ℝ}
    {ρNode : Vw → ℝ} {k : E} {j : Vw} (h : G.src k = Sum.inr j) :
    G.inletNodeDensity s ρNode k = ρNode j := by rw [inletNodeDensity_def, h, Sum.elim_inr]

/-- Whenever supply and withdrawal densities are positive, `inletNodeDensity` is positive. -/
theorem inletNodeDensity_pos {G : GasNetwork Vs Vw E} {s : Vs → ℝ} {ρNode : Vw → ℝ}
    (hs : ∀ i : Vs, 0 < s i) (hρ : ∀ j : Vw, 0 < ρNode j) (k : E) :
    0 < G.inletNodeDensity s ρNode k := by
  rw [inletNodeDensity_def]; rcases G.src k with i | j; exacts [hs i, hρ j]

/-- Classical positive-density solution of the continuous gas pipeline network
initial-boundary-value problem on `[0, T]` with inertia parameter `δ`: simplified isothermal flow
PDEs on every pipe `k`, admissible compressor boost ratios, positive supply and withdrawal-node
densities, inlet compression and outlet pressure-continuity boundary conditions, mass-flow
conservation at every withdrawal node, and prescribed spatial initial profiles at `t = 0`. -/
def IsContinuousNetworkIBVP [Fintype E] [DecidableEq (Vs ⊕ Vw)] (G : GasNetwork Vs Vw E)
    (δ T : ℝ) (μ : ℝ → E → ℝ) (s : ℝ → Vs → ℝ) (w : ℝ → Vw → ℝ) (ρInit φInit : E → ℝ → ℝ)
    (ρNode : ℝ → Vw → ℝ) (ρEdge φEdge : E → ℝ → ℝ → ℝ) : Prop :=
  0 ≤ T ∧ (∀ k : E, IsSimplifiedPipeSolution (G.pipeParams k) δ T (ρEdge k) (φEdge k)) ∧
    (∀ t ∈ Set.Icc 0 T, G.IsAdmissibleCompressor (μ t) ∧ (∀ i : Vs, 0 < s t i) ∧
      (∀ j : Vw, 0 < ρNode t j) ∧
      (∀ k : E, ρEdge k t 0 = μ t k * G.inletNodeDensity (s t) (ρNode t) k) ∧
      (∀ k : E, ρEdge k t (G.length k) = ρNode t (G.dstWithdrawal k)) ∧
      (∀ j : Vw, w t j = (∑ k ∈ G.incomingEdges (Sum.inr j), G.area k * φEdge k t (G.length k)) -
        ∑ k ∈ G.outgoingEdges (Sum.inr j), G.area k * φEdge k t 0)) ∧
    (∀ k : E, ∀ x ∈ Set.Icc 0 (G.length k), ρEdge k 0 x = ρInit k x ∧ φEdge k 0 x = φInit k x)

lemma isContinuousNetworkIBVP_def [Fintype E] [DecidableEq (Vs ⊕ Vw)] (G : GasNetwork Vs Vw E)
    (δ T : ℝ) (μ : ℝ → E → ℝ) (s : ℝ → Vs → ℝ) (w : ℝ → Vw → ℝ) (ρInit φInit : E → ℝ → ℝ)
    (ρNode : ℝ → Vw → ℝ) (ρEdge φEdge : E → ℝ → ℝ → ℝ) :
    G.IsContinuousNetworkIBVP δ T μ s w ρInit φInit ρNode ρEdge φEdge =
      (0 ≤ T ∧ (∀ k : E, IsSimplifiedPipeSolution (G.pipeParams k) δ T (ρEdge k) (φEdge k)) ∧
        (∀ t ∈ Set.Icc 0 T, G.IsAdmissibleCompressor (μ t) ∧ (∀ i : Vs, 0 < s t i) ∧
          (∀ j : Vw, 0 < ρNode t j) ∧
          (∀ k : E, ρEdge k t 0 = μ t k * G.inletNodeDensity (s t) (ρNode t) k) ∧
          (∀ k : E, ρEdge k t (G.length k) = ρNode t (G.dstWithdrawal k)) ∧
          (∀ j : Vw, w t j =
            (∑ k ∈ G.incomingEdges (Sum.inr j), G.area k * φEdge k t (G.length k)) -
              ∑ k ∈ G.outgoingEdges (Sum.inr j), G.area k * φEdge k t 0)) ∧
        (∀ k : E, ∀ x ∈ Set.Icc 0 (G.length k),
          ρEdge k 0 x = ρInit k x ∧ φEdge k 0 x = φInit k x)) := rfl

@[simp, grind =] lemma isContinuousNetworkIBVP_iff [Fintype E] [DecidableEq (Vs ⊕ Vw)]
    (G : GasNetwork Vs Vw E) (δ T : ℝ) (μ : ℝ → E → ℝ) (s : ℝ → Vs → ℝ) (w : ℝ → Vw → ℝ)
    (ρInit φInit : E → ℝ → ℝ) (ρNode : ℝ → Vw → ℝ) (ρEdge φEdge : E → ℝ → ℝ → ℝ) :
    G.IsContinuousNetworkIBVP δ T μ s w ρInit φInit ρNode ρEdge φEdge ↔
      0 ≤ T ∧ (∀ k : E, IsSimplifiedPipeSolution (G.pipeParams k) δ T (ρEdge k) (φEdge k)) ∧
        (∀ t ∈ Set.Icc 0 T, G.IsAdmissibleCompressor (μ t) ∧ (∀ i : Vs, 0 < s t i) ∧
          (∀ j : Vw, 0 < ρNode t j) ∧
          (∀ k : E, ρEdge k t 0 = μ t k * G.inletNodeDensity (s t) (ρNode t) k) ∧
          (∀ k : E, ρEdge k t (G.length k) = ρNode t (G.dstWithdrawal k)) ∧
          (∀ j : Vw, w t j =
            (∑ k ∈ G.incomingEdges (Sum.inr j), G.area k * φEdge k t (G.length k)) -
              ∑ k ∈ G.outgoingEdges (Sum.inr j), G.area k * φEdge k t 0)) ∧
        (∀ k : E, ∀ x ∈ Set.Icc 0 (G.length k),
          ρEdge k 0 x = ρInit k x ∧ φEdge k 0 x = φInit k x) := Iff.rfl

/-- Classical subsonic solution of the continuous gas pipeline network IBVP on `[0, T]`, adding
`|\varphi_k(t, x) / \rho_k(t, x)| < \sigma` everywhere along every pipe. -/
def IsSubsonicContinuousNetworkIBVP [Fintype E] [DecidableEq (Vs ⊕ Vw)] (G : GasNetwork Vs Vw E)
    (δ T : ℝ) (μ : ℝ → E → ℝ) (s : ℝ → Vs → ℝ) (w : ℝ → Vw → ℝ) (ρInit φInit : E → ℝ → ℝ)
    (ρNode : ℝ → Vw → ℝ) (ρEdge φEdge : E → ℝ → ℝ → ℝ) : Prop :=
  G.IsContinuousNetworkIBVP δ T μ s w ρInit φInit ρNode ρEdge φEdge ∧
    ∀ k : E, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc 0 (G.length k),
      |φEdge k t x / ρEdge k t x| < G.soundSpeed

lemma isSubsonicContinuousNetworkIBVP_def [Fintype E] [DecidableEq (Vs ⊕ Vw)]
    (G : GasNetwork Vs Vw E) (δ T : ℝ) (μ : ℝ → E → ℝ) (s : ℝ → Vs → ℝ) (w : ℝ → Vw → ℝ)
    (ρInit φInit : E → ℝ → ℝ) (ρNode : ℝ → Vw → ℝ) (ρEdge φEdge : E → ℝ → ℝ → ℝ) :
    G.IsSubsonicContinuousNetworkIBVP δ T μ s w ρInit φInit ρNode ρEdge φEdge =
      (G.IsContinuousNetworkIBVP δ T μ s w ρInit φInit ρNode ρEdge φEdge ∧
        ∀ k : E, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc 0 (G.length k),
          |φEdge k t x / ρEdge k t x| < G.soundSpeed) := rfl
@[simp, grind =] lemma isSubsonicContinuousNetworkIBVP_iff [Fintype E] [DecidableEq (Vs ⊕ Vw)]
    (G : GasNetwork Vs Vw E) (δ T : ℝ) (μ : ℝ → E → ℝ) (s : ℝ → Vs → ℝ) (w : ℝ → Vw → ℝ)
    (ρInit φInit : E → ℝ → ℝ) (ρNode : ℝ → Vw → ℝ) (ρEdge φEdge : E → ℝ → ℝ → ℝ) :
    G.IsSubsonicContinuousNetworkIBVP δ T μ s w ρInit φInit ρNode ρEdge φEdge ↔
      G.IsContinuousNetworkIBVP δ T μ s w ρInit φInit ρNode ρEdge φEdge ∧
        ∀ k : E, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc 0 (G.length k),
          |φEdge k t x / ρEdge k t x| < G.soundSpeed := Iff.rfl

/-- Every subsonic continuous network IBVP solution satisfies `IsContinuousNetworkIBVP`. -/
theorem IsSubsonicContinuousNetworkIBVP.isContinuousNetworkIBVP [Fintype E] [DecidableEq (Vs ⊕ Vw)]
    {G : GasNetwork Vs Vw E} {δ T : ℝ} {μ : ℝ → E → ℝ} {s : ℝ → Vs → ℝ} {w : ℝ → Vw → ℝ}
    {ρInit φInit : E → ℝ → ℝ} {ρNode : ℝ → Vw → ℝ} {ρEdge φEdge : E → ℝ → ℝ → ℝ}
    (h : G.IsSubsonicContinuousNetworkIBVP δ T μ s w ρInit φInit ρNode ρEdge φEdge) :
    G.IsContinuousNetworkIBVP δ T μ s w ρInit φInit ρNode ρEdge φEdge := h.1

/-- If a continuous network IBVP solution on a network with at least one supply node exhibits
strictly positive inlet fluxes `0 < φEdge k t 0` and nonnegative withdrawals `0 ≤ w t j` at some
`t ∈ [0, T]`, then every withdrawal node has at least one incoming pipe. -/
theorem hasIncomingAtWithdrawals_of_isContinuousNetworkIBVP_pos_inlet_flux [Fintype E]
    [DecidableEq (Vs ⊕ Vw)] [Nonempty Vs] {G : GasNetwork Vs Vw E} {δ T : ℝ} {μ : ℝ → E → ℝ}
    {s : ℝ → Vs → ℝ} {w : ℝ → Vw → ℝ} {ρInit φInit : E → ℝ → ℝ} {ρNode : ℝ → Vw → ℝ}
    {ρEdge φEdge : E → ℝ → ℝ → ℝ}
    (hIBVP : G.IsContinuousNetworkIBVP δ T μ s w ρInit φInit ρNode ρEdge φEdge) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) (hφ₀ : ∀ k : E, 0 < φEdge k t 0) (hw : ∀ j : Vw, 0 ≤ w t j) :
    G.HasIncomingAtWithdrawals :=
  G.hasIncomingAtWithdrawals_of_pos_flux_balance hφ₀ hw (hIBVP.2.2.1 t ht).2.2.2.2.2

end ContinuousIBVP

/-! ### Part 2: Steady-State Subsonic Continuous PDE Counterexample for Mass-Matrix Positivity -/

/-- Physical 3-node, 2-pipe gas network (`0_s → 0_w ← 1_w`) with 5 km pipes, diameter
$0.5\text{ m}$, friction factor $0.01$, sound speed $377\text{ m/s}$, and no compressors, in which
withdrawal node `1` has only an outgoing pipe to `0_w` and zero incoming pipes. -/
noncomputable def steadyCounterexampleNet : GasNetwork (Fin 1) (Fin 2) (Fin 2) where
  src k := if k = 0 then Sum.inl 0 else Sum.inr 1
  dst _ := Sum.inr 0
  compressors := ∅
  length _ := 5000
  diameter _ := 1 / 2
  friction _ := 1 / 100
  soundSpeed := 377
  loopless k := by fin_cases k <;> decide
  supply_outgoing _ _ h := by cases h
  connected := (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    ⟨(Sum.inr 0 : Fin 1 ⊕ Fin 2), fun u ↦ by
      rcases u with i | j
      · fin_cases i; exact SimpleGraph.Adj.reachable
          ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨by decide, Or.inr ⟨0, rfl, rfl⟩⟩)
      · fin_cases j
        · exact SimpleGraph.Reachable.refl _
        · exact SimpleGraph.Adj.reachable
            ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨by decide, Or.inr ⟨1, rfl, rfl⟩⟩)⟩
  length_pos _ := by norm_num
  diameter_pos _ := by norm_num
  friction_pos _ := by norm_num
  soundSpeed_pos := by norm_num

@[simp, grind =] lemma steadyCounterexampleNet_src (k : Fin 2) :
    steadyCounterexampleNet.src k = if k = 0 then Sum.inl 0 else Sum.inr 1 := rfl
@[simp, grind =] lemma steadyCounterexampleNet_dst (k : Fin 2) :
    steadyCounterexampleNet.dst k = Sum.inr 0 := rfl
@[simp, grind =] lemma steadyCounterexampleNet_dstWithdrawal (k : Fin 2) :
    steadyCounterexampleNet.dstWithdrawal k = 0 :=
  (steadyCounterexampleNet.dstWithdrawal_eq_iff (k := k) (j := 0)).mpr rfl
@[simp, grind =] lemma steadyCounterexampleNet_compressors :
    steadyCounterexampleNet.compressors = ∅ := rfl
@[simp, grind =] lemma steadyCounterexampleNet_length (k : Fin 2) :
    steadyCounterexampleNet.length k = 5000 := rfl
@[simp, grind =] lemma steadyCounterexampleNet_diameter (k : Fin 2) :
    steadyCounterexampleNet.diameter k = 1 / 2 := rfl
@[simp, grind =] lemma steadyCounterexampleNet_friction (k : Fin 2) :
    steadyCounterexampleNet.friction k = 1 / 100 := rfl
@[simp, grind =] lemma steadyCounterexampleNet_soundSpeed :
    steadyCounterexampleNet.soundSpeed = 377 := rfl

/-- Exact stationary withdrawal-node densities for `steadyCounterexampleNet` under supply density
`40` at `0_s`, mass flux `+20` along pipe `0` (`0_s → 0_w`), and mass flux `-10` along pipe `1`. -/
noncomputable def steadyCounterexampleNodeDensity (j : Fin 2) : ℝ :=
  let P₀ := steadyCounterexampleNet.pipeParams 0
  let ρw₀ := steadyPipeDensity P₀ 40 20 5000
  if j = 0 then ρw₀ else steadyPipeDensity P₀ ρw₀ 10 5000

lemma steadyCounterexampleNodeDensity_def (j : Fin 2) :
    steadyCounterexampleNodeDensity j =
      if j = 0 then steadyPipeDensity (steadyCounterexampleNet.pipeParams 0) 40 20 5000
      else steadyPipeDensity (steadyCounterexampleNet.pipeParams 0)
        (steadyPipeDensity (steadyCounterexampleNet.pipeParams 0) 40 20 5000) 10 5000 := rfl
@[simp, grind =] lemma steadyCounterexampleNodeDensity_zero : steadyCounterexampleNodeDensity 0 =
    steadyPipeDensity (steadyCounterexampleNet.pipeParams 0) 40 20 5000 := rfl
@[simp, grind =] lemma steadyCounterexampleNodeDensity_one : steadyCounterexampleNodeDensity 1 =
    steadyPipeDensity (steadyCounterexampleNet.pipeParams 0)
      (steadyCounterexampleNodeDensity 0) 10 5000 := rfl

/-- Constant mass fluxes `+20` on pipe `0` and `-10` on pipe `1` of `steadyCounterexampleNet`. -/
def steadyCounterexampleEdgeFlux (k : Fin 2) : ℝ := if k = 0 then 20 else -10

lemma steadyCounterexampleEdgeFlux_def (k : Fin 2) :
    steadyCounterexampleEdgeFlux k = if k = 0 then 20 else -10 := rfl
@[simp, grind =] lemma steadyCounterexampleEdgeFlux_zero :
    steadyCounterexampleEdgeFlux 0 = 20 := rfl
@[simp, grind =] lemma steadyCounterexampleEdgeFlux_one :
    steadyCounterexampleEdgeFlux 1 = -10 := rfl

/-- Exact steady-state axial density profiles along each pipe of `steadyCounterexampleNet`. -/
noncomputable def steadyCounterexampleEdgeDensity (k : Fin 2) (x : ℝ) : ℝ :=
  if k = 0 then steadyPipeDensity (steadyCounterexampleNet.pipeParams 0) 40 20 x
  else steadyPipeDensity (steadyCounterexampleNet.pipeParams 1)
    (steadyCounterexampleNodeDensity 1) (-10) x

lemma steadyCounterexampleEdgeDensity_def (k : Fin 2) (x : ℝ) :
    steadyCounterexampleEdgeDensity k x =
      if k = 0 then steadyPipeDensity (steadyCounterexampleNet.pipeParams 0) 40 20 x
      else steadyPipeDensity (steadyCounterexampleNet.pipeParams 1)
        (steadyCounterexampleNodeDensity 1) (-10) x := rfl
@[simp, grind =] lemma steadyCounterexampleEdgeDensity_zero (x : ℝ) :
    steadyCounterexampleEdgeDensity 0 x =
      steadyPipeDensity (steadyCounterexampleNet.pipeParams 0) 40 20 x := rfl
@[simp, grind =] lemma steadyCounterexampleEdgeDensity_one (x : ℝ) :
    steadyCounterexampleEdgeDensity 1 x = steadyPipeDensity (steadyCounterexampleNet.pipeParams 1)
      (steadyCounterexampleNodeDensity 1) (-10) x := rfl

/-- Positive nodal mass withdrawal rate $10 \chi_0$ at both withdrawal nodes of
`steadyCounterexampleNet`. -/
noncomputable def steadyCounterexampleWithdrawal (_ : Fin 2) : ℝ :=
  10 * steadyCounterexampleNet.area 0

lemma steadyCounterexampleWithdrawal_def (j : Fin 2) :
    steadyCounterexampleWithdrawal j = 10 * steadyCounterexampleNet.area 0 := rfl

/-- Both withdrawal nodes of `steadyCounterexampleNet` have strictly positive mass outflow. -/
theorem steadyCounterexampleWithdrawal_pos (j : Fin 2) : 0 < steadyCounterexampleWithdrawal j :=
  steadyCounterexampleWithdrawal_def j ▸ mul_pos (by norm_num) (steadyCounterexampleNet.area_pos 0)

private lemma steadyCounterexample_bounds :
    let P₀ := steadyCounterexampleNet.pipeParams 0
    let P₁ := steadyCounterexampleNet.pipeParams 1
    (∀ x ∈ Set.Icc (0 : ℝ) 5000, 1599 < (40 : ℝ) ^ 2 -
      (P₀.friction * 20 * |(20 : ℝ)| / (P₀.soundSpeed ^ 2 * P₀.diameter)) * x) ∧
    39 < steadyCounterexampleNodeDensity 0 ∧ 39 < steadyCounterexampleNodeDensity 1 ∧
    steadyCounterexampleNodeDensity 1 ^ 2 =
      steadyCounterexampleNodeDensity 0 ^ 2 -
        ((1 / 100 : ℝ) * 10 * 10 / (377 ^ 2 * (1 / 2))) * 5000 ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 5000, 1521 < steadyCounterexampleNodeDensity 1 ^ 2 -
      (P₁.friction * (-10) * |(-10 : ℝ)| / (P₁.soundSpeed ^ 2 * P₁.diameter)) * x) := by
  intro P₀ P₁
  have hrad0 : ∀ x ∈ Set.Icc (0 : ℝ) 5000, 1599 < (40 : ℝ) ^ 2 -
      (P₀.friction * 20 * |(20 : ℝ)| / (P₀.soundSpeed ^ 2 * P₀.diameter)) * x := fun x ⟨_, hx1⟩ ↦ by
    simp only [P₀, pipeParams_friction, pipeParams_soundSpeed, pipeParams_diameter,
      steadyCounterexampleNet_friction, steadyCounterexampleNet_soundSpeed,
      steadyCounterexampleNet_diameter, abs_of_pos (by norm_num : (0 : ℝ) < 20)]; nlinarith
  have h0_end := hrad0 5000 ⟨by norm_num, le_rfl⟩
  have h0_gt : 39 < steadyCounterexampleNodeDensity 0 := by
    rw [steadyCounterexampleNodeDensity_zero, steadyPipeDensity_def,
      Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 39)]; linarith
  have h0_sq : steadyCounterexampleNodeDensity 0 ^ 2 =
      (40 : ℝ) ^ 2 - ((1 / 100 : ℝ) * 20 * 20 / (377 ^ 2 * (1 / 2))) * 5000 := by
    rw [steadyCounterexampleNodeDensity_zero, steadyPipeDensity_def, Real.sq_sqrt (by linarith)]
    simp
  have hrad1_end : 1599 < steadyCounterexampleNodeDensity 0 ^ 2 -
      (P₀.friction * 10 * |(10 : ℝ)| / (P₀.soundSpeed ^ 2 * P₀.diameter)) * 5000 := by
    rw [h0_sq]; simp only [P₀, pipeParams_friction, pipeParams_soundSpeed, pipeParams_diameter,
      steadyCounterexampleNet_friction, steadyCounterexampleNet_soundSpeed,
      steadyCounterexampleNet_diameter, abs_of_pos (by norm_num : (0 : ℝ) < 10)]; norm_num
  have h1_gt : 39 < steadyCounterexampleNodeDensity 1 := by
    rw [steadyCounterexampleNodeDensity_one, steadyPipeDensity_def,
      Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 39)]; linarith
  have h1_sq : steadyCounterexampleNodeDensity 1 ^ 2 =
      steadyCounterexampleNodeDensity 0 ^ 2 -
        ((1 / 100 : ℝ) * 10 * 10 / (377 ^ 2 * (1 / 2))) * 5000 := by
    rw [steadyCounterexampleNodeDensity_one, steadyPipeDensity_def, Real.sq_sqrt (by linarith)]
    simp
  refine ⟨hrad0, h0_gt, h1_gt, h1_sq, fun x ⟨hx0, _⟩ ↦ ?_⟩
  simp only [P₁, pipeParams_friction, pipeParams_soundSpeed, pipeParams_diameter,
    steadyCounterexampleNet_friction, steadyCounterexampleNet_soundSpeed,
    steadyCounterexampleNet_diameter, abs_of_neg (by norm_num : (-10 : ℝ) < 0)]; nlinarith

/-- For every `δ : ℝ` and `0 ≤ T`, the exact stationary `steadyPipeDensity` and constant-flux
profiles solve `IsSubsonicContinuousNetworkIBVP` on `steadyCounterexampleNet` with bypassed
compressors ($\mu \equiv 1$) and strictly positive withdrawals at both withdrawal nodes. -/
theorem steadyCounterexampleNet_isSubsonicContinuousNetworkIBVP (δ : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    steadyCounterexampleNet.IsSubsonicContinuousNetworkIBVP δ T (fun _ _ ↦ 1) (fun _ _ ↦ 40)
      (fun _ ↦ steadyCounterexampleWithdrawal) steadyCounterexampleEdgeDensity
      (fun k _ ↦ steadyCounterexampleEdgeFlux k) (fun _ ↦ steadyCounterexampleNodeDensity)
      (fun k _ x ↦ steadyCounterexampleEdgeDensity k x)
      (fun k _ _ ↦ steadyCounterexampleEdgeFlux k) := by
  obtain ⟨hrad0, h0_gt, h1_gt, h1_sq, hrad1⟩ := steadyCounterexample_bounds
  have hfin2 : ∀ u : Fin 2, u = 0 ∨ u = 1 := by decide
  rw [isSubsonicContinuousNetworkIBVP_iff, isContinuousNetworkIBVP_iff]
  refine ⟨⟨hT, ?_, ?_, fun _ _ _ ↦ ⟨rfl, rfl⟩⟩, ?_⟩
  · intro k; rcases hfin2 k with rfl | rfl
    · simpa using isSimplifiedPipeSolution_steadyPipeDensity (steadyCounterexampleNet.pipeParams 0)
        δ hT 40 20 fun x hx ↦ lt_trans (by norm_num) (hrad0 x (by simpa using hx))
    · simpa using isSimplifiedPipeSolution_steadyPipeDensity (steadyCounterexampleNet.pipeParams 1)
        δ hT (steadyCounterexampleNodeDensity 1) (-10) fun x hx ↦
          lt_trans (by norm_num) (hrad1 x (by simpa using hx))
  · intro t _
    refine ⟨steadyCounterexampleNet.isAdmissibleCompressor_one, fun _ ↦ by norm_num,
      fun j ↦ by rcases hfin2 j with rfl | rfl <;> linarith, ?_, ?_, ?_⟩
    · intro k; rcases hfin2 k with rfl | rfl
      · rw [steadyCounterexampleEdgeDensity_zero, steadyPipeDensity_def, mul_zero, sub_zero,
          Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 40), inletNodeDensity_def,
          steadyCounterexampleNet_src, ite_eq_left rfl, Sum.elim_inl, one_mul]
      · rw [steadyCounterexampleEdgeDensity_one, steadyPipeDensity_def, mul_zero, sub_zero,
          Real.sqrt_sq (by linarith), inletNodeDensity_def, steadyCounterexampleNet_src,
          ite_eq_right one_ne_zero, Sum.elim_inr, one_mul]
    · intro k; rcases hfin2 k with rfl | rfl
      · rw [steadyCounterexampleNet_length, steadyCounterexampleNet_dstWithdrawal,
          steadyCounterexampleEdgeDensity_zero, steadyCounterexampleNodeDensity_zero]
      · have hrad_eq : steadyCounterexampleNodeDensity 1 ^ 2 -
            (steadyCounterexampleNet.pipeParams 1).friction * (-10) * |(-10 : ℝ)| /
              ((steadyCounterexampleNet.pipeParams 1).soundSpeed ^ 2 *
                (steadyCounterexampleNet.pipeParams 1).diameter) * 5000 =
            steadyCounterexampleNodeDensity 0 ^ 2 := by rw [h1_sq]; simp; ring
        rw [steadyCounterexampleNet_length, steadyCounterexampleNet_dstWithdrawal,
          steadyCounterexampleEdgeDensity_one, steadyPipeDensity_def, hrad_eq,
          Real.sqrt_sq (by linarith)]
    · intro j
      have harea : steadyCounterexampleNet.area 1 = steadyCounterexampleNet.area 0 := by
        rw [area_def, area_def, steadyCounterexampleNet_diameter, steadyCounterexampleNet_diameter]
      rw [steadyCounterexampleWithdrawal_def, incomingEdges_def, outgoingEdges_def,
        Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_two, Fin.sum_univ_two]
      rcases hfin2 j with rfl | rfl <;> · simp [harea]; ring
  · intro k _ _ x hx
    rw [steadyCounterexampleNet_length] at hx; rw [steadyCounterexampleNet_soundSpeed]
    rcases hfin2 k with rfl | rfl
    · have hgt39 : 39 < steadyCounterexampleEdgeDensity 0 x := by
        rw [steadyCounterexampleEdgeDensity_zero, steadyPipeDensity_def,
          Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 39)]; linarith [hrad0 x hx]
      have hpos : 0 < steadyCounterexampleEdgeDensity 0 x := by linarith
      rw [steadyCounterexampleEdgeFlux_zero, abs_of_pos (div_pos (by norm_num) hpos),
        div_lt_iff₀ hpos]; linarith
    · have hgt39 : 39 < steadyCounterexampleEdgeDensity 1 x := by
        rw [steadyCounterexampleEdgeDensity_one, steadyPipeDensity_def,
          Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 39)]; linarith [hrad1 x hx]
      have hpos : 0 < steadyCounterexampleEdgeDensity 1 x := by linarith
      rw [steadyCounterexampleEdgeFlux_one, neg_div, abs_neg,
        abs_of_pos (div_pos (by norm_num) hpos), div_lt_iff₀ hpos]; linarith

/-- On `steadyCounterexampleNet`, the `(1, 1)` entry of $\Lambda$ vanishes and $\det \Lambda$ is
not a unit. -/
theorem steadyCounterexampleNet_massMatrix_diag_eq_zero :
    steadyCounterexampleNet.massMatrix 1 1 = 0 ∧
      ¬ IsUnit steadyCounterexampleNet.massMatrix.det := by
  have hvol : steadyCounterexampleNet.withdrawalVolume 1 = 0 := by
    rw [withdrawalVolume_def]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [steadyCounterexampleNet_dstWithdrawal]; simp
  exact ⟨by rw [steadyCounterexampleNet.massMatrix_eq_diagonal, Matrix.diagonal_apply_eq, hvol],
    by rw [steadyCounterexampleNet.massMatrix_eq_diagonal, Matrix.det_diagonal, Fin.prod_univ_two,
        hvol, mul_zero]; exact not_isUnit_zero⟩

/-- Existence of a physical 3-node, 2-pipe gas network and exact steady-state continuous profiles
with strictly positive outflows at every withdrawal node and bypassed compressors ($\mu \equiv 1$)
solving `IsSubsonicContinuousNetworkIBVP` for every $\delta \in \mathbb{R}$ and $T \ge 0$, whose
lumped-element mass matrix $\Lambda$ nonetheless has $\Lambda_{1,1} = 0$ and singular
determinant. -/
theorem exists_subsonic_steady_ibvp_massMatrix_diag_eq_zero :
    ∃ (G : GasNetwork (Fin 1) (Fin 2) (Fin 2)) (s₀ : Fin 1 → ℝ) (w₀ : Fin 2 → ℝ)
      (ρInit φInit : Fin 2 → ℝ → ℝ) (ρNode₀ : Fin 2 → ℝ),
      (∀ j : Fin 2, 0 < w₀ j) ∧
      (∀ (δ T : ℝ), 0 ≤ T →
        G.IsSubsonicContinuousNetworkIBVP δ T (fun _ _ ↦ 1) (fun _ ↦ s₀) (fun _ ↦ w₀)
          ρInit φInit (fun _ ↦ ρNode₀) (fun k _ x ↦ ρInit k x) (fun k _ x ↦ φInit k x)) ∧
      G.massMatrix 1 1 = 0 ∧ ¬ IsUnit G.massMatrix.det :=
  ⟨steadyCounterexampleNet, fun _ ↦ 40, steadyCounterexampleWithdrawal,
    steadyCounterexampleEdgeDensity, fun k _ ↦ steadyCounterexampleEdgeFlux k,
    steadyCounterexampleNodeDensity, steadyCounterexampleWithdrawal_pos,
    fun δ _ hT ↦ steadyCounterexampleNet_isSubsonicContinuousNetworkIBVP δ hT,
    steadyCounterexampleNet_massMatrix_diag_eq_zero⟩

/-! ### Part 3: Lumped-Element Spatial FTC Integration -/

section LumpedFTC
variable {Vs Vw E : Type*} [Fintype E] [DecidableEq (Vs ⊕ Vw)]

/-- Spatial Fundamental-Theorem-of-Calculus integration of the simplified network PDEs over pipe
segment `[0, G.length k]`: for any classical solution of `IsContinuousNetworkIBVP` whose spatial
derivatives `∂_x φ_k(t, ·)` and `∂_x ρ_k(t, ·)` are continuous on `[0, G.length k]`,
(1) integrating mass conservation eliminates `∂_x φ_k` against boundary fluxes and reduces under
lumped outlet-density quadrature to `G.length k * ρDot (G.dstWithdrawal k) = φ_k^0 - φ_k^ℓ`; and
(2) integrating momentum balance incorporates the compressor inlet and outlet continuity boundary
conditions and reduces under lumped inlet-flux / outlet-density quadrature to the discretized pipe
momentum equation. -/
theorem spatial_integral_simplified_pde {G : GasNetwork Vs Vw E} {δ T : ℝ}
    {μ : ℝ → E → ℝ} {s : ℝ → Vs → ℝ} {w : ℝ → Vw → ℝ}
    {ρInit φInit : E → ℝ → ℝ} {ρNode : ℝ → Vw → ℝ} {ρEdge φEdge : E → ℝ → ℝ → ℝ}
    (hIBVP : G.IsContinuousNetworkIBVP δ T μ s w ρInit φInit ρNode ρEdge φEdge)
    (k : E) {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (hφx : ContinuousOn (fun x ↦ deriv (fun y ↦ φEdge k t y) x) (Set.Icc 0 (G.length k)))
    (hρx : ContinuousOn (fun x ↦ deriv (fun y ↦ ρEdge k t y) x) (Set.Icc 0 (G.length k))) :
    ((∫ x in (0 : ℝ)..G.length k, deriv (fun τ ↦ ρEdge k τ x) t) +
        (φEdge k t (G.length k) - φEdge k t 0) = 0 ∧
      ∀ ρDot : Vw → ℝ,
        (∫ x in (0 : ℝ)..G.length k, deriv (fun τ ↦ ρEdge k τ x) t) =
          (∫ _ in (0 : ℝ)..G.length k, ρDot (G.dstWithdrawal k)) →
        G.length k * ρDot (G.dstWithdrawal k) = φEdge k t 0 - φEdge k t (G.length k)) ∧
    ((∫ x in (0 : ℝ)..G.length k, δ * deriv (fun τ ↦ φEdge k τ x) t) +
        G.soundSpeed ^ 2 *
          (ρNode t (G.dstWithdrawal k) - μ t k * G.inletNodeDensity (s t) (ρNode t) k) =
        (∫ x in (0 : ℝ)..G.length k,
          darcyFriction (G.pipeParams k) (ρEdge k t x) (φEdge k t x)) ∧
      ∀ φ₀Dot : E → ℝ,
        (∫ x in (0 : ℝ)..G.length k, δ * deriv (fun τ ↦ φEdge k τ x) t) =
          (∫ _ in (0 : ℝ)..G.length k, δ * φ₀Dot k) →
        (∫ x in (0 : ℝ)..G.length k,
            darcyFriction (G.pipeParams k) (ρEdge k t x) (φEdge k t x)) =
          (∫ _ in (0 : ℝ)..G.length k,
            darcyFriction (G.pipeParams k) (ρNode t (G.dstWithdrawal k)) (φEdge k t 0)) →
        G.length k * δ * φ₀Dot k +
            G.soundSpeed ^ 2 *
              (ρNode t (G.dstWithdrawal k) - μ t k * G.inletNodeDensity (s t) (ρNode t) k) =
          -(G.friction k * G.length k / (2 * G.diameter k)) *
            (φEdge k t 0 * |φEdge k t 0| / ρNode t (G.dstWithdrawal k))) := by
  have hℓ : 0 ≤ G.length k := (G.length_pos k).le
  have huIcc : Set.uIcc 0 (G.length k) = Set.Icc 0 (G.length k) := Set.uIcc_of_le hℓ
  have hpde := (isSimplifiedPipeSolution_iff _ _ _ _ _).mp (hIBVP.2.1 k)
  have hpoint : ∀ x ∈ Set.Icc 0 (G.length k), 0 < ρEdge k t x ∧
      HasDerivAt (fun y ↦ φEdge k t y) (deriv (fun y ↦ φEdge k t y) x) x ∧
      HasDerivAt (fun y ↦ ρEdge k t y) (deriv (fun y ↦ ρEdge k t y) x) x ∧
      deriv (fun τ ↦ ρEdge k τ x) t + deriv (fun y ↦ φEdge k t y) x = 0 ∧
      δ * deriv (fun τ ↦ φEdge k τ x) t + G.soundSpeed ^ 2 * deriv (fun y ↦ ρEdge k t y) x =
        darcyFriction (G.pipeParams k) (ρEdge k t x) (φEdge k t x) := fun x hx ↦ by
    obtain ⟨hρpos, _, hdφx, _, hdρx, heq1, heq2⟩ := hpde.2 t ht x (by rwa [pipeParams_length])
    rw [pipeParams_soundSpeed] at heq2; exact ⟨hρpos, hdφx.hasDerivAt, hdρx.hasDerivAt, heq1, heq2⟩
  have hφ_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx ↦ (hpoint x (huIcc ▸ hx)).2.1) (hφx.intervalIntegrable_of_Icc hℓ)
  have hρ_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx ↦ (hpoint x (huIcc ▸ hx)).2.2.1) (hρx.intervalIntegrable_of_Icc hℓ)
  have hmass_eq : (∫ x in (0 : ℝ)..G.length k, deriv (fun τ ↦ ρEdge k τ x) t) =
      -(φEdge k t (G.length k) - φEdge k t 0) := by
    rw [intervalIntegral.integral_congr fun x hx ↦
      show deriv (fun τ ↦ ρEdge k τ x) t = -deriv (fun y ↦ φEdge k t y) x by
        linarith [(hpoint x (huIcc ▸ hx)).2.2.2.1], intervalIntegral.integral_neg, hφ_ftc]
  have hcont_φ : ContinuousOn (fun x ↦ φEdge k t x) (Set.Icc 0 (G.length k)) :=
    fun x hx ↦ (hpoint x hx).2.1.continuousAt.continuousWithinAt
  have hcont_ρ : ContinuousOn (fun x ↦ ρEdge k t x) (Set.Icc 0 (G.length k)) :=
    fun x hx ↦ (hpoint x hx).2.2.1.continuousAt.continuousWithinAt
  have hcont_fric : ContinuousOn
      (fun x ↦ darcyFriction (G.pipeParams k) (ρEdge k t x) (φEdge k t x))
      (Set.Icc 0 (G.length k)) :=
    ContinuousOn.congr (f := fun x ↦
        -(G.friction k / (2 * G.diameter k)) * (φEdge k t x * |φEdge k t x| / ρEdge k t x))
      (fun x hx ↦ continuousWithinAt_const.mul
        (((hcont_φ x hx).mul ((continuous_abs.comp_continuousOn hcont_φ) x hx)).div
          (hcont_ρ x hx) ((hpoint x hx).1).ne'))
      fun x _ ↦ G.darcyFriction_pipeParams k _ _
  have hint_fric := hcont_fric.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hℓ
  have hint_σρx := (show ContinuousOn (fun x ↦ G.soundSpeed ^ 2 * deriv (fun y ↦ ρEdge k t y) x)
      (Set.Icc 0 (G.length k)) from fun x hx ↦ continuousWithinAt_const.mul (hρx x hx))
    |>.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hℓ
  obtain ⟨_, _, _, hbc_in, hbc_out, _⟩ := hIBVP.2.2.1 t ht
  have hmom_eq : (∫ x in (0 : ℝ)..G.length k, δ * deriv (fun τ ↦ φEdge k τ x) t) +
      G.soundSpeed ^ 2 *
        (ρNode t (G.dstWithdrawal k) - μ t k * G.inletNodeDensity (s t) (ρNode t) k) =
      ∫ x in (0 : ℝ)..G.length k, darcyFriction (G.pipeParams k) (ρEdge k t x) (φEdge k t x) := by
    rw [intervalIntegral.integral_congr fun x hx ↦
        show δ * deriv (fun τ ↦ φEdge k τ x) t =
          darcyFriction (G.pipeParams k) (ρEdge k t x) (φEdge k t x) -
            G.soundSpeed ^ 2 * deriv (fun y ↦ ρEdge k t y) x by
          linarith [(hpoint x (huIcc ▸ hx)).2.2.2.2],
      intervalIntegral.integral_sub hint_fric hint_σρx, intervalIntegral.integral_const_mul,
      hρ_ftc, hbc_out k, hbc_in k]; ring
  refine ⟨⟨by linarith, fun ρDot hquad ↦ ?_⟩, ⟨hmom_eq, fun φ₀Dot hquad_φ hquad_f ↦ ?_⟩⟩
  · rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hquad; linarith
  · rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hquad_φ
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, darcyFriction_pipeParams] at hquad_f
    rw [hquad_φ, hquad_f] at hmom_eq; linear_combination hmom_eq

/-- If a classical `IsContinuousNetworkIBVP` solution has differentiable withdrawal-node densities
and pipe inlet fluxes on `I ⊆ Set.Icc 0 T` whose spatial integrals over `[0, G.length k]` satisfy
the lumped endpoint quadrature rules, then it induces a `G.IsDiscretizedDAETrajectory` on `I`. -/
theorem isDiscretizedDAETrajectory_of_lumped_quadrature [Fintype Vs] [Fintype Vw] [DecidableEq E]
    {G : GasNetwork Vs Vw E} {δ T : ℝ} {μ : ℝ → E → ℝ} {s : ℝ → Vs → ℝ} {w : ℝ → Vw → ℝ}
    {ρInit φInit : E → ℝ → ℝ} {ρNode : ℝ → Vw → ℝ} {ρEdge φEdge : E → ℝ → ℝ → ℝ}
    {I : Set ℝ} (hI : I ⊆ Set.Icc 0 T)
    (hIBVP : G.IsContinuousNetworkIBVP δ T μ s w ρInit φInit ρNode ρEdge φEdge)
    (hreg : ∀ t ∈ I, ∀ k : E,
      ContinuousOn (fun x ↦ deriv (fun y ↦ φEdge k t y) x) (Set.Icc 0 (G.length k)) ∧
      ContinuousOn (fun x ↦ deriv (fun y ↦ ρEdge k t y) x) (Set.Icc 0 (G.length k)))
    (hquad : ∀ t ∈ I, ∃ (ρDot : Vw → ℝ) (φ₀Dot : E → ℝ),
      (∀ j : Vw, HasDerivAt (fun τ ↦ ρNode τ j) (ρDot j) t) ∧
      (δ = 0 ∨ ∀ k : E, HasDerivAt (fun τ ↦ φEdge k τ 0) (φ₀Dot k) t) ∧
      (∀ k : E, (∫ x in (0 : ℝ)..G.length k, deriv (fun τ ↦ ρEdge k τ x) t) =
        ∫ _ in (0 : ℝ)..G.length k, ρDot (G.dstWithdrawal k)) ∧
      (∀ k : E, (∫ x in (0 : ℝ)..G.length k, δ * deriv (fun τ ↦ φEdge k τ x) t) =
        ∫ _ in (0 : ℝ)..G.length k, δ * φ₀Dot k) ∧
      (∀ k : E, (∫ x in (0 : ℝ)..G.length k,
          darcyFriction (G.pipeParams k) (ρEdge k t x) (φEdge k t x)) =
        ∫ _ in (0 : ℝ)..G.length k,
          darcyFriction (G.pipeParams k) (ρNode t (G.dstWithdrawal k)) (φEdge k t 0))) :
    G.IsDiscretizedDAETrajectory δ ρNode (fun t k ↦ φEdge k t 0)
      (fun t k ↦ φEdge k t (G.length k)) μ s w I := by
  rw [G.isDiscretizedDAETrajectory_iff_componentwise]; intro t htI
  obtain ⟨_, _, hρpos, _, _, hbal⟩ := hIBVP.2.2.1 t (hI htI)
  obtain ⟨ρDot, φ₀Dot, hdρ, hdφ, hqρ, hqφ, hqf⟩ := hquad t htI
  refine ⟨hρpos, ρDot, φ₀Dot, hdρ, hdφ, fun k ↦ ?_, fun k ↦ ?_, hbal⟩
  · exact (spatial_integral_simplified_pde hIBVP k (hI htI) (hreg t htI k).1 (hreg t htI k).2).1.2
      ρDot (hqρ k)
  · have heq := (spatial_integral_simplified_pde hIBVP k (hI htI)
      (hreg t htI k).1 (hreg t htI k).2).2.2 φ₀Dot (hqφ k) (hqf k)
    rwa [inletNodeDensity_def] at heq

end LumpedFTC

/-! ### Part 4: Topological Spatial Graph Refinement -/

/-- Withdrawal node type of a spatially refined pipeline network, adjoining `subdiv k - 1`
auxiliary internal junction nodes along each original directed edge `k : E`. -/
abbrev RefinedVw (Vw E : Type*) (subdiv : E → ℕ) : Type _ := Vw ⊕ Σ k : E, Fin (subdiv k - 1)

/-- Directed pipeline segment type of a spatially refined pipeline network, subdividing each
original directed edge `k : E` into `subdiv k` consecutive segments. -/
abbrev RefinedEdge (E : Type*) (subdiv : E → ℕ) : Type _ := Σ k : E, Fin (subdiv k)

section GraphRefinement
variable {Vs Vw E : Type*}

/-- Source node of segment `e = ⟨k, s⟩` in the spatial refinement of `G` by `subdiv`. -/
def refinedSrc (G : GasNetwork Vs Vw E) (subdiv : E → ℕ) (e : RefinedEdge E subdiv) :
    Vs ⊕ RefinedVw Vw E subdiv :=
  if hs : (e.2 : ℕ) = 0 then (G.src e.1).map id Sum.inl
  else Sum.inr (Sum.inr ⟨e.1, ⟨(e.2 : ℕ) - 1, by have := e.2.isLt; omega⟩⟩)

lemma refinedSrc_def (G : GasNetwork Vs Vw E) (subdiv : E → ℕ) (e : RefinedEdge E subdiv) :
    G.refinedSrc subdiv e = if hs : (e.2 : ℕ) = 0 then (G.src e.1).map id Sum.inl
      else Sum.inr (Sum.inr ⟨e.1, ⟨(e.2 : ℕ) - 1, by have := e.2.isLt; omega⟩⟩) := rfl
@[simp, grind =] lemma refinedSrc_of_val_eq_zero (G : GasNetwork Vs Vw E) (subdiv : E → ℕ)
    {k : E} {s : Fin (subdiv k)} (hs : (s : ℕ) = 0) :
    G.refinedSrc subdiv ⟨k, s⟩ = (G.src k).map id Sum.inl := by
  rw [refinedSrc_def, dite_eq_left hs]
@[simp, grind =] lemma refinedSrc_of_val_ne_zero (G : GasNetwork Vs Vw E) (subdiv : E → ℕ)
    {k : E} {s : Fin (subdiv k)} (hs : (s : ℕ) ≠ 0) :
    G.refinedSrc subdiv ⟨k, s⟩ =
      Sum.inr (Sum.inr ⟨k, ⟨(s : ℕ) - 1, by have := s.isLt; omega⟩⟩) := by
  rw [refinedSrc_def, dite_eq_right hs]

/-- Destination node of segment `e = ⟨k, s⟩` in the spatial refinement of `G` by `subdiv`. -/
def refinedDst (G : GasNetwork Vs Vw E) (subdiv : E → ℕ) (e : RefinedEdge E subdiv) :
    Vs ⊕ RefinedVw Vw E subdiv :=
  if hs : (e.2 : ℕ) + 1 = subdiv e.1 then Sum.inr (Sum.inl (G.dstWithdrawal e.1))
  else Sum.inr (Sum.inr ⟨e.1, ⟨(e.2 : ℕ), by have := e.2.isLt; omega⟩⟩)

lemma refinedDst_def (G : GasNetwork Vs Vw E) (subdiv : E → ℕ) (e : RefinedEdge E subdiv) :
    G.refinedDst subdiv e =
      if hs : (e.2 : ℕ) + 1 = subdiv e.1 then Sum.inr (Sum.inl (G.dstWithdrawal e.1))
      else Sum.inr (Sum.inr ⟨e.1, ⟨(e.2 : ℕ), by have := e.2.isLt; omega⟩⟩) := rfl
@[simp, grind =] lemma refinedDst_of_succ_eq (G : GasNetwork Vs Vw E) (subdiv : E → ℕ)
    {k : E} {s : Fin (subdiv k)} (hs : (s : ℕ) + 1 = subdiv k) :
    G.refinedDst subdiv ⟨k, s⟩ = Sum.inr (Sum.inl (G.dstWithdrawal k)) := by
  rw [refinedDst_def, dite_eq_left hs]
@[simp, grind =] lemma refinedDst_of_succ_ne (G : GasNetwork Vs Vw E) (subdiv : E → ℕ)
    {k : E} {s : Fin (subdiv k)} (hs : (s : ℕ) + 1 ≠ subdiv k) :
    G.refinedDst subdiv ⟨k, s⟩ =
      Sum.inr (Sum.inr ⟨k, ⟨(s : ℕ), by have := s.isLt; omega⟩⟩) := by
  rw [refinedDst_def, dite_eq_right hs]

/-- Every subdivided pipeline segment connects two distinct nodes (no self-loops). -/
theorem refinedSrc_ne_refinedDst (G : GasNetwork Vs Vw E) (subdiv : E → ℕ)
    (e : RefinedEdge E subdiv) : G.refinedSrc subdiv e ≠ G.refinedDst subdiv e := by
  rcases e with ⟨k, s⟩
  by_cases hs0 : (s : ℕ) = 0 <;> by_cases hs1 : (s : ℕ) + 1 = subdiv k
  · rw [refinedSrc_of_val_eq_zero G subdiv hs0, refinedDst_of_succ_eq G subdiv hs1]; intro heq
    have hdst : ((G.dst k).map id Sum.inl : Vs ⊕ RefinedVw Vw E subdiv) =
        Sum.inr (Sum.inl (G.dstWithdrawal k)) := by rw [G.dst_eq_inr_dstWithdrawal k]; rfl
    exact G.loopless k
      ((Sum.map_injective.mpr ⟨Function.injective_id, Sum.inl_injective⟩) (heq.trans hdst.symm))
  · rw [refinedSrc_of_val_eq_zero G subdiv hs0, refinedDst_of_succ_ne G subdiv hs1]
    rcases G.src k with i | j <;> simp
  · rw [refinedSrc_of_val_ne_zero G subdiv hs0, refinedDst_of_succ_eq G subdiv hs1]; simp
  · rw [refinedSrc_of_val_ne_zero G subdiv hs0, refinedDst_of_succ_ne G subdiv hs1]
    intro heq; injection heq with heq1; injection heq1 with heq2
    have hval : (s : ℕ) - 1 = (s : ℕ) := congrArg Fin.val (eq_of_heq (Sigma.ext_iff.mp heq2).2)
    omega

private def refinedChainNode (G : GasNetwork Vs Vw E) (subdiv : E → ℕ) (k : E) (n : ℕ)
    (hn : n ≤ subdiv k) : Vs ⊕ RefinedVw Vw E subdiv :=
  if hn0 : n = 0 then (G.src k).map id Sum.inl
  else if hnm : n = subdiv k then Sum.inr (Sum.inl (G.dstWithdrawal k))
  else Sum.inr (Sum.inr ⟨k, ⟨n - 1, by omega⟩⟩)

/-- Subdividing every directed edge `k` into `subdiv k > 0` segments preserves connectedness of the
underlying undirected graph. -/
theorem connected_refinedRel (G : GasNetwork Vs Vw E) (subdiv : E → ℕ)
    (hsub : ∀ k : E, 0 < subdiv k) :
    (SimpleGraph.fromRel fun u v ↦ ∃ e : RefinedEdge E subdiv,
      G.refinedSrc subdiv e = u ∧ G.refinedDst subdiv e = v).Connected := by
  let H : SimpleGraph (Vs ⊕ RefinedVw Vw E subdiv) := SimpleGraph.fromRel fun u v ↦
    ∃ e : RefinedEdge E subdiv, G.refinedSrc subdiv e = u ∧ G.refinedDst subdiv e = v
  have hchain : ∀ (k : E) (n : ℕ) (hn : n ≤ subdiv k),
      H.Reachable ((G.src k).map id Sum.inl) (refinedChainNode G subdiv k n hn) := by
    intro k n; induction n with
    | zero => intro hn; rw [show refinedChainNode G subdiv k 0 hn = _ from dite_eq_left rfl]
    | succ m ih =>
      intro hm; let s : Fin (subdiv k) := ⟨m, hm⟩
      have hsrc : refinedChainNode G subdiv k m s.isLt.le = G.refinedSrc subdiv ⟨k, s⟩ := by
        unfold refinedChainNode; by_cases hs0 : m = 0
        · rw [dite_eq_left hs0, refinedSrc_of_val_eq_zero G subdiv hs0]
        · rw [dite_eq_right hs0, dite_eq_right s.isLt.ne, refinedSrc_of_val_ne_zero G subdiv hs0]
      have hdst : refinedChainNode G subdiv k (m + 1) hm = G.refinedDst subdiv ⟨k, s⟩ := by
        unfold refinedChainNode; rw [dite_eq_right (Nat.succ_ne_zero _)]
        by_cases hs1 : m + 1 = subdiv k
        · rw [dite_eq_left hs1, refinedDst_of_succ_eq G subdiv hs1]
        · rw [dite_eq_right hs1, refinedDst_of_succ_ne G subdiv hs1]; rfl
      refine (ih s.isLt.le).trans (SimpleGraph.Adj.reachable ?_)
      rw [hsrc, hdst]; exact (SimpleGraph.fromRel_adj _ _ _).mpr
        ⟨refinedSrc_ne_refinedDst G subdiv ⟨k, s⟩, Or.inl ⟨⟨k, s⟩, rfl, rfl⟩⟩
  have hedge : ∀ k : E, H.Reachable ((G.src k).map id Sum.inl) ((G.dst k).map id Sum.inl) := by
    intro k
    have hlast : refinedChainNode G subdiv k (subdiv k) le_rfl = (G.dst k).map id Sum.inl := by
      unfold refinedChainNode
      rw [dite_eq_right (hsub k).ne', dite_eq_left rfl, G.dst_eq_inr_dstWithdrawal k]; rfl
    simpa [hlast] using hchain k (subdiv k) le_rfl
  have horig : ∀ u v : Vs ⊕ Vw, H.Reachable (u.map id Sum.inl) (v.map id Sum.inl) := by
    intro u v; obtain ⟨p⟩ := G.connected_underlyingGraph u v
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons hadj _ ih =>
      rcases (G.underlyingGraph_adj).mp hadj with ⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩
      · exact (hedge k).trans ih
      · exact (hedge k).symm.trans ih
  obtain ⟨v₀⟩ := G.connected_underlyingGraph.nonempty
  refine (SimpleGraph.connected_iff_exists_forall_reachable H).mpr ⟨v₀.map id Sum.inl, fun w ↦ ?_⟩
  rcases w with i | (j | ⟨k, r⟩)
  · exact horig v₀ (Sum.inl i)
  · exact horig v₀ (Sum.inr j)
  · have hr1 : (r : ℕ) + 1 < subdiv k := by have := r.isLt; have := hsub k; omega
    have hnode : refinedChainNode G subdiv k ((r : ℕ) + 1) hr1.le = Sum.inr (Sum.inr ⟨k, r⟩) := by
      unfold refinedChainNode; rw [dite_eq_right (Nat.succ_ne_zero _), dite_eq_right hr1.ne]; rfl
    exact (horig v₀ (G.src k)).trans (hnode ▸ hchain k ((r : ℕ) + 1) hr1.le)

/-- Topological spatial refinement of a gas pipeline network `G`, subdividing each pipe `k : E`
into `subdiv k > 0` segments of equal length `G.length k / subdiv k` and placing each compressor
at the inlet segment `(s : ℕ) = 0` of its incident edge. -/
noncomputable def refineGasNetwork (G : GasNetwork Vs Vw E) (subdiv : E → ℕ)
    (hsub : ∀ k : E, 0 < subdiv k) :
    GasNetwork Vs (RefinedVw Vw E subdiv) (RefinedEdge E subdiv) where
  src := G.refinedSrc subdiv
  dst := G.refinedDst subdiv
  compressors := {e | e.1 ∈ G.compressors ∧ (e.2 : ℕ) = 0}
  length e := G.length e.1 / (subdiv e.1 : ℝ)
  diameter e := G.diameter e.1
  friction e := G.friction e.1
  soundSpeed := G.soundSpeed
  loopless := refinedSrc_ne_refinedDst G subdiv
  supply_outgoing e i h := by rw [refinedDst_def] at h; split_ifs at h
  connected := connected_refinedRel G subdiv hsub
  length_pos e := div_pos (G.length_pos e.1) (Nat.cast_pos.mpr (hsub e.1))
  diameter_pos e := G.diameter_pos e.1
  friction_pos e := G.friction_pos e.1
  soundSpeed_pos := G.soundSpeed_pos

@[simp, grind =] lemma refineGasNetwork_src (G : GasNetwork Vs Vw E) (subdiv : E → ℕ)
    (hsub : ∀ k : E, 0 < subdiv k) (e : RefinedEdge E subdiv) :
    (G.refineGasNetwork subdiv hsub).src e = G.refinedSrc subdiv e := rfl
@[simp, grind =] lemma refineGasNetwork_dst (G : GasNetwork Vs Vw E) (subdiv : E → ℕ)
    (hsub : ∀ k : E, 0 < subdiv k) (e : RefinedEdge E subdiv) :
    (G.refineGasNetwork subdiv hsub).dst e = G.refinedDst subdiv e := rfl
@[simp, grind =] lemma refineGasNetwork_compressors (G : GasNetwork Vs Vw E) (subdiv : E → ℕ)
    (hsub : ∀ k : E, 0 < subdiv k) :
    (G.refineGasNetwork subdiv hsub).compressors =
      {e | e.1 ∈ G.compressors ∧ (e.2 : ℕ) = 0} := rfl
@[simp, grind =] lemma mem_compressors_refineGasNetwork_iff (G : GasNetwork Vs Vw E)
    (subdiv : E → ℕ) (hsub : ∀ k : E, 0 < subdiv k) (e : RefinedEdge E subdiv) :
    e ∈ (G.refineGasNetwork subdiv hsub).compressors ↔
      e.1 ∈ G.compressors ∧ (e.2 : ℕ) = 0 := Iff.rfl
@[simp, grind =] lemma refineGasNetwork_length (G : GasNetwork Vs Vw E) (subdiv : E → ℕ)
    (hsub : ∀ k : E, 0 < subdiv k) (e : RefinedEdge E subdiv) :
    (G.refineGasNetwork subdiv hsub).length e = G.length e.1 / (subdiv e.1 : ℝ) := rfl
@[simp, grind =] lemma refineGasNetwork_diameter (G : GasNetwork Vs Vw E) (subdiv : E → ℕ)
    (hsub : ∀ k : E, 0 < subdiv k) (e : RefinedEdge E subdiv) :
    (G.refineGasNetwork subdiv hsub).diameter e = G.diameter e.1 := rfl
@[simp, grind =] lemma refineGasNetwork_friction (G : GasNetwork Vs Vw E) (subdiv : E → ℕ)
    (hsub : ∀ k : E, 0 < subdiv k) (e : RefinedEdge E subdiv) :
    (G.refineGasNetwork subdiv hsub).friction e = G.friction e.1 := rfl
@[simp, grind =] lemma refineGasNetwork_soundSpeed (G : GasNetwork Vs Vw E) (subdiv : E → ℕ)
    (hsub : ∀ k : E, 0 < subdiv k) :
    (G.refineGasNetwork subdiv hsub).soundSpeed = G.soundSpeed := rfl
@[simp, grind =] lemma refineGasNetwork_area (G : GasNetwork Vs Vw E) (subdiv : E → ℕ)
    (hsub : ∀ k : E, 0 < subdiv k) (e : RefinedEdge E subdiv) :
    (G.refineGasNetwork subdiv hsub).area e = G.area e.1 := by
  rw [area_def, area_def, refineGasNetwork_diameter]

/-- Whenever `G.length k ≤ ℓMax * subdiv k` for every original pipe `k`, every refined segment of
`G.refineGasNetwork subdiv hsub` has axial length at most `ℓMax`. -/
theorem refineGasNetwork_length_le (G : GasNetwork Vs Vw E) (subdiv : E → ℕ)
    (hsub : ∀ k : E, 0 < subdiv k) {ℓMax : ℝ}
    (hbound : ∀ k : E, G.length k ≤ ℓMax * (subdiv k : ℝ)) (e : RefinedEdge E subdiv) :
    (G.refineGasNetwork subdiv hsub).length e ≤ ℓMax := by
  rw [refineGasNetwork_length, div_le_iff₀ (Nat.cast_pos.mpr (hsub e.1))]; exact hbound e.1

/-- Canonical subdivision count `max 1 ⌈G.length k / ℓMax⌉₊` enforcing mesh bound `ℓMax > 0`. -/
noncomputable def uniformSubdiv (G : GasNetwork Vs Vw E) (ℓMax : ℝ) (k : E) : ℕ :=
  max 1 ⌈G.length k / ℓMax⌉₊

lemma uniformSubdiv_def (G : GasNetwork Vs Vw E) (ℓMax : ℝ) (k : E) :
    G.uniformSubdiv ℓMax k = max 1 ⌈G.length k / ℓMax⌉₊ := rfl

/-- `uniformSubdiv` assigns at least one segment to every pipe. -/
theorem uniformSubdiv_pos (G : GasNetwork Vs Vw E) (ℓMax : ℝ) (k : E) :
    0 < G.uniformSubdiv ℓMax k := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)

/-- For any positive mesh bound `0 < ℓMax`, `G.length k ≤ ℓMax * G.uniformSubdiv ℓMax k`. -/
theorem length_le_mul_uniformSubdiv (G : GasNetwork Vs Vw E) {ℓMax : ℝ} (hℓ : 0 < ℓMax) (k : E) :
    G.length k ≤ ℓMax * (G.uniformSubdiv ℓMax k : ℝ) := by
  have hceil : G.length k / ℓMax ≤ (G.uniformSubdiv ℓMax k : ℝ) :=
    (Nat.le_ceil (G.length k / ℓMax)).trans (Nat.cast_le.mpr (le_max_right 1 _))
  rwa [div_le_iff₀ hℓ, mul_comm] at hceil

/-- Refining `G` by `G.uniformSubdiv ℓMax` (`0 < ℓMax`) bounds every segment length by `ℓMax`. -/
theorem refineGasNetwork_uniformSubdiv_length_le (G : GasNetwork Vs Vw E) {ℓMax : ℝ}
    (hℓ : 0 < ℓMax) (e : RefinedEdge E (G.uniformSubdiv ℓMax)) :
    (G.refineGasNetwork (G.uniformSubdiv ℓMax) (G.uniformSubdiv_pos ℓMax)).length e ≤ ℓMax :=
  G.refineGasNetwork_length_le (G.uniformSubdiv ℓMax) (G.uniformSubdiv_pos ℓMax)
    (G.length_le_mul_uniformSubdiv hℓ) e

/-- Topological edge refinement preserves `HasIncomingAtWithdrawals` in both directions. -/
@[grind =] theorem hasIncomingAtWithdrawals_refineGasNetwork_iff (G : GasNetwork Vs Vw E)
    (subdiv : E → ℕ) (hsub : ∀ k : E, 0 < subdiv k) :
    (G.refineGasNetwork subdiv hsub).HasIncomingAtWithdrawals ↔ G.HasIncomingAtWithdrawals := by
  rw [hasIncomingAtWithdrawals_iff, hasIncomingAtWithdrawals_iff_dstWithdrawal]
  refine ⟨fun h j ↦ ?_, fun h u ↦ ?_⟩
  · obtain ⟨⟨k, s⟩, hdst⟩ := h (Sum.inl j); rw [refineGasNetwork_dst, refinedDst_def] at hdst
    split_ifs at hdst with hs
    · injection hdst with h1; injection h1 with h2; exact ⟨k, h2⟩
    · injection hdst with h1; cases h1
  · rcases u with j | ⟨k, r⟩
    · obtain ⟨k, hk⟩ := h j
      exact ⟨⟨k, ⟨subdiv k - 1, Nat.sub_lt (hsub k) zero_lt_one⟩⟩, by
        rw [refineGasNetwork_dst, refinedDst_of_succ_eq G subdiv (Nat.sub_add_cancel (hsub k)), hk]⟩
    · have hr : (r : ℕ) < subdiv k := by have := r.isLt; omega
      have hne : (r : ℕ) + 1 ≠ subdiv k := by have := r.isLt; have := hsub k; omega
      exact ⟨⟨k, ⟨(r : ℕ), hr⟩⟩, by rw [refineGasNetwork_dst, refinedDst_of_succ_ne G subdiv hne]⟩

/-- Positive definiteness of the lumped-element mass matrix is invariant under refinement. -/
theorem posDef_massMatrix_refineGasNetwork_iff [Fintype E] [DecidableEq E]
    (G : GasNetwork Vs Vw E) (subdiv : E → ℕ) (hsub : ∀ k : E, 0 < subdiv k) :
    (G.refineGasNetwork subdiv hsub).massMatrix.PosDef ↔ G.massMatrix.PosDef := by
  rw [posDef_massMatrix_iff, posDef_massMatrix_iff, hasIncomingAtWithdrawals_refineGasNetwork_iff]

/-- Total number of refined pipeline segments equals `∑ k, subdiv k`. -/
theorem card_refinedEdge [Fintype E] (subdiv : E → ℕ) :
    Fintype.card (RefinedEdge E subdiv) = ∑ k : E, subdiv k := by
  simp [RefinedEdge, Fintype.card_sigma]

/-- Total number of refined withdrawal and junction nodes equals
`Fintype.card Vw + ∑ k, (subdiv k - 1)`. -/
theorem card_refinedVw [Fintype Vw] [Fintype E] (subdiv : E → ℕ) :
    Fintype.card (RefinedVw Vw E subdiv) = Fintype.card Vw + ∑ k : E, (subdiv k - 1) := by
  simp [RefinedVw, Fintype.card_sigma]

/-- Subdividing a single-pipe network (`1` supply node, `1` withdrawal node, `1` pipe) into `m > 0`
segments yields `m` refined withdrawal nodes and `m` refined pipeline segments. -/
theorem card_refinedVw_and_edge_singlePipe {m : ℕ} (hm : 0 < m) :
    Fintype.card (RefinedVw (Fin 1) (Fin 1) (fun _ ↦ m)) = m ∧
      Fintype.card (RefinedEdge (Fin 1) (fun _ ↦ m)) = m := by
  rw [card_refinedVw, card_refinedEdge]
  simp only [Fintype.card_fin, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  exact ⟨by omega, trivial⟩

end GraphRefinement

/-! ### Part 5: 5-Node Cyclic Benchmark Network and $95 \times 95$ Refined State Space -/

/-- The 5-node cyclic benchmark gas transmission network with 1 supply node (`Sum.inl 0`),
4 withdrawal nodes (`Sum.inr 0 .. Sum.inr 3`), 5 directed pipes (`0_s → 0_w`, `0_w → 1_w`,
`1_w → 2_w`, `2_w → 3_w`, `0_w → 2_w`), 3 compressor stations on edges `{0, 1, 3}`, pipe lengths
`![20000, 70000, 10000, 80000, 60000]` m, diameters $0.9144\text{ m}$ ($0.635\text{ m}$ on edge
`4`), friction factors $0.01$ ($0.015$ on edge `4`), and sound speed $377.964\text{ m/s}$. -/
noncomputable def fiveNodeCyclicNetwork : GasNetwork (Fin 1) (Fin 4) (Fin 5) where
  src := ![Sum.inl 0, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 0]
  dst := ![Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 2]
  compressors := {0, 1, 3}
  length := ![20000, 70000, 10000, 80000, 60000]
  diameter k := if k = 4 then 635 / 1000 else 9144 / 10000
  friction k := if k = 4 then 15 / 1000 else 1 / 100
  soundSpeed := 377964 / 1000
  loopless k := by fin_cases k <;> decide
  supply_outgoing k _ h := by fin_cases k <;> cases h
  connected := (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    ⟨(Sum.inr 0 : Fin 1 ⊕ Fin 4), fun u ↦ by
      let G₀ := SimpleGraph.fromRel fun u v : Fin 1 ⊕ Fin 4 ↦ ∃ k : Fin 5,
        ![Sum.inl 0, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 0] k = u ∧
        ![Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 2] k = v
      have h01 : G₀.Adj (Sum.inr 0) (Sum.inr 1) :=
        (SimpleGraph.fromRel_adj _ _ _).mpr ⟨by decide, Or.inl ⟨1, rfl, rfl⟩⟩
      have h12 : G₀.Adj (Sum.inr 1) (Sum.inr 2) :=
        (SimpleGraph.fromRel_adj _ _ _).mpr ⟨by decide, Or.inl ⟨2, rfl, rfl⟩⟩
      have h23 : G₀.Adj (Sum.inr 2) (Sum.inr 3) :=
        (SimpleGraph.fromRel_adj _ _ _).mpr ⟨by decide, Or.inl ⟨3, rfl, rfl⟩⟩
      rcases u with i | j
      · fin_cases i; exact SimpleGraph.Adj.reachable
          ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨by decide, Or.inr ⟨0, rfl, rfl⟩⟩)
      · fin_cases j
        · exact SimpleGraph.Reachable.refl _
        · exact h01.reachable
        · exact h01.reachable.trans h12.reachable
        · exact h01.reachable.trans (h12.reachable.trans h23.reachable)⟩
  length_pos k := by fin_cases k <;> norm_num
  diameter_pos k := by fin_cases k <;> norm_num
  friction_pos k := by fin_cases k <;> norm_num
  soundSpeed_pos := by norm_num

@[simp, grind =] lemma fiveNodeCyclicNetwork_src (k : Fin 5) :
    fiveNodeCyclicNetwork.src k = ![Sum.inl 0, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 0] k := rfl
@[simp, grind =] lemma fiveNodeCyclicNetwork_dst (k : Fin 5) :
    fiveNodeCyclicNetwork.dst k = ![Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 2] k := rfl
@[simp, grind =] lemma fiveNodeCyclicNetwork_compressors :
    fiveNodeCyclicNetwork.compressors = {0, 1, 3} := rfl
@[simp, grind =] lemma fiveNodeCyclicNetwork_length (k : Fin 5) :
    fiveNodeCyclicNetwork.length k = ![20000, 70000, 10000, 80000, 60000] k := rfl
@[simp, grind =] lemma fiveNodeCyclicNetwork_diameter (k : Fin 5) :
    fiveNodeCyclicNetwork.diameter k = if k = 4 then 635 / 1000 else 9144 / 10000 := rfl
@[simp, grind =] lemma fiveNodeCyclicNetwork_friction (k : Fin 5) :
    fiveNodeCyclicNetwork.friction k = if k = 4 then 15 / 1000 else 1 / 100 := rfl
@[simp, grind =] lemma fiveNodeCyclicNetwork_soundSpeed :
    fiveNodeCyclicNetwork.soundSpeed = 377964 / 1000 := rfl

/-- Every withdrawal node of `fiveNodeCyclicNetwork` has at least one incoming pipe. -/
theorem hasIncomingAtWithdrawals_fiveNodeCyclicNetwork :
    fiveNodeCyclicNetwork.HasIncomingAtWithdrawals := by
  rw [hasIncomingAtWithdrawals_iff]
  intro j; fin_cases j <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩

/-- Uniform 5 km subdivision profile `![4, 14, 2, 16, 12]` for `fiveNodeCyclicNetwork`. -/
def fiveNodeCyclicSubdiv : Fin 5 → ℕ := ![4, 14, 2, 16, 12]
lemma fiveNodeCyclicSubdiv_def : fiveNodeCyclicSubdiv = ![4, 14, 2, 16, 12] := rfl

/-- Every edge of `fiveNodeCyclicNetwork` receives a strictly positive subdivision count. -/
theorem fiveNodeCyclicSubdiv_pos (k : Fin 5) : 0 < fiveNodeCyclicSubdiv k := by
  fin_cases k <;> decide

/-- `fiveNodeCyclicSubdiv` agrees identically with `fiveNodeCyclicNetwork.uniformSubdiv 5000`. -/
theorem uniformSubdiv_fiveNodeCyclicNetwork_5000 :
    fiveNodeCyclicNetwork.uniformSubdiv 5000 = fiveNodeCyclicSubdiv := by
  ext k; rw [uniformSubdiv_def, fiveNodeCyclicNetwork_length, fiveNodeCyclicSubdiv_def]
  fin_cases k <;> norm_num

/-- The 48-segment, 5 km uniform spatial refinement of `fiveNodeCyclicNetwork`. -/
noncomputable def fiveNodeCyclicRefined :
    GasNetwork (Fin 1) (RefinedVw (Fin 4) (Fin 5) fiveNodeCyclicSubdiv)
      (RefinedEdge (Fin 5) fiveNodeCyclicSubdiv) :=
  fiveNodeCyclicNetwork.refineGasNetwork fiveNodeCyclicSubdiv fiveNodeCyclicSubdiv_pos
lemma fiveNodeCyclicRefined_def : fiveNodeCyclicRefined =
    fiveNodeCyclicNetwork.refineGasNetwork fiveNodeCyclicSubdiv fiveNodeCyclicSubdiv_pos := rfl

/-- Every refined pipe of `fiveNodeCyclicRefined` has length $5000\text{ m}$ ($5\text{ km}$). -/
@[simp, grind =] theorem fiveNodeCyclicRefined_length
    (e : RefinedEdge (Fin 5) fiveNodeCyclicSubdiv) : fiveNodeCyclicRefined.length e = 5000 := by
  rcases e with ⟨k, _⟩; rw [fiveNodeCyclicRefined_def, refineGasNetwork_length]; dsimp only
  rw [fiveNodeCyclicNetwork_length, fiveNodeCyclicSubdiv_def]; fin_cases k <;> norm_num

/-- The refined 5-node cyclic network has `48` pipeline segments. -/
theorem card_fiveNodeCyclic_refinedEdge :
    Fintype.card (RefinedEdge (Fin 5) fiveNodeCyclicSubdiv) = 48 := by
  rw [card_refinedEdge, fiveNodeCyclicSubdiv_def]; decide

/-- The refined 5-node cyclic network has `47` withdrawal and auxiliary junction nodes. -/
theorem card_fiveNodeCyclic_refinedVw :
    Fintype.card (RefinedVw (Fin 4) (Fin 5) fiveNodeCyclicSubdiv) = 47 := by
  rw [card_refinedVw, fiveNodeCyclicSubdiv_def]; decide

/-- The joint density-flux state vector of `fiveNodeCyclicRefined` has dimension `47 + 48 = 95`,
matching the $95 \times 95$ linearized state matrix $\overline{A}$. -/
theorem card_fiveNodeCyclic_stateSpace :
    Fintype.card (RefinedVw (Fin 4) (Fin 5) fiveNodeCyclicSubdiv ⊕
      RefinedEdge (Fin 5) fiveNodeCyclicSubdiv) = 95 := by
  rw [Fintype.card_sum, card_fiveNodeCyclic_refinedVw, card_fiveNodeCyclic_refinedEdge]

/-- The spatially refined 5-node cyclic network satisfies `HasIncomingAtWithdrawals`. -/
theorem hasIncomingAtWithdrawals_fiveNodeCyclicRefined :
    fiveNodeCyclicRefined.HasIncomingAtWithdrawals := by
  rw [fiveNodeCyclicRefined_def, hasIncomingAtWithdrawals_refineGasNetwork_iff]
  exact hasIncomingAtWithdrawals_fiveNodeCyclicNetwork

/-- The $47 \times 47$ mass matrix of `fiveNodeCyclicRefined` is positive definite. -/
theorem posDef_massMatrix_fiveNodeCyclicRefined :
    fiveNodeCyclicRefined.massMatrix.PosDef :=
  fiveNodeCyclicRefined.posDef_massMatrix_iff.mpr hasIncomingAtWithdrawals_fiveNodeCyclicRefined

end GasNetwork

end Papers.arxiv_2305_06658
