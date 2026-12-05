module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke S. Baker, Saif R. Kazi, Anatoly
   Zlotnik, "Transitions from Monotonicity to Chaos in Gas Mixture Dynamics in Pipeline
   Networks", arXiv:2303.17692, https://arxiv.org/abs/2303.17692. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_17692.SinglePipePDE
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.Embedding

/-!
# Directed Gas Network Graph, Controls, Boundary Conditions, and IBVP

Formalization of directed pipeline network partitions, compressor and regulator controls,
slack-node pressure-concentration equivalence, nodal boundary conditions, steady-state initial
conditions, and concrete baseline network configurations from Section 2.2 (`arXiv:2303.17692`).

## Main declarations

- `GasNetwork`, `GasNetwork.inEdges`, `GasNetwork.outEdges`, `GasNetwork.NoIncomingToSlack`,
  `NetworkControls`, `slackPressureAndConcOfDensities`, `slackDensitiesOfPressureAndConc`,
  `slackPressureAndConc_bijection`, `bijOn_slackPressureAndConcOfDensities`: directed pipeline
  network with canonically ordered slack, injection, and withdrawal node partitions, compressor
  and regulator controls, and slack-node pressure-concentration bijection.
- `nodalSpeciesFluxBalance`, `IsNetworkBoundaryCondition`,
  `IsNetworkBoundaryCondition.inlet_massFraction_eq_slack`,
  `IsNetworkBoundaryCondition.inlet_massFraction_eq_nonSlack`,
  `IsNetworkBoundaryCondition.outlet_massFraction_eq_nonSlack`,
  `IsNetworkBoundaryCondition.nodal_total_mass_conservation`, `IsSteadyStateNetworkPDE`,
  `IsSteadyStateInitialCondition`, `IsGasNetworkPDE`: network boundary and steady-state initial
  conditions and nodal mass conservation.
- `hydrogenMethaneWaveSpeeds`, `trunkGasPipe`, `branchGasPipe`, `threeNodeNetwork`,
  `threeNodeNetwork_noIncomingToSlack`, `threeNodeControls`, `hydrogenMethane_slack_bijection`:
  concrete 3-node gas mixture network configuration and slack bijection check.

## Source correspondence

- `main.tex`:
  - `GasNetwork`, `GasNetwork.inEdges`, `GasNetwork.outEdges`, `NetworkControls`,
    `slackPressureAndConcOfDensities`, `slackDensitiesOfPressureAndConc`,
    `slackPressureAndConc_bijection`.
  - , , , :
    `IsNetworkBoundaryCondition`, `IsSteadyStateNetworkPDE`, `IsSteadyStateInitialCondition`,
    `IsGasNetworkPDE`.

## Formalization Notes

None.
-/

@[expose] public section

open Set PaperLib PaperLib.PipeFlow
open scoped Topology BigOperators

namespace Papers.arxiv_2303_17692

/-! ### 3. Directed Gas Network Graph, Controls, and Boundary Conditions -/

section NetworkGraphAndControls

/-- Directed gas pipeline transport network with edge count $E$, node count $V$ partitioned and
ordered as slack nodes $\mathcal{V}_s$, non-slack injection nodes $\mathcal{V}_q$, and
non-slack withdrawal nodes $\mathcal{V}_w$, per-edge pipe parameters, and mixture wave speeds. -/
@[ext]
structure GasNetwork where
  /-- Number of directed pipeline edges $E$. -/
  edgeCount : ℕ
  /-- Total number of network nodes $V$. -/
  nodeCount : ℕ
  /-- Source (inlet) node of each directed pipeline edge. -/
  src : Fin edgeCount → Fin nodeCount
  /-- Target (outlet) node of each directed pipeline edge. -/
  tgt : Fin edgeCount → Fin nodeCount
  /-- Absence of self-loops: every pipeline connects two distinct nodes. -/
  noSelfLoop : ∀ k, src k ≠ tgt k
  /-- Number of slack (pressure/concentration) nodes $V_s$. -/
  slackCount : ℕ
  /-- Number of non-slack injection nodes $V_q$. -/
  injCount : ℕ
  /-- Number of non-slack withdrawal nodes $V_w$. -/
  withdrawCount : ℕ
  /-- Node partition cardinality identity $V = V_s + (V_q + V_w)$. -/
  nodeCount_eq : nodeCount = slackCount + (injCount + withdrawCount)
  /-- Geometric and friction parameters for each pipeline edge. -/
  pipe : Fin edgeCount → GasPipe
  /-- Constituent gas wave speeds $\sigma_1, \sigma_2 > 0$. -/
  waves : GasMixtureWaveSpeeds

namespace GasNetwork

/-- Number of non-slack nodes $V_d = V_q + V_w$. -/
def nonSlackCount (G : GasNetwork) : ℕ := G.injCount + G.withdrawCount

/-- Unfolding formula for `GasNetwork.nonSlackCount`. -/
theorem nonSlackCount_def (G : GasNetwork) : G.nonSlackCount = G.injCount + G.withdrawCount := rfl

/-- Canonical embedding of slack nodes $\mathcal{V}_s$ into $\mathcal{V}$. -/
def slackNode (G : GasNetwork) : Fin G.slackCount ↪ Fin G.nodeCount :=
  (Fin.castAddEmb G.nonSlackCount).trans (finCongr G.nodeCount_eq.symm).toEmbedding

/-- Canonical embedding of non-slack nodes $\mathcal{V}_d$ into $\mathcal{V}$. -/
def nonSlackNode (G : GasNetwork) : Fin G.nonSlackCount ↪ Fin G.nodeCount :=
  (Fin.natAddEmb G.slackCount).trans (finCongr G.nodeCount_eq.symm).toEmbedding

/-- Canonical embedding of injection nodes $\mathcal{V}_q$ into $\mathcal{V}_d$. -/
def injNonSlackNode (G : GasNetwork) : Fin G.injCount ↪ Fin G.nonSlackCount :=
  Fin.castAddEmb G.withdrawCount

/-- Canonical embedding of withdrawal nodes $\mathcal{V}_w$ into $\mathcal{V}_d$. -/
def withdrawNonSlackNode (G : GasNetwork) : Fin G.withdrawCount ↪ Fin G.nonSlackCount :=
  Fin.natAddEmb G.injCount

/-- Canonical embedding of injection nodes $\mathcal{V}_q$ into $\mathcal{V}$. -/
def injNode (G : GasNetwork) : Fin G.injCount ↪ Fin G.nodeCount :=
  G.injNonSlackNode.trans G.nonSlackNode

/-- Canonical embedding of withdrawal nodes $\mathcal{V}_w$ into $\mathcal{V}$. -/
def withdrawNode (G : GasNetwork) : Fin G.withdrawCount ↪ Fin G.nodeCount :=
  G.withdrawNonSlackNode.trans G.nonSlackNode

@[simp, grind =]
theorem slackNode_val (G : GasNetwork) (i : Fin G.slackCount) : (G.slackNode i).val = i.val := rfl

@[simp, grind =]
theorem nonSlackNode_val (G : GasNetwork) (j : Fin G.nonSlackCount) :
    (G.nonSlackNode j).val = G.slackCount + j.val := rfl

@[simp, grind =]
theorem injNonSlackNode_val (G : GasNetwork) (i : Fin G.injCount) :
    (G.injNonSlackNode i).val = i.val := rfl

@[simp, grind =]
theorem withdrawNonSlackNode_val (G : GasNetwork) (j : Fin G.withdrawCount) :
    (G.withdrawNonSlackNode j).val = G.injCount + j.val := rfl

@[simp, grind =]
theorem injNode_val (G : GasNetwork) (i : Fin G.injCount) :
    (G.injNode i).val = G.slackCount + i.val := rfl

@[simp, grind =]
theorem withdrawNode_val (G : GasNetwork) (j : Fin G.withdrawCount) :
    (G.withdrawNode j).val = G.slackCount + (G.injCount + j.val) := rfl

/-- Every slack node precedes every non-slack node in the canonical node ordering. -/
theorem slackNode_lt_nonSlackNode (G : GasNetwork) (i : Fin G.slackCount)
    (j : Fin G.nonSlackCount) : G.slackNode i < G.nonSlackNode j := by
  change (G.slackNode i).val < (G.nonSlackNode j).val; rw [slackNode_val, nonSlackNode_val]; omega

/-- Every non-slack injection node precedes every withdrawal node in $\mathcal{V}_d$. -/
theorem injNonSlackNode_lt_withdrawNonSlackNode (G : GasNetwork) (i : Fin G.injCount)
    (j : Fin G.withdrawCount) : G.injNonSlackNode i < G.withdrawNonSlackNode j := by
  change (G.injNonSlackNode i).val < (G.withdrawNonSlackNode j).val
  rw [injNonSlackNode_val, withdrawNonSlackNode_val]; omega

/-- Every injection node precedes every withdrawal node in $\mathcal{V}$. -/
theorem injNode_lt_withdrawNode (G : GasNetwork) (i : Fin G.injCount)
    (j : Fin G.withdrawCount) : G.injNode i < G.withdrawNode j := by
  change (G.nonSlackNode (G.injNonSlackNode i)).val <
    (G.nonSlackNode (G.withdrawNonSlackNode j)).val
  rw [nonSlackNode_val, nonSlackNode_val, injNonSlackNode_val, withdrawNonSlackNode_val]; omega

/-- Slack nodes and non-slack nodes are disjoint. -/
theorem slackNode_ne_nonSlackNode (G : GasNetwork) (i : Fin G.slackCount)
    (j : Fin G.nonSlackCount) : G.slackNode i ≠ G.nonSlackNode j :=
  (G.slackNode_lt_nonSlackNode i j).ne

/-- Injection nodes and withdrawal nodes are disjoint in $\mathcal{V}_d$. -/
theorem injNonSlackNode_ne_withdrawNonSlackNode (G : GasNetwork) (i : Fin G.injCount)
    (j : Fin G.withdrawCount) : G.injNonSlackNode i ≠ G.withdrawNonSlackNode j :=
  (G.injNonSlackNode_lt_withdrawNonSlackNode i j).ne

/-- Every node in $\mathcal{V}$ is either a slack node or a non-slack node. -/
theorem eq_slackNode_or_nonSlackNode (G : GasNetwork) (v : Fin G.nodeCount) :
    (∃ i : Fin G.slackCount, G.slackNode i = v) ∨
      (∃ j : Fin G.nonSlackCount, G.nonSlackNode j = v) := by
  by_cases hv : v.val < G.slackCount
  · exact Or.inl ⟨⟨v.val, hv⟩, Fin.ext rfl⟩
  · have hlt : v.val < G.slackCount + G.nonSlackCount := by
      rw [nonSlackCount_def, ← G.nodeCount_eq]; exact v.isLt
    exact Or.inr ⟨⟨v.val - G.slackCount, by omega⟩,
      Fin.ext (by simp only [nonSlackNode_val]; omega)⟩

/-- Every non-slack node in $\mathcal{V}_d$ is either an injection node or a withdrawal node. -/
theorem eq_injNonSlackNode_or_withdrawNonSlackNode (G : GasNetwork) (j : Fin G.nonSlackCount) :
    (∃ i : Fin G.injCount, G.injNonSlackNode i = j) ∨
      (∃ i : Fin G.withdrawCount, G.withdrawNonSlackNode i = j) := by
  by_cases hj : j.val < G.injCount
  · exact Or.inl ⟨⟨j.val, hj⟩, Fin.ext rfl⟩
  · have hlt : j.val < G.injCount + G.withdrawCount := by
      rw [← nonSlackCount_def]; exact j.isLt
    exact Or.inr ⟨⟨j.val - G.injCount, by omega⟩,
      Fin.ext (by simp only [withdrawNonSlackNode_val]; omega)⟩

/-- Set of incoming edges ${}_{\mapsto} j = \{k \in \mathcal{E} \mid k : i \mapsto j\}$. -/
def inEdges (G : GasNetwork) (j : Fin G.nodeCount) : Finset (Fin G.edgeCount) :=
  Finset.univ.filter fun k ↦ G.tgt k = j

/-- Unfolding formula for `GasNetwork.inEdges`. -/
theorem inEdges_def (G : GasNetwork) (j : Fin G.nodeCount) :
    G.inEdges j = Finset.univ.filter fun k ↦ G.tgt k = j := rfl

@[simp, grind =]
theorem mem_inEdges {G : GasNetwork} {j : Fin G.nodeCount} {k : Fin G.edgeCount} :
    k ∈ G.inEdges j ↔ G.tgt k = j := by simp [inEdges_def]

/-- Set of outgoing edges $j_{\mapsto} = \{k \in \mathcal{E} \mid k : j \mapsto i\}$. -/
def outEdges (G : GasNetwork) (j : Fin G.nodeCount) : Finset (Fin G.edgeCount) :=
  Finset.univ.filter fun k ↦ G.src k = j

/-- Unfolding formula for `GasNetwork.outEdges`. -/
theorem outEdges_def (G : GasNetwork) (j : Fin G.nodeCount) :
    G.outEdges j = Finset.univ.filter fun k ↦ G.src k = j := rfl

@[simp, grind =]
theorem mem_outEdges {G : GasNetwork} {j : Fin G.nodeCount} {k : Fin G.edgeCount} :
    k ∈ G.outEdges j ↔ G.src k = j := by simp [outEdges_def]

/-- At every node $j$, incoming and outgoing edge sets are disjoint (no self-loops). -/
theorem disjoint_inEdges_outEdges (G : GasNetwork) (j : Fin G.nodeCount) :
    Disjoint (G.inEdges j) (G.outEdges j) := by
  rw [Finset.disjoint_left]; intro k hIn hOut
  rw [mem_inEdges] at hIn; rw [mem_outEdges] at hOut; exact G.noSelfLoop k (hOut.trans hIn.symm)

/-- Predicate stating that no pipeline edge terminates at a slack node. -/
def NoIncomingToSlack (G : GasNetwork) : Prop :=
  ∀ i : Fin G.slackCount, G.inEdges (G.slackNode i) = ∅

end GasNetwork

/-- Multiplicative compressor and regulator ratios $(\underline{\mu}_k, \overline{\mu}_k)$ on a
network with $E$ pipeline edges, satisfying $\underline{\mu}_k \ge 1$ and
$\overline{\mu}_k \ge 1$. -/
@[ext]
structure NetworkControls (E : ℕ) where
  /-- Inlet compressor ratios $\underline{\mu}_k \ge 1$. -/
  muUnder : Fin E → ℝ
  /-- Outlet regulator ratios $\overline{\mu}_k \ge 1$. -/
  muOver : Fin E → ℝ
  /-- Lower bound $\underline{\mu}_k \ge 1$ on every edge. -/
  one_le_muUnder : ∀ k, 1 ≤ muUnder k
  /-- Lower bound $\overline{\mu}_k \ge 1$ on every edge. -/
  one_le_muOver : ∀ k, 1 ≤ muOver k

/-- Forward transformation at a slack node from partial densities $(s^{(1)}, s^{(2)})$ to slack
pressure and second-species mass fraction $(p_s, \alpha^{(2)})$. -/
noncomputable def slackPressureAndConcOfDensities (w : GasMixtureWaveSpeeds)
    (s : ℝ × ℝ) : ℝ × ℝ :=
  (daltonPressure w.sigma1 w.sigma2 s.1 s.2, massFraction s.1 s.2 1)

/-- Unfolding formula for `slackPressureAndConcOfDensities`. -/
theorem slackPressureAndConcOfDensities_def (w : GasMixtureWaveSpeeds) (s : ℝ × ℝ) :
    slackPressureAndConcOfDensities w s =
      (daltonPressure w.sigma1 w.sigma2 s.1 s.2, massFraction s.1 s.2 1) := rfl

/-- Inverse transformation at a slack node from slack pressure and second-species mass fraction
$(p_s, \alpha^{(2)})$ to partial densities $(s^{(1)}, s^{(2)})$. -/
noncomputable def slackDensitiesOfPressureAndConc (w : GasMixtureWaveSpeeds)
    (pAlpha : ℝ × ℝ) : ℝ × ℝ :=
  let denom := mixtureWaveSpeedSq w.sigma1 w.sigma2 (1 - pAlpha.2) pAlpha.2
  ((1 - pAlpha.2) * pAlpha.1 / denom, pAlpha.2 * pAlpha.1 / denom)

/-- Unfolding formula for `slackDensitiesOfPressureAndConc`. -/
theorem slackDensitiesOfPressureAndConc_def (w : GasMixtureWaveSpeeds) (pAlpha : ℝ × ℝ) :
    slackDensitiesOfPressureAndConc w pAlpha =
      ((1 - pAlpha.2) * pAlpha.1 /
          mixtureWaveSpeedSq w.sigma1 w.sigma2 (1 - pAlpha.2) pAlpha.2,
        pAlpha.2 * pAlpha.1 /
          mixtureWaveSpeedSq w.sigma1 w.sigma2 (1 - pAlpha.2) pAlpha.2) := rfl

/-- Exact round-trip bijection between slack-node partial densities
$\{(s_1, s_2) \mid 0 \le s_1,\, 0 \le s_2,\, 0 < s_1 + s_2\}$ and slack-node pressure-concentration
pairs $\{(p_s, \alpha_2) \mid 0 < p_s,\, 0 \le \alpha_2 \le 1\}$. -/
theorem slackPressureAndConc_bijection (w : GasMixtureWaveSpeeds) :
    (∀ s : ℝ × ℝ, 0 ≤ s.1 → 0 ≤ s.2 → 0 < s.1 + s.2 →
      0 < (slackPressureAndConcOfDensities w s).1 ∧
        0 ≤ (slackPressureAndConcOfDensities w s).2 ∧
        (slackPressureAndConcOfDensities w s).2 ≤ 1 ∧
        slackDensitiesOfPressureAndConc w (slackPressureAndConcOfDensities w s) = s) ∧
    (∀ pa : ℝ × ℝ, 0 < pa.1 → 0 ≤ pa.2 → pa.2 ≤ 1 →
      0 ≤ (slackDensitiesOfPressureAndConc w pa).1 ∧
        0 ≤ (slackDensitiesOfPressureAndConc w pa).2 ∧
        0 < (slackDensitiesOfPressureAndConc w pa).1 +
          (slackDensitiesOfPressureAndConc w pa).2 ∧
        slackPressureAndConcOfDensities w (slackDensitiesOfPressureAndConc w pa) = pa) := by
  constructor
  · rintro ⟨s₁, s₂⟩ hs₁ hs₂ hsum
    rw [slackPressureAndConcOfDensities_def, slackDensitiesOfPressureAndConc_def]
    simp only [massFraction_one]
    have hp_pos := daltonPressure_pos w.sigma1_pos w.sigma2_pos hs₁ hs₂ hsum
    refine ⟨hp_pos, div_nonneg hs₂ hsum.le,
      (div_le_one hsum).mpr (le_add_of_nonneg_left hs₁), ?_⟩
    have hden :
        mixtureWaveSpeedSq w.sigma1 w.sigma2 (1 - s₂ / (s₁ + s₂)) (s₂ / (s₁ + s₂)) =
          daltonPressure w.sigma1 w.sigma2 s₁ s₂ / (s₁ + s₂) := by
      rw [mixtureWaveSpeedSq_def, daltonPressure_def]
      field_simp [hsum.ne']; ring
    rw [hden]
    ext <;> dsimp only
    · field_simp [hsum.ne', hp_pos.ne']; ring
    · field_simp [hsum.ne', hp_pos.ne']
  · rintro ⟨p, α⟩ hp hα0 hα1
    rw [slackDensitiesOfPressureAndConc_def, slackPressureAndConcOfDensities_def]
    set D := mixtureWaveSpeedSq w.sigma1 w.sigma2 (1 - α) α
    have hdenom := mixtureWaveSpeedSq_pos w.sigma1_pos w.sigma2_pos hα0 hα1
    have hsum_pos : 0 < (1 - α) * p / D + α * p / D := by
      have heq : (1 - α) * p / D + α * p / D = p / D := by ring
      rw [heq]; exact div_pos hp hdenom
    refine ⟨div_nonneg (mul_nonneg (sub_nonneg.mpr hα1) hp.le) hdenom.le,
      div_nonneg (mul_nonneg hα0 hp.le) hdenom.le, hsum_pos, ?_⟩
    have hD_eq : daltonPressure w.sigma1 w.sigma2 ((1 - α) * p / D) (α * p / D) = p := by
      rw [daltonPressure_def]
      have hD_def : D = w.sigma1 ^ 2 * (1 - α) + w.sigma2 ^ 2 * α := mixtureWaveSpeedSq_def ..
      have hmul : w.sigma1 ^ 2 * ((1 - α) * p / D) + w.sigma2 ^ 2 * (α * p / D) =
          (w.sigma1 ^ 2 * (1 - α) + w.sigma2 ^ 2 * α) * p / D := by ring
      rw [hmul, ← hD_def, mul_div_cancel_left₀ _ hdenom.ne']
    ext <;> dsimp only
    · exact hD_eq
    · rw [massFraction_one]
      have hsum_eq : (1 - α) * p / D + α * p / D = p / D := by ring
      have hD_ne : D ≠ 0 := hdenom.ne'
      rw [hsum_eq]
      field_simp [hD_ne, hp.ne']

/-- `Set.BijOn` specialization of `slackPressureAndConc_bijection`. -/
theorem bijOn_slackPressureAndConcOfDensities (w : GasMixtureWaveSpeeds) :
    Set.BijOn (slackPressureAndConcOfDensities w)
      { s : ℝ × ℝ | 0 ≤ s.1 ∧ 0 ≤ s.2 ∧ 0 < s.1 + s.2 }
      { pa : ℝ × ℝ | 0 < pa.1 ∧ 0 ≤ pa.2 ∧ pa.2 ≤ 1 } := by
  have hbij := slackPressureAndConc_bijection w
  refine ⟨fun s hs ↦ ?_, fun x hx y hy hxy ↦ ?_, fun pa hpa ↦ ?_⟩
  · have h := hbij.1 s hs.1 hs.2.1 hs.2.2; exact ⟨h.1, h.2.1, h.2.2.1⟩
  · rw [← (hbij.1 x hx.1 hx.2.1 hx.2.2).2.2.2, ← (hbij.1 y hy.1 hy.2.1 hy.2.2).2.2.2, hxy]
  · have h := hbij.2 pa hpa.1 hpa.2.1 hpa.2.2
    exact ⟨slackDensitiesOfPressureAndConc w pa, ⟨h.1, h.2.1, h.2.2.1⟩, h.2.2.2⟩

end NetworkGraphAndControls

/-! ### 4. Network Boundary Conditions, Steady State, and Complete IBVP -/

section NetworkBoundaryAndIBVP

/-- Net species-$m$ mass inflow balance at node $j \in \mathcal{V}$:
$\sum_{k \in {}_{\mapsto} j} \chi_k \overline{\eta}_k^{(m)}(t) \overline{\varphi}_k(t) -
\sum_{k \in j_{\mapsto}} \chi_k \underline{\eta}_k^{(m)}(t) \underline{\varphi}_k(t)$. -/
noncomputable def nodalSpeciesFluxBalance (G : GasNetwork)
    (ρ₁ ρ₂ φ : Fin G.edgeCount → ℝ → ℝ → ℝ) (t : ℝ) (j : Fin G.nodeCount) (m : Fin 2) : ℝ :=
  (∑ k ∈ G.inEdges j, (G.pipe k).crossSectionArea *
      massFraction (ρ₁ k t (G.pipe k).length) (ρ₂ k t (G.pipe k).length) m *
      φ k t (G.pipe k).length) -
    (∑ k ∈ G.outEdges j, (G.pipe k).crossSectionArea *
      massFraction (ρ₁ k t 0) (ρ₂ k t 0) m * φ k t 0)

/-- Unfolding formula for `nodalSpeciesFluxBalance`. -/
theorem nodalSpeciesFluxBalance_def (G : GasNetwork)
    (ρ₁ ρ₂ φ : Fin G.edgeCount → ℝ → ℝ → ℝ) (t : ℝ) (j : Fin G.nodeCount) (m : Fin 2) :
    nodalSpeciesFluxBalance G ρ₁ ρ₂ φ t j m =
      (∑ k ∈ G.inEdges j, (G.pipe k).crossSectionArea *
          massFraction (ρ₁ k t (G.pipe k).length) (ρ₂ k t (G.pipe k).length) m *
          φ k t (G.pipe k).length) -
        (∑ k ∈ G.outEdges j, (G.pipe k).crossSectionArea *
          massFraction (ρ₁ k t 0) (ρ₂ k t 0) m * φ k t 0) := rfl

/-- Network boundary conditions `(5)-(7)` on $[0, T]$ for compressor/regulator controls `ctrl`,
slack partial densities `(s₁, s₂)`, non-slack injection `(q, β₂)`, withdrawal `w`, edge fields
`(ρ₁, ρ₂, φ)`, and non-slack nodal partial densities `(ρNode₁, ρNode₂)`. -/
def IsNetworkBoundaryCondition (G : GasNetwork) (T : ℝ)
    (ctrl : ℝ → NetworkControls G.edgeCount)
    (s₁ s₂ : ℝ → Fin G.slackCount → ℝ) (q β₂ : ℝ → Fin G.injCount → ℝ)
    (w : ℝ → Fin G.withdrawCount → ℝ) (ρ₁ ρ₂ φ : Fin G.edgeCount → ℝ → ℝ → ℝ)
    (ρNode₁ ρNode₂ : ℝ → Fin G.nonSlackCount → ℝ) : Prop :=
  0 < T ∧
    (∀ t ∈ Icc 0 T, ∀ i : Fin G.slackCount,
      0 ≤ s₁ t i ∧ 0 ≤ s₂ t i ∧ 0 < s₁ t i + s₂ t i) ∧
    (∀ t ∈ Icc 0 T, ∀ j : Fin G.nonSlackCount,
      0 ≤ ρNode₁ t j ∧ 0 ≤ ρNode₂ t j ∧ 0 < ρNode₁ t j + ρNode₂ t j) ∧
    (∀ t ∈ Icc 0 T, ∀ i : Fin G.injCount, 0 ≤ q t i ∧ 0 ≤ β₂ t i ∧ β₂ t i ≤ 1) ∧
    (∀ t ∈ Icc 0 T, ∀ i : Fin G.withdrawCount, 0 ≤ w t i) ∧
    (∀ t ∈ Icc 0 T, ∀ (k : Fin G.edgeCount) (i : Fin G.slackCount) (j : Fin G.nonSlackCount),
      G.src k = G.slackNode i → G.tgt k = G.nonSlackNode j →
        ρ₁ k t 0 = (ctrl t).muUnder k * s₁ t i ∧
        ρ₂ k t 0 = (ctrl t).muUnder k * s₂ t i ∧
        ρ₁ k t (G.pipe k).length = (ctrl t).muOver k * ρNode₁ t j ∧
        ρ₂ k t (G.pipe k).length = (ctrl t).muOver k * ρNode₂ t j) ∧
    (∀ t ∈ Icc 0 T, ∀ (k : Fin G.edgeCount) (i j : Fin G.nonSlackCount),
      G.src k = G.nonSlackNode i → G.tgt k = G.nonSlackNode j →
        ρ₁ k t 0 = (ctrl t).muUnder k * ρNode₁ t i ∧
        ρ₂ k t 0 = (ctrl t).muUnder k * ρNode₂ t i ∧
        ρ₁ k t (G.pipe k).length = (ctrl t).muOver k * ρNode₁ t j ∧
        ρ₂ k t (G.pipe k).length = (ctrl t).muOver k * ρNode₂ t j) ∧
    (∀ t ∈ Icc 0 T, ∀ (i : Fin G.injCount) (m : Fin 2),
      -(if m = 0 then 1 - β₂ t i else β₂ t i) * q t i =
        nodalSpeciesFluxBalance G ρ₁ ρ₂ φ t (G.injNode i) m) ∧
    (∀ t ∈ Icc 0 T, ∀ (i : Fin G.withdrawCount) (m : Fin 2),
      massFraction (ρNode₁ t (G.withdrawNonSlackNode i))
          (ρNode₂ t (G.withdrawNonSlackNode i)) m * w t i =
        nodalSpeciesFluxBalance G ρ₁ ρ₂ φ t (G.withdrawNode i) m)

private lemma massFraction_mul_left {μ : ℝ} (hμ : μ ≠ 0) (a b : ℝ) (m : Fin 2) :
    massFraction (μ * a) (μ * b) m = massFraction a b m := by
  fin_cases m <;> simp only [Fin.zero_eta, Fin.mk_one, massFraction_zero, massFraction_one] <;>
    rw [← mul_add, mul_div_mul_left _ _ hμ]

/-- Along an edge leaving a slack node $i \in \mathcal{V}_s$ and entering a non-slack node, the
compressor ratio cancels so the edge inlet mass fraction equals the slack node mass fraction. -/
theorem IsNetworkBoundaryCondition.inlet_massFraction_eq_slack {G : GasNetwork} {T : ℝ}
    {ctrl : ℝ → NetworkControls G.edgeCount}
    {s₁ s₂ : ℝ → Fin G.slackCount → ℝ} {q β₂ : ℝ → Fin G.injCount → ℝ}
    {w : ℝ → Fin G.withdrawCount → ℝ} {ρ₁ ρ₂ φ : Fin G.edgeCount → ℝ → ℝ → ℝ}
    {ρNode₁ ρNode₂ : ℝ → Fin G.nonSlackCount → ℝ}
    (hbc : IsNetworkBoundaryCondition G T ctrl s₁ s₂ q β₂ w ρ₁ ρ₂ φ ρNode₁ ρNode₂)
    {t : ℝ} (ht : t ∈ Icc 0 T) {k : Fin G.edgeCount} {i : Fin G.slackCount}
    {j : Fin G.nonSlackCount} (hsrc : G.src k = G.slackNode i) (htgt : G.tgt k = G.nonSlackNode j)
    (m : Fin 2) :
    massFraction (ρ₁ k t 0) (ρ₂ k t 0) m = massFraction (s₁ t i) (s₂ t i) m := by
  have h5 := hbc.2.2.2.2.2.1 t ht k i j hsrc htgt
  rw [h5.1, h5.2.1]
  exact massFraction_mul_left (by linarith [(ctrl t).one_le_muUnder k]) _ _ m

/-- Along an edge leaving a non-slack node $i \in \mathcal{V}_d$ and entering a non-slack node,
the compressor ratio cancels so the edge inlet mass fraction equals the source node mass
fraction. -/
theorem IsNetworkBoundaryCondition.inlet_massFraction_eq_nonSlack {G : GasNetwork} {T : ℝ}
    {ctrl : ℝ → NetworkControls G.edgeCount}
    {s₁ s₂ : ℝ → Fin G.slackCount → ℝ} {q β₂ : ℝ → Fin G.injCount → ℝ}
    {w : ℝ → Fin G.withdrawCount → ℝ} {ρ₁ ρ₂ φ : Fin G.edgeCount → ℝ → ℝ → ℝ}
    {ρNode₁ ρNode₂ : ℝ → Fin G.nonSlackCount → ℝ}
    (hbc : IsNetworkBoundaryCondition G T ctrl s₁ s₂ q β₂ w ρ₁ ρ₂ φ ρNode₁ ρNode₂)
    {t : ℝ} (ht : t ∈ Icc 0 T) {k : Fin G.edgeCount} {i j : Fin G.nonSlackCount}
    (hsrc : G.src k = G.nonSlackNode i) (htgt : G.tgt k = G.nonSlackNode j) (m : Fin 2) :
    massFraction (ρ₁ k t 0) (ρ₂ k t 0) m = massFraction (ρNode₁ t i) (ρNode₂ t i) m := by
  have h6 := hbc.2.2.2.2.2.2.1 t ht k i j hsrc htgt
  rw [h6.1, h6.2.1]
  exact massFraction_mul_left (by linarith [(ctrl t).one_le_muUnder k]) _ _ m

/-- Along any edge entering a non-slack node $j \in \mathcal{V}_d$, the regulator ratio cancels so
the edge outlet mass fraction equals the target node mass fraction. -/
theorem IsNetworkBoundaryCondition.outlet_massFraction_eq_nonSlack {G : GasNetwork} {T : ℝ}
    {ctrl : ℝ → NetworkControls G.edgeCount}
    {s₁ s₂ : ℝ → Fin G.slackCount → ℝ} {q β₂ : ℝ → Fin G.injCount → ℝ}
    {w : ℝ → Fin G.withdrawCount → ℝ} {ρ₁ ρ₂ φ : Fin G.edgeCount → ℝ → ℝ → ℝ}
    {ρNode₁ ρNode₂ : ℝ → Fin G.nonSlackCount → ℝ}
    (hbc : IsNetworkBoundaryCondition G T ctrl s₁ s₂ q β₂ w ρ₁ ρ₂ φ ρNode₁ ρNode₂)
    {t : ℝ} (ht : t ∈ Icc 0 T) {k : Fin G.edgeCount} {j : Fin G.nonSlackCount}
    (htgt : G.tgt k = G.nonSlackNode j) (m : Fin 2) :
    massFraction (ρ₁ k t (G.pipe k).length) (ρ₂ k t (G.pipe k).length) m =
      massFraction (ρNode₁ t j) (ρNode₂ t j) m := by
  have hμ : (ctrl t).muOver k ≠ 0 := by linarith [(ctrl t).one_le_muOver k]
  rcases G.eq_slackNode_or_nonSlackNode (G.src k) with ⟨i, hsrc⟩ | ⟨i, hsrc⟩
  · have h5 := hbc.2.2.2.2.2.1 t ht k i j hsrc.symm htgt
    rw [h5.2.2.1, h5.2.2.2]; exact massFraction_mul_left hμ _ _ m
  · have h6 := hbc.2.2.2.2.2.2.1 t ht k i j hsrc.symm htgt
    rw [h6.2.2.1, h6.2.2.2]; exact massFraction_mul_left hμ _ _ m

private lemma sum_massFraction_flux_eq {ι : Type*} (s : Finset ι)
    (χ ρ₁ ρ₂ φ : ι → ℝ) (hρ : ∀ k ∈ s, ρ₁ k + ρ₂ k ≠ 0) :
    (∑ k ∈ s, χ k * massFraction (ρ₁ k) (ρ₂ k) 0 * φ k) +
      (∑ k ∈ s, χ k * massFraction (ρ₁ k) (ρ₂ k) 1 * φ k) = ∑ k ∈ s, χ k * φ k := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hm := massFraction_add_eq_one (hρ k hk)
  calc
    χ k * massFraction (ρ₁ k) (ρ₂ k) 0 * φ k + χ k * massFraction (ρ₁ k) (ρ₂ k) 1 * φ k =
      χ k * (massFraction (ρ₁ k) (ρ₂ k) 0 + massFraction (ρ₁ k) (ρ₂ k) 1) * φ k := by ring
    _ = χ k * φ k := by rw [hm, mul_one]

/-- Total nodal mass conservation at injection and withdrawal nodes obtained by summing the
species boundary condition `(7)` over $m = 0$ and $m = 1$. -/
theorem IsNetworkBoundaryCondition.nodal_total_mass_conservation {G : GasNetwork} {T : ℝ}
    {ctrl : ℝ → NetworkControls G.edgeCount}
    {s₁ s₂ : ℝ → Fin G.slackCount → ℝ} {q β₂ : ℝ → Fin G.injCount → ℝ}
    {w : ℝ → Fin G.withdrawCount → ℝ} {ρ₁ ρ₂ φ : Fin G.edgeCount → ℝ → ℝ → ℝ}
    {ρNode₁ ρNode₂ : ℝ → Fin G.nonSlackCount → ℝ}
    (hbc : IsNetworkBoundaryCondition G T ctrl s₁ s₂ q β₂ w ρ₁ ρ₂ φ ρNode₁ ρNode₂)
    {t : ℝ} (ht : t ∈ Icc 0 T)
    (hpos : ∀ k : Fin G.edgeCount, ∀ x ∈ Icc 0 (G.pipe k).length, 0 < ρ₁ k t x + ρ₂ k t x) :
    (∀ i : Fin G.injCount,
      (∑ k ∈ G.inEdges (G.injNode i),
          (G.pipe k).crossSectionArea * φ k t (G.pipe k).length) -
        (∑ k ∈ G.outEdges (G.injNode i),
          (G.pipe k).crossSectionArea * φ k t 0) = -q t i) ∧
    (∀ i : Fin G.withdrawCount,
      (∑ k ∈ G.inEdges (G.withdrawNode i),
          (G.pipe k).crossSectionArea * φ k t (G.pipe k).length) -
        (∑ k ∈ G.outEdges (G.withdrawNode i),
          (G.pipe k).crossSectionArea * φ k t 0) = w t i) := by
  have hOut : ∀ k, ρ₁ k t (G.pipe k).length + ρ₂ k t (G.pipe k).length ≠ 0 :=
    fun k ↦ (hpos k (G.pipe k).length ⟨(G.pipe k).length_pos.le, le_rfl⟩).ne'
  have hIn : ∀ k, ρ₁ k t 0 + ρ₂ k t 0 ≠ 0 :=
    fun k ↦ (hpos k 0 ⟨le_rfl, (G.pipe k).length_pos.le⟩).ne'
  have hbal : ∀ j : Fin G.nodeCount,
      nodalSpeciesFluxBalance G ρ₁ ρ₂ φ t j 0 + nodalSpeciesFluxBalance G ρ₁ ρ₂ φ t j 1 =
        (∑ k ∈ G.inEdges j, (G.pipe k).crossSectionArea * φ k t (G.pipe k).length) -
          (∑ k ∈ G.outEdges j, (G.pipe k).crossSectionArea * φ k t 0) := by
    intro j; simp only [nodalSpeciesFluxBalance_def]
    have s1 := sum_massFraction_flux_eq (G.inEdges j) (fun k ↦ (G.pipe k).crossSectionArea)
      (fun k ↦ ρ₁ k t (G.pipe k).length) (fun k ↦ ρ₂ k t (G.pipe k).length)
      (fun k ↦ φ k t (G.pipe k).length) (fun k _ ↦ hOut k)
    have s2 := sum_massFraction_flux_eq (G.outEdges j) (fun k ↦ (G.pipe k).crossSectionArea)
      (fun k ↦ ρ₁ k t 0) (fun k ↦ ρ₂ k t 0) (fun k ↦ φ k t 0) (fun k _ ↦ hIn k)
    linarith
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · have h0 := hbc.2.2.2.2.2.2.2.1 t ht i 0
    have h1 := hbc.2.2.2.2.2.2.2.1 t ht i 1
    simp only [Fin.isValue, ite_true, ite_false, one_ne_zero] at h0 h1
    linarith [hbal (G.injNode i)]
  · have h0 := hbc.2.2.2.2.2.2.2.2 t ht i 0
    have h1 := hbc.2.2.2.2.2.2.2.2 t ht i 1
    have hm := massFraction_add_eq_one (hbc.2.2.1 t ht (G.withdrawNonSlackNode i)).2.2.ne'
    have hcomb :
        massFraction (ρNode₁ t (G.withdrawNonSlackNode i))
            (ρNode₂ t (G.withdrawNonSlackNode i)) 0 * w t i +
          massFraction (ρNode₁ t (G.withdrawNonSlackNode i))
            (ρNode₂ t (G.withdrawNonSlackNode i)) 1 * w t i = w t i := by
      rw [← add_mul, hm, one_mul]
    linarith [hbal (G.withdrawNode i)]

/-- Steady-state network PDE predicate: time-independent configuration `(ϱ₁, ϱ₂, ϕ, ϱNode₁,
ϱNode₂)` solves the network PDEs and boundary conditions for time-invariant controls `ctrl₀` and
boundary values `(s₁₀, s₂₀, q₀, β₂₀, w₀)`. -/
def IsSteadyStateNetworkPDE (G : GasNetwork) (T : ℝ)
    (ctrl₀ : NetworkControls G.edgeCount) (s₁₀ s₂₀ : Fin G.slackCount → ℝ)
    (q₀ β₂₀ : Fin G.injCount → ℝ) (w₀ : Fin G.withdrawCount → ℝ)
    (ϱ₁ ϱ₂ ϕ : Fin G.edgeCount → ℝ → ℝ) (ϱNode₁ ϱNode₂ : Fin G.nonSlackCount → ℝ) : Prop :=
  (∀ k : Fin G.edgeCount,
    IsPartialDensityPipePDE (G.pipe k) G.waves T
      (fun _ x ↦ ϱ₁ k x) (fun _ x ↦ ϱ₂ k x) (fun _ x ↦ ϕ k x)) ∧
  IsNetworkBoundaryCondition G T (fun _ ↦ ctrl₀) (fun _ ↦ s₁₀) (fun _ ↦ s₂₀)
    (fun _ ↦ q₀) (fun _ ↦ β₂₀) (fun _ ↦ w₀)
    (fun k _ x ↦ ϱ₁ k x) (fun k _ x ↦ ϱ₂ k x) (fun k _ x ↦ ϕ k x)
    (fun _ ↦ ϱNode₁) (fun _ ↦ ϱNode₂)

/-- Steady-state initial condition `(8)`: at $t = 0$, the edge partial densities
$\rho_k^{(m)}(0, x) = \varrho_k^{(m)}(x)$ agree with a steady-state solution corresponding to the
initial boundary values at $t = 0$. -/
def IsSteadyStateInitialCondition (G : GasNetwork) (T : ℝ)
    (ctrl : ℝ → NetworkControls G.edgeCount)
    (s₁ s₂ : ℝ → Fin G.slackCount → ℝ) (q β₂ : ℝ → Fin G.injCount → ℝ)
    (w : ℝ → Fin G.withdrawCount → ℝ) (ρ₁ ρ₂ : Fin G.edgeCount → ℝ → ℝ → ℝ) : Prop :=
  ∃ (ϱ₁ ϱ₂ ϕ : Fin G.edgeCount → ℝ → ℝ) (ϱNode₁ ϱNode₂ : Fin G.nonSlackCount → ℝ),
    IsSteadyStateNetworkPDE G T (ctrl 0) (s₁ 0) (s₂ 0) (q 0) (β₂ 0) (w 0)
      ϱ₁ ϱ₂ ϕ ϱNode₁ ϱNode₂ ∧
    ∀ (k : Fin G.edgeCount), ∀ x ∈ Icc 0 (G.pipe k).length,
      ρ₁ k 0 x = ϱ₁ k x ∧ ρ₂ k 0 x = ϱ₂ k x

/-- Complete initial-boundary value problem `(3)-(8)` for gas mixture dynamics on a pipeline
network `G`. -/
def IsGasNetworkPDE (G : GasNetwork) (T : ℝ)
    (ctrl : ℝ → NetworkControls G.edgeCount)
    (s₁ s₂ : ℝ → Fin G.slackCount → ℝ) (q β₂ : ℝ → Fin G.injCount → ℝ)
    (w : ℝ → Fin G.withdrawCount → ℝ) (ρ₁ ρ₂ φ : Fin G.edgeCount → ℝ → ℝ → ℝ)
    (ρNode₁ ρNode₂ : ℝ → Fin G.nonSlackCount → ℝ) : Prop :=
  (∀ k : Fin G.edgeCount, IsPartialDensityPipePDE (G.pipe k) G.waves T (ρ₁ k) (ρ₂ k) (φ k)) ∧
  IsNetworkBoundaryCondition G T ctrl s₁ s₂ q β₂ w ρ₁ ρ₂ φ ρNode₁ ρNode₂ ∧
  IsSteadyStateInitialCondition G T ctrl s₁ s₂ q β₂ w ρ₁ ρ₂

end NetworkBoundaryAndIBVP

/-! ### 5. Concrete Instantiations and Non-Vacuity Witnesses -/

section ConcreteWitnesses

/-- Realistic natural-gas / hydrogen wave speeds ($\sigma_1 = 377\ \mathrm{m/s}$,
$\sigma_2 = 2.8\,\sigma_1 = 1055.6\ \mathrm{m/s}$). -/
def hydrogenMethaneWaveSpeeds : GasMixtureWaveSpeeds where
  sigma1 := 377
  sigma2 := 2.8 * 377
  sigma1_pos := by norm_num
  sigma2_pos := by norm_num

@[simp] theorem hydrogenMethaneWaveSpeeds_sigma1 : hydrogenMethaneWaveSpeeds.sigma1 = 377 := rfl
@[simp] theorem hydrogenMethaneWaveSpeeds_sigma2 :
    hydrogenMethaneWaveSpeeds.sigma2 = 2.8 * 377 := rfl

/-- First pipeline segment: $20\ \mathrm{km}$ trunk line ($D = 0.9144\ \mathrm{m}$,
$\lambda = 0.01$). -/
def trunkGasPipe : GasPipe where
  length := 20000
  diameter := 0.9144
  friction := 0.01
  length_pos := by norm_num
  diameter_pos := by norm_num
  friction_pos := by norm_num

@[simp] theorem trunkGasPipe_length : trunkGasPipe.length = 20000 := rfl
@[simp] theorem trunkGasPipe_diameter : trunkGasPipe.diameter = 0.9144 := rfl
@[simp] theorem trunkGasPipe_friction : trunkGasPipe.friction = 0.01 := rfl

/-- Second pipeline segment: $60\ \mathrm{km}$ branch line ($D = 0.635\ \mathrm{m}$,
$\lambda = 0.015$). -/
def branchGasPipe : GasPipe where
  length := 60000
  diameter := 0.635
  friction := 0.015
  length_pos := by norm_num
  diameter_pos := by norm_num
  friction_pos := by norm_num

@[simp] theorem branchGasPipe_length : branchGasPipe.length = 60000 := rfl
@[simp] theorem branchGasPipe_diameter : branchGasPipe.diameter = 0.635 := rfl
@[simp] theorem branchGasPipe_friction : branchGasPipe.friction = 0.015 := rfl

/-- Concrete 3-node, 2-edge directed gas network (`slack 0 ↦ injection 1 ↦ withdrawal 2`) with
distinct pipelines and hydrogen-methane wave speeds. -/
def threeNodeNetwork : GasNetwork where
  edgeCount := 2
  nodeCount := 3
  src := fun k ↦ if k = 0 then 0 else 1
  tgt := fun k ↦ if k = 0 then 1 else 2
  noSelfLoop := by intro k; fin_cases k <;> decide
  slackCount := 1
  injCount := 1
  withdrawCount := 1
  nodeCount_eq := rfl
  pipe := fun k ↦ if k = 0 then trunkGasPipe else branchGasPipe
  waves := hydrogenMethaneWaveSpeeds

/-- Verification that `threeNodeNetwork` has no edges entering its slack node. -/
theorem threeNodeNetwork_noIncomingToSlack : threeNodeNetwork.NoIncomingToSlack := by
  intro i
  ext k
  fin_cases i; fin_cases k <;>
    simp only [GasNetwork.mem_inEdges, Finset.notMem_empty, iff_false] <;>
    intro h <;>
    have hv := congrArg Fin.val h <;>
    simp only [GasNetwork.slackNode_val] at hv <;>
    revert hv <;> decide

/-- Concrete compressor and regulator controls with $\underline{\mu}_k > 1$ and
$\overline{\mu}_k > 1$ on both edges of `threeNodeNetwork`. -/
def threeNodeControls : NetworkControls 2 where
  muUnder := fun k ↦ if k = 0 then 1.0678 else 1.0140
  muOver := fun k ↦ if k = 0 then 1.02 else 1.01
  one_le_muUnder := fun k ↦ by fin_cases k <;> norm_num
  one_le_muOver := fun k ↦ by fin_cases k <;> norm_num

@[simp] theorem threeNodeControls_muUnder (k : Fin 2) :
    threeNodeControls.muUnder k = if k = 0 then 1.0678 else 1.0140 := rfl
@[simp] theorem threeNodeControls_muOver (k : Fin 2) :
    threeNodeControls.muOver k = if k = 0 then 1.02 else 1.01 := rfl

/-- Instantiation of `slackPressureAndConc_bijection` on a concrete $7\ \mathrm{MPa}$
hydrogen-methane mixture ($\alpha_2 = 1/50$, $\sigma_1 = 377$, $\sigma_2 = 2.8\,\sigma_1$). -/
theorem hydrogenMethane_slack_bijection :
    let pa : ℝ × ℝ := (7000000, 1 / 50)
    let s := slackDensitiesOfPressureAndConc hydrogenMethaneWaveSpeeds pa
    0 < s.1 ∧ 0 < s.2 ∧
      slackPressureAndConcOfDensities hydrogenMethaneWaveSpeeds s = pa := by
  dsimp only
  have hbij := (slackPressureAndConc_bijection hydrogenMethaneWaveSpeeds).2
    (7000000, 1 / 50) (by norm_num) (by norm_num) (by norm_num)
  have hdenom := mixtureWaveSpeedSq_pos hydrogenMethaneWaveSpeeds.sigma1_pos
    hydrogenMethaneWaveSpeeds.sigma2_pos (by norm_num : (0 : ℝ) ≤ 1 / 50) (by norm_num)
  refine ⟨?_, ?_, hbij.2.2.2⟩ <;> exact div_pos (by norm_num) hdenom

end ConcreteWitnesses

end Papers.arxiv_2303_17692
