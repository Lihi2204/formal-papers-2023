module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Amakhin, Anton Chizhov, Guillaume
   Girier, Mathieu Desroches, Jan Sieber, Serafim Rodrigues, "Observing hidden neuronal states
   in experiments", arXiv:2308.15477 (v3), https://arxiv.org/abs/2308.15477. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.JumpCalculus
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# General Conductance-Based Neuron Models and Clamp Protocols

This module formalizes the general vector-gate and scalar-gate conductance-based membrane models
under voltage-clamp (VC) and current-clamp (CC) electrophysiology protocols, the coupled slow-fast
ODE vector fields, the steady-state correspondence between closed-loop VC and open-loop CC fast
subsystems, and the concrete Morris–Lecar (ML) and Wang–Buzsáki (WB) neuronal models.

## Main declarations

- `Papers.arxiv_2308_15477.VectorGateMembrane`: general vector-gate conductance-based membrane
  model with channel index type `ι`, per-channel gate index family `κ : ι → Type*`, positive
  capacitance `C > 0`, channel currents `I_j(x_j, V)`, steady-state gating curves `x_{\infty,j}`,
  and positive diagonal relaxation rates `r_{j,k}(V) > 0`.
- `Papers.arxiv_2308_15477.ConductanceMembrane`: scalar-gate conductance-based membrane model
  embedding canonically into `VectorGateMembrane` via `ConductanceMembrane.toVectorGateMembrane`.
- `Papers.arxiv_2308_15477.ConductanceMembrane.vcVectorField`,
  `Papers.arxiv_2308_15477.ConductanceMembrane.ccVectorField`,
  `Papers.arxiv_2308_15477.ConductanceMembrane.vcSlowFastField`,
  `Papers.arxiv_2308_15477.ConductanceMembrane.ccSlowFastField`: fast-subsystem and coupled
  slow-fast ODE vector fields for VC and CC protocols.
- `Papers.arxiv_2308_15477.ConductanceMembrane.isVCEquilibrium_iff`,
  `Papers.arxiv_2308_15477.ConductanceMembrane.isCCEquilibrium_iff`,
  `Papers.arxiv_2308_15477.ConductanceMembrane.isVCEquilibrium_iff_isCCEquilibrium`,
  `Papers.arxiv_2308_15477.ConductanceMembrane.vcCurrent_eq_smoothed_sub_disturbance`,
  `Papers.arxiv_2308_15477.hasDerivAt_smoothedVC_comp`: steady-state and protocol-recasting
  equivalences.
- `Papers.arxiv_2308_15477.MorrisLecarNeuron`, `Papers.arxiv_2308_15477.morrisLecarTypeI`,
  `Papers.arxiv_2308_15477.morrisLecarTypeII`, `Papers.arxiv_2308_15477.WangBuzsakiNeuron`,
  `Papers.arxiv_2308_15477.wangBuzsakiDefault`: Morris–Lecar and Wang–Buzsáki neurons and
  parameter sets.

## Source correspondence

- `ACGDSR_main_and_SI.tex`:
  - Eq. `\eqref{eq:gencond}` (lines 157–172): `VectorGateMembrane`,
    `VectorGateMembrane.vcVectorField`, `VectorGateMembrane.ccVectorField`,
    `VectorGateMembrane.vcSlowFastField`, `VectorGateMembrane.ccSlowFastField`,
    `VectorGateMembrane.isVCEquilibrium_iff_isCCEquilibrium`.
  - Eq. `\eqref{eq:VCSRfast1}` (lines 540–543): `ConductanceMembrane`,
    `ConductanceMembrane.toVectorGateMembrane`, `ConductanceMembrane.vcVectorField`,
    `ConductanceMembrane.ccVectorField`.
  - Eq. `\eqref{eq:VCSR}` (lines 181–187) & Eq. `\eqref{eq:VCSRfast1eq}` (lines 205–211):
    `ConductanceMembrane.vcCurrent`, `ConductanceMembrane.vcSlowFastField`,
    `ConductanceMembrane.eqCurrent`, `ConductanceMembrane.isVCEquilibrium_iff`.
  - Eq. `\eqref{eq:CCSR}` (lines 191–199), Eq. `\eqref{eq:VCSRI}` (lines 245–254), &
    Eq. `\eqref{eq:VCSRIfasteq}` (lines 258–262): `ConductanceMembrane.ccSlowFastField`,
    `ConductanceMembrane.isCCEquilibrium_iff`,
    `ConductanceMembrane.isVCEquilibrium_iff_isCCEquilibrium`,
    `ConductanceMembrane.vcCurrent_eq_smoothed_sub_disturbance`, `hasDerivAt_smoothedVC_comp`.
  - Eq. `\eqref{eq:ML}`–`\eqref{eq:inact}` (lines 332–347) & Table `\ref{tab:variables}`
    (lines 351–367): `MorrisLecarNeuron`, `mlMinf`, `mlWinf`, `mlTauW`,
    `MorrisLecarNeuron.toConductanceMembrane`, `MorrisLecarNeuron.vcVectorField_eq_ode`,
    `morrisLecarTypeI`, `morrisLecarTypeII`.
  - Eq. `\eqref{eq:MLspikes}` (lines 486–492): `mlSpikePulse`, `mlSpikePulse_eq_heaviside_mul`.
  - Eq. `\eqref{eq:WB}`–`\eqref{eq:inactWB}` (lines 373–394) & Table `\ref{tab:variablesWB}`
    (lines 398–412): `WangBuzsakiNeuron`, `WangBuzsakiNeuron.toConductanceMembrane`,
    `WangBuzsakiNeuron.vcVectorField_eq_ode`, `wangBuzsakiDefault`.
  - SI Section S4 (line 532): `ivSlopeRatio`.
-/

public section

namespace Papers.arxiv_2308_15477

noncomputable section

/-! ### General Vector-Gate Conductance-Based Membrane Model (Main Eq. (1)) -/

/-- A general vector-gate conductance-based membrane model (`eq:gencond`) with channel index type
`ι`, per-channel gate index family `κ : ι → Type*`, positive capacitance `C`, channel currents
`I_j(x_j, V)`, steady-state gating vectors `x_{\infty,j}(V)`, and positive diagonal relaxation
rates `r_{j,k}(V) = 1 / \tau_{j,k}(V)`. -/
@[ext]
structure VectorGateMembrane (ι : Type*) (κ : ι → Type*) where
  /-- Membrane capacitance `C`. -/
  capacitance : ℝ
  /-- Ionic current `I_j(x_j, V)` for channel `j` and gate vector `x_j : κ j → ℝ`. -/
  channelCurrent : (j : ι) → (κ j → ℝ) → ℝ → ℝ
  /-- Steady-state gating curve `x_{\infty,j}(V) : κ j → ℝ` for channel `j`. -/
  steadyStateGate : (j : ι) → ℝ → (κ j → ℝ)
  /-- Diagonal relaxation rate `r_{j,k}(V) = 1 / \tau_{j,k}(V)` for channel `j`, gate `k`. -/
  relaxationRate : (j : ι) → κ j → ℝ → ℝ
  /-- Strict positivity of membrane capacitance `C > 0`. -/
  capacitance_pos : 0 < capacitance
  /-- Strict positivity of every gating relaxation rate `r_{j,k}(V) > 0`. -/
  relaxationRate_pos : ∀ j k V, 0 < relaxationRate j k V

/-- Equilibrium state vector `(V, (x_{\infty,j}(V))_{j,k})` of a `VectorGateMembrane`. -/
def VectorGateMembrane.eqState {ι : Type*} {κ : ι → Type*} (M : VectorGateMembrane ι κ)
    (V : ℝ) : Option ((j : ι) × κ j) → ℝ
  | none => V
  | some jk => M.steadyStateGate jk.1 V jk.2

@[simp] theorem VectorGateMembrane.eqState_none {ι : Type*} {κ : ι → Type*}
    (M : VectorGateMembrane ι κ) (V : ℝ) :
    M.eqState V none = V := by
  unfold VectorGateMembrane.eqState
  rfl

@[simp] theorem VectorGateMembrane.eqState_some {ι : Type*} {κ : ι → Type*}
    (M : VectorGateMembrane ι κ) (V : ℝ) (j : ι) (k : κ j) :
    M.eqState V (some ⟨j, k⟩) = M.steadyStateGate j V k := by
  unfold VectorGateMembrane.eqState
  rfl

section VectorGateGeneral

variable {ι : Type*} {κ : ι → Type*} [Fintype ι]

/-- Equilibrium ionic current `I_{\mathrm{eq}}(V) = \sum_j I_j(x_{\infty,j}(V), V)` for a
`VectorGateMembrane`. -/
def VectorGateMembrane.eqCurrent (M : VectorGateMembrane ι κ) (V : ℝ) : ℝ :=
  ∑ j : ι, M.channelCurrent j (M.steadyStateGate j V) V

/-- Definitional expansion of `VectorGateMembrane.eqCurrent`. -/
theorem VectorGateMembrane.eqCurrent_def (M : VectorGateMembrane ι κ) (V : ℝ) :
    M.eqCurrent V = ∑ j : ι, M.channelCurrent j (M.steadyStateGate j V) V := by
  unfold VectorGateMembrane.eqCurrent
  rfl

/-- Proportional voltage-clamp feedback current
`I_{\mathrm{vc}} = g_{\mathrm{c}}(V_{\mathrm{h}} - V)`. -/
def vcCurrent (g_c V_h V : ℝ) : ℝ :=
  g_c * (V_h - V)

/-- Definitional expansion of `vcCurrent`. -/
theorem vcCurrent_def (g_c V_h V : ℝ) :
    vcCurrent g_c V_h V = g_c * (V_h - V) := by
  unfold vcCurrent
  rfl

/-- Fast-subsystem vector field of a `VectorGateMembrane` under voltage clamp at `V_{\mathrm{h}}`.
-/
def VectorGateMembrane.vcVectorField (M : VectorGateMembrane ι κ) (g_c V_h : ℝ)
    (y : Option ((j : ι) × κ j) → ℝ) : Option ((j : ι) × κ j) → ℝ
  | none =>
      (-∑ j : ι, M.channelCurrent j (fun k ↦ y (some ⟨j, k⟩)) (y none) + g_c * (V_h - y none)) /
        M.capacitance
  | some jk =>
      (M.steadyStateGate jk.1 (y none) jk.2 - y (some jk)) * M.relaxationRate jk.1 jk.2 (y none)

@[simp] theorem VectorGateMembrane.vcVectorField_none (M : VectorGateMembrane ι κ) (g_c V_h : ℝ)
    (y : Option ((j : ι) × κ j) → ℝ) :
    M.vcVectorField g_c V_h y none =
      (-∑ j : ι, M.channelCurrent j (fun k ↦ y (some ⟨j, k⟩)) (y none) + g_c * (V_h - y none)) /
        M.capacitance := by
  unfold VectorGateMembrane.vcVectorField
  rfl

@[simp] theorem VectorGateMembrane.vcVectorField_some (M : VectorGateMembrane ι κ) (g_c V_h : ℝ)
    (y : Option ((j : ι) × κ j) → ℝ) (jk : (j : ι) × κ j) :
    M.vcVectorField g_c V_h y (some jk) =
      (M.steadyStateGate jk.1 (y none) jk.2 - y (some jk)) * M.relaxationRate jk.1 jk.2 (y none) :=
  by
  unfold VectorGateMembrane.vcVectorField
  rfl

/-- Fast-subsystem vector field of a `VectorGateMembrane` under current clamp at `I_{\mathrm{h}}`.
-/
def VectorGateMembrane.ccVectorField (M : VectorGateMembrane ι κ) (I_h : ℝ)
    (y : Option ((j : ι) × κ j) → ℝ) : Option ((j : ι) × κ j) → ℝ
  | none =>
      (-∑ j : ι, M.channelCurrent j (fun k ↦ y (some ⟨j, k⟩)) (y none) + I_h) / M.capacitance
  | some jk =>
      (M.steadyStateGate jk.1 (y none) jk.2 - y (some jk)) * M.relaxationRate jk.1 jk.2 (y none)

@[simp] theorem VectorGateMembrane.ccVectorField_none (M : VectorGateMembrane ι κ) (I_h : ℝ)
    (y : Option ((j : ι) × κ j) → ℝ) :
    M.ccVectorField I_h y none =
      (-∑ j : ι, M.channelCurrent j (fun k ↦ y (some ⟨j, k⟩)) (y none) + I_h) / M.capacitance := by
  unfold VectorGateMembrane.ccVectorField
  rfl

@[simp] theorem VectorGateMembrane.ccVectorField_some (M : VectorGateMembrane ι κ) (I_h : ℝ)
    (y : Option ((j : ι) × κ j) → ℝ) (jk : (j : ι) × κ j) :
    M.ccVectorField I_h y (some jk) =
      (M.steadyStateGate jk.1 (y none) jk.2 - y (some jk)) * M.relaxationRate jk.1 jk.2 (y none) :=
  by
  unfold VectorGateMembrane.ccVectorField
  rfl

/-- Coupled slow-fast vector field of the voltage-clamped `VectorGateMembrane` (`eq:gencond`,
`eq:VCSR`) on `(y, V_{\mathrm{h}})`. -/
def VectorGateMembrane.vcSlowFastField (M : VectorGateMembrane ι κ) (g_c ε Δ_V : ℝ)
    (z : (Option ((j : ι) × κ j) → ℝ) × ℝ) : (Option ((j : ι) × κ j) → ℝ) × ℝ :=
  (M.vcVectorField g_c z.2 z.1, ε * Δ_V)

@[simp] theorem VectorGateMembrane.vcSlowFastField_fst (M : VectorGateMembrane ι κ)
    (g_c ε Δ_V : ℝ) (z : (Option ((j : ι) × κ j) → ℝ) × ℝ) :
    (M.vcSlowFastField g_c ε Δ_V z).1 = M.vcVectorField g_c z.2 z.1 := by
  unfold VectorGateMembrane.vcSlowFastField; rfl

@[simp] theorem VectorGateMembrane.vcSlowFastField_snd (M : VectorGateMembrane ι κ)
    (g_c ε Δ_V : ℝ) (z : (Option ((j : ι) × κ j) → ℝ) × ℝ) :
    (M.vcSlowFastField g_c ε Δ_V z).2 = ε * Δ_V := by
  unfold VectorGateMembrane.vcSlowFastField; rfl

/-- Coupled slow-fast vector field of the current-clamped `VectorGateMembrane` (`eq:gencond`,
`eq:CCSR`) on `(y, I_{\mathrm{h}})`. -/
def VectorGateMembrane.ccSlowFastField (M : VectorGateMembrane ι κ) (ε Δ_I : ℝ)
    (z : (Option ((j : ι) × κ j) → ℝ) × ℝ) : (Option ((j : ι) × κ j) → ℝ) × ℝ :=
  (M.ccVectorField z.2 z.1, ε * Δ_I)

@[simp] theorem VectorGateMembrane.ccSlowFastField_fst (M : VectorGateMembrane ι κ)
    (ε Δ_I : ℝ) (z : (Option ((j : ι) × κ j) → ℝ) × ℝ) :
    (M.ccSlowFastField ε Δ_I z).1 = M.ccVectorField z.2 z.1 := by
  unfold VectorGateMembrane.ccSlowFastField; rfl

@[simp] theorem VectorGateMembrane.ccSlowFastField_snd (M : VectorGateMembrane ι κ)
    (ε Δ_I : ℝ) (z : (Option ((j : ι) × κ j) → ℝ) × ℝ) :
    (M.ccSlowFastField ε Δ_I z).2 = ε * Δ_I := by
  unfold VectorGateMembrane.ccSlowFastField; rfl

/-- Equilibrium characterization for the vector-gate voltage-clamp fast subsystem. -/
theorem VectorGateMembrane.isVCEquilibrium_iff (M : VectorGateMembrane ι κ) (g_c V_h : ℝ)
    (y : Option ((j : ι) × κ j) → ℝ) :
    M.vcVectorField g_c V_h y = 0 ↔
      (∀ (j : ι) (k : κ j), y (some ⟨j, k⟩) = M.steadyStateGate j (y none) k) ∧
        M.eqCurrent (y none) = vcCurrent g_c V_h (y none) := by
  rw [funext_iff, Option.forall]
  have hC : M.capacitance ≠ 0 := M.capacitance_pos.ne'
  simp only [Pi.zero_apply, VectorGateMembrane.vcVectorField_none,
    VectorGateMembrane.vcVectorField_some, div_eq_zero_iff, hC, or_false, mul_eq_zero, Sigma.forall]
  constructor
  · rintro ⟨hV, hx⟩
    have hx' : ∀ j k, y (some ⟨j, k⟩) = M.steadyStateGate j (y none) k := by
      intro j k
      rcases hx j k with hdiff | hr
      · linarith
      · exact absurd hr (M.relaxationRate_pos j k (y none)).ne'
    refine ⟨hx', ?_⟩
    rw [VectorGateMembrane.eqCurrent_def, vcCurrent_def]
    have hsum : ∑ j : ι, M.channelCurrent j (M.steadyStateGate j (y none)) (y none) =
        ∑ j : ι, M.channelCurrent j (fun k ↦ y (some ⟨j, k⟩)) (y none) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      ext k
      exact (hx' j k).symm
    linarith
  · rintro ⟨hx, hI⟩
    refine ⟨?_, fun j k ↦ Or.inl (by linarith [hx j k])⟩
    rw [VectorGateMembrane.eqCurrent_def, vcCurrent_def] at hI
    have hsum : ∑ j : ι, M.channelCurrent j (fun k ↦ y (some ⟨j, k⟩)) (y none) =
        ∑ j : ι, M.channelCurrent j (M.steadyStateGate j (y none)) (y none) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      ext k
      exact hx j k
    linarith

/-- Equilibrium characterization for the vector-gate current-clamp fast subsystem. -/
theorem VectorGateMembrane.isCCEquilibrium_iff (M : VectorGateMembrane ι κ) (I_h : ℝ)
    (y : Option ((j : ι) × κ j) → ℝ) :
    M.ccVectorField I_h y = 0 ↔
      (∀ (j : ι) (k : κ j), y (some ⟨j, k⟩) = M.steadyStateGate j (y none) k) ∧
        M.eqCurrent (y none) = I_h := by
  rw [funext_iff, Option.forall]
  have hC : M.capacitance ≠ 0 := M.capacitance_pos.ne'
  simp only [Pi.zero_apply, VectorGateMembrane.ccVectorField_none,
    VectorGateMembrane.ccVectorField_some, div_eq_zero_iff, hC, or_false, mul_eq_zero, Sigma.forall]
  constructor
  · rintro ⟨hV, hx⟩
    have hx' : ∀ j k, y (some ⟨j, k⟩) = M.steadyStateGate j (y none) k := by
      intro j k
      rcases hx j k with hdiff | hr
      · linarith
      · exact absurd hr (M.relaxationRate_pos j k (y none)).ne'
    refine ⟨hx', ?_⟩
    rw [VectorGateMembrane.eqCurrent_def]
    have hsum : ∑ j : ι, M.channelCurrent j (M.steadyStateGate j (y none)) (y none) =
        ∑ j : ι, M.channelCurrent j (fun k ↦ y (some ⟨j, k⟩)) (y none) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      ext k
      exact (hx' j k).symm
    linarith
  · rintro ⟨hx, hI⟩
    refine ⟨?_, fun j k ↦ Or.inl (by linarith [hx j k])⟩
    rw [VectorGateMembrane.eqCurrent_def] at hI
    have hsum : ∑ j : ι, M.channelCurrent j (fun k ↦ y (some ⟨j, k⟩)) (y none) =
        ∑ j : ι, M.channelCurrent j (M.steadyStateGate j (y none)) (y none) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      ext k
      exact hx j k
    linarith

/-- Shared steady-state locus between VC and CC fast subsystems for a `VectorGateMembrane`. -/
theorem VectorGateMembrane.isVCEquilibrium_iff_isCCEquilibrium (M : VectorGateMembrane ι κ)
    (g_c V_h : ℝ) (y : Option ((j : ι) × κ j) → ℝ) :
    M.vcVectorField g_c V_h y = 0 ↔
      M.ccVectorField (vcCurrent g_c V_h (y none)) y = 0 := by
  rw [M.isVCEquilibrium_iff, M.isCCEquilibrium_iff]

end VectorGateGeneral

/-- Concrete non-separable multi-gate channel witness (`Hodgkin–Huxley` sodium form
`g_{\mathrm{Na}} m^3 h (V - V_{\mathrm{Na}})` with vector gate `(m, h) : Bool → ℝ`), showing
`VectorGateMembrane` accommodates multi-gate channels not separable by scalar gates alone. -/
noncomputable def hhSodiumMultiGateMembrane (C g_Na V_Na : ℝ) (hC : 0 < C)
    (m_inf h_inf r_m r_h : ℝ → ℝ) (hrm : ∀ V, 0 < r_m V) (hrh : ∀ V, 0 < r_h V) :
    VectorGateMembrane Unit (fun _ ↦ Bool) where
  capacitance := C
  channelCurrent _ x V := g_Na * (x true) ^ 3 * (x false) * (V - V_Na)
  steadyStateGate _ V b := if b then m_inf V else h_inf V
  relaxationRate _ b V := if b then r_m V else r_h V
  capacitance_pos := hC
  relaxationRate_pos _ b V := by cases b <;> [exact hrh V; exact hrm V]

/-! ### Scalar-Gate Conductance-Based Membrane Model (SI Eq. (S2)) -/

/-- A scalar-gate conductance-based membrane model (`eq:VCSRfast1`) with channel index type `ι`,
positive capacitance `C`, channel currents `I_j(x_j, V)`, steady-state gating curves
`x_{\infty,j}(V)`, and positive relaxation rates `r_j(V) = 1 / \tau_j(V)`. -/
@[ext]
structure ConductanceMembrane (ι : Type*) where
  /-- Membrane capacitance `C`. -/
  capacitance : ℝ
  /-- Ionic current `I_j(x_j, V)` for channel index `j`. -/
  channelCurrent : ι → ℝ → ℝ → ℝ
  /-- Steady-state gating curve `x_{\infty,j}(V)` for channel index `j`. -/
  steadyStateGate : ι → ℝ → ℝ
  /-- Relaxation rate `r_j(V) = 1 / \tau_j(V)` for channel index `j`. -/
  relaxationRate : ι → ℝ → ℝ
  /-- Strict positivity of membrane capacitance `C > 0`. -/
  capacitance_pos : 0 < capacitance
  /-- Strict positivity of every gating relaxation rate `r_j(V) > 0`. -/
  relaxationRate_pos : ∀ j V, 0 < relaxationRate j V

/-- Canonical embedding of a scalar-gate `ConductanceMembrane ι` into
`VectorGateMembrane ι (fun _ ↦ Unit)`. -/
def ConductanceMembrane.toVectorGateMembrane {ι : Type*} (M : ConductanceMembrane ι) :
    VectorGateMembrane ι (fun _ ↦ Unit) where
  capacitance := M.capacitance
  channelCurrent j x V := M.channelCurrent j (x ()) V
  steadyStateGate j V _ := M.steadyStateGate j V
  relaxationRate j _ V := M.relaxationRate j V
  capacitance_pos := M.capacitance_pos
  relaxationRate_pos j _ V := M.relaxationRate_pos j V

@[simp] theorem ConductanceMembrane.toVectorGateMembrane_capacitance {ι : Type*}
    (M : ConductanceMembrane ι) :
    M.toVectorGateMembrane.capacitance = M.capacitance := by
  unfold ConductanceMembrane.toVectorGateMembrane; rfl

@[simp] theorem ConductanceMembrane.toVectorGateMembrane_channelCurrent {ι : Type*}
    (M : ConductanceMembrane ι) (j : ι) (x : Unit → ℝ) (V : ℝ) :
    M.toVectorGateMembrane.channelCurrent j x V = M.channelCurrent j (x ()) V := by
  unfold ConductanceMembrane.toVectorGateMembrane; rfl

@[simp] theorem ConductanceMembrane.toVectorGateMembrane_steadyStateGate {ι : Type*}
    (M : ConductanceMembrane ι) (j : ι) (V : ℝ) (u : Unit) :
    M.toVectorGateMembrane.steadyStateGate j V u = M.steadyStateGate j V := by
  unfold ConductanceMembrane.toVectorGateMembrane; rfl

@[simp] theorem ConductanceMembrane.toVectorGateMembrane_relaxationRate {ι : Type*}
    (M : ConductanceMembrane ι) (j : ι) (u : Unit) (V : ℝ) :
    M.toVectorGateMembrane.relaxationRate j u V = M.relaxationRate j V := by
  unfold ConductanceMembrane.toVectorGateMembrane; rfl

/-- Full state vector `(V, (x_{\infty,j}(V))_j)` associated to a membrane potential `V`. -/
def ConductanceMembrane.eqState {ι : Type*} (M : ConductanceMembrane ι) (V : ℝ) : Option ι → ℝ
  | none => V
  | some j => M.steadyStateGate j V

@[simp] theorem ConductanceMembrane.eqState_none {ι : Type*} (M : ConductanceMembrane ι)
    (V : ℝ) :
    M.eqState V none = V := by
  unfold ConductanceMembrane.eqState
  rfl

@[simp] theorem ConductanceMembrane.eqState_some {ι : Type*} (M : ConductanceMembrane ι) (V : ℝ)
    (j : ι) :
    M.eqState V (some j) = M.steadyStateGate j V := by
  unfold ConductanceMembrane.eqState
  rfl

section GeneralModel

variable {ι : Type*} [Fintype ι]

/-- Equilibrium ionic current `I_{\mathrm{eq}}(V) = \sum_j I_j(x_{\infty,j}(V), V)` at fixed
membrane potential `V`. -/
def ConductanceMembrane.eqCurrent (M : ConductanceMembrane ι) (V : ℝ) : ℝ :=
  ∑ j : ι, M.channelCurrent j (M.steadyStateGate j V) V

/-- Definitional expansion of `ConductanceMembrane.eqCurrent`. -/
theorem ConductanceMembrane.eqCurrent_def (M : ConductanceMembrane ι) (V : ℝ) :
    M.eqCurrent V = ∑ j : ι, M.channelCurrent j (M.steadyStateGate j V) V := by
  unfold ConductanceMembrane.eqCurrent
  rfl

/-- Agreement of equilibrium ionic currents under `ConductanceMembrane.toVectorGateMembrane`. -/
@[simp] theorem ConductanceMembrane.toVectorGateMembrane_eqCurrent (M : ConductanceMembrane ι)
    (V : ℝ) :
    M.toVectorGateMembrane.eqCurrent V = M.eqCurrent V := by
  rw [VectorGateMembrane.eqCurrent_def, ConductanceMembrane.eqCurrent_def]
  simp

/-- Fast-subsystem vector field of the voltage-clamped conductance-based membrane at fixed hold
voltage `V_{\mathrm{h}}` and feedback gain `g_{\mathrm{c}}`, with state `y : Option ι → ℝ`
where `y none = V` is membrane potential and `y (some j) = x_j` is the `j`-th gate. -/
def ConductanceMembrane.vcVectorField (M : ConductanceMembrane ι) (g_c V_h : ℝ)
    (y : Option ι → ℝ) : Option ι → ℝ
  | none =>
      (-∑ j : ι, M.channelCurrent j (y (some j)) (y none) + g_c * (V_h - y none)) /
        M.capacitance
  | some j =>
      (M.steadyStateGate j (y none) - y (some j)) * M.relaxationRate j (y none)

@[simp] theorem ConductanceMembrane.vcVectorField_none (M : ConductanceMembrane ι) (g_c V_h : ℝ)
    (y : Option ι → ℝ) :
    M.vcVectorField g_c V_h y none =
      (-∑ j : ι, M.channelCurrent j (y (some j)) (y none) + g_c * (V_h - y none)) /
        M.capacitance := by
  unfold ConductanceMembrane.vcVectorField
  rfl

@[simp] theorem ConductanceMembrane.vcVectorField_some (M : ConductanceMembrane ι) (g_c V_h : ℝ)
    (y : Option ι → ℝ) (j : ι) :
    M.vcVectorField g_c V_h y (some j) =
      (M.steadyStateGate j (y none) - y (some j)) * M.relaxationRate j (y none) := by
  unfold ConductanceMembrane.vcVectorField
  rfl

/-- Fast-subsystem vector field of the current-clamped conductance-based membrane at fixed hold
current `I_{\mathrm{h}}`. -/
def ConductanceMembrane.ccVectorField (M : ConductanceMembrane ι) (I_h : ℝ)
    (y : Option ι → ℝ) : Option ι → ℝ
  | none =>
      (-∑ j : ι, M.channelCurrent j (y (some j)) (y none) + I_h) / M.capacitance
  | some j =>
      (M.steadyStateGate j (y none) - y (some j)) * M.relaxationRate j (y none)

@[simp] theorem ConductanceMembrane.ccVectorField_none (M : ConductanceMembrane ι) (I_h : ℝ)
    (y : Option ι → ℝ) :
    M.ccVectorField I_h y none =
      (-∑ j : ι, M.channelCurrent j (y (some j)) (y none) + I_h) / M.capacitance := by
  unfold ConductanceMembrane.ccVectorField
  rfl

@[simp] theorem ConductanceMembrane.ccVectorField_some (M : ConductanceMembrane ι) (I_h : ℝ)
    (y : Option ι → ℝ) (j : ι) :
    M.ccVectorField I_h y (some j) =
      (M.steadyStateGate j (y none) - y (some j)) * M.relaxationRate j (y none) := by
  unfold ConductanceMembrane.ccVectorField
  rfl

/-- Coupled slow-fast vector field of the voltage-clamped conductance-based membrane
(`eq:gencond`, `eq:VCSR`) on `(Option ι → ℝ) × ℝ` with slow speed `\varepsilon \Delta_V`. -/
def ConductanceMembrane.vcSlowFastField (M : ConductanceMembrane ι) (g_c ε Δ_V : ℝ)
    (z : (Option ι → ℝ) × ℝ) : (Option ι → ℝ) × ℝ :=
  (M.vcVectorField g_c z.2 z.1, ε * Δ_V)

@[simp] theorem ConductanceMembrane.vcSlowFastField_fst (M : ConductanceMembrane ι)
    (g_c ε Δ_V : ℝ) (z : (Option ι → ℝ) × ℝ) :
    (M.vcSlowFastField g_c ε Δ_V z).1 = M.vcVectorField g_c z.2 z.1 := by
  unfold ConductanceMembrane.vcSlowFastField; rfl

@[simp] theorem ConductanceMembrane.vcSlowFastField_snd (M : ConductanceMembrane ι)
    (g_c ε Δ_V : ℝ) (z : (Option ι → ℝ) × ℝ) :
    (M.vcSlowFastField g_c ε Δ_V z).2 = ε * Δ_V := by
  unfold ConductanceMembrane.vcSlowFastField; rfl

/-- At `\varepsilon = 0`, critical equilibria of `vcSlowFastField` coincide with equilibria of
`vcVectorField` at `V_{\mathrm{h}} = z.2`. -/
theorem ConductanceMembrane.vcSlowFastField_zero_eq_zero_iff (M : ConductanceMembrane ι)
    (g_c Δ_V : ℝ) (z : (Option ι → ℝ) × ℝ) :
    M.vcSlowFastField g_c 0 Δ_V z = 0 ↔ M.vcVectorField g_c z.2 z.1 = 0 := by
  simp [Prod.ext_iff]

/-- Coupled slow-fast vector field of the current-clamped conductance-based membrane
(`eq:gencond`, `eq:CCSR`) on `(Option ι → ℝ) × ℝ` with slow speed `\varepsilon \Delta_I`. -/
def ConductanceMembrane.ccSlowFastField (M : ConductanceMembrane ι) (ε Δ_I : ℝ)
    (z : (Option ι → ℝ) × ℝ) : (Option ι → ℝ) × ℝ :=
  (M.ccVectorField z.2 z.1, ε * Δ_I)

@[simp] theorem ConductanceMembrane.ccSlowFastField_fst (M : ConductanceMembrane ι)
    (ε Δ_I : ℝ) (z : (Option ι → ℝ) × ℝ) :
    (M.ccSlowFastField ε Δ_I z).1 = M.ccVectorField z.2 z.1 := by
  unfold ConductanceMembrane.ccSlowFastField; rfl

@[simp] theorem ConductanceMembrane.ccSlowFastField_snd (M : ConductanceMembrane ι)
    (ε Δ_I : ℝ) (z : (Option ι → ℝ) × ℝ) :
    (M.ccSlowFastField ε Δ_I z).2 = ε * Δ_I := by
  unfold ConductanceMembrane.ccSlowFastField; rfl

/-- Agreement of the VC fast-subsystem vector field under the canonical embedding
`ConductanceMembrane.toVectorGateMembrane`. -/
theorem ConductanceMembrane.toVectorGateMembrane_vcVectorField (M : ConductanceMembrane ι)
    (g_c V_h : ℝ) (y : Option ι → ℝ) :
    let y' : Option ((_j : ι) × Unit) → ℝ := fun u ↦ y (u.map fun jk ↦ jk.1)
    M.toVectorGateMembrane.vcVectorField g_c V_h y' none = M.vcVectorField g_c V_h y none ∧
      ∀ (j : ι) (k : Unit),
        M.toVectorGateMembrane.vcVectorField g_c V_h y' (some ⟨j, k⟩) =
          M.vcVectorField g_c V_h y (some j) := by
  refine ⟨?_, fun j k ↦ by simp⟩
  simp

/-- Characterization of equilibria of the voltage-clamped fast subsystem: `y` is an equilibrium
at hold voltage `V_{\mathrm{h}}` iff `y (some j) = x_{\infty,j}(y none)` for every `j` and
`I_{\mathrm{eq}}(y none) = g_{\mathrm{c}}(V_{\mathrm{h}} - y none)`. -/
theorem ConductanceMembrane.isVCEquilibrium_iff (M : ConductanceMembrane ι) (g_c V_h : ℝ)
    (y : Option ι → ℝ) :
    M.vcVectorField g_c V_h y = 0 ↔
      (∀ j : ι, y (some j) = M.steadyStateGate j (y none)) ∧
        M.eqCurrent (y none) = vcCurrent g_c V_h (y none) := by
  rw [funext_iff, Option.forall]
  have hC : M.capacitance ≠ 0 := M.capacitance_pos.ne'
  simp only [Pi.zero_apply, ConductanceMembrane.vcVectorField_none,
    ConductanceMembrane.vcVectorField_some, div_eq_zero_iff, hC, or_false, mul_eq_zero]
  constructor
  · rintro ⟨hV, hx⟩
    have hx' : ∀ j : ι, y (some j) = M.steadyStateGate j (y none) := by
      intro j
      rcases hx j with hdiff | hr
      · linarith
      · exact absurd hr (M.relaxationRate_pos j (y none)).ne'
    refine ⟨hx', ?_⟩
    rw [ConductanceMembrane.eqCurrent_def, vcCurrent_def]
    have hsum : ∑ j : ι, M.channelCurrent j (M.steadyStateGate j (y none)) (y none) =
        ∑ j : ι, M.channelCurrent j (y (some j)) (y none) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hx' j]
    linarith
  · rintro ⟨hx, hI⟩
    refine ⟨?_, fun j ↦ Or.inl (by linarith [hx j])⟩
    rw [ConductanceMembrane.eqCurrent_def, vcCurrent_def] at hI
    have hsum : ∑ j : ι, M.channelCurrent j (y (some j)) (y none) =
        ∑ j : ι, M.channelCurrent j (M.steadyStateGate j (y none)) (y none) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hx j]
    linarith

/-- Characterization of equilibria of the current-clamped fast subsystem: `y` is an equilibrium
at hold current `I_{\mathrm{h}}` iff `y (some j) = x_{\infty,j}(y none)` for every `j` and
`I_{\mathrm{eq}}(y none) = I_{\mathrm{h}}`. -/
theorem ConductanceMembrane.isCCEquilibrium_iff (M : ConductanceMembrane ι) (I_h : ℝ)
    (y : Option ι → ℝ) :
    M.ccVectorField I_h y = 0 ↔
      (∀ j : ι, y (some j) = M.steadyStateGate j (y none)) ∧
        M.eqCurrent (y none) = I_h := by
  rw [funext_iff, Option.forall]
  have hC : M.capacitance ≠ 0 := M.capacitance_pos.ne'
  simp only [Pi.zero_apply, ConductanceMembrane.ccVectorField_none,
    ConductanceMembrane.ccVectorField_some, div_eq_zero_iff, hC, or_false, mul_eq_zero]
  constructor
  · rintro ⟨hV, hx⟩
    have hx' : ∀ j : ι, y (some j) = M.steadyStateGate j (y none) := by
      intro j
      rcases hx j with hdiff | hr
      · linarith
      · exact absurd hr (M.relaxationRate_pos j (y none)).ne'
    refine ⟨hx', ?_⟩
    rw [ConductanceMembrane.eqCurrent_def]
    have hsum : ∑ j : ι, M.channelCurrent j (M.steadyStateGate j (y none)) (y none) =
        ∑ j : ι, M.channelCurrent j (y (some j)) (y none) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hx' j]
    linarith
  · rintro ⟨hx, hI⟩
    refine ⟨?_, fun j ↦ Or.inl (by linarith [hx j])⟩
    rw [ConductanceMembrane.eqCurrent_def] at hI
    have hsum : ∑ j : ι, M.channelCurrent j (y (some j)) (y none) =
        ∑ j : ι, M.channelCurrent j (M.steadyStateGate j (y none)) (y none) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hx j]
    linarith

/-- Shared fast-subsystem steady-state locus: `y` is an equilibrium of the VC fast subsystem at
hold voltage `V_{\mathrm{h}}` iff `y` is an equilibrium of the CC fast subsystem at hold current
`I_{\mathrm{h}} = g_{\mathrm{c}}(V_{\mathrm{h}} - y none)`. -/
theorem ConductanceMembrane.isVCEquilibrium_iff_isCCEquilibrium (M : ConductanceMembrane ι)
    (g_c V_h : ℝ) (y : Option ι → ℝ) :
    M.vcVectorField g_c V_h y = 0 ↔
      M.ccVectorField (vcCurrent g_c V_h (y none)) y = 0 := by
  rw [M.isVCEquilibrium_iff, M.isCCEquilibrium_iff]

/-- Exact recasting of the VC feedback current in terms of a smoothed profile
`I_{\mathrm{vc,sm}}(V_{\mathrm{h}})` and disturbance
`\eta_{\mathrm{vc}}(t) = I_{\mathrm{vc,sm}}(V_{\mathrm{h}}(t)) - I_{\mathrm{vc}}(t)`:
`I_{\mathrm{vc}}(t) = I_{\mathrm{vc,sm}}(V_{\mathrm{h}}(t)) - \eta_{\mathrm{vc}}(t)`. -/
theorem ConductanceMembrane.vcCurrent_eq_smoothed_sub_disturbance
    (I_vc_sm V_h V : ℝ → ℝ) (g_c t : ℝ) :
    let η_vc := fun s ↦ I_vc_sm (V_h s) - vcCurrent g_c (V_h s) (V s)
    vcCurrent g_c (V_h t) (V t) = I_vc_sm (V_h t) - η_vc t := by
  dsimp only
  ring

end GeneralModel

/-- Chain rule for the recast smoothed VC current speed (Eq. `\eqref{eq:VCSRI}`, line 253):
when `\dot{V}_{\mathrm{h}}(t) = \varepsilon \Delta_V` and `I_{\mathrm{vc,sm}}` has derivative
`dI_{\mathrm{sm}}` at `V_{\mathrm{h}}(t)`, the time derivative of
`t \mapsto I_{\mathrm{vc,sm}}(V_{\mathrm{h}}(t))` equals `\varepsilon \Delta_{I,\mathrm{vc}}`
with `\Delta_{I,\mathrm{vc}} = I_{\mathrm{vc,sm}}'(V_{\mathrm{h}}(t)) \Delta_V`. -/
theorem hasDerivAt_smoothedVC_comp {I_vc_sm V_h : ℝ → ℝ} {t ε Δ_V dI_sm : ℝ}
    (hI : HasDerivAt I_vc_sm dI_sm (V_h t)) (hV : HasDerivAt V_h (ε * Δ_V) t) :
    HasDerivAt (fun s ↦ I_vc_sm (V_h s)) (ε * (dI_sm * Δ_V)) t := by
  have hcomp : HasDerivAt (fun s ↦ I_vc_sm (V_h s)) (dI_sm * (ε * Δ_V)) t :=
    hI.comp t hV
  refine hcomp.congr_deriv (by ring)

/-- Concrete nonzero-disturbance check (`g_{\mathrm{c}} = 2`, `V_{\mathrm{h}}(0) = -30`,
`V(0) = -35`, `I_{\mathrm{vc,sm}}(-30) = 12`, `\eta_{\mathrm{vc}}(0) = 2 \ne 0`) confirming that
with `\eta_{\mathrm{vc}}(t) = I_{\mathrm{vc,sm}}(V_{\mathrm{h}}(t)) - I_{\mathrm{vc}}(t)` (line
245), `I_{\mathrm{vc}}(0) = I_{\mathrm{vc,sm}}(V_{\mathrm{h}}(0)) - \eta_{\mathrm{vc}}(0) = 10`
whereas `I_{\mathrm{vc,sm}}(V_{\mathrm{h}}(0)) + \eta_{\mathrm{vc}}(0) = 14 \ne I_{\mathrm{vc}}(0)`
(line 249). -/
theorem vcCurrent_recast_sign_counterexample :
    let g_c : ℝ := 2
    let V_h : ℝ → ℝ := fun _ ↦ -30
    let V : ℝ → ℝ := fun _ ↦ -35
    let I_vc_sm : ℝ → ℝ := fun _ ↦ 12
    let η_vc : ℝ → ℝ := fun s ↦ I_vc_sm (V_h s) - vcCurrent g_c (V_h s) (V s)
    η_vc 0 ≠ 0 ∧
      vcCurrent g_c (V_h 0) (V 0) = I_vc_sm (V_h 0) - η_vc 0 ∧
      vcCurrent g_c (V_h 0) (V 0) ≠ I_vc_sm (V_h 0) + η_vc 0 := by
  dsimp only
  rw [vcCurrent_def]
  norm_num

/-! ### Morris–Lecar Model -/

/-- The two-dimensional Morris–Lecar conductance-based neuron (`eq:ML`, `eq:inact`), with nonzero
slope scales `V_2 \ne 0` and `V_4 \ne 0` guarding the hyperbolic activation arguments. -/
@[ext]
structure MorrisLecarNeuron where
  /-- Membrane capacitance `C` (pF). -/
  C : ℝ
  /-- Leak conductance `g_{\mathrm{L}}` (nS). -/
  g_L : ℝ
  /-- Leak reversal potential `V_{\mathrm{L}}` (mV). -/
  V_L : ℝ
  /-- Calcium conductance `g_{\mathrm{Ca}}` (nS). -/
  g_Ca : ℝ
  /-- Calcium reversal potential `V_{\mathrm{Ca}}` (mV). -/
  V_Ca : ℝ
  /-- Potassium conductance `g_{\mathrm{K}}` (nS). -/
  g_K : ℝ
  /-- Potassium reversal potential `V_{\mathrm{K}}` (mV). -/
  V_K : ℝ
  /-- Voltage-clamp feedback gain `g_{\mathrm{c}}` (nS). -/
  g_c : ℝ
  /-- Dimensionless temperature/rate scaling factor `\phi`. -/
  φ : ℝ
  /-- Calcium half-activation potential `V_1` (mV). -/
  V_1 : ℝ
  /-- Calcium activation slope scale `V_2` (mV). -/
  V_2 : ℝ
  /-- Potassium half-activation potential `V_3` (mV). -/
  V_3 : ℝ
  /-- Potassium activation slope scale `V_4` (mV). -/
  V_4 : ℝ
  /-- Strict positivity of membrane capacitance `C > 0`. -/
  C_pos : 0 < C
  /-- Strict positivity of rate scaling factor `\phi > 0`. -/
  φ_pos : 0 < φ
  /-- Nonzeroness of calcium activation slope scale `V_2 \ne 0`. -/
  V_2_ne_zero : V_2 ≠ 0
  /-- Nonzeroness of potassium activation slope scale `V_4 \ne 0`. -/
  V_4_ne_zero : V_4 ≠ 0

/-- Instantaneous Morris–Lecar calcium activation function
`m_\infty(V) = 0.5 (1 + \tanh((V - V_1) / V_2))`. -/
def mlMinf (p : MorrisLecarNeuron) (V : ℝ) : ℝ :=
  (1 / 2) * (1 + Real.tanh ((V - p.V_1) / p.V_2))

/-- Definitional expansion of `mlMinf`. -/
theorem mlMinf_def (p : MorrisLecarNeuron) (V : ℝ) :
    mlMinf p V = (1 / 2) * (1 + Real.tanh ((V - p.V_1) / p.V_2)) := by
  unfold mlMinf
  rfl

/-- Morris–Lecar steady-state potassium activation function
`w_\infty(V) = 0.5 (1 + \tanh((V - V_3) / V_4))`. -/
def mlWinf (p : MorrisLecarNeuron) (V : ℝ) : ℝ :=
  (1 / 2) * (1 + Real.tanh ((V - p.V_3) / p.V_4))

/-- Definitional expansion of `mlWinf`. -/
theorem mlWinf_def (p : MorrisLecarNeuron) (V : ℝ) :
    mlWinf p V = (1 / 2) * (1 + Real.tanh ((V - p.V_3) / p.V_4)) := by
  unfold mlWinf
  rfl

/-- Morris–Lecar potassium relaxation time constant
`\tau_w(V) = \cosh((V - V_3) / (2 V_4))^{-1}`. -/
def mlTauW (p : MorrisLecarNeuron) (V : ℝ) : ℝ :=
  (Real.cosh ((V - p.V_3) / (2 * p.V_4)))⁻¹

/-- Definitional expansion of `mlTauW`. -/
theorem mlTauW_def (p : MorrisLecarNeuron) (V : ℝ) :
    mlTauW p V = (Real.cosh ((V - p.V_3) / (2 * p.V_4)))⁻¹ := by
  unfold mlTauW
  rfl

/-- Strict positivity of the Morris–Lecar relaxation time constant `\tau_w(V) > 0`. -/
theorem mlTauW_pos (p : MorrisLecarNeuron) (V : ℝ) : 0 < mlTauW p V :=
  inv_pos.mpr (Real.cosh_pos _)

/-- Embedding of a `MorrisLecarNeuron` into `ConductanceMembrane Unit` with single dynamic
potassium recovery variable `w` and instantaneous leak and calcium currents. -/
def MorrisLecarNeuron.toConductanceMembrane (p : MorrisLecarNeuron) :
    ConductanceMembrane Unit where
  capacitance := p.C
  channelCurrent _ w V :=
    p.g_L * (V - p.V_L) + p.g_Ca * mlMinf p V * (V - p.V_Ca) + p.g_K * w * (V - p.V_K)
  steadyStateGate _ V := mlWinf p V
  relaxationRate _ V := p.φ / mlTauW p V
  capacitance_pos := p.C_pos
  relaxationRate_pos _ V := div_pos p.φ_pos (mlTauW_pos p V)

@[simp] theorem MorrisLecarNeuron.toConductanceMembrane_capacitance (p : MorrisLecarNeuron) :
    p.toConductanceMembrane.capacitance = p.C := by
  unfold MorrisLecarNeuron.toConductanceMembrane; rfl

@[simp] theorem MorrisLecarNeuron.toConductanceMembrane_channelCurrent (p : MorrisLecarNeuron)
    (j : Unit) (w V : ℝ) :
    p.toConductanceMembrane.channelCurrent j w V =
      p.g_L * (V - p.V_L) + p.g_Ca * mlMinf p V * (V - p.V_Ca) + p.g_K * w * (V - p.V_K) := by
  unfold MorrisLecarNeuron.toConductanceMembrane; rfl

@[simp] theorem MorrisLecarNeuron.toConductanceMembrane_steadyStateGate (p : MorrisLecarNeuron)
    (j : Unit) (V : ℝ) :
    p.toConductanceMembrane.steadyStateGate j V = mlWinf p V := by
  unfold MorrisLecarNeuron.toConductanceMembrane; rfl

@[simp] theorem MorrisLecarNeuron.toConductanceMembrane_relaxationRate (p : MorrisLecarNeuron)
    (j : Unit) (V : ℝ) :
    p.toConductanceMembrane.relaxationRate j V = p.φ / mlTauW p V := by
  unfold MorrisLecarNeuron.toConductanceMembrane; rfl

/-- Verification that `(p.toConductanceMembrane).vcVectorField p.g_c V_h` matches the explicit
Morris–Lecar ODE system in voltage-clamp mode. -/
theorem MorrisLecarNeuron.vcVectorField_eq_ode (p : MorrisLecarNeuron) (V_h V w : ℝ) :
    let y : Option Unit → ℝ := fun
      | none => V
      | some _ => w
    (p.toConductanceMembrane).vcVectorField p.g_c V_h y none =
        (-p.g_L * (V - p.V_L) - p.g_Ca * mlMinf p V * (V - p.V_Ca) -
          p.g_K * w * (V - p.V_K) + p.g_c * (V_h - V)) / p.C ∧
      (p.toConductanceMembrane).vcVectorField p.g_c V_h y (some ()) =
        p.φ * ((mlWinf p V - w) / mlTauW p V) := by
  unfold MorrisLecarNeuron.toConductanceMembrane ConductanceMembrane.vcVectorField
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
  refine ⟨?_, ?_⟩
  · ring
  · ring

/-- Morris–Lecar Type-I neuron from Table I (`C = 20`, `g_L = 2`, `V_L = -60`,
`g_{Ca} = 4.0`, `V_{Ca} = 120`, `g_K = 12`, `V_K = -84`, `g_c = 40`, `\phi = 0.067`,
`V_1 = -1.2`, `V_2 = 18`, `V_3 = 12`, `V_4 = 17.4`). -/
def morrisLecarTypeI : MorrisLecarNeuron where
  C := 20
  g_L := 2
  V_L := -60
  g_Ca := 4
  V_Ca := 120
  g_K := 12
  V_K := -84
  g_c := 40
  φ := 67 / 1000
  V_1 := -6 / 5
  V_2 := 18
  V_3 := 12
  V_4 := 87 / 5
  C_pos := by norm_num
  φ_pos := by norm_num
  V_2_ne_zero := by norm_num
  V_4_ne_zero := by norm_num

@[simp] theorem morrisLecarTypeI_fields :
    morrisLecarTypeI.C = 20 ∧ morrisLecarTypeI.g_L = 2 ∧ morrisLecarTypeI.V_L = -60 ∧
      morrisLecarTypeI.g_Ca = 4 ∧ morrisLecarTypeI.V_Ca = 120 ∧ morrisLecarTypeI.g_K = 12 ∧
      morrisLecarTypeI.V_K = -84 ∧ morrisLecarTypeI.g_c = 40 ∧
      morrisLecarTypeI.φ = 67 / 1000 ∧ morrisLecarTypeI.V_1 = -6 / 5 ∧
      morrisLecarTypeI.V_2 = 18 ∧ morrisLecarTypeI.V_3 = 12 ∧
      morrisLecarTypeI.V_4 = 87 / 5 := by
  unfold morrisLecarTypeI
  simp

/-- Morris–Lecar Type-II neuron from Table I (`C = 20`, `g_L = 2`, `V_L = -60`,
`g_{Ca} = 4.4`, `V_{Ca} = 120`, `g_K = 12`, `V_K = -84`, `g_c = 150`, `\phi = 0.040`,
`V_1 = -1.2`, `V_2 = 18`, `V_3 = 2`, `V_4 = 30.0`). -/
def morrisLecarTypeII : MorrisLecarNeuron where
  C := 20
  g_L := 2
  V_L := -60
  g_Ca := 22 / 5
  V_Ca := 120
  g_K := 12
  V_K := -84
  g_c := 150
  φ := 1 / 25
  V_1 := -6 / 5
  V_2 := 18
  V_3 := 2
  V_4 := 30
  C_pos := by norm_num
  φ_pos := by norm_num
  V_2_ne_zero := by norm_num
  V_4_ne_zero := by norm_num

@[simp] theorem morrisLecarTypeII_fields :
    morrisLecarTypeII.C = 20 ∧ morrisLecarTypeII.g_L = 2 ∧ morrisLecarTypeII.V_L = -60 ∧
      morrisLecarTypeII.g_Ca = 22 / 5 ∧ morrisLecarTypeII.V_Ca = 120 ∧
      morrisLecarTypeII.g_K = 12 ∧ morrisLecarTypeII.V_K = -84 ∧
      morrisLecarTypeII.g_c = 150 ∧ morrisLecarTypeII.φ = 1 / 25 ∧
      morrisLecarTypeII.V_1 = -6 / 5 ∧ morrisLecarTypeII.V_2 = 18 ∧
      morrisLecarTypeII.V_3 = 2 ∧ morrisLecarTypeII.V_4 = 30 := by
  unfold morrisLecarTypeII
  simp

/-- Rectangular current-pulse approximation `I_p \cdot \mathbf{1}_{[t_i, t_i + t_{\mathrm{dur}}]}`
used in the noisy Morris–Lecar fluctuation simulation (`t_{\mathrm{dur}} = 10` ms,
`I_p = 50` pA). -/
def mlSpikePulse (I_p t_i t_dur t : ℝ) : ℝ :=
  if t_i ≤ t ∧ t ≤ t_i + t_dur then I_p else 0

/-- Definitional expansion of `mlSpikePulse`. -/
theorem mlSpikePulse_def (I_p t_i t_dur t : ℝ) :
    mlSpikePulse I_p t_i t_dur t = if t_i ≤ t ∧ t ≤ t_i + t_dur then I_p else 0 := by
  unfold mlSpikePulse
  rfl

/-- Representation of the rectangular spike pulse `mlSpikePulse` as `I_p` times the pointwise
product `heavisideStep (t - t_i) * heavisideStep (t_i + t_{\mathrm{dur}} - t)` using
`PaperLib`'s canonical `heavisideStep`. -/
theorem mlSpikePulse_eq_heaviside_mul (I_p t_i t_dur t : ℝ) :
    mlSpikePulse I_p t_i t_dur t =
      I_p * (heavisideStep (t - t_i) * heavisideStep (t_i + t_dur - t)) := by
  unfold mlSpikePulse
  by_cases h1 : t_i ≤ t <;> by_cases h2 : t ≤ t_i + t_dur
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨h1, h2⟩ h,
      heavisideStep_of_nonneg (sub_nonneg.mpr h1),
      heavisideStep_of_nonneg (sub_nonneg.mpr h2)]
    ring
  · rw [ite_eq_right_iff.mpr fun ⟨_, h⟩ ↦ absurd h h2,
      heavisideStep_of_neg (sub_neg.mpr (lt_of_not_ge h2))]
    ring
  · rw [ite_eq_right_iff.mpr fun ⟨h, _⟩ ↦ absurd h h1,
      heavisideStep_of_neg (sub_neg.mpr (lt_of_not_ge h1))]
    ring
  · rw [ite_eq_right_iff.mpr fun ⟨h, _⟩ ↦ absurd h h1,
      heavisideStep_of_neg (sub_neg.mpr (lt_of_not_ge h1))]
    ring

/-! ### Wang–Buzsáki Model -/

/-- The three-dimensional Wang–Buzsáki inhibitory interneuron model (`eq:WB`, `eq:inactWB`). -/
@[ext]
structure WangBuzsakiNeuron where
  /-- Membrane capacitance `C` (pF). -/
  C : ℝ
  /-- Leak conductance `g_{\mathrm{L}}` (nS). -/
  g_L : ℝ
  /-- Leak reversal potential `V_{\mathrm{L}}` (mV). -/
  V_L : ℝ
  /-- Sodium conductance `g_{\mathrm{Na}}` (nS). -/
  g_Na : ℝ
  /-- Sodium reversal potential `V_{\mathrm{Na}}` (mV). -/
  V_Na : ℝ
  /-- Potassium conductance `g_{\mathrm{K}}` (nS). -/
  g_K : ℝ
  /-- Potassium reversal potential `V_{\mathrm{K}}` (mV). -/
  V_K : ℝ
  /-- Voltage-clamp feedback gain `g_{\mathrm{c}}` (nS). -/
  g_c : ℝ
  /-- Dimensionless temperature/rate scaling factor `\phi`. -/
  φ : ℝ
  /-- Strict positivity of membrane capacitance `C > 0`. -/
  C_pos : 0 < C
  /-- Strict positivity of rate scaling factor `\phi > 0`. -/
  φ_pos : 0 < φ

/-- Continuous extension of `u / (1 - \exp(-u))` with value `1` at `u = 0`, used to remove the
removable singularity at `V = -35` mV and `V = -34` mV in the Wang–Buzsáki rate functions. -/
def relExpQuot (u : ℝ) : ℝ :=
  if u = 0 then 1 else u / (1 - Real.exp (-u))

/-- Unfolding lemma for `relExpQuot`. -/
theorem relExpQuot_def (u : ℝ) :
    relExpQuot u = if u = 0 then 1 else u / (1 - Real.exp (-u)) := by
  unfold relExpQuot; rfl

/-- Evaluation of `relExpQuot` away from `0`. -/
theorem relExpQuot_of_ne_zero {u : ℝ} (hu : u ≠ 0) :
    relExpQuot u = u / (1 - Real.exp (-u)) := by
  rw [relExpQuot_def, ite_eq_right_iff.mpr fun h ↦ absurd h hu]

/-- Strict positivity of `relExpQuot u` for every `u : ℝ`. -/
theorem relExpQuot_pos (u : ℝ) : 0 < relExpQuot u := by
  unfold relExpQuot
  split_ifs with hu
  · norm_num
  · rcases lt_trichotomy u 0 with hneg | rfl | hpos
    · have hexp : 1 < Real.exp (-u) := Real.one_lt_exp_iff.mpr (neg_pos.mpr hneg)
      exact div_pos_of_neg_of_neg hneg (sub_neg.mpr hexp)
    · exact absurd rfl hu
    · have hexp : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hpos)
      exact div_pos hpos (sub_pos.mpr hexp)

/-- Wang–Buzsáki sodium activation opening rate `\alpha_m(V)`. -/
def wbAlphaM (V : ℝ) : ℝ :=
  relExpQuot ((1 / 10) * (V + 35))

theorem wbAlphaM_def (V : ℝ) : wbAlphaM V = relExpQuot ((1 / 10) * (V + 35)) := by
  unfold wbAlphaM; rfl

/-- Wang–Buzsáki sodium activation closing rate `\beta_m(V)`. -/
def wbBetaM (V : ℝ) : ℝ :=
  4 * Real.exp (-(556 / 10000) * (V + 60))

theorem wbBetaM_def (V : ℝ) : wbBetaM V = 4 * Real.exp (-(556 / 10000) * (V + 60)) := by
  unfold wbBetaM; rfl

/-- Wang–Buzsáki sodium inactivation opening rate `\alpha_h(V)` (correcting the `p` for `V`
variable-name typo at line 387 of Eq. `\eqref{eq:inactWB}`). -/
def wbAlphaH (V : ℝ) : ℝ :=
  (7 / 100) * Real.exp (-(1 / 20) * (V + 58))

theorem wbAlphaH_def (V : ℝ) : wbAlphaH V = (7 / 100) * Real.exp (-(1 / 20) * (V + 58)) := by
  unfold wbAlphaH; rfl

/-- Erratum check on Eq. `\eqref{eq:inactWB}` (line 387): `\alpha_h` genuinely varies with the
membrane potential `V` (`\alpha_h(-58) \ne \alpha_h(0)`), confirming `p` at line 387 is a typo
for `V`. -/
theorem wbAlphaH_ne_const : wbAlphaH (-58) ≠ wbAlphaH 0 := by
  rw [wbAlphaH_def, wbAlphaH_def]
  norm_num

/-- Wang–Buzsáki sodium inactivation closing rate `\beta_h(V)`. -/
def wbBetaH (V : ℝ) : ℝ :=
  (1 + Real.exp (-(1 / 10) * (V + 28)))⁻¹

theorem wbBetaH_def (V : ℝ) : wbBetaH V = (1 + Real.exp (-(1 / 10) * (V + 28)))⁻¹ := by
  unfold wbBetaH; rfl

/-- Wang–Buzsáki potassium activation opening rate `\alpha_n(V)`. -/
def wbAlphaN (V : ℝ) : ℝ :=
  (1 / 10) * relExpQuot ((1 / 10) * (V + 34))

theorem wbAlphaN_def (V : ℝ) :
    wbAlphaN V = (1 / 10) * relExpQuot ((1 / 10) * (V + 34)) := by
  unfold wbAlphaN; rfl

/-- Wang–Buzsáki potassium activation closing rate `\beta_n(V)`. -/
def wbBetaN (V : ℝ) : ℝ :=
  (1 / 8) * Real.exp (-(1 / 80) * (V + 44))

theorem wbBetaN_def (V : ℝ) : wbBetaN V = (1 / 8) * Real.exp (-(1 / 80) * (V + 44)) := by
  unfold wbBetaN; rfl

/-- Steady-state gating curve `p_\infty(V) = \alpha_p(V) / (\alpha_p(V) + \beta_p(V))`. -/
def wbGateInf (α β : ℝ → ℝ) (V : ℝ) : ℝ :=
  α V / (α V + β V)

theorem wbGateInf_def (α β : ℝ → ℝ) (V : ℝ) :
    wbGateInf α β V = α V / (α V + β V) := by
  unfold wbGateInf; rfl

/-- Relaxation time constant `\tau_p(V) = (\alpha_p(V) + \beta_p(V))⁻¹`. -/
def wbTau (α β : ℝ → ℝ) (V : ℝ) : ℝ :=
  (α V + β V)⁻¹

theorem wbTau_def (α β : ℝ → ℝ) (V : ℝ) : wbTau α β V = (α V + β V)⁻¹ := by
  unfold wbTau; rfl

/-- Strict positivity of `wbTau wbAlphaM wbBetaM V`. -/
theorem wbTauM_pos (V : ℝ) : 0 < wbTau wbAlphaM wbBetaM V := by
  unfold wbTau wbAlphaM wbBetaM
  have h1 : 0 < relExpQuot ((1 / 10) * (V + 35)) := relExpQuot_pos _
  have h2 : 0 < 4 * Real.exp (-(556 / 10000) * (V + 60)) := by positivity
  exact inv_pos.mpr (add_pos h1 h2)

/-- Strict positivity of `wbTau wbAlphaH wbBetaH V`. -/
theorem wbTauH_pos (V : ℝ) : 0 < wbTau wbAlphaH wbBetaH V := by
  unfold wbTau wbAlphaH wbBetaH
  positivity

/-- Strict positivity of `wbTau wbAlphaN wbBetaN V`. -/
theorem wbTauN_pos (V : ℝ) : 0 < wbTau wbAlphaN wbBetaN V := by
  unfold wbTau wbAlphaN wbBetaN
  have h1 : 0 < (1 / 10 : ℝ) * relExpQuot ((1 / 10) * (V + 34)) :=
    mul_pos (by norm_num) (relExpQuot_pos _)
  have h2 : 0 < (1 / 8 : ℝ) * Real.exp (-(1 / 80) * (V + 44)) := by positivity
  linarith [inv_pos.mpr (add_pos h1 h2)]

/-- Embedding of a `WangBuzsakiNeuron` into `ConductanceMembrane Bool`, where `true` indexes
sodium inactivation `h` and `false` indexes potassium activation `n`. -/
def WangBuzsakiNeuron.toConductanceMembrane (p : WangBuzsakiNeuron) :
    ConductanceMembrane Bool where
  capacitance := p.C
  channelCurrent b x V :=
    if b then
      p.g_L * (V - p.V_L) + p.g_Na * (wbGateInf wbAlphaM wbBetaM V) ^ 3 * x * (V - p.V_Na)
    else
      p.g_K * x ^ 4 * (V - p.V_K)
  steadyStateGate b V :=
    if b then wbGateInf wbAlphaH wbBetaH V else wbGateInf wbAlphaN wbBetaN V
  relaxationRate b V :=
    if b then p.φ / wbTau wbAlphaH wbBetaH V else p.φ / wbTau wbAlphaN wbBetaN V
  capacitance_pos := p.C_pos
  relaxationRate_pos b V := by
    cases b
    · exact div_pos p.φ_pos (wbTauN_pos V)
    · exact div_pos p.φ_pos (wbTauH_pos V)

@[simp] theorem WangBuzsakiNeuron.toConductanceMembrane_capacitance (p : WangBuzsakiNeuron) :
    p.toConductanceMembrane.capacitance = p.C := by
  unfold WangBuzsakiNeuron.toConductanceMembrane; rfl

@[simp] theorem WangBuzsakiNeuron.toConductanceMembrane_channelCurrent (p : WangBuzsakiNeuron)
    (b : Bool) (x V : ℝ) :
    p.toConductanceMembrane.channelCurrent b x V =
      if b then
        p.g_L * (V - p.V_L) + p.g_Na * (wbGateInf wbAlphaM wbBetaM V) ^ 3 * x * (V - p.V_Na)
      else
        p.g_K * x ^ 4 * (V - p.V_K) := by
  unfold WangBuzsakiNeuron.toConductanceMembrane; rfl

@[simp] theorem WangBuzsakiNeuron.toConductanceMembrane_steadyStateGate (p : WangBuzsakiNeuron)
    (b : Bool) (V : ℝ) :
    p.toConductanceMembrane.steadyStateGate b V =
      if b then wbGateInf wbAlphaH wbBetaH V else wbGateInf wbAlphaN wbBetaN V := by
  unfold WangBuzsakiNeuron.toConductanceMembrane; rfl

@[simp] theorem WangBuzsakiNeuron.toConductanceMembrane_relaxationRate (p : WangBuzsakiNeuron)
    (b : Bool) (V : ℝ) :
    p.toConductanceMembrane.relaxationRate b V =
      if b then p.φ / wbTau wbAlphaH wbBetaH V else p.φ / wbTau wbAlphaN wbBetaN V := by
  unfold WangBuzsakiNeuron.toConductanceMembrane; rfl

/-- Verification that `(p.toConductanceMembrane).vcVectorField p.g_c V_h` matches the explicit
Wang–Buzsáki ODE system in voltage-clamp mode. -/
theorem WangBuzsakiNeuron.vcVectorField_eq_ode (p : WangBuzsakiNeuron) (V_h V h n : ℝ) :
    let y : Option Bool → ℝ := fun
      | none => V
      | some true => h
      | some false => n
    (p.toConductanceMembrane).vcVectorField p.g_c V_h y none =
        (-p.g_L * (V - p.V_L) -
          p.g_Na * (wbGateInf wbAlphaM wbBetaM V) ^ 3 * h * (V - p.V_Na) -
          p.g_K * n ^ 4 * (V - p.V_K) + p.g_c * (V_h - V)) / p.C ∧
      (p.toConductanceMembrane).vcVectorField p.g_c V_h y (some true) =
        p.φ * ((wbGateInf wbAlphaH wbBetaH V - h) / wbTau wbAlphaH wbBetaH V) ∧
      (p.toConductanceMembrane).vcVectorField p.g_c V_h y (some false) =
        p.φ * ((wbGateInf wbAlphaN wbBetaN V - n) / wbTau wbAlphaN wbBetaN V) := by
  unfold WangBuzsakiNeuron.toConductanceMembrane ConductanceMembrane.vcVectorField
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
  refine ⟨?_, ?_, ?_⟩
  · ring
  · ring
  · ring

/-- Default Wang–Buzsáki neuron from Table II (`C = 1`, `g_L = 0.1`, `V_L = -65`,
`g_{Na} = 35.0`, `V_{Na} = 55`, `g_K = 9`, `V_K = -90`, `g_c = 20`, `\phi = 5`). -/
def wangBuzsakiDefault : WangBuzsakiNeuron where
  C := 1
  g_L := 1 / 10
  V_L := -65
  g_Na := 35
  V_Na := 55
  g_K := 9
  V_K := -90
  g_c := 20
  φ := 5
  C_pos := by norm_num
  φ_pos := by norm_num

@[simp] theorem wangBuzsakiDefault_fields :
    wangBuzsakiDefault.C = 1 ∧ wangBuzsakiDefault.g_L = 1 / 10 ∧
      wangBuzsakiDefault.V_L = -65 ∧ wangBuzsakiDefault.g_Na = 35 ∧
      wangBuzsakiDefault.V_Na = 55 ∧ wangBuzsakiDefault.g_K = 9 ∧
      wangBuzsakiDefault.V_K = -90 ∧ wangBuzsakiDefault.g_c = 20 ∧
      wangBuzsakiDefault.φ = 5 := by
  unfold wangBuzsakiDefault
  simp

/-! ### Hysteresis I-V Slope Ratio (SI Section S4) -/

/-- The I-V slope ratio defined in SI Section S4 as the ratio of the minimal slope of the
ascending ramp I-V relationship to the nonzero slope of the descending ramp I-V relationship at
`-35` mV. -/
def ivSlopeRatio (minAscSlope : ℝ) (descSlopeAtNeg35 : {d : ℝ // d ≠ 0}) : ℝ :=
  minAscSlope / descSlopeAtNeg35.1

/-- Definitional expansion of `ivSlopeRatio`. -/
theorem ivSlopeRatio_def (minAscSlope : ℝ) (descSlopeAtNeg35 : {d : ℝ // d ≠ 0}) :
    ivSlopeRatio minAscSlope descSlopeAtNeg35 = minAscSlope / descSlopeAtNeg35.1 := by
  unfold ivSlopeRatio
  rfl

/-- In control conditions, an S-shaped ascending I-V curve (`minAscSlope < 0`) paired with a
monotonically increasing descending I-V curve (`descSlopeAtNeg35 > 0`) yields a strictly negative
I-V slope ratio. -/
theorem ivSlopeRatio_neg_of_neg_asc_pos_desc {minAscSlope : ℝ}
    {descSlopeAtNeg35 : {d : ℝ // d ≠ 0}} (hasc : minAscSlope < 0)
    (hdesc : 0 < descSlopeAtNeg35.1) :
    ivSlopeRatio minAscSlope descSlopeAtNeg35 < 0 :=
  div_neg_of_neg_of_pos hasc hdesc

/-- When both ascending and descending I-V curves are strictly increasing (`minAscSlope > 0`,
`descSlopeAtNeg35 > 0`), the I-V slope ratio is strictly positive. -/
theorem ivSlopeRatio_pos_of_pos_asc_pos_desc {minAscSlope : ℝ}
    {descSlopeAtNeg35 : {d : ℝ // d ≠ 0}} (hasc : 0 < minAscSlope)
    (hdesc : 0 < descSlopeAtNeg35.1) :
    0 < ivSlopeRatio minAscSlope descSlopeAtNeg35 :=
  div_pos hasc hdesc

/-- Increasing the minimal ascending slope while keeping the descending slope at `-35` mV
positive monotonically increases the I-V slope ratio. -/
theorem ivSlopeRatio_mono_asc {minAscSlope₁ minAscSlope₂ : ℝ}
    {descSlopeAtNeg35 : {d : ℝ // d ≠ 0}} (hle : minAscSlope₁ ≤ minAscSlope₂)
    (hdesc : 0 < descSlopeAtNeg35.1) :
    ivSlopeRatio minAscSlope₁ descSlopeAtNeg35 ≤ ivSlopeRatio minAscSlope₂ descSlopeAtNeg35 :=
  div_le_div_of_nonneg_right hle hdesc.le

end

end Papers.arxiv_2308_15477
