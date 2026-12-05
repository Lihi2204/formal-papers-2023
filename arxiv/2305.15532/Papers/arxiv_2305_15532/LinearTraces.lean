module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto de A. Capistrano-Filho, Boumediène
   Chentouf, Victor H. Gonzalez Martinez, Juan Ricardo Muñoz, "On the boundary stabilization of
   the KdV-KdV system with time-dependent delay", arXiv:2305.15532 (arXiv:2305.15532v1),
   https://arxiv.org/abs/2305.15532, DOI: https://doi.org/10.1016/j.nonrwa2024.104122. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2305.15532/README.md.
-/

public import Papers.arxiv_2305_15532.CauchyWellPosedness
public import Papers.arxiv_2305_15532.IntervalEstimates

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Graph-Space Sobolev Lift, Energy Dissipation, and Classical Boundary-Trace Bounds

This module constructs the continuous linear Sobolev and trace projections on `GraphSpace (A(0))`
via the Closed Graph Theorem, establishes the energy dissipation law (Proposition 2.3
`\label{pr:Diss}`, `\label{eq:EnDiss3}`), and proves the classical energy-trace and Morawetz
integral identities along forced smooth trajectories from Capistrano-Filho, Chentouf, Gonzalez
Martinez, and Muñoz (`arXiv:2305.15532v1`), proved under standard Lean axioms (with linear
evolution from `CauchyWellPosedness`).

## Main declarations

* `graphSpatialEtaL`, `graphSpatialOmegaL`, `graphDelayZetaL`, `graphEtaDerivTraceL`,
  `graphDelayTrace1L`, `graphPairH1L`: continuous linear Sobolev and boundary-trace projections on
  `LinearEvolution.GraphSpace (kdvDelayOpFamily hL α β τ 0)` via the Closed Graph Theorem.
* `effEnergy`, `effTraceGap`, `effBoundaryQuad_le_neg_effTraceGap`: effective positive-definite
  delay energy and coercive boundary trace gap (valid for all `α, β` satisfying
  `IsFeedbackGain α β d`, including `β = 0`).
* `hasDerivWithinAt_weightedEnergy_of_kdvDelayOp`, `hasDerivWithinAt_morawetz_of_kdvDelayOp`:
  differential energy and Morawetz multiplier identities along classical trajectories with spatial
  forcing.
* `hasDerivWithinAt_totalEnergy_classical`, `antitoneOn_totalEnergy_kdvLinearMildSol`: classical
  total-energy dissipation identity and monotonicity of `E(t)` for all mild solutions on `[0, ∞)`
  (Proposition 2.3, `\label{pr:Diss}`, `\label{eq:EnDiss3}`).
* `kdvTraceConst`, `kdvKatoConst`, `classical_effEnergy_trace_bound`,
  `classical_morawetz_kato_bound`: classical forced a priori energy-trace and Morawetz bounds on
  `[0, T]`.
* `bourgainContPartL`, `bourgainH1PartL`, `bourgainDerivPartL`: continuous linear coordinate
  projections out of `BourgainSpace L T`.

## Source correspondence

* `KdV-KdV-Boundary-time-dep-delay.tex` (`arXiv:2305.15532v1`):
  * Proposition 2.3 (`\label{pr:Diss}`, eq. (2.10) `\label{eq:EnDiss3}`):
    `hasDerivWithinAt_totalEnergy_classical`, `antitoneOn_totalEnergy_kdvLinearMildSol` (where
    the boundary matrix at time `t` is `phiMatrixAt α β (derivWithin τ (Ici 0) t) ≤ phiMatrix α
    β d ≤ 0`).
  * Classical energy-trace and Morawetz estimates underlying Proposition 2.4 and Theorem 2.5:
    `classical_effEnergy_trace_bound`, `classical_morawetz_kato_bound`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Interval Topology

namespace Papers.arxiv_2305_15532

/-! ### Section 1: Continuous Linear Projections and Sobolev Lift on `GraphSpace (A(0))` -/

private def phaseFstL (L : ℝ) : PhaseSpace L →L[ℝ] PairL2 L :=
  (ContinuousLinearMap.fst ℝ (PairL2 L) DelayL2).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (PairL2 L) DelayL2).toContinuousLinearMap

private def phaseSndL (L : ℝ) : PhaseSpace L →L[ℝ] DelayL2 :=
  (ContinuousLinearMap.snd ℝ (PairL2 L) DelayL2).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (PairL2 L) DelayL2).toContinuousLinearMap

private def pairFstL (L : ℝ) : PairL2 L →L[ℝ] SpatialL2 L :=
  (ContinuousLinearMap.fst ℝ (SpatialL2 L) (SpatialL2 L)).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (SpatialL2 L) (SpatialL2 L)).toContinuousLinearMap

private def pairSndL (L : ℝ) : PairL2 L →L[ℝ] SpatialL2 L :=
  (ContinuousLinearMap.snd ℝ (SpatialL2 L) (SpatialL2 L)).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (SpatialL2 L) (SpatialL2 L)).toContinuousLinearMap

private lemma mem_kdvDelayDomain_of_graph {L : ℝ} (hL : 0 < L) (α β : ℝ) (τ : ℝ → ℝ)
    (u : LinearEvolution.GraphSpace (kdvDelayOpFamily hL α β τ 0)) :
    (LinearEvolution.graphInclL _ u) ∈ kdvDelayDomain hL α β := by
  simpa [kdvDelayOpFamily_domain] using u.val.2

private def liftOfClosedGraphL {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : CompleteSpace E) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [AddCommGroup G] [Module ℝ G] [TopologicalSpace G] [T2Space G]
    (valL : F →L[ℝ] G) (hval : Function.Injective valL) (projL : E →L[ℝ] G)
    (f : E → F) (hf : ∀ u, valL (f u) = projL u) : E →L[ℝ] F := by
  let Lmap : E →ₗ[ℝ] F :=
    { toFun := f
      map_add' := fun u v ↦ hval <| by rw [hf (u + v), map_add, map_add, hf u, hf v]
      map_smul' := fun c u ↦ hval <| by
        rw [RingHom.id_apply, hf (c • u), map_smul, map_smul, hf u] }
  have hclosed : IsClosed (Lmap.graph : Set (E × F)) := by
    have heq : (Lmap.graph : Set (E × F)) = {p | valL p.2 = projL p.1} := by
      ext ⟨u, y⟩; simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ h ▸ hf u, fun h ↦ hval (h.trans (hf u).symm)⟩
    rw [heq]
    exact isClosed_eq (valL.continuous.comp continuous_snd) (projL.continuous.comp continuous_fst)
  exact ContinuousLinearMap.ofIsClosedGraph hclosed

private lemma liftOfClosedGraphL_val {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : CompleteSpace E) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [AddCommGroup G] [Module ℝ G] [TopologicalSpace G] [T2Space G]
    (valL : F →L[ℝ] G) (hval : Function.Injective valL) (projL : E →L[ℝ] G)
    (f : E → F) (hf : ∀ u, valL (f u) = projL u) (u : E) :
    valL (liftOfClosedGraphL hE valL hval projL f hf u) = projL u :=
  hf u

/-- Continuous linear extraction `u ↦ η ∈ H³(0, L)` on
`LinearEvolution.GraphSpace (kdvDelayOpFamily hL α β τ 0)` via the Closed Graph Theorem. -/
def graphSpatialEtaL {L M d α β : ℝ} {τ : ℝ → ℝ} (hL : 0 < L)
    (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) :
    LinearEvolution.GraphSpace (kdvDelayOpFamily hL α β τ 0) →L[ℝ] SpatialH3 L :=
  liftOfClosedGraphL
    (LinearEvolution.GraphSpace.completeSpace_of_isClosed (isClosed_kdvDelayOpFamily hL hτ hgain 0))
    h3ValueL h3ValueL_injective
    ((pairFstL L).comp ((phaseFstL L).comp (LinearEvolution.graphInclL _)))
    (fun u ↦ ((mem_kdvDelayDomain_iff hL α β _).mp (mem_kdvDelayDomain_of_graph hL α β τ u)).choose)
    (fun u ↦ ((mem_kdvDelayDomain_iff hL α β _).mp
      (mem_kdvDelayDomain_of_graph hL α β τ u)).choose_spec.choose_spec.choose_spec.1)

/-- Continuous linear extraction `u ↦ ω ∈ H³(0, L)` on
`LinearEvolution.GraphSpace (kdvDelayOpFamily hL α β τ 0)` via the Closed Graph Theorem. -/
def graphSpatialOmegaL {L M d α β : ℝ} {τ : ℝ → ℝ} (hL : 0 < L)
    (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) :
    LinearEvolution.GraphSpace (kdvDelayOpFamily hL α β τ 0) →L[ℝ] SpatialH3 L :=
  liftOfClosedGraphL
    (LinearEvolution.GraphSpace.completeSpace_of_isClosed (isClosed_kdvDelayOpFamily hL hτ hgain 0))
    h3ValueL h3ValueL_injective
    ((pairSndL L).comp ((phaseFstL L).comp (LinearEvolution.graphInclL _)))
    (fun u ↦ ((mem_kdvDelayDomain_iff hL α β _).mp
      (mem_kdvDelayDomain_of_graph hL α β τ u)).choose_spec.choose)
    (fun u ↦ ((mem_kdvDelayDomain_iff hL α β _).mp
      (mem_kdvDelayDomain_of_graph hL α β τ u)).choose_spec.choose_spec.choose_spec.2.1)

/-- Continuous linear extraction `u ↦ z ∈ H¹(0, 1)` on
`LinearEvolution.GraphSpace (kdvDelayOpFamily hL α β τ 0)` via the Closed Graph Theorem. -/
def graphDelayZetaL {L M d α β : ℝ} {τ : ℝ → ℝ} (hL : 0 < L)
    (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) :
    LinearEvolution.GraphSpace (kdvDelayOpFamily hL α β τ 0) →L[ℝ] DelayH1 :=
  liftOfClosedGraphL
    (LinearEvolution.GraphSpace.completeSpace_of_isClosed (isClosed_kdvDelayOpFamily hL hτ hgain 0))
    delayValueL delayValueL_injective
    ((phaseSndL L).comp (LinearEvolution.graphInclL _))
    (fun u ↦ ((mem_kdvDelayDomain_iff hL α β _).mp
      (mem_kdvDelayDomain_of_graph hL α β τ u)).choose_spec.choose_spec.choose)
    (fun u ↦ ((mem_kdvDelayDomain_iff hL α β _).mp
      (mem_kdvDelayDomain_of_graph hL α β τ u)).choose_spec.choose_spec.choose_spec.2.2.1)

/-- Continuous linear boundary trace `u ↦ η_x(L)` on
`LinearEvolution.GraphSpace (kdvDelayOpFamily hL α β τ 0)`. -/
def graphEtaDerivTraceL {L M d α β : ℝ} {τ : ℝ → ℝ} (hL : 0 < L)
    (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) :
    LinearEvolution.GraphSpace (kdvDelayOpFamily hL α β τ 0) →L[ℝ] ℝ :=
  (h3DerivTraceL hL).comp (graphSpatialEtaL hL hτ hgain)

/-- Continuous linear delay endpoint trace `u ↦ z(1)` on
`LinearEvolution.GraphSpace (kdvDelayOpFamily hL α β τ 0)`. -/
def graphDelayTrace1L {L M d α β : ℝ} {τ : ℝ → ℝ} (hL : 0 < L)
    (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) :
    LinearEvolution.GraphSpace (kdvDelayOpFamily hL α β τ 0) →L[ℝ] ℝ :=
  delayTrace1.comp (graphDelayZetaL hL hτ hgain)

/-- Continuous linear spatial `[H¹(0, L)]²` projection `u ↦ (η, ω)` on
`LinearEvolution.GraphSpace (kdvDelayOpFamily hL α β τ 0)`. -/
def graphPairH1L {L M d α β : ℝ} {τ : ℝ → ℝ} (hL : 0 < L)
    (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) :
    LinearEvolution.GraphSpace (kdvDelayOpFamily hL α β τ 0) →L[ℝ] PairH1 L :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (SpatialH1 L) (SpatialH1 L)).symm.toContinuousLinearMap.comp
    ((h3ToH1L.comp (graphSpatialEtaL hL hτ hgain)).prod
      (h3ToH1L.comp (graphSpatialOmegaL hL hτ hgain)))

@[simp]
theorem graphEtaDerivTraceL_apply {L M d α β : ℝ} {τ : ℝ → ℝ} (hL : 0 < L)
    (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d)
    (u : LinearEvolution.GraphSpace (kdvDelayOpFamily hL α β τ 0)) :
    graphEtaDerivTraceL hL hτ hgain u = h3DerivTraceL hL (graphSpatialEtaL hL hτ hgain u) := by rfl

@[simp]
theorem graphDelayTrace1L_apply {L M d α β : ℝ} {τ : ℝ → ℝ} (hL : 0 < L)
    (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d)
    (u : LinearEvolution.GraphSpace (kdvDelayOpFamily hL α β τ 0)) :
    graphDelayTrace1L hL hτ hgain u = delayTrace1 (graphDelayZetaL hL hτ hgain u) := by rfl

/-- `h3ValueL` of `graphSpatialEtaL` recovers the first spatial `L²(0, L)` component. -/
theorem h3ValueL_graphSpatialEtaL {L M d α β : ℝ} {τ : ℝ → ℝ} (hL : 0 < L)
    (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d)
    (u : LinearEvolution.GraphSpace (kdvDelayOpFamily hL α β τ 0)) :
    h3ValueL (graphSpatialEtaL hL hτ hgain u) = (LinearEvolution.graphInclL _ u).fst.fst :=
  liftOfClosedGraphL_val _ _ _ _ _ _ u

/-- `h3ValueL` of `graphSpatialOmegaL` recovers the second spatial `L²(0, L)` component. -/
theorem h3ValueL_graphSpatialOmegaL {L M d α β : ℝ} {τ : ℝ → ℝ} (hL : 0 < L)
    (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d)
    (u : LinearEvolution.GraphSpace (kdvDelayOpFamily hL α β τ 0)) :
    h3ValueL (graphSpatialOmegaL hL hτ hgain u) = (LinearEvolution.graphInclL _ u).fst.snd :=
  liftOfClosedGraphL_val _ _ _ _ _ _ u

/-- `delayValueL` of `graphDelayZetaL` recovers the delay `L²(0, 1)` component. -/
theorem delayValueL_graphDelayZetaL {L M d α β : ℝ} {τ : ℝ → ℝ} (hL : 0 < L)
    (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d)
    (u : LinearEvolution.GraphSpace (kdvDelayOpFamily hL α β τ 0)) :
    delayValueL (graphDelayZetaL hL hτ hgain u) = (LinearEvolution.graphInclL _ u).snd :=
  liftOfClosedGraphL_val _ _ _ _ _ _ u

/-- Characterization of `graphSpatialEtaL` by its `L²(0, L)` value. -/
theorem graphSpatialEtaL_eq_of_h3ValueL {L M d α β : ℝ} {τ : ℝ → ℝ} (hL : 0 < L)
    (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d)
    (u : LinearEvolution.GraphSpace (kdvDelayOpFamily hL α β τ 0)) (η : SpatialH3 L)
    (hη : h3ValueL η = (LinearEvolution.graphInclL _ u).fst.fst) :
    graphSpatialEtaL hL hτ hgain u = η :=
  h3ValueL_injective ((h3ValueL_graphSpatialEtaL hL hτ hgain u).trans hη.symm)

/-- Characterization of `graphSpatialOmegaL` by its `L²(0, L)` value. -/
theorem graphSpatialOmegaL_eq_of_h3ValueL {L M d α β : ℝ} {τ : ℝ → ℝ} (hL : 0 < L)
    (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d)
    (u : LinearEvolution.GraphSpace (kdvDelayOpFamily hL α β τ 0)) (ω : SpatialH3 L)
    (hω : h3ValueL ω = (LinearEvolution.graphInclL _ u).fst.snd) :
    graphSpatialOmegaL hL hτ hgain u = ω :=
  h3ValueL_injective ((h3ValueL_graphSpatialOmegaL hL hτ hgain u).trans hω.symm)

/-- Characterization of `graphDelayZetaL` by its `L²(0, 1)` value. -/
theorem graphDelayZetaL_eq_of_delayValueL {L M d α β : ℝ} {τ : ℝ → ℝ} (hL : 0 < L)
    (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d)
    (u : LinearEvolution.GraphSpace (kdvDelayOpFamily hL α β τ 0)) (z : DelayH1)
    (hz : delayValueL z = (LinearEvolution.graphInclL _ u).snd) :
    graphDelayZetaL hL hτ hgain u = z :=
  delayValueL_injective ((delayValueL_graphDelayZetaL hL hτ hgain u).trans hz.symm)

/-- Homogeneous Dirichlet regularity and boundary conditions on `GraphSpace (A(0))`. -/
theorem graphLift_boundary_conditions {L M d α β : ℝ} {τ : ℝ → ℝ} (hL : 0 < L)
    (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d)
    (u : LinearEvolution.GraphSpace (kdvDelayOpFamily hL α β τ 0)) :
    h3ToH1L (graphSpatialEtaL hL hτ hgain u) ∈ SpatialH01Submodule L ∧
      h3ToH1L (graphSpatialOmegaL hL hτ hgain u) ∈ SpatialH01Submodule L ∧
      h3DerivTrace0 hL (graphSpatialEtaL hL hτ hgain u) = 0 ∧
      delayTrace0 (graphDelayZetaL hL hτ hgain u) = graphEtaDerivTraceL hL hτ hgain u ∧
      h3DerivTraceL hL (graphSpatialOmegaL hL hτ hgain u) =
        -α * graphEtaDerivTraceL hL hτ hgain u + β * graphDelayTrace1L hL hτ hgain u := by
  obtain ⟨η, ω, z, hη, hω, hz, h0η, h0ω, hd0, htr0, hbc⟩ :=
    (mem_kdvDelayDomain_iff hL α β _).mp (mem_kdvDelayDomain_of_graph hL α β τ u)
  rw [graphEtaDerivTraceL_apply, graphDelayTrace1L_apply,
    graphSpatialEtaL_eq_of_h3ValueL hL hτ hgain u η hη,
    graphSpatialOmegaL_eq_of_h3ValueL hL hτ hgain u ω hω,
    graphDelayZetaL_eq_of_delayValueL hL hτ hgain u z hz]
  exact ⟨h0η, h0ω, hd0, htr0, hbc⟩

@[simp]
theorem graphPairH1L_fst {L M d α β : ℝ} {τ : ℝ → ℝ} (hL : 0 < L)
    (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d)
    (u : LinearEvolution.GraphSpace (kdvDelayOpFamily hL α β τ 0)) :
    (graphPairH1L hL hτ hgain u).fst = h3ToH1L (graphSpatialEtaL hL hτ hgain u) := by rfl

@[simp]
theorem graphPairH1L_snd {L M d α β : ℝ} {τ : ℝ → ℝ} (hL : 0 < L)
    (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d)
    (u : LinearEvolution.GraphSpace (kdvDelayOpFamily hL α β τ 0)) :
    (graphPairH1L hL hτ hgain u).snd = h3ToH1L (graphSpatialOmegaL hL hτ hgain u) := by rfl

@[simp]
theorem pairH1ValueL_graphPairH1L {L M d α β : ℝ} {τ : ℝ → ℝ} (hL : 0 < L)
    (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d)
    (u : LinearEvolution.GraphSpace (kdvDelayOpFamily hL α β τ 0)) :
    pairH1ValueL L (graphPairH1L hL hτ hgain u) = (LinearEvolution.graphInclL _ u).fst := by
  apply WithLp.ofLp_injective 2; refine Prod.ext ?_ ?_
  · change (pairH1ValueL L (graphPairH1L hL hτ hgain u)).fst = _
    rw [pairH1ValueL_fst, graphPairH1L_fst, value_h3ToH1L, h3ValueL_graphSpatialEtaL]; rfl
  · change (pairH1ValueL L (graphPairH1L hL hτ hgain u)).snd = _
    rw [pairH1ValueL_snd, graphPairH1L_snd, value_h3ToH1L, h3ValueL_graphSpatialOmegaL]; rfl

/-- Evaluation of `pairH1DerivL L` on `graphPairH1L` gives `(η_x, ω_x)`. -/
theorem pairH1DerivL_graphPairH1L {L M d α β : ℝ} {τ : ℝ → ℝ} (hL : 0 < L)
    (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d)
    (u : LinearEvolution.GraphSpace (kdvDelayOpFamily hL α β τ 0)) :
    pairH1DerivL L (graphPairH1L hL hτ hgain u) =
      WithLp.toLp 2 (h3Deriv1L2L (graphSpatialEtaL hL hτ hgain u),
        h3Deriv1L2L (graphSpatialOmegaL hL hτ hgain u)) := by
  apply WithLp.ofLp_injective 2; refine Prod.ext ?_ ?_
  · change (pairH1DerivL L (graphPairH1L hL hτ hgain u)).fst = _
    rw [pairH1DerivL_fst, graphPairH1L_fst, gradient_h3ToH1L]
  · change (pairH1DerivL L (graphPairH1L hL hτ hgain u)).snd = _
    rw [pairH1DerivL_snd, graphPairH1L_snd, gradient_h3ToH1L]

/-! ### Section 2: Effective Energy, Classical Dissipation, and Proposition 2.3 -/

/-- Effective positive-definite delay energy
`(1 / 2) * ‖u.fst‖ ^ 2 + (effGain α β / 2) * τ_t * ‖u.snd‖ ^ 2`. -/
def effEnergy {L : ℝ} (α β τ_t : ℝ) (u : PhaseSpace L) : ℝ :=
  (1 / 2 : ℝ) * ‖u.fst‖ ^ 2 + (effGain α β / 2) * τ_t * ‖u.snd‖ ^ 2

theorem effEnergy_def {L : ℝ} (α β τ_t : ℝ) (u : PhaseSpace L) :
    effEnergy α β τ_t u = (1 / 2 : ℝ) * ‖u.fst‖ ^ 2 + (effGain α β / 2) * τ_t * ‖u.snd‖ ^ 2 := by
  rfl

/-- When `β ≠ 0`, `effEnergy α β τ_t u` agrees with `totalEnergy β τ_t u`. -/
theorem effEnergy_eq_totalEnergy {L : ℝ} {α β τ_t : ℝ} (hβ : β ≠ 0) (u : PhaseSpace L) :
    effEnergy α β τ_t u = totalEnergy β τ_t u := by
  simp [effEnergy_def, totalEnergy_def, effGain_def, hβ]

/-- Two-sided equivalence of `effEnergy α β (τ t) u` with `‖u‖ ^ 2` for `t ≥ 0`. -/
theorem effEnergy_bounds {L M d α β : ℝ} {τ : ℝ → ℝ}
    (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) {t : ℝ} (ht : 0 ≤ t)
    (u : PhaseSpace L) :
    min (1 / 2) (effGain α β * τ 0 / 2) * ‖u‖ ^ 2 ≤ effEnergy α β (τ t) u ∧
      effEnergy α β (τ t) u ≤ max (1 / 2) (effGain α β * M / 2) * ‖u‖ ^ 2 := by
  have hg : 0 < effGain α β := effGain_pos hgain
  have hτ0 : τ 0 ≤ τ t := hτ.tau_zero_le ht
  have hτM : τ t ≤ M := hτ.tau_le_M ht
  rw [effEnergy_def, WithLp.prod_norm_sq_eq_of_L2 u]
  have hlo1 : min (1 / 2) (effGain α β * τ 0 / 2) ≤ 1 / 2 := min_le_left _ _
  have hlo2 : min (1 / 2) (effGain α β * τ 0 / 2) ≤ (effGain α β / 2) * τ t :=
    (min_le_right _ _).trans (by nlinarith)
  have hhi1 : (1 / 2 : ℝ) ≤ max (1 / 2) (effGain α β * M / 2) := le_max_left _ _
  have hhi2 : (effGain α β / 2) * τ t ≤ max (1 / 2) (effGain α β * M / 2) :=
    (by nlinarith : (effGain α β / 2) * τ t ≤ effGain α β * M / 2).trans (le_max_right _ _)
  exact ⟨by nlinarith [sq_nonneg ‖u.fst‖, sq_nonneg ‖u.snd‖],
    by nlinarith [sq_nonneg ‖u.fst‖, sq_nonneg ‖u.snd‖]⟩

/-- Positive boundary trace coercivity gap `if β = 0 then α * (1 - d) / 2 else phiGap α β d`,
strictly positive for all `α, β` satisfying `IsFeedbackGain α β d` (including `β = 0`). -/
def effTraceGap (α β d : ℝ) : ℝ :=
  if β = 0 then α * (1 - d) / 2 else phiGap α β d

theorem effTraceGap_def (α β d : ℝ) :
    effTraceGap α β d = if β = 0 then α * (1 - d) / 2 else phiGap α β d := by rfl

/-- Strict positivity of `effTraceGap α β d` under `IsFeedbackGain α β d`. -/
theorem effTraceGap_pos {α β d : ℝ} (hgain : IsFeedbackGain α β d) :
    0 < effTraceGap α β d := by
  rw [effTraceGap_def]; split_ifs with hβ
  · have := hgain.alpha_pos; have : 0 < 1 - d := sub_pos.mpr hgain.d_lt_one; positivity
  · exact phiGap_pos hgain hβ

/-- Coercivity of the effective boundary quadratic form under `IsFeedbackGain α β d` and `r ≤ d`. -/
theorem effBoundaryQuad_le_neg_effTraceGap {α β d r : ℝ} (hgain : IsFeedbackGain α β d)
    (hr : r ≤ d) (a b : ℝ) :
    (-α + effGain α β / 2) * a ^ 2 + β * a * b + (effGain α β / 2) * (r - 1) * b ^ 2 ≤
      -effTraceGap α β d * (a ^ 2 + b ^ 2) := by
  by_cases hβ : β = 0
  · subst hβ
    have hα : 0 < α := hgain.alpha_pos
    have hd0 : 0 ≤ d := hgain.d_nonneg
    simp only [effGain_def, effTraceGap_def, ↓reduceIte, zero_mul]
    have ha : (-α + α / 2) * a ^ 2 ≤ -(α * (1 - d) / 2) * a ^ 2 := by
      have hc : -α + α / 2 ≤ -(α * (1 - d) / 2) := by nlinarith
      exact mul_le_mul_of_nonneg_right hc (sq_nonneg a)
    have hb : (α / 2) * (r - 1) * b ^ 2 ≤ -(α * (1 - d) / 2) * b ^ 2 := by
      have hc : (α / 2) * (r - 1) ≤ -(α * (1 - d) / 2) := by nlinarith
      exact mul_le_mul_of_nonneg_right hc (sq_nonneg b)
    linarith
  · simp only [effGain_def, effTraceGap_def, hβ, ↓reduceIte]
    have hq : (-α + |β| / 2) * a ^ 2 + β * a * b + (|β| / 2) * (r - 1) * b ^ 2 =
        (1 / 2 : ℝ) * quadForm2 (phiMatrixAt α β r) a b := by rw [quadForm2_phiMatrixAt]; ring
    rw [hq]
    exact (quadForm2_phiMatrixAt_le_phiMatrix hr a b).trans
      ((exists_coercive_phiMatrix hgain hβ).2 a b)

private lemma linearPMap_apply_congr {X : Type*} [AddCommGroup X] [Module ℝ X]
    {A₁ A₂ : X →ₗ.[ℝ] X} (hA : A₁ = A₂) {x₁ : A₁.domain} {x₂ : A₂.domain}
    (hx : (x₁ : X) = (x₂ : X)) : A₁ x₁ = A₂ x₂ := by
  cases hA; exact congrArg A₁ (Subtype.ext hx)

private lemma operatorOnGraphL_kdvDelay_eval {L M d α β : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d)
    {t : ℝ} (ht : 0 ≤ t) (uz : LinearEvolution.GraphSpace (kdvDelayOpFamily hL α β τ 0)) :
    LinearEvolution.operatorOnGraphL (isClosed_kdvDelayOpFamily hL hτ hgain 0)
        (isClosed_kdvDelayOpFamily hL hτ hgain t) (kdvDelayOpFamily_domain_eq hL α β τ t) uz =
      WithLp.toLp 2
        (WithLp.toLp 2
          (-h3Deriv1L2L (graphSpatialOmegaL hL hτ hgain uz) -
              h3Deriv3L2L (graphSpatialOmegaL hL hτ hgain uz),
            -h3Deriv1L2L (graphSpatialEtaL hL hτ hgain uz) -
              h3Deriv3L2L (graphSpatialEtaL hL hτ hgain uz)),
          delayTransportMulL (τ t) (derivWithin τ (Ici (0 : ℝ)) t)
            (delayDerivL (graphDelayZetaL hL hτ hgain uz))) := by
  rw [LinearEvolution.operatorOnGraphL_apply]
  have hmem : LinearEvolution.graphInclL _ uz ∈
      (kdvDelayOp hL α β (τ t) (derivWithin τ (Ici (0 : ℝ)) t)).domain := by
    rw [kdvDelayOp_domain]; exact mem_kdvDelayDomain_of_graph hL α β τ uz
  exact (linearPMap_apply_congr (kdvDelayOpFamily_of_nonneg hL α β τ ht) rfl).trans
    (kdvDelayOp_apply_of_lift hL α β (τ t) (derivWithin τ (Ici (0 : ℝ)) t) ⟨_, hmem⟩
      (graphSpatialEtaL hL hτ hgain uz) (graphSpatialOmegaL hL hτ hgain uz)
      (graphDelayZetaL hL hτ hgain uz) (h3ValueL_graphSpatialEtaL hL hτ hgain uz)
      (h3ValueL_graphSpatialOmegaL hL hτ hgain uz) (delayValueL_graphDelayZetaL hL hτ hgain uz))

/-- Time-derivative identity for `(1 / 2) * ‖(u s).fst‖ ^ 2 + (γ / 2) * τ s * ‖(u s).snd‖ ^ 2`
along a classical solution of `u'(t) = A(t) u(t) + (f_t, 0)` on `S ⊆ [0, ∞)`. -/
theorem hasDerivWithinAt_weightedEnergy_of_kdvDelayOp {L M d α β : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d)
    {S : Set ℝ} (hS : S ⊆ Ici (0 : ℝ)) {t : ℝ} (htS : t ∈ S) (γ : ℝ) {u : ℝ → PhaseSpace L}
    (uz_t : LinearEvolution.GraphSpace (kdvDelayOpFamily hL α β τ 0))
    (huz : LinearEvolution.graphInclL _ uz_t = u t) (f_t : PairL2 L)
    (hdu : HasDerivWithinAt u
      (LinearEvolution.operatorOnGraphL (isClosed_kdvDelayOpFamily hL hτ hgain 0)
        (isClosed_kdvDelayOpFamily hL hτ hgain t)
        (kdvDelayOpFamily_domain_eq hL α β τ t) uz_t + WithLp.toLp 2 (f_t, 0)) S t) :
    HasDerivWithinAt
      (fun s ↦ (1 / 2 : ℝ) * ‖(u s).fst‖ ^ 2 + (γ / 2) * τ s * ‖(u s).snd‖ ^ 2)
      ((-α + γ / 2) * (graphEtaDerivTraceL hL hτ hgain uz_t) ^ 2 +
        β * graphEtaDerivTraceL hL hτ hgain uz_t * graphDelayTrace1L hL hτ hgain uz_t +
        (γ / 2) * (derivWithin τ (Ici (0 : ℝ)) t - 1) *
          (graphDelayTrace1L hL hτ hgain uz_t) ^ 2 +
        ⟪(u t).fst, f_t⟫_ℝ) S t := by
  have ht : 0 ≤ t := hS htS
  set dτ_t : ℝ := derivWithin τ (Ici (0 : ℝ)) t
  have hdτ : HasDerivWithinAt τ dτ_t S t :=
    ((hτ.contDiffOn t ht).differentiableWithinAt one_ne_zero).hasDerivWithinAt.mono hS
  have heval := operatorOnGraphL_kdvDelay_eval hL hτ hgain ht uz_t
  set η := graphSpatialEtaL hL hτ hgain uz_t
  set ω := graphSpatialOmegaL hL hτ hgain uz_t
  set z := graphDelayZetaL hL hτ hgain uz_t
  obtain ⟨h0η, h0ω, hd0η, hz0, hω_bc⟩ := graphLift_boundary_conditions hL hτ hgain uz_t
  have hdfst : HasDerivWithinAt (fun s ↦ (u s).fst)
      (WithLp.toLp 2 (-h3Deriv1L2L ω - h3Deriv3L2L ω,
        -h3Deriv1L2L η - h3Deriv3L2L η) + f_t) S t := by
    have h := (phaseFstL L).hasFDerivAt.comp_hasDerivWithinAt t hdu
    rw [heval] at h; exact h
  have hdsnd : HasDerivWithinAt (fun s ↦ (u s).snd)
      (delayTransportMulL (τ t) dτ_t (delayDerivL z)) S t := by
    have h := (phaseSndL L).hasFDerivAt.comp_hasDerivWithinAt t hdu
    rw [heval, map_add] at h
    have h0 : phaseSndL L (WithLp.toLp 2 (f_t, 0)) = 0 := rfl
    have h1 : phaseSndL L (WithLp.toLp 2
        (WithLp.toLp 2 (-h3Deriv1L2L ω - h3Deriv3L2L ω, -h3Deriv1L2L η - h3Deriv3L2L η),
          delayTransportMulL (τ t) dτ_t (delayDerivL z))) =
        delayTransportMulL (τ t) dτ_t (delayDerivL z) := rfl
    dsimp only [dτ_t] at h1 ⊢; rw [h1, h0, add_zero] at h; exact h
  have hkin : HasDerivWithinAt (fun s ↦ (1 / 2 : ℝ) * ‖(u s).fst‖ ^ 2)
      (⟪(u t).fst,
        WithLp.toLp 2 (-h3Deriv1L2L ω - h3Deriv3L2L ω,
          -h3Deriv1L2L η - h3Deriv3L2L η) + f_t⟫_ℝ) S t :=
    by simpa [mul_assoc] using hdfst.norm_sq.const_mul (1 / 2 : ℝ)
  have hsp_inner :
      ⟪(u t).fst,
        WithLp.toLp 2 (-h3Deriv1L2L ω - h3Deriv3L2L ω, -h3Deriv1L2L η - h3Deriv3L2L η) + f_t⟫_ℝ =
      -α * (graphEtaDerivTraceL hL hτ hgain uz_t) ^ 2 +
        β * graphEtaDerivTraceL hL hτ hgain uz_t * graphDelayTrace1L hL hτ hgain uz_t +
        ⟪(u t).fst, f_t⟫_ℝ := by
    rw [inner_add_right,
      real_inner_comm
        (WithLp.toLp 2 (-h3Deriv1L2L ω - h3Deriv3L2L ω, -h3Deriv1L2L η - h3Deriv3L2L η))
        (u t).fst, WithLp.prod_inner_apply]
    change (⟪-h3Deriv1L2L ω - h3Deriv3L2L ω, (u t).fst.fst⟫_ℝ +
        ⟪-h3Deriv1L2L η - h3Deriv3L2L η, (u t).fst.snd⟫_ℝ) + ⟪(u t).fst, f_t⟫_ℝ = _
    rw [← huz, ← h3ValueL_graphSpatialEtaL hL hτ hgain uz_t,
      ← h3ValueL_graphSpatialOmegaL hL hτ hgain uz_t,
      inner_kdvLinear_symm_eq hL h0η h0ω hd0η, hω_bc, graphEtaDerivTraceL_apply]; ring
  have hdel_prod := (hdτ.const_mul (γ / 2)).mul hdsnd.norm_sq
  have hdel_ibp :
      ((γ / 2) * dτ_t) * ‖(u t).snd‖ ^ 2 +
        ((γ / 2) * τ t) * (2 * ⟪(u t).snd, delayTransportMulL (τ t) dτ_t (delayDerivL z)⟫_ℝ) =
      (γ / 2) * (dτ_t - 1) * (graphDelayTrace1L hL hτ hgain uz_t) ^ 2 +
        (γ / 2) * (graphEtaDerivTraceL hL hτ hgain uz_t) ^ 2 := by
    have hibp := inner_delayTransportMulL_self (dτ_t := dτ_t) (hτ.tau_pos ht).ne' z
    rw [← huz, ← delayValueL_graphDelayZetaL hL hτ hgain uz_t,
      real_inner_comm (delayTransportMulL (τ t) dτ_t (delayDerivL z)) (delayValueL z)]
    have hmul : ((γ / 2) * τ t) *
        (2 * ⟪delayTransportMulL (τ t) dτ_t (delayDerivL z), delayValueL z⟫_ℝ) =
        (γ / 2) * (2 * τ t *
          ⟪delayTransportMulL (τ t) dτ_t (delayDerivL z), delayValueL z⟫_ℝ) := by ring
    rw [hmul, hibp, hz0, graphDelayTrace1L_apply]; ring
  exact (hkin.add hdel_prod).congr_deriv (by rw [hsp_inner, hdel_ibp]; ring)

private lemma coordMulL2L_inner_comm (L : ℝ) (u v : SpatialL2 L) :
    ⟪u, coordMulL2L L v⟫_ℝ = ⟪coordMulL2L L u, v⟫_ℝ := by
  rw [real_inner_comm v (coordMulL2L L u), inner_coordMulL2L_eq_integral,
    inner_coordMulL2L_eq_integral]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)

/-- Time-derivative identity for the Morawetz multiplier `⟪η(s), x ω(s)⟫_{L²(0, L)}` along a
classical solution of `u'(t) = A(t) u(t) + (f_t, 0)` on `S ⊆ [0, ∞)`. -/
theorem hasDerivWithinAt_morawetz_of_kdvDelayOp {L M d α β : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d)
    {S : Set ℝ} (hS : S ⊆ Ici (0 : ℝ)) {t : ℝ} (htS : t ∈ S) {u : ℝ → PhaseSpace L}
    (uz_t : LinearEvolution.GraphSpace (kdvDelayOpFamily hL α β τ 0))
    (huz : LinearEvolution.graphInclL _ uz_t = u t) (f_t : PairL2 L)
    (hdu : HasDerivWithinAt u
      (LinearEvolution.operatorOnGraphL (isClosed_kdvDelayOpFamily hL hτ hgain 0)
        (isClosed_kdvDelayOpFamily hL hτ hgain t)
        (kdvDelayOpFamily_domain_eq hL α β τ t) uz_t + WithLp.toLp 2 (f_t, 0)) S t) :
    HasDerivWithinAt
      (fun s ↦ ⟪(u s).fst.fst, coordMulL2L L (u s).fst.snd⟫_ℝ)
      ((1 / 2 : ℝ) * ‖(u t).fst‖ ^ 2 -
        (3 / 2 : ℝ) * ‖pairH1DerivL L (graphPairH1L hL hτ hgain uz_t)‖ ^ 2 +
        (L / 2) *
          ((-α * graphEtaDerivTraceL hL hτ hgain uz_t +
              β * graphDelayTrace1L hL hτ hgain uz_t) ^ 2 +
            (graphEtaDerivTraceL hL hτ hgain uz_t) ^ 2) +
        ⟪f_t.fst, coordMulL2L L (u t).fst.snd⟫_ℝ +
        ⟪f_t.snd, coordMulL2L L (u t).fst.fst⟫_ℝ) S t := by
  have ht : 0 ≤ t := hS htS
  have heval := operatorOnGraphL_kdvDelay_eval hL hτ hgain ht uz_t
  set η := graphSpatialEtaL hL hτ hgain uz_t
  set ω := graphSpatialOmegaL hL hτ hgain uz_t
  obtain ⟨h0η, h0ω, _, _, hω_bc⟩ := graphLift_boundary_conditions hL hτ hgain uz_t
  have hd_eta : HasDerivWithinAt (fun s ↦ (u s).fst.fst)
      (-h3Deriv1L2L ω - h3Deriv3L2L ω + f_t.fst) S t := by
    have h := ((pairFstL L).comp (phaseFstL L)).hasFDerivAt.comp_hasDerivWithinAt t hdu
    rw [heval] at h; exact h
  have hd_xomega : HasDerivWithinAt (fun s ↦ coordMulL2L L (u s).fst.snd)
      (coordMulL2L L (-h3Deriv1L2L η - h3Deriv3L2L η + f_t.snd)) S t := by
    have h := ((coordMulL2L L).comp ((pairSndL L).comp (phaseFstL L))
      ).hasFDerivAt.comp_hasDerivWithinAt t hdu
    rw [heval] at h; exact h
  refine (hd_eta.inner ℝ hd_xomega).congr_deriv ?_
  have hut_fst : (u t).fst.fst = h3ValueL η := by rw [← huz, h3ValueL_graphSpatialEtaL]
  have hut_snd : (u t).fst.snd = h3ValueL ω := by rw [← huz, h3ValueL_graphSpatialOmegaL]
  have hval_sq : ‖(u t).fst‖ ^ 2 = ‖h3ValueL η‖ ^ 2 + ‖h3ValueL ω‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2 (u t).fst, hut_fst, hut_snd]
  have hder_sq : ‖pairH1DerivL L (graphPairH1L hL hτ hgain uz_t)‖ ^ 2 =
      ‖h3Deriv1L2L η‖ ^ 2 + ‖h3Deriv1L2L ω‖ ^ 2 := by
    rw [pairH1DerivL_graphPairH1L, WithLp.prod_norm_sq_eq_of_L2]; rfl
  rw [map_add (coordMulL2L L), inner_add_right, inner_add_left,
    coordMulL2L_inner_comm L (u t).fst.fst (-h3Deriv1L2L η - h3Deriv3L2L η),
    coordMulL2L_inner_comm L (u t).fst.fst f_t.snd,
    real_inner_comm (-h3Deriv1L2L η - h3Deriv3L2L η) (coordMulL2L L (u t).fst.fst),
    real_inner_comm f_t.snd (coordMulL2L L (u t).fst.fst),
    hut_fst, hut_snd, inner_kdvLinear_coordMul_eq hL h0ω, inner_kdvLinear_coordMul_eq hL h0η,
    hval_sq, hder_sq, hω_bc, graphEtaDerivTraceL_apply]
  ring

/-- **Proposition 2.3 (Classical Energy Dissipation, `\label{eq:EnDiss3}`)**: for every
`u₀ ∈ kdvDelayDomain hL α β` and `t ≥ 0` with Sobolev lift `(η, ω, z)` of
`kdvLinearMildSol hL hτ hgain u₀ t`, `s ↦ totalEnergy β (τ s) (kdvLinearMildSol hL hτ hgain u₀ s)`
has derivative within `[0, ∞)` at `t` equal to
`(1 / 2) * quadForm2 (phiMatrixAt α β (derivWithin τ (Ici 0) t)) (η_x(L)) (z(1)) ≤ 0`. -/
theorem hasDerivWithinAt_totalEnergy_classical {L M d α β : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d)
    {u₀ : PhaseSpace L} (hu₀ : u₀ ∈ kdvDelayDomain hL α β)
    {t : ℝ} (ht : 0 ≤ t) (η : SpatialH3 L) (z : DelayH1)
    (hη : h3ValueL η = (kdvLinearMildSol hL hτ hgain u₀ t).fst.fst)
    (hz : delayValueL z = (kdvLinearMildSol hL hτ hgain u₀ t).snd) :
    HasDerivWithinAt
        (fun s ↦ totalEnergy β (τ s) (kdvLinearMildSol hL hτ hgain u₀ s))
        ((1 / 2 : ℝ) * quadForm2 (phiMatrixAt α β (derivWithin τ (Ici (0 : ℝ)) t))
          (h3DerivTraceL hL η) (delayTrace1 z))
        (Ici (0 : ℝ)) t ∧
      (1 / 2 : ℝ) * quadForm2 (phiMatrixAt α β (derivWithin τ (Ici (0 : ℝ)) t))
          (h3DerivTraceL hL η) (delayTrace1 z) ≤
        (1 / 2 : ℝ) * quadForm2 (phiMatrix α β d) (h3DerivTraceL hL η) (delayTrace1 z) ∧
      (1 / 2 : ℝ) * quadForm2 (phiMatrix α β d) (h3DerivTraceL hL η) (delayTrace1 z) ≤ 0 := by
  let z₀ : LinearEvolution.GraphSpace (kdvDelayOpFamily hL α β τ 0) :=
    ⟨⟨u₀, by rwa [kdvDelayOpFamily_domain]⟩⟩
  obtain ⟨uz, _, huz_eq, u', _, hderiv⟩ :=
    (isGlobalKatoEvolutionFamily_kdvEvolutionFamily hL hτ hgain).2.2.2.2 z₀
  have hfun : (fun r ↦ kdvEvolutionFamily hL hτ hgain r 0 (LinearEvolution.graphInclL _ z₀)) =
      kdvLinearMildSol hL hτ hgain u₀ :=
    funext fun r ↦ (kdvLinearMildSol_def hL hτ hgain u₀ r).symm
  have huz_t : LinearEvolution.graphInclL _ (uz t) = kdvLinearMildSol hL hτ hgain u₀ t :=
    (huz_eq t ht).trans (kdvLinearMildSol_def hL hτ hgain u₀ t).symm
  obtain ⟨hd, hu'_eq⟩ := hderiv t ht; rw [hfun] at hd
  have hdu : HasDerivWithinAt (kdvLinearMildSol hL hτ hgain u₀)
      (LinearEvolution.operatorOnGraphL (isClosed_kdvDelayOpFamily hL hτ hgain 0)
        (isClosed_kdvDelayOpFamily hL hτ hgain t)
        (kdvDelayOpFamily_domain_eq hL α β τ t) (uz t) + WithLp.toLp 2 (0, 0))
      (Ici (0 : ℝ)) t := by
    have hzero : (WithLp.toLp 2 (0, 0) : PhaseSpace L) = 0 := rfl
    rw [hzero, add_zero, ← hu'_eq]; exact hd
  have hE := hasDerivWithinAt_weightedEnergy_of_kdvDelayOp hL hτ hgain Subset.rfl ht |β|
    (uz t) huz_t 0 hdu
  have hη_eq := graphSpatialEtaL_eq_of_h3ValueL hL hτ hgain (uz t) η (by rw [huz_t, hη])
  have hz_eq := graphDelayZetaL_eq_of_delayValueL hL hτ hgain (uz t) z (by rw [huz_t, hz])
  refine ⟨?_, quadForm2_phiMatrixAt_le_phiMatrix (hτ.derivWithin_le ht) _ _,
    by linarith [quadForm2_phiMatrix_nonpos hgain (h3DerivTraceL hL η) (delayTrace1 z)]⟩
  simp only [totalEnergy_def]; refine hE.congr_deriv ?_
  rw [inner_zero_right, add_zero, graphEtaDerivTraceL_apply, graphDelayTrace1L_apply, hη_eq, hz_eq,
    quadForm2_phiMatrixAt]; ring

/-- **Proposition 2.3 (`\label{pr:Diss}`)**: for every initial state `u₀ : PhaseSpace L`, the
total delay energy `t ↦ totalEnergy β (τ t) (kdvLinearMildSol hL hτ hgain u₀ t)` is non-increasing
on `[0, ∞)`. -/
theorem antitoneOn_totalEnergy_kdvLinearMildSol {L M d α β : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d)
    (u₀ : PhaseSpace L) :
    AntitoneOn (fun t ↦ totalEnergy β (τ t) (kdvLinearMildSol hL hτ hgain u₀ t)) (Ici (0 : ℝ)) := by
  have hcl : ∀ v ∈ kdvDelayDomain hL α β, AntitoneOn
      (fun t ↦ totalEnergy β (τ t) (kdvLinearMildSol hL hτ hgain v t)) (Ici (0 : ℝ)) := by
    intro v hv
    let z₀ : LinearEvolution.GraphSpace (kdvDelayOpFamily hL α β τ 0) :=
      ⟨⟨v, by rwa [kdvDelayOpFamily_domain]⟩⟩
    obtain ⟨uz, _, huz_eq, _, _, _⟩ :=
      (isGlobalKatoEvolutionFamily_kdvEvolutionFamily hL hτ hgain).2.2.2.2 z₀
    let E' : ℝ → ℝ := fun t ↦
      (1 / 2 : ℝ) * quadForm2 (phiMatrixAt α β (derivWithin τ (Ici (0 : ℝ)) t))
        (graphEtaDerivTraceL hL hτ hgain (uz t)) (graphDelayTrace1L hL hτ hgain (uz t))
    have hd_all : ∀ t ≥ (0 : ℝ),
        HasDerivWithinAt (fun s ↦ totalEnergy β (τ s) (kdvLinearMildSol hL hτ hgain v s))
          (E' t) (Ici (0 : ℝ)) t ∧ E' t ≤ 0 := by
      intro t ht
      have h1 : h3ValueL (graphSpatialEtaL hL hτ hgain (uz t)) =
          (kdvLinearMildSol hL hτ hgain v t).fst.fst := by
        rw [h3ValueL_graphSpatialEtaL, huz_eq t ht, kdvLinearMildSol_def]; rfl
      have h2 : delayValueL (graphDelayZetaL hL hτ hgain (uz t)) =
          (kdvLinearMildSol hL hτ hgain v t).snd := by
        rw [delayValueL_graphDelayZetaL, huz_eq t ht, kdvLinearMildSol_def]; rfl
      obtain ⟨hd, hle1, hle2⟩ := hasDerivWithinAt_totalEnergy_classical hL hτ hgain hv ht
        (graphSpatialEtaL hL hτ hgain (uz t)) (graphDelayZetaL hL hτ hgain (uz t)) h1 h2
      exact ⟨hd, hle1.trans hle2⟩
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := E') (convex_Ici 0)
      (fun t ht ↦ (hd_all t ht).1.continuousWithinAt) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Ici] at ht ⊢; exact (hd_all t ht.le).1.mono Ioi_subset_Ici_self
    · rw [interior_Ici] at ht; exact (hd_all t ht.le).2
  intro s hs t ht hst
  let T : ℝ := t + 1
  have hT : 0 < T := by linarith [mem_Ici.mp hs]
  obtain ⟨u_seq, hmem, _, hunif⟩ :=
    exists_tendstoUniformlyOn_classical_kdvLinearMildSol hL hτ hgain hT u₀
  have hcontE : Continuous fun p : ℝ × PhaseSpace L ↦ totalEnergy β p.1 p.2 := by
    simp only [totalEnergy_def]
    exact (continuous_const.mul ((continuous_pow 2).comp
        (((phaseFstL L).continuous.comp continuous_snd).norm))).add
      ((continuous_const.mul continuous_fst).mul
        ((continuous_pow 2).comp (((phaseSndL L).continuous.comp continuous_snd).norm)))
  have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs, hst.trans (by simp [T])⟩
  have htT : t ∈ Icc (0 : ℝ) T := ⟨ht, by simp [T]⟩
  exact le_of_tendsto_of_tendsto
    (hcontE.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds (hunif.tendsto_at htT)))
    (hcontE.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds (hunif.tendsto_at hsT)))
    (Eventually.of_forall fun n ↦ hcl (u_seq n) (hmem n) hs ht hst)

/-! ### Section 3: Classical Integral Bounds and Bourgain Projections -/

/-- Fundamental theorem of calculus on `Ioo a b` for `C¹` functions on `Icc a b` (`a ≤ b`). -/
theorem integral_Ioo_eq_sub_of_hasDerivWithinAt_Icc {a b : ℝ} (hab : a ≤ b)
    (φ φ' : ℝ → ℝ) (hd : ∀ t ∈ Icc a b, HasDerivWithinAt φ (φ' t) (Icc a b) t)
    (hφ' : ContinuousOn φ' (Icc a b)) :
    ∫ t in Ioo a b, φ' t = φ b - φ a := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab
    (fun t ht ↦ (hd t ht).continuousWithinAt)
    (fun t ht ↦ ((hd t ⟨ht.1.le, ht.2.le⟩).mono (s := Ioo t b)
      fun _ hr ↦ ⟨ht.1.le.trans hr.1.le, hr.2.le⟩).mono_of_mem_nhdsWithin <|
      mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, ht.2, fun _ hr ↦ ⟨hr.2, hr.1⟩⟩)
    (hφ'.mono (by rw [uIcc_of_le hab])).intervalIntegrable
  rwa [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo] at hftc

private lemma integrable_Ioo_of_cont {a b : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    Integrable f (volume.restrict (Ioo a b)) :=
  hf.integrableOn_Icc.mono_set Ioo_subset_Icc_self

/-- Explicit positive constant bounding `‖η_x(·, L)‖_{L²(0, T)}² + ‖z(·, 1)‖_{L²(0, T)}²` in
terms of `‖u₀‖²` for all `α, β` satisfying `IsFeedbackGain α β d` (including `β = 0`). -/
def kdvTraceConst (α β d τ₀ : ℝ) : ℝ :=
  max (1 / 2) (effGain α β * τ₀ / 2) / effTraceGap α β d

theorem kdvTraceConst_def (α β d τ₀ : ℝ) :
    kdvTraceConst α β d τ₀ = max (1 / 2) (effGain α β * τ₀ / 2) / effTraceGap α β d := by rfl

/-- Strict positivity of `kdvTraceConst α β d τ₀` under `IsFeedbackGain α β d`. -/
theorem kdvTraceConst_pos {α β d τ₀ : ℝ} (hgain : IsFeedbackGain α β d) :
    0 < kdvTraceConst α β d τ₀ :=
  div_pos (lt_of_lt_of_le (by norm_num) (le_max_left _ _)) (effTraceGap_pos hgain)

/-- Explicit positive Kato smoothing constant bounding `‖(η_x, ω_x)‖_{L²(0, T; X₀)}²` in terms of
`‖u₀‖²` (`\label{eq:Kato2}`). -/
def kdvKatoConst (α β d τ₀ L T : ℝ) : ℝ :=
  (2 / 3 : ℝ) *
    ((2 * L + T) * max (1 / 2) (effGain α β * τ₀ / 2) +
      (α ^ 2 + 1 / 2) * L * kdvTraceConst α β d τ₀)

theorem kdvKatoConst_def (α β d τ₀ L T : ℝ) :
    kdvKatoConst α β d τ₀ L T =
      (2 / 3 : ℝ) *
        ((2 * L + T) * max (1 / 2) (effGain α β * τ₀ / 2) +
          (α ^ 2 + 1 / 2) * L * kdvTraceConst α β d τ₀) := by rfl

/-- Strict positivity of `kdvKatoConst α β d τ₀ L T` for `0 < L`, `0 < T`, and
`IsFeedbackGain α β d`. -/
theorem kdvKatoConst_pos {α β d τ₀ L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (hgain : IsFeedbackGain α β d) : 0 < kdvKatoConst α β d τ₀ L T := by
  rw [kdvKatoConst_def]
  have : 0 < max (1 / 2 : ℝ) (effGain α β * τ₀ / 2) :=
    lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have := kdvTraceConst_pos (τ₀ := τ₀) hgain
  positivity

/-- Cauchy--Schwarz bound `|⟪w.fst, x w.snd⟫_{L²(0, L)}| ≤ (L / 2) * ‖w‖²` for `w : PairL2 L`. -/
theorem morawetz_abs_le {L : ℝ} (hL : 0 ≤ L) (w : PairL2 L) :
    |⟪w.fst, coordMulL2L L w.snd⟫_ℝ| ≤ (L / 2) * ‖w‖ ^ 2 := by
  have hcs := abs_real_inner_le_norm w.fst (coordMulL2L L w.snd)
  have hmul : ‖coordMulL2L L w.snd‖ ≤ L * ‖w.snd‖ := by
    simpa [abs_of_nonneg hL] using norm_coordMulL2L_le L w.snd
  have hnorm := WithLp.prod_norm_sq_eq_of_L2 w
  have h1 : ‖w.fst‖ * ‖coordMulL2L L w.snd‖ ≤ L * (‖w.fst‖ * ‖w.snd‖) := by
    nlinarith [norm_nonneg w.fst]
  nlinarith [sq_nonneg (‖w.fst‖ - ‖w.snd‖)]

/-- Quadratic Morawetz boundary bound `(-α a + β b)² + a² ≤ (2 α² + 1) * (a² + b²)` when
`|β| ≤ α`. -/
theorem morawetz_boundary_sq_le {α β : ℝ} (hβ_le : |β| ≤ α) (a b : ℝ) :
    (-α * a + β * b) ^ 2 + a ^ 2 ≤ (2 * α ^ 2 + 1) * (a ^ 2 + b ^ 2) := by
  have hβ2 : β ^ 2 ≤ α ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg β) hβ_le 2; rwa [sq_abs] at h
  nlinarith [sq_nonneg (α * a + β * b), sq_nonneg b]

/-- Upper bound `effEnergy α β τ₀ u ≤ max (1 / 2) (effGain α β * τ₀ / 2) * ‖u‖ ^ 2`. -/
theorem effEnergy_zero_le_norm_sq {L : ℝ} (α β τ₀ : ℝ) (u : PhaseSpace L) :
    effEnergy α β τ₀ u ≤ max (1 / 2) (effGain α β * τ₀ / 2) * ‖u‖ ^ 2 := by
  rw [effEnergy_def, WithLp.prod_norm_sq_eq_of_L2 u]
  have h1 : (1 / 2 : ℝ) ≤ max (1 / 2) (effGain α β * τ₀ / 2) := le_max_left _ _
  have h2 : (effGain α β / 2) * τ₀ ≤ max (1 / 2) (effGain α β * τ₀ / 2) := by
    linarith [le_max_right (1 / 2 : ℝ) (effGain α β * τ₀ / 2)]
  nlinarith [sq_nonneg ‖u.fst‖, sq_nonneg ‖u.snd‖]

/-- Classical energy-trace bound on `[0, T]` with continuous spatial forcing `f`. -/
theorem classical_effEnergy_trace_bound {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d)
    {u : ℝ → PhaseSpace L} {f : ℝ → PairL2 L}
    {uz : ℝ → LinearEvolution.GraphSpace (kdvDelayOpFamily hL α β τ 0)}
    (huz_cont : ContinuousOn uz (Icc (0 : ℝ) T))
    (huz_eq : ∀ t ∈ Icc (0 : ℝ) T, LinearEvolution.graphInclL _ (uz t) = u t)
    (hf_cont : ContinuousOn f (Icc (0 : ℝ) T))
    (hdu : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt u
      (LinearEvolution.operatorOnGraphL (isClosed_kdvDelayOpFamily hL hτ hgain 0)
        (isClosed_kdvDelayOpFamily hL hτ hgain t)
        (kdvDelayOpFamily_domain_eq hL α β τ t) (uz t) + WithLp.toLp 2 (f t, 0))
      (Icc (0 : ℝ) T) t)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) :
    effEnergy α β (τ s) (u s) +
        effTraceGap α β d * ∫ t in Ioo (0 : ℝ) s,
          ((graphEtaDerivTraceL hL hτ hgain (uz t)) ^ 2 +
            (graphDelayTrace1L hL hτ hgain (uz t)) ^ 2) ≤
      effEnergy α β (τ 0) (u 0) + ∫ t in Ioo (0 : ℝ) s, ⟪(u t).fst, f t⟫_ℝ := by
  let a : ℝ → ℝ := fun t ↦ graphEtaDerivTraceL hL hτ hgain (uz t)
  let b : ℝ → ℝ := fun t ↦ graphDelayTrace1L hL hτ hgain (uz t)
  have hsub : Icc (0 : ℝ) s ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_right hs.2
  have ha_s : ContinuousOn a (Icc 0 s) :=
    (graphEtaDerivTraceL hL hτ hgain).continuous.comp_continuousOn (huz_cont.mono hsub)
  have hb_s : ContinuousOn b (Icc 0 s) :=
    (graphDelayTrace1L hL hτ hgain).continuous.comp_continuousOn (huz_cont.mono hsub)
  have hdτ_s : ContinuousOn (derivWithin τ (Ici (0 : ℝ))) (Icc 0 s) :=
    (hτ.contDiffOn.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl).mono
      (hsub.trans Icc_subset_Ici_self)
  have hu_s : ContinuousOn u (Icc 0 s) :=
    ((LinearEvolution.graphInclL _).continuous.comp_continuousOn (huz_cont.mono hsub)).congr
      fun t ht ↦ (huz_eq t (hsub ht)).symm
  have huf_s : ContinuousOn (fun t ↦ ⟪(u t).fst, f t⟫_ℝ) (Icc 0 s) :=
    ((phaseFstL L).continuous.comp_continuousOn hu_s).inner (hf_cont.mono hsub)
  let E' : ℝ → ℝ := fun t ↦ (-α + effGain α β / 2) * a t ^ 2 + β * a t * b t +
    (effGain α β / 2) * (derivWithin τ (Ici (0 : ℝ)) t - 1) * b t ^ 2 + ⟪(u t).fst, f t⟫_ℝ
  have hE'_cont : ContinuousOn E' (Icc 0 s) :=
    (((continuousOn_const.mul (ha_s.pow 2)).add ((continuousOn_const.mul ha_s).mul hb_s)).add
      ((continuousOn_const.mul (hdτ_s.sub continuousOn_const)).mul (hb_s.pow 2))).add huf_s
  have hE_ftc := integral_Ioo_eq_sub_of_hasDerivWithinAt_Icc hs.1
    (fun r ↦ effEnergy α β (τ r) (u r)) E' (fun t ht ↦ by
      have htT : t ∈ Icc (0 : ℝ) T := hsub ht
      have h := hasDerivWithinAt_weightedEnergy_of_kdvDelayOp hL hτ hgain Icc_subset_Ici_self htT
        (effGain α β) (uz t) (huz_eq t htT) (f t) (hdu t htT)
      simpa [effEnergy_def, E', a, b] using h.mono hsub) hE'_cont
  let rhs : ℝ → ℝ := fun t ↦ (-effTraceGap α β d) * (a t ^ 2 + b t ^ 2) + ⟪(u t).fst, f t⟫_ℝ
  have hint_tr : Integrable (fun t ↦ a t ^ 2 + b t ^ 2) (volume.restrict (Ioo (0 : ℝ) s)) :=
    integrable_Ioo_of_cont ((ha_s.pow 2).add (hb_s.pow 2))
  have hint_uf : Integrable (fun t ↦ ⟪(u t).fst, f t⟫_ℝ) (volume.restrict (Ioo (0 : ℝ) s)) :=
    integrable_Ioo_of_cont huf_s
  have hle_int : ∫ t in Ioo (0 : ℝ) s, E' t ≤ ∫ t in Ioo (0 : ℝ) s, rhs t := by
    refine integral_mono_ae (integrable_Ioo_of_cont hE'_cont)
      ((hint_tr.const_mul (-effTraceGap α β d)).add hint_uf) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hq := effBoundaryQuad_le_neg_effTraceGap hgain (hτ.derivWithin_le ht.1.le) (a t) (b t)
    dsimp [E', rhs]; linarith
  have hrhs_eq : ∫ t in Ioo (0 : ℝ) s, rhs t =
      -effTraceGap α β d * (∫ t in Ioo (0 : ℝ) s, (a t ^ 2 + b t ^ 2)) +
        ∫ t in Ioo (0 : ℝ) s, ⟪(u t).fst, f t⟫_ℝ := by
    change ∫ t in Ioo (0 : ℝ) s,
      ((-effTraceGap α β d) * (a t ^ 2 + b t ^ 2) + ⟪(u t).fst, f t⟫_ℝ) = _
    rw [integral_add (hint_tr.const_mul (-effTraceGap α β d)) hint_uf, integral_const_mul]
  rw [hE_ftc, hrhs_eq] at hle_int
  dsimp [a, b] at hle_int ⊢; linarith

/-- Classical Morawetz Kato smoothing bound on `[0, T]` with continuous spatial forcing `f`. -/
theorem classical_morawetz_kato_bound {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T)
    {u : ℝ → PhaseSpace L} {f : ℝ → PairL2 L}
    {uz : ℝ → LinearEvolution.GraphSpace (kdvDelayOpFamily hL α β τ 0)}
    (huz_cont : ContinuousOn uz (Icc (0 : ℝ) T))
    (huz_eq : ∀ t ∈ Icc (0 : ℝ) T, LinearEvolution.graphInclL _ (uz t) = u t)
    (hf_cont : ContinuousOn f (Icc (0 : ℝ) T))
    (hdu : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt u
      (LinearEvolution.operatorOnGraphL (isClosed_kdvDelayOpFamily hL hτ hgain 0)
        (isClosed_kdvDelayOpFamily hL hτ hgain t)
        (kdvDelayOpFamily_domain_eq hL α β τ t) (uz t) + WithLp.toLp 2 (f t, 0))
      (Icc (0 : ℝ) T) t) :
    (3 / 2 : ℝ) * (∫ t in Ioo (0 : ℝ) T,
        ‖pairH1DerivL L (graphPairH1L hL hτ hgain (uz t))‖ ^ 2) ≤
      |⟪(u T).fst.fst, coordMulL2L L (u T).fst.snd⟫_ℝ| +
        |⟪(u 0).fst.fst, coordMulL2L L (u 0).fst.snd⟫_ℝ| +
        (1 / 2 : ℝ) * (∫ t in Ioo (0 : ℝ) T, ‖(u t).fst‖ ^ 2) +
        (α ^ 2 + 1 / 2) * L * (∫ t in Ioo (0 : ℝ) T,
          ((graphEtaDerivTraceL hL hτ hgain (uz t)) ^ 2 +
            (graphDelayTrace1L hL hτ hgain (uz t)) ^ 2)) +
        ∫ t in Ioo (0 : ℝ) T, (⟪(f t).fst, coordMulL2L L (u t).fst.snd⟫_ℝ +
          ⟪(f t).snd, coordMulL2L L (u t).fst.fst⟫_ℝ) := by
  let a : ℝ → ℝ := fun t ↦ graphEtaDerivTraceL hL hτ hgain (uz t)
  let b : ℝ → ℝ := fun t ↦ graphDelayTrace1L hL hτ hgain (uz t)
  let Dsq : ℝ → ℝ := fun t ↦ ‖pairH1DerivL L (graphPairH1L hL hτ hgain (uz t))‖ ^ 2
  let Bsq : ℝ → ℝ := fun t ↦ (-α * a t + β * b t) ^ 2 + a t ^ 2
  let Ftr : ℝ → ℝ := fun t ↦
    ⟪(f t).fst, coordMulL2L L (u t).fst.snd⟫_ℝ + ⟪(f t).snd, coordMulL2L L (u t).fst.fst⟫_ℝ
  let M' : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * ‖(u t).fst‖ ^ 2 - (3 / 2 : ℝ) * Dsq t +
    (L / 2) * Bsq t + Ftr t
  have hu_cont : ContinuousOn u (Icc 0 T) :=
    ((LinearEvolution.graphInclL _).continuous.comp_continuousOn huz_cont).congr
      fun t ht ↦ (huz_eq t ht).symm
  have haT : ContinuousOn a (Icc 0 T) :=
    (graphEtaDerivTraceL hL hτ hgain).continuous.comp_continuousOn huz_cont
  have hbT : ContinuousOn b (Icc 0 T) :=
    (graphDelayTrace1L hL hτ hgain).continuous.comp_continuousOn huz_cont
  have hufst_sq : ContinuousOn (fun t ↦ ‖(u t).fst‖ ^ 2) (Icc 0 T) :=
    (((phaseFstL L).continuous.comp_continuousOn hu_cont).norm).pow 2
  have hDsq : ContinuousOn Dsq (Icc 0 T) :=
    ((((pairH1DerivL L).comp (graphPairH1L hL hτ hgain)).continuous.comp_continuousOn
      huz_cont).norm).pow 2
  have hBsq : ContinuousOn Bsq (Icc 0 T) :=
    (((continuousOn_const.mul haT).add (continuousOn_const.mul hbT)).pow 2).add (haT.pow 2)
  have hFtr : ContinuousOn Ftr (Icc 0 T) :=
    (((pairFstL L).continuous.comp_continuousOn hf_cont).inner
      ((coordMulL2L L).continuous.comp_continuousOn
        ((pairSndL L).continuous.comp_continuousOn
          ((phaseFstL L).continuous.comp_continuousOn hu_cont)))).add
      (((pairSndL L).continuous.comp_continuousOn hf_cont).inner
        ((coordMulL2L L).continuous.comp_continuousOn
          ((pairFstL L).continuous.comp_continuousOn
            ((phaseFstL L).continuous.comp_continuousOn hu_cont))))
  have hM_ftc := integral_Ioo_eq_sub_of_hasDerivWithinAt_Icc hT.le
    (fun s ↦ ⟪(u s).fst.fst, coordMulL2L L (u s).fst.snd⟫_ℝ) M' (fun t ht ↦ by
      simpa [M', Dsq, Bsq, Ftr, a, b, add_assoc] using
        hasDerivWithinAt_morawetz_of_kdvDelayOp hL hτ hgain Icc_subset_Ici_self ht
          (uz t) (huz_eq t ht) (f t) (hdu t ht))
    ((((continuousOn_const.mul hufst_sq).sub (continuousOn_const.mul hDsq)).add
      (continuousOn_const.mul hBsq)).add hFtr)
  have hi1 : Integrable (fun t ↦ (1 / 2 : ℝ) * ‖(u t).fst‖ ^ 2)
      (volume.restrict (Ioo (0 : ℝ) T)) := integrable_Ioo_of_cont (continuousOn_const.mul hufst_sq)
  have hi2 : Integrable (fun t ↦ (3 / 2 : ℝ) * Dsq t) (volume.restrict (Ioo (0 : ℝ) T)) :=
    integrable_Ioo_of_cont (continuousOn_const.mul hDsq)
  have hi3 : Integrable (fun t ↦ (L / 2) * Bsq t) (volume.restrict (Ioo (0 : ℝ) T)) :=
    integrable_Ioo_of_cont (continuousOn_const.mul hBsq)
  have hi4 : Integrable Ftr (volume.restrict (Ioo (0 : ℝ) T)) := integrable_Ioo_of_cont hFtr
  have hi12 : Integrable (fun t ↦ (1 / 2 : ℝ) * ‖(u t).fst‖ ^ 2 - (3 / 2 : ℝ) * Dsq t)
      (volume.restrict (Ioo (0 : ℝ) T)) := hi1.sub hi2
  have hi123 : Integrable (fun t ↦ (1 / 2 : ℝ) * ‖(u t).fst‖ ^ 2 - (3 / 2 : ℝ) * Dsq t +
      (L / 2) * Bsq t) (volume.restrict (Ioo (0 : ℝ) T)) := hi12.add hi3
  have hsplit : ∫ t in Ioo (0 : ℝ) T, M' t =
      (1 / 2 : ℝ) * (∫ t in Ioo (0 : ℝ) T, ‖(u t).fst‖ ^ 2) -
        (3 / 2 : ℝ) * (∫ t in Ioo (0 : ℝ) T, Dsq t) +
        (L / 2) * (∫ t in Ioo (0 : ℝ) T, Bsq t) + ∫ t in Ioo (0 : ℝ) T, Ftr t := by
    change ∫ t in Ioo (0 : ℝ) T,
      ((1 / 2 : ℝ) * ‖(u t).fst‖ ^ 2 - (3 / 2 : ℝ) * Dsq t + (L / 2) * Bsq t + Ftr t) = _
    rw [integral_add hi123 hi4, integral_add hi12 hi3, integral_sub hi1 hi2,
      integral_const_mul, integral_const_mul, integral_const_mul]
  have hint_trT : Integrable (fun t ↦ a t ^ 2 + b t ^ 2) (volume.restrict (Ioo (0 : ℝ) T)) :=
    integrable_Ioo_of_cont ((haT.pow 2).add (hbT.pow 2))
  have hB_int : (L / 2) * (∫ t in Ioo (0 : ℝ) T, Bsq t) ≤
      (α ^ 2 + 1 / 2) * L * (∫ t in Ioo (0 : ℝ) T, (a t ^ 2 + b t ^ 2)) := by
    have h1 := integral_mono_ae hi3 (hint_trT.const_mul (L / 2 * (2 * α ^ 2 + 1)))
      (Eventually.of_forall fun t ↦ by
        dsimp only; rw [mul_assoc (L / 2)]
        exact mul_le_mul_of_nonneg_left
          (morawetz_boundary_sq_le hgain.abs_beta_le_alpha (a t) (b t)) (by positivity))
    change ∫ t in Ioo (0 : ℝ) T, (L / 2) * Bsq t ≤ _ at h1
    rw [integral_const_mul, integral_const_mul] at h1; exact h1.trans_eq (by ring)
  set I1 := ∫ t in Ioo (0 : ℝ) T, ‖(u t).fst‖ ^ 2
  set I2 := ∫ t in Ioo (0 : ℝ) T, Dsq t
  set I3 := ∫ t in Ioo (0 : ℝ) T, (a t ^ 2 + b t ^ 2)
  set I4 := ∫ t in Ioo (0 : ℝ) T, Ftr t
  set mT := ⟪(u T).fst.fst, coordMulL2L L (u T).fst.snd⟫_ℝ
  set m0 := ⟪(u 0).fst.fst, coordMulL2L L (u 0).fst.snd⟫_ℝ
  have hlin : mT - m0 ≤ (1 / 2 : ℝ) * I1 - (3 / 2 : ℝ) * I2 + (α ^ 2 + 1 / 2) * L * I3 + I4 := by
    rw [← hM_ftc, hsplit]; linarith [hB_int]
  have hdiff : -(mT - m0) ≤ |mT| + |m0| := by
    have := neg_abs_le mT; have := le_abs_self m0; linarith
  linarith [hlin, hdiff]

/-- Continuous linear extraction `BourgainSpace L T →L[ℝ] C([0, T], PairL2 L)` (`w ↦ w.contPart`).
-/
def bourgainContPartL (L T : ℝ) : BourgainSpace L T →L[ℝ] C(Icc (0 : ℝ) T, PairL2 L) :=
  LinearMap.mkContinuous
    { toFun := BourgainSpace.contPart, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun w ↦ by
      change ‖w.contPart‖ ≤ 1 * ‖w‖; rw [one_mul, BourgainSpace.norm_eq]
      linarith [norm_nonneg w.derivPart]

/-- Continuous linear extraction `BourgainSpace L T →L[ℝ] L²(0, T; PairH1 L)` (`w ↦ w.h1Part`) for
`0 ≤ T`. -/
def bourgainH1PartL {L T : ℝ} (hT : 0 ≤ T) :
    BourgainSpace L T →L[ℝ] Lp (PairH1 L) 2 (volume.restrict (Ioo (0 : ℝ) T)) :=
  LinearMap.mkContinuous
    { toFun := BourgainSpace.h1Part, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    (Real.sqrt T + 1) fun w ↦ BourgainSpace.norm_h1Part_le hT w

/-- Continuous linear extraction `BourgainSpace L T →L[ℝ] L²(0, T; PairL2 L)` (`w ↦ w.derivPart`)
for `0 ≤ T`. -/
def bourgainDerivPartL {L T : ℝ} (hT : 0 ≤ T) :
    BourgainSpace L T →L[ℝ] Lp (PairL2 L) 2 (volume.restrict (Ioo (0 : ℝ) T)) :=
  ((pairH1DerivL L).compLpL 2 (volume.restrict (Ioo (0 : ℝ) T))).comp (bourgainH1PartL hT)

@[simp] theorem bourgainContPartL_apply (L T : ℝ) (w : BourgainSpace L T) :
    bourgainContPartL L T w = w.contPart := by rfl
@[simp] theorem bourgainH1PartL_apply {L T : ℝ} (hT : 0 ≤ T) (w : BourgainSpace L T) :
    bourgainH1PartL hT w = w.h1Part := by rfl
@[simp] theorem bourgainDerivPartL_apply {L T : ℝ} (hT : 0 ≤ T) (w : BourgainSpace L T) :
    bourgainDerivPartL hT w = w.derivPart := (BourgainSpace.derivPart_def w).symm

end Papers.arxiv_2305_15532

end
