module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amarjit Budhiraja, Adam Waterbury, Pavlos
   Zoubouloglou, "Large deviations for empirical measures of self-interacting Markov chains",
   arXiv:2304.01384, https://arxiv.org/abs/2304.01384, DOI:
   https://doi.org/10.1016/j.spa.2025.104640. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.Metrizable.Urysohn
public import TauCeti.MeasureTheory.Constructions.BorelSpace.Order
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable
public import Papers.arxiv_2304_01384.ControlledMeasures

import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.Ascoli
import TauCeti.Probability.Density

/-!
# Tightness and Weak-Limit Test-Function Machinery for Controlled Processes

This module formalizes Lemma 4.3 and the weak-limit disintegration and
test-function framework for Lemma 4.4 in Section 4.1 (`main.tex`,
lines 734–806) of Amarjit Budhiraja, Adam Waterbury, and Pavlos Zoubouloglou, *Large deviations
for empirical measures of self-interacting Markov chains* (`arXiv:2304.01384`), establishing
tightness and sequential relative compactness of the controlled 6-tuples
$\{(\check{\mathbf{L}}^n, \check{\boldsymbol{\mathcal{T}}}^n, \check\Lambda^n, \gamma^n, \beta^n,
\theta^n)\}$ together with the disintegration kernel `disintegrateLambda` and the limit
characterization predicate `WeakLimitCharacterization` (the almost-sure proof of Lemma 4.4 and
Theorem 4.1 follow in `Papers.arxiv_2304_01384.LaplaceUpperBound`). All results hold under
standard Lean axioms.

## Main declarations and source correspondence

- Controlled 6-tuple state spaces (both $S$-indexed and $\mathcal{V}^d$-indexed via
  `unitCoordHomeomorph`) and finite-horizon $A_+$-support bounds (`\eqref{eq:389a}`):
  `ControlledTupleSpace`, `UnitCoordControlledTupleSpace`, `controlledTupleUnitCoordHomeomorph`,
  `controlledTuple`, `controlledTupleLaw`, `ae_probMass_controlledRevT_off_posSupport_le`,
  `ae_controlledBeta_off_posSupport`.
- Section 4.1, Lemma 4.3:
  `compactL1LipschitzPaths`, `isCompact_compactL1LipschitzPaths`, `compactControlledTupleSet`,
  `isCompact_compactControlledTupleSet`, `isTightMeasureSet_controlledTupleLaw`,
  `isTightMeasureSet_unitCoordControlledTupleLaw`, `exists_subseq_tendsto_controlledTupleLaw`.
- Section 4.1, weak-limit disintegration and predicate for Lemma 4.4:
  `fiberMeasure1`, `fiberMeasure2`, `liftCc1`, `liftBcf1`, `liftBcf2`, `tentOuter`,
  `disintegrateLambda`, `disintegrateLambda_spec`, `WeakLimitCharacterization`.
-/

@[expose] public section

namespace Papers.arxiv_2304_01384

open Filter InformationTheory MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology
open scoped BoundedContinuousFunction CompactlySupported ENNReal NNReal

/-! ### 1. Controlled 6-Tuple Space, $\mathcal{V}^d$ Homeomorphism, and Off-Support Bounds -/

section ControlledTupleAndSupport

private theorem prod_borel {α β : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [BorelSpace α] [SecondCountableTopology α] [TopologicalSpace β] [MeasurableSpace β]
    [BorelSpace β] : BorelSpace (α × β) := inferInstance

/-- Canonical Polish product carrier for the controlled 6-tuple
$(\check{\mathbf{L}}^n, \check{\boldsymbol{\mathcal{T}}}^n, \check\Lambda^n, \gamma^n, \beta^n,
\theta^n)$. -/
def ControlledTupleSpace (S : Type*) [Fintype S] [TopologicalSpace S] [DiscreteTopology S]
    [MeasurableSpace S] [BorelSpace S] :=
  C(ℝ≥0, ProbabilityMeasure S) ×
  C(ℝ≥0, ProbabilityMeasure (S × S)) ×
  LocallyFiniteMeasure (S × ℝ≥0) ×
  ProbabilityMeasure (S × ℝ≥0) ×
  ProbabilityMeasure (S × S × ℝ≥0) ×
  ProbabilityMeasure (S × S × ℝ≥0)

private abbrev ctF1 (S : Type*) [TopologicalSpace S] [MeasurableSpace S] [OpensMeasurableSpace S] :=
  C(ℝ≥0, ProbabilityMeasure S)
private abbrev ctF2 (S : Type*) [Fintype S] [TopologicalSpace S] [DiscreteTopology S]
    [MeasurableSpace S] [BorelSpace S] := C(ℝ≥0, ProbabilityMeasure (S × S))
private abbrev ctF3 (S : Type*) [TopologicalSpace S] [MeasurableSpace S] :=
  LocallyFiniteMeasure (S × ℝ≥0)
private abbrev ctF4 (S : Type*) [MeasurableSpace S] := ProbabilityMeasure (S × ℝ≥0)
private abbrev ctF5 (S : Type*) [MeasurableSpace S] := ProbabilityMeasure (S × S × ℝ≥0)

section ControlledTupleInstances

variable {S : Type*} [Fintype S] [TopologicalSpace S] [DiscreteTopology S]
  [MeasurableSpace S] [BorelSpace S]

noncomputable instance instTopologicalSpaceControlledTupleSpace :
    TopologicalSpace (ControlledTupleSpace S) := by unfold ControlledTupleSpace; infer_instance

noncomputable instance instMeasurableSpaceControlledTupleSpace :
    MeasurableSpace (ControlledTupleSpace S) := by unfold ControlledTupleSpace; infer_instance

instance instT2SpaceControlledTupleSpace : T2Space (ControlledTupleSpace S) := by
  have : T2Space (ctF1 S) := inferInstance; have : T2Space (ctF2 S) := inferInstance
  have : T2Space (ctF3 S) := inferInstance; have : T2Space (ctF4 S) := inferInstance
  have : T2Space (ctF5 S) := inferInstance
  change T2Space (ctF1 S × ctF2 S × ctF3 S × ctF4 S × ctF5 S × ctF5 S); infer_instance

instance instSecondCountableControlledTupleSpace :
    SecondCountableTopology (ControlledTupleSpace S) := by
  have : SecondCountableTopology (ctF1 S) := inferInstance
  have : SecondCountableTopology (ctF2 S) := inferInstance
  have : SecondCountableTopology (ctF3 S) := inferInstance
  have : SecondCountableTopology (ctF4 S) := inferInstance
  have : SecondCountableTopology (ctF5 S) := inferInstance
  change SecondCountableTopology (ctF1 S × ctF2 S × ctF3 S × ctF4 S × ctF5 S × ctF5 S)
  infer_instance

instance instBorelSpaceControlledTupleSpace : BorelSpace (ControlledTupleSpace S) := by
  have : SecondCountableTopology S := DiscreteTopology.secondCountableTopology_of_countable
  have : BorelSpace (ctF1 S) := inferInstance; have : BorelSpace (ctF2 S) := inferInstance
  have : BorelSpace (ctF3 S) := inferInstance; have : BorelSpace (ctF4 S) := inferInstance
  have : BorelSpace (ctF5 S) := inferInstance
  have : SecondCountableTopology (ctF1 S) := inferInstance
  have : SecondCountableTopology (ctF2 S) := inferInstance
  have : SecondCountableTopology (ctF3 S) := inferInstance
  have : SecondCountableTopology (ctF4 S) := inferInstance
  have : SecondCountableTopology (ctF5 S) := inferInstance
  have : BorelSpace (ctF5 S × ctF5 S) := prod_borel
  have : BorelSpace (ctF4 S × ctF5 S × ctF5 S) := prod_borel
  have : BorelSpace (ctF3 S × ctF4 S × ctF5 S × ctF5 S) := prod_borel
  have : BorelSpace (ctF2 S × ctF3 S × ctF4 S × ctF5 S × ctF5 S) := prod_borel
  change BorelSpace (ctF1 S × ctF2 S × ctF3 S × ctF4 S × ctF5 S × ctF5 S); exact prod_borel

instance instPseudoMetrizableControlledTupleSpace :
    TopologicalSpace.PseudoMetrizableSpace (ControlledTupleSpace S) := by
  have : TopologicalSpace.PseudoMetrizableSpace (ctF1 S) :=
    (isClosedEmbedding_probVecContinuousMap S).isInducing.pseudoMetrizableSpace
  have : TopologicalSpace.PseudoMetrizableSpace (ctF2 S) :=
    (isClosedEmbedding_probVecContinuousMap (S × S)).isInducing.pseudoMetrizableSpace
  have : TopologicalSpace.PseudoMetrizableSpace (ctF3 S) := inferInstance
  have : TopologicalSpace.PseudoMetrizableSpace (ctF4 S) := inferInstance
  have : TopologicalSpace.PseudoMetrizableSpace (ctF5 S) := inferInstance
  change TopologicalSpace.PseudoMetrizableSpace
    (ctF1 S × ctF2 S × ctF3 S × ctF4 S × ctF5 S × ctF5 S); infer_instance

/-- First component $\check{\mathbf{L}}$ of a `ControlledTupleSpace S` point. -/
def tupleL (z : ControlledTupleSpace S) : C(ℝ≥0, ProbabilityMeasure S) := z.1
/-- Second component $\check{\boldsymbol{\mathcal{T}}}$ of a `ControlledTupleSpace S` point. -/
def tupleT (z : ControlledTupleSpace S) : C(ℝ≥0, ProbabilityMeasure (S × S)) := z.2.1
/-- Third component $\check\Lambda$ of a `ControlledTupleSpace S` point. -/
def tupleLambda (z : ControlledTupleSpace S) : LocallyFiniteMeasure (S × ℝ≥0) := z.2.2.1
/-- Fourth component $\gamma$ of a `ControlledTupleSpace S` point. -/
def tupleGamma (z : ControlledTupleSpace S) : ProbabilityMeasure (S × ℝ≥0) := z.2.2.2.1
/-- Fifth component $\beta$ of a `ControlledTupleSpace S` point. -/
def tupleBeta (z : ControlledTupleSpace S) : ProbabilityMeasure (S × S × ℝ≥0) := z.2.2.2.2.1
/-- Sixth component $\theta$ of a `ControlledTupleSpace S` point. -/
def tupleTheta (z : ControlledTupleSpace S) : ProbabilityMeasure (S × S × ℝ≥0) := z.2.2.2.2.2

theorem continuous_tupleL : Continuous (tupleL (S := S)) := continuous_fst
theorem continuous_tupleT : Continuous (tupleT (S := S)) := continuous_fst.comp continuous_snd
theorem continuous_tupleLambda : Continuous (tupleLambda (S := S)) :=
  continuous_fst.comp (continuous_snd.comp continuous_snd)
theorem continuous_tupleGamma : Continuous (tupleGamma (S := S)) :=
  continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
theorem continuous_tupleBeta : Continuous (tupleBeta (S := S)) :=
  continuous_fst.comp (continuous_snd.comp (continuous_snd.comp
    (continuous_snd.comp continuous_snd)))
theorem continuous_tupleTheta : Continuous (tupleTheta (S := S)) :=
  continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
    (continuous_snd.comp continuous_snd)))

end ControlledTupleInstances

/-- Unit-coordinate-indexed 6-tuple space $C(\mathbb{R}_{\ge 0} : \mathcal{P}(S)) \times
C(\mathbb{R}_{\ge 0} : \mathcal{P}(S \times S)) \times \mathcal{M}(\mathcal{V}^d \times
\mathbb{R}_{\ge 0}) \times \mathcal{P}(\mathcal{V}^d \times \mathbb{R}_{\ge 0}) \times
\mathcal{P}(\mathcal{V}^d \times \mathcal{V}^d \times \mathbb{R}_{\ge 0})^2$ from Lemma 4.3. -/
def UnitCoordControlledTupleSpace (S : Type*) [Fintype S] [TopologicalSpace S]
    [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S] :=
  C(ℝ≥0, ProbabilityMeasure S) × C(ℝ≥0, ProbabilityMeasure (S × S)) ×
  LocallyFiniteMeasure (UnitCoordSpace S × ℝ≥0) × ProbabilityMeasure (UnitCoordSpace S × ℝ≥0) ×
  ProbabilityMeasure (UnitCoordSpace S × UnitCoordSpace S × ℝ≥0) ×
  ProbabilityMeasure (UnitCoordSpace S × UnitCoordSpace S × ℝ≥0)

section UnitCoordTupleInstances

variable {S : Type*} [Fintype S] [TopologicalSpace S] [DiscreteTopology S]
  [MeasurableSpace S] [BorelSpace S]

noncomputable instance instTopologicalSpaceUnitCoordControlledTupleSpace :
    TopologicalSpace (UnitCoordControlledTupleSpace S) := by
  let U := UnitCoordSpace S
  have : SecondCountableTopology U := inferInstance
  have : OpensMeasurableSpace (U × ℝ≥0) := inferInstance
  have : OpensMeasurableSpace (U × U × ℝ≥0) := inferInstance
  unfold UnitCoordControlledTupleSpace; infer_instance

noncomputable instance instMeasurableSpaceUnitCoordControlledTupleSpace :
    MeasurableSpace (UnitCoordControlledTupleSpace S) := borel (UnitCoordControlledTupleSpace S)

instance instBorelSpaceUnitCoordControlledTupleSpace :
    BorelSpace (UnitCoordControlledTupleSpace S) := ⟨rfl⟩

instance instOpensMeasurableSpaceUnitCoordControlledTupleSpace :
    OpensMeasurableSpace (UnitCoordControlledTupleSpace S) := BorelSpace.opensMeasurable

end UnitCoordTupleInstances

/-- Pushforward of a `LocallyFiniteMeasure` along a homeomorphism between Borel spaces. -/
noncomputable def locallyFiniteMeasureMapHomeomorph {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] (e : X ≃ₜ Y)
    (μ : LocallyFiniteMeasure X) : LocallyFiniteMeasure Y :=
  ⟨(μ : Measure X).map e, ⟨fun y ↦ by
    obtain ⟨U, hyU, hU_open, hU_lt⟩ := (μ : Measure X).exists_isOpen_measure_lt_top (e.symm y)
    refine ⟨e.symm ⁻¹' U, (hU_open.preimage e.symm.continuous).mem_nhds hyU, ?_⟩
    rw [Measure.map_apply e.continuous.measurable
      (hU_open.preimage e.symm.continuous).measurableSet,
      show e ⁻¹' (e.symm ⁻¹' U) = U by ext x; simp]
    exact hU_lt⟩⟩

theorem continuous_locallyFiniteMeasureMapHomeomorph {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] (e : X ≃ₜ Y) :
    Continuous (locallyFiniteMeasureMapHomeomorph e) := by
  rw [continuous_iff_continuousAt]; intro μ₀
  refine LocallyFiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f ↦ ?_
  let fX : C_c(X, ℝ) := f.comp e.toCocompactMap
  have heq : ∀ ν : LocallyFiniteMeasure X,
      (∫ y, f y ∂(locallyFiniteMeasureMapHomeomorph e ν : Measure Y)) =
        ∫ x, fX x ∂(ν : Measure X) := fun ν ↦
    integral_map e.continuous.aemeasurable (map_continuous f).aestronglyMeasurable
  simp_rw [heq]; exact (LocallyFiniteMeasure.continuous_integral fX).continuousAt

/-- Homeomorphism on `LocallyFiniteMeasure` induced by a homeomorphism of base Borel spaces. -/
noncomputable def locallyFiniteMeasureHomeomorph {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] (e : X ≃ₜ Y) :
    LocallyFiniteMeasure X ≃ₜ LocallyFiniteMeasure Y where
  toFun := locallyFiniteMeasureMapHomeomorph e
  invFun := locallyFiniteMeasureMapHomeomorph e.symm
  left_inv μ := LocallyFiniteMeasure.ext fun B _ ↦ by
    change (((μ : Measure X).map e).map e.symm) B = (μ : Measure X) B
    rw [Measure.map_map e.symm.continuous.measurable e.continuous.measurable]; simp
  right_inv ν := LocallyFiniteMeasure.ext fun B _ ↦ by
    change (((ν : Measure Y).map e.symm).map e) B = (ν : Measure Y) B
    rw [Measure.map_map e.continuous.measurable e.symm.continuous.measurable]; simp
  continuous_toFun := continuous_locallyFiniteMeasureMapHomeomorph e
  continuous_invFun := continuous_locallyFiniteMeasureMapHomeomorph e.symm

/-- Homeomorphism on `ProbabilityMeasure` induced by a homeomorphism of base Borel spaces. -/
noncomputable def probabilityMeasureHomeomorphOfBase {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] (e : X ≃ₜ Y) :
    ProbabilityMeasure X ≃ₜ ProbabilityMeasure Y where
  toFun μ := ⟨(μ : Measure X).map e,
    (Measure.isProbabilityMeasure_map_iff e.continuous.aemeasurable).mpr inferInstance⟩
  invFun ν := ⟨(ν : Measure Y).map e.symm,
    (Measure.isProbabilityMeasure_map_iff e.symm.continuous.aemeasurable).mpr inferInstance⟩
  left_inv μ := ProbabilityMeasure.toMeasure_injective (by
    change (((μ : Measure X).map e).map e.symm) = (μ : Measure X)
    rw [Measure.map_map e.symm.continuous.measurable e.continuous.measurable]; simp)
  right_inv ν := ProbabilityMeasure.toMeasure_injective (by
    change (((ν : Measure Y).map e.symm).map e) = (ν : Measure Y)
    rw [Measure.map_map e.continuous.measurable e.symm.continuous.measurable]; simp)
  continuous_toFun := ProbabilityMeasure.continuous_map e.continuous
  continuous_invFun := ProbabilityMeasure.continuous_map e.symm.continuous

/-- Canonical homeomorphism between `ControlledTupleSpace S` and `UnitCoordControlledTupleSpace S`
induced by `unitCoordHomeomorph S : S ≃ₜ UnitCoordSpace S`. -/
noncomputable def controlledTupleUnitCoordHomeomorph (S : Type*) [Fintype S] [TopologicalSpace S]
    [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S] :
    ControlledTupleSpace S ≃ₜ UnitCoordControlledTupleSpace S := by
  let U := UnitCoordSpace S
  have : SecondCountableTopology U := inferInstance
  have : BorelSpace (U × ℝ≥0) := inferInstance; have : BorelSpace (U × U × ℝ≥0) := inferInstance
  have : OpensMeasurableSpace (U × ℝ≥0) := inferInstance
  have : OpensMeasurableSpace (U × U × ℝ≥0) := inferInstance
  let e1 : S × ℝ≥0 ≃ₜ U × ℝ≥0 := (unitCoordHomeomorph S).prodCongr (Homeomorph.refl ℝ≥0)
  let e2 : S × S × ℝ≥0 ≃ₜ U × U × ℝ≥0 :=
    (unitCoordHomeomorph S).prodCongr ((unitCoordHomeomorph S).prodCongr (Homeomorph.refl ℝ≥0))
  unfold ControlledTupleSpace UnitCoordControlledTupleSpace
  exact (Homeomorph.refl _).prodCongr <| (Homeomorph.refl _).prodCongr <|
    (locallyFiniteMeasureHomeomorph e1).prodCongr <|
      (probabilityMeasureHomeomorphOfBase e1).prodCongr <|
        (probabilityMeasureHomeomorphOfBase e2).prodCongr (probabilityMeasureHomeomorphOfBase e2)

instance instT2SpaceUnitCoordControlledTupleSpace {S : Type*} [Fintype S] [TopologicalSpace S]
    [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S] :
    T2Space (UnitCoordControlledTupleSpace S) :=
  (controlledTupleUnitCoordHomeomorph S).symm.isEmbedding.t2Space

/-- Pushforward of a probability measure on `ControlledTupleSpace S` to
`UnitCoordControlledTupleSpace S`. -/
noncomputable def mapUnitCoordLaw {S : Type*} [Fintype S] [TopologicalSpace S]
    [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S]
    (Q : ProbabilityMeasure (ControlledTupleSpace S)) :
    ProbabilityMeasure (UnitCoordControlledTupleSpace S) :=
  ⟨(Q : Measure (ControlledTupleSpace S)).map (controlledTupleUnitCoordHomeomorph S),
    (Measure.isProbabilityMeasure_map_iff
      (controlledTupleUnitCoordHomeomorph S).continuous.aemeasurable).mpr inferInstance⟩

section ControlledTupleDefs

variable {S : Type*} [Fintype S] [TopologicalSpace S] [DiscreteTopology S]
  [MeasurableSpace S] [BorelSpace S]

/-- Controlled 6-tuple $(\check{\mathbf{L}}^n, \check{\boldsymbol{\mathcal{T}}}^n, \check\Lambda^n,
\gamma^n, \beta^n, \theta^n)(\omega) \in \text{ControlledTupleSpace } S$. -/
noncomputable def controlledTuple (G : ProbabilityMeasure S → Matrix S S ℝ)
    (hG : ∀ m, IsStochasticMatrix (G m)) {Ω' : Type*} (Xbar : ℕ → Ω' → S)
    (mubar : ℕ → Ω' → ProbabilityMeasure S) {n : ℕ} (hn : 1 ≤ n) (ω : Ω') :
    ControlledTupleSpace S :=
  (controlledRevL Xbar n ω, controlledRevT Xbar n ω, controlledRevLambda Xbar n ω,
   controlledGamma Xbar hn ω, controlledBeta Xbar mubar hn ω, controlledTheta G hG Xbar hn ω)

section ControlledTupleSimp
variable (G : ProbabilityMeasure S → Matrix S S ℝ) (hG : ∀ m, IsStochasticMatrix (G m))
  {Ω' : Type*} (Xbar : ℕ → Ω' → S) (mubar : ℕ → Ω' → ProbabilityMeasure S) {n : ℕ} (hn : 1 ≤ n)
  (ω : Ω')
@[simp] theorem tupleL_controlledTuple :
    tupleL (controlledTuple G hG Xbar mubar hn ω) = controlledRevL Xbar n ω := rfl
@[simp] theorem tupleT_controlledTuple :
    tupleT (controlledTuple G hG Xbar mubar hn ω) = controlledRevT Xbar n ω := rfl
@[simp] theorem tupleLambda_controlledTuple :
    tupleLambda (controlledTuple G hG Xbar mubar hn ω) = controlledRevLambda Xbar n ω := rfl
@[simp] theorem tupleGamma_controlledTuple :
    tupleGamma (controlledTuple G hG Xbar mubar hn ω) = controlledGamma Xbar hn ω := rfl
@[simp] theorem tupleBeta_controlledTuple :
    tupleBeta (controlledTuple G hG Xbar mubar hn ω) = controlledBeta Xbar mubar hn ω := rfl
@[simp] theorem tupleTheta_controlledTuple :
    tupleTheta (controlledTuple G hG Xbar mubar hn ω) = controlledTheta G hG Xbar hn ω := rfl
end ControlledTupleSimp

theorem measurable_controlledTuple (G : ProbabilityMeasure S → Matrix S S ℝ)
    (hG : ∀ m, IsStochasticMatrix (G m)) {Ω' : Type*} [MeasurableSpace Ω']
    {Xbar : ℕ → Ω' → S} (hX : ∀ k, Measurable (Xbar k))
    {mubar : ℕ → Ω' → ProbabilityMeasure S} (hmu : ∀ k, Measurable (mubar k)) {n : ℕ} (hn : 1 ≤ n) :
    Measurable (controlledTuple G hG Xbar mubar hn) :=
  (measurable_controlledRevL hX n).prodMk <| (measurable_controlledRevT hX n).prodMk <|
    (measurable_controlledRevLambda hX n).prodMk <| (measurable_controlledGamma hX hn).prodMk <|
      (measurable_controlledBeta hX hmu hn).prodMk (measurable_controlledTheta G hG hX hn)

/-- Joint probability law of `controlledTuple` on `ControlledTupleSpace S`. -/
noncomputable def controlledTupleLaw (G : ProbabilityMeasure S → Matrix S S ℝ)
    (hG : ∀ m, IsStochasticMatrix (G m)) {Ω' : Type*} [MeasurableSpace Ω']
    (P' : Measure Ω') [IsProbabilityMeasure P'] {Xbar : ℕ → Ω' → S} (hX : ∀ k, Measurable (Xbar k))
    {mubar : ℕ → Ω' → ProbabilityMeasure S} (hmu : ∀ k, Measurable (mubar k))
    {n : ℕ} (hn : 1 ≤ n) : ProbabilityMeasure (ControlledTupleSpace S) :=
  ⟨P'.map (controlledTuple G hG Xbar mubar hn),
    (Measure.isProbabilityMeasure_map_iff
      (measurable_controlledTuple G hG hX hmu hn).aemeasurable).mpr inferInstance⟩

/-- Under an $A_+$-admissible adapted control at horizon $n$, the off-$A_+$ mass of
$\check{\boldsymbol{\mathcal{T}}}^n(t)$ is uniformly bounded by $(n + 1)^{-1}$ for all $t \ge 0$
almost surely. -/
theorem ae_probMass_controlledRevT_off_posSupport_le {Ω' : Type*} [MeasurableSpace Ω']
    {A : Matrix S S ℝ} {x₀ : S} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Xbar : ℕ → Ω' → S} {mubar : ℕ → Ω' → ProbabilityMeasure S}
    (hchain : IsAdaptedControlledChain x₀ P' Xbar mubar) {n : ℕ}
    (hadm : IsSupportAdmissibleControl A P' Xbar mubar n) :
    ∀ᵐ ω ∂P', ∀ (t : ℝ≥0), ∀ p ∉ posSupport A,
      probMass (controlledRevT Xbar n ω t) p ≤ ((n + 1 : ℕ) : ℝ)⁻¹ := by
  filter_upwards [hchain.ae_pairEmpiricalMeasure_off_posSupport hadm] with ω ⟨hzero, hlast⟩ t p hp
  have hj_le : ∀ j ≤ n, probMass (pairEmpiricalMeasure (fun i ↦ Xbar i ω) j) p ≤
      ((n + 1 : ℕ) : ℝ)⁻¹ := fun j hj ↦ by
    rcases lt_or_eq_of_le hj with hlt | rfl
    · rw [hzero j hlt p hp]; positivity
    · exact hlast p hp
  rcases eq_or_lt_of_le (NNReal.coe_nonneg t) with ht0 | ht_pos
  · obtain rfl : t = 0 := NNReal.eq ht0.symm; rw [controlledRevT_zero]; exact hj_le n le_rfl
  · change probMass (probHarmonicTimeRev
      (fun k ↦ pairEmpiricalMeasure (fun i ↦ Xbar i ω) k) n (t : ℝ)) p ≤ _
    rw [probHarmonicTimeRev_of_nonneg _ _ ht_pos.le]
    by_cases hs : harmonicTime n - (t : ℝ) ≤ 0
    · rw [probHarmonicInterp_of_nonpos _ hs]
      exact hj_le 0 (Nat.zero_le n)
    · push Not at hs
      set s := harmonicTime n - (t : ℝ)
      set k := stepIndex s
      have hkn : k + 1 ≤ n := Nat.succ_le_of_lt (by
        by_contra! hnk
        linarith [harmonicTime_stepIndex_le hs.le, harmonicTime_mono hnk])
      have hκ0 : 0 ≤ ((k : ℝ) + 2) * (s - leftGridTime s) :=
        mul_nonneg (by positivity) (sub_leftGridTime_nonneg hs.le)
      have hκ1 : ((k : ℝ) + 2) * (s - leftGridTime s) ≤ 1 := by
        have hpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        exact (mul_le_mul_of_nonneg_left (sub_leftGridTime_lt s).le hpos.le).trans_eq
          (mul_inv_cancel₀ hpos.ne')
      set κ := ((k : ℝ) + 2) * (s - leftGridTime s)
      rw [← probVec_apply, probVec_probHarmonicInterp, harmonicInterp_of_nonneg _ hs.le]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, probVec_apply]
      have hconv : probMass (pairEmpiricalMeasure (fun i ↦ Xbar i ω) k) p +
          ((k : ℝ) + 2) * ((s - leftGridTime s) *
            (probMass (pairEmpiricalMeasure (fun i ↦ Xbar i ω) (k + 1)) p -
              probMass (pairEmpiricalMeasure (fun i ↦ Xbar i ω) k) p)) =
          κ * probMass (pairEmpiricalMeasure (fun i ↦ Xbar i ω) (k + 1)) p +
            (1 - κ) * probMass (pairEmpiricalMeasure (fun i ↦ Xbar i ω) k) p := by
        dsimp [κ]; ring
      rw [hconv]
      calc κ * probMass (pairEmpiricalMeasure (fun i ↦ Xbar i ω) (k + 1)) p +
            (1 - κ) * probMass (pairEmpiricalMeasure (fun i ↦ Xbar i ω) k) p
          ≤ κ * ((n + 1 : ℕ) : ℝ)⁻¹ + (1 - κ) * ((n + 1 : ℕ) : ℝ)⁻¹ :=
            add_le_add (mul_le_mul_of_nonneg_left (hj_le (k + 1) hkn) hκ0)
              (mul_le_mul_of_nonneg_left (hj_le k (Nat.le_of_succ_le hkn)) (sub_nonneg.mpr hκ1))
        _ = ((n + 1 : ℕ) : ℝ)⁻¹ := by ring

theorem harmonicDiscountDensity_apply (n : ℕ) (s : ℝ≥0) :
    harmonicDiscountDensity n s =
      if (s : ℝ) < harmonicTime n then (n : ℝ)⁻¹ * stepWeight (harmonicTime n - (s : ℝ)) else 0 :=
  rfl

omit [Fintype S] in
/-- Off-$A_+$ support vanishing `\eqref{eq:389a}` for $\beta^n$: under an $A_+$-admissible control
at horizon $n \ge 1$, $\beta^n(\{x\} \times \{y\} \times \mathbb{R}_{\ge 0}) = 0$ almost surely
whenever $(x, y) \notin A_+$. -/
theorem ae_controlledBeta_off_posSupport {Ω' : Type*} [MeasurableSpace Ω']
    {A : Matrix S S ℝ} {P' : Measure Ω'} {Xbar : ℕ → Ω' → S}
    {mubar : ℕ → Ω' → ProbabilityMeasure S} {n : ℕ} (hn : 1 ≤ n)
    (hadm : IsSupportAdmissibleControl A P' Xbar mubar n) :
    ∀ᵐ ω ∂P', ∀ p ∉ posSupport A,
      (controlledBeta Xbar mubar hn ω : Measure (S × S × ℝ≥0))
        ({p.1} ×ˢ ({p.2} ×ˢ univ)) = 0 := by
  have hall : ∀ᵐ ω ∂P', ∀ k ∈ Finset.range n, ∀ y : S,
      (Xbar k ω, y) ∉ posSupport A → probMass (mubar (k + 1) ω) y = 0 := by
    rw [eventually_all_finset]
    intro k hk
    exact hadm k (Finset.mem_range.mp hk)
  have hzero_null : nnrealLebesgue ({0} : Set ℝ≥0) = 0 := measure_singleton 0
  filter_upwards [hall] with ω hω p hp
  rw [controlledBeta_apply_singleton_prod Xbar mubar hn ω p.1 p.2 MeasurableSet.univ,
    Measure.restrict_univ]
  refine (lintegral_eq_zero_iff ?_).mpr ?_
  · have hm_idx : Measurable (fun u : ℝ≥0 ↦ stepIndex (harmonicTime n - (u : ℝ))) :=
      measurable_stepIndex.comp (measurable_const.sub measurable_coe_nnreal_real)
    exact (((measurable_harmonicDiscountDensity n).mul
      ((Measurable.of_discrete (f := fun k ↦ probMass (mubar (k + 1) ω) p.2)).comp
        hm_idx)).ennreal_ofReal).indicator
      (((Measurable.of_discrete (f := fun k ↦ Xbar k ω)).comp hm_idx)
        (measurableSet_singleton p.1))
  · filter_upwards [compl_mem_ae_iff.mpr hzero_null] with s hs_ne0
    have hs_pos : (0 : ℝ) < (s : ℝ) :=
      lt_of_le_of_ne (NNReal.coe_nonneg s) (fun h ↦ hs_ne0 (NNReal.eq h.symm))
    by_cases hlt : (s : ℝ) < harmonicTime n
    · by_cases hx : Xbar (stepIndex (harmonicTime n - (s : ℝ))) ω = p.1
      · have hkn : stepIndex (harmonicTime n - (s : ℝ)) < n := by
          by_contra! hnk
          linarith [harmonicTime_stepIndex_le (sub_nonneg.mpr hlt.le), harmonicTime_mono hnk]
        have hnot : (Xbar (stepIndex (harmonicTime n - (s : ℝ))) ω, p.2) ∉ posSupport A := by
          rwa [hx]
        have hpm0 := hω _ (Finset.mem_range.mpr hkn) p.2 hnot
        simp [hx, hpm0]
      · simp [hx]
    · exact Set.indicator_apply_eq_zero.mpr fun _ ↦ by
        rw [harmonicDiscountDensity_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hlt, zero_mul,
          ENNReal.ofReal_zero]

end ControlledTupleDefs
end ControlledTupleAndSupport

/-! ### 2. Lemma 4.3: Tightness and Relative Compactness -/

section Tightness

/-- Compact subset of $C(\mathbb{R}_{\ge 0}, \mathcal{P}(Y))$ consisting of paths that are
$2$-Lipschitz in the $\ell^1$ distance. -/
def compactL1LipschitzPaths (Y : Type*) [Fintype Y] [TopologicalSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] : Set C(ℝ≥0, ProbabilityMeasure Y) :=
  {f | ∀ s t : ℝ≥0, l1Dist (f t) (f s) ≤ 2 * |(t : ℝ) - (s : ℝ)|}

theorem isCompact_compactL1LipschitzPaths (Y : Type*) [Fintype Y] [TopologicalSpace Y]
    [DiscreteTopology Y] [MeasurableSpace Y] [BorelSpace Y] :
    IsCompact (compactL1LipschitzPaths Y) := by
  let Kvec : Set C(ℝ≥0, Y → ℝ) :=
    {g | (∀ t y, g t y ∈ Icc (0 : ℝ) 1) ∧ ∀ s t : ℝ≥0, l1Norm (g t - g s) ≤ 2 * |(t : ℝ) - (s : ℝ)|}
  have hKvec_compact : IsCompact Kvec := by
    refine ArzelaAscoli.isCompact_of_equicontinuous Kvec ?_ ?_
    · let Kpi : Set (ℝ≥0 → Y → ℝ) :=
        {f | (∀ t y, f t y ∈ Icc (0 : ℝ) 1) ∧
          ∀ s t : ℝ≥0, l1Norm (f t - f s) ≤ 2 * |(t : ℝ) - (s : ℝ)|}
      have himg : ContinuousMap.toFun '' Kvec = Kpi := by
        ext f; refine ⟨by rintro ⟨g, hg, rfl⟩; exact hg, fun ⟨hbnd, hlip⟩ ↦ ?_⟩
        have hf_cont : Continuous f := continuous_pi fun y ↦
          Metric.continuous_iff.mpr fun t₀ ε hε ↦ ⟨ε / 2, half_pos hε, fun t ht ↦ by
            rw [NNReal.dist_eq] at ht; rw [Real.dist_eq]
            calc |f t y - f t₀ y| ≤ l1Norm (f t - f t₀) := abs_apply_le_l1Norm (f t - f t₀) y
              _ ≤ 2 * |(t : ℝ) - (t₀ : ℝ)| := hlip t₀ t
              _ < 2 * (ε / 2) := mul_lt_mul_of_pos_left ht two_pos
              _ = ε := by ring⟩
        exact ⟨⟨f, hf_cont⟩, ⟨hbnd, hlip⟩, rfl⟩
      rw [himg]
      have hBox : IsCompact (univ.pi fun _ : ℝ≥0 ↦ univ.pi fun _ : Y ↦ Icc (0 : ℝ) 1) :=
        isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
      have heval : ∀ t : ℝ≥0, Continuous (fun f : ℝ≥0 → Y → ℝ ↦ f t) := continuous_apply
      have hc_l1 : Continuous (fun v : Y → ℝ ↦ l1Norm v) := by simp_rw [l1Norm_def]; fun_prop
      have hc1 : IsClosed {f : ℝ≥0 → Y → ℝ | ∀ t y, f t y ∈ Icc (0 : ℝ) 1} := by
        rw [show {f : ℝ≥0 → Y → ℝ | ∀ t y, f t y ∈ Icc (0 : ℝ) 1} =
          ⋂ (t : ℝ≥0) (y : Y), (fun f : ℝ≥0 → Y → ℝ ↦ f t y) ⁻¹' Icc 0 1 by ext; simp]
        exact isClosed_iInter fun t ↦ isClosed_iInter fun y ↦
          isClosed_Icc.preimage ((continuous_apply y).comp (heval t))
      have hc2 : IsClosed {f : ℝ≥0 → Y → ℝ |
          ∀ s t : ℝ≥0, l1Norm (f t - f s) ≤ 2 * |(t : ℝ) - (s : ℝ)|} := by
        rw [show {f : ℝ≥0 → Y → ℝ | ∀ s t : ℝ≥0, l1Norm (f t - f s) ≤ 2 * |(t : ℝ) - (s : ℝ)|} =
          ⋂ (s : ℝ≥0) (t : ℝ≥0),
            {f : ℝ≥0 → Y → ℝ | l1Norm (f t - f s) ≤ 2 * |(t : ℝ) - (s : ℝ)|} by ext; simp]
        exact isClosed_iInter fun s ↦ isClosed_iInter fun t ↦
          isClosed_le (hc_l1.comp ((heval t).sub (heval s))) continuous_const
      exact IsCompact.of_isClosed_subset hBox (hc1.inter hc2) fun f hf t _ y _ ↦ hf.1 t y
    · intro t₀; rw [Metric.equicontinuousAt_iff]; intro ε hε
      refine ⟨ε / 2, half_pos hε, fun t ht ⟨g, hg⟩ ↦ ?_⟩
      change dist (g t₀) (g t) < ε; rw [dist_eq_norm]
      have hd : |(t₀ : ℝ) - (t : ℝ)| < ε / 2 := by rwa [NNReal.dist_eq, abs_sub_comm] at ht
      calc ‖g t₀ - g t‖ ≤ l1Norm (g t₀ - g t) := norm_le_l1Norm _
        _ ≤ 2 * |(t₀ : ℝ) - (t : ℝ)| := hg.2 t t₀
        _ < 2 * (ε / 2) := mul_lt_mul_of_pos_left hd two_pos
        _ = ε := by ring
  have hemb := isClosedEmbedding_probVecContinuousMap Y
  have himg_eq : probVecContinuousMap Y '' compactL1LipschitzPaths Y =
      Kvec ∩ Set.range (probVecContinuousMap Y) := by
    ext g; refine ⟨?_, ?_⟩
    · rintro ⟨f, hf, rfl⟩
      exact ⟨⟨fun t y ↦ ⟨probMass_nonneg (f t) y, probMass_le_one (f t) y⟩, hf⟩, f, rfl⟩
    · rintro ⟨hg, f, rfl⟩; exact ⟨f, hg.2, rfl⟩
  rw [hemb.isInducing.isCompact_iff, himg_eq]
  exact hKvec_compact.inter_right hemb.isClosed_range

/-- Canonical compact exhaustion $K_m = S \times [0, m]$ of $S \times \mathbb{R}_{\ge 0}$. -/
def stateTimeCompactExhaustion (S : Type*) [Finite S] [TopologicalSpace S] :
    CompactExhaustion (S × ℝ≥0) where
  toFun m := univ ×ˢ Icc 0 (m : ℝ≥0)
  isCompact' _ := isCompact_univ.prod isCompact_Icc
  subset_interior_succ' m := by
    have hsub : (univ : Set S) ×ˢ Icc (0 : ℝ≥0) m ⊆ univ ×ˢ Iio (↑(m + 1) : ℝ≥0) :=
      fun ⟨_, _⟩ ⟨_, _, h2⟩ ↦ ⟨trivial, lt_of_le_of_lt h2 (Nat.cast_lt.mpr (Nat.lt_succ_self m))⟩
    exact hsub.trans (interior_maximal (fun ⟨_, _⟩ ⟨_, h2⟩ ↦ ⟨trivial, bot_le, h2.le⟩)
      (isOpen_univ.prod isOpen_Iio))
  iUnion_eq' := by
    ext ⟨_, t⟩; simp only [mem_iUnion, mem_prod, mem_univ, mem_Icc, true_and, iff_true]
    exact ⟨⌈(t : ℝ)⌉₊, bot_le, NNReal.coe_le_coe.mp (Nat.le_ceil (t : ℝ))⟩

/-- Compact subset of `LocallyFiniteMeasure (S × ℝ≥0)` bounding every compact box $S \times [0, m]$
by $m$. -/
noncomputable def compactBoundedLambda (S : Type*) [Finite S] [TopologicalSpace S]
    [MeasurableSpace S] : Set (LocallyFiniteMeasure (S × ℝ≥0)) :=
  closure {μ : LocallyFiniteMeasure (S × ℝ≥0) |
    ∀ m : ℕ, (μ : Measure (S × ℝ≥0)) (stateTimeCompactExhaustion S m) ≤ (m : ℝ≥0)}

theorem isCompact_compactBoundedLambda (S : Type*) [Finite S] [TopologicalSpace S]
    [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S] :
    IsCompact (compactBoundedLambda S) :=
  LocallyFiniteMeasure.isCompact_closure_setOf_forall_measure_le
    (stateTimeCompactExhaustion S) (fun m ↦ (m : ℝ≥0))

theorem controlledRevLambda_mem_compactBoundedLambda {S : Type*} [Finite S] [TopologicalSpace S]
    [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S] {Ω' : Type*}
    (Xbar : ℕ → Ω' → S) (n : ℕ) (ω : Ω') :
    controlledRevLambda Xbar n ω ∈ compactBoundedLambda S := by
  refine subset_closure fun m ↦ ?_
  have hbox : stateTimeCompactExhaustion S m = univ ×ˢ Iic (m : ℝ≥0) := by
    change univ ×ˢ Icc (0 : ℝ≥0) (m : ℝ≥0) = univ ×ˢ Iic (m : ℝ≥0); ext ⟨x, t⟩; simp
  change controlledRevLambdaMeasure Xbar n ω (stateTimeCompactExhaustion S m) ≤ ((m : ℝ≥0) : ℝ≥0∞)
  rw [hbox]; exact (controlledRevLambdaMeasure_univ_prod_Iic Xbar n ω (m : ℝ≥0)).trans_eq (by simp)

/-- Tightness of the deterministic discounted time marginals $\{w_n(s)\,ds : n \ge 1\}$. -/
theorem isTightMeasureSet_harmonicDiscountProb :
    IsTightMeasureSet {μ : Measure ℝ≥0 | ∃ (n : ℕ) (hn : 1 ≤ n),
      μ = (harmonicDiscountProb hn : Measure ℝ≥0)} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]; intro ε hε
  by_cases htop : ε = ∞
  · subst htop; exact ⟨∅, isCompact_empty, fun _ _ ↦ le_top⟩
  · have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
    let δ : ℝ := min (ε.toReal / 2) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε_pos) (by positivity)
    have hδ_le_one : δ ≤ 1 := (min_le_right _ _).trans (by norm_num)
    obtain ⟨t, ht_pos, n₀, _, htail⟩ := exists_tail_stepWeight_integral_ge hδ_pos
    let T : ℝ≥0 := max (Real.toNNReal t) (Real.toNNReal (harmonicTime n₀))
    refine ⟨Icc 0 T, isCompact_Icc, ?_⟩
    rintro _ ⟨n, hn, rfl⟩
    rcases lt_or_ge n n₀ with hlt | hge
    · have hzero : (harmonicDiscountProb hn : Measure ℝ≥0) (Icc 0 T)ᶜ = 0 := by
        rw [harmonicDiscountProb_apply hn isClosed_Icc.measurableSet.compl,
          setLIntegral_eq_zero_iff isClosed_Icc.measurableSet.compl
            (measurable_harmonicDiscountDensity n).ennreal_ofReal]
        refine Filter.Eventually.of_forall fun s hs ↦ ?_
        have hTs : T < s := not_le.mp fun hle ↦ hs ⟨bot_le, hle⟩
        have htn_le : harmonicTime n ≤ (T : ℝ) := (harmonicTime_mono hlt.le).trans
          ((Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.mpr (le_max_right _ _)))
        have hnot : ¬ (s : ℝ) < harmonicTime n :=
          not_lt.mpr (htn_le.trans (NNReal.coe_le_coe.mpr hTs.le))
        rw [harmonicDiscountDensity_apply]; simp [hnot]
      rw [hzero]; exact bot_le
    · have hm_ge : ENNReal.ofReal (1 - δ) ≤ (harmonicDiscountProb hn : Measure ℝ≥0) (Icc 0 T) := by
        set b : ℝ := min (harmonicTime n) t
        have hb0 : 0 ≤ b := le_min (harmonicTime_nonneg n) ht_pos.le
        refine le_trans ?_ (measure_mono (Icc_subset_Icc_right
          ((Real.toNNReal_mono (min_le_right (harmonicTime n) t)).trans (le_max_left _ _))))
        rw [harmonicDiscountProb_apply hn measurableSet_Icc,
          ← lintegral_indicator measurableSet_Icc, lintegral_nnrealLebesgue]
        have hant : Antitone (fun u : ℝ ↦ stepWeight (harmonicTime n - u)) :=
          fun _ _ hu ↦ stepWeight_mono (by linarith)
        have hi : IntervalIntegrable (fun u : ℝ ↦ stepWeight (harmonicTime n - u)) volume 0 b :=
          hant.intervalIntegrable
        have hint : IntegrableOn (fun u : ℝ ↦ (n : ℝ)⁻¹ * stepWeight (harmonicTime n - u))
            (Ioc 0 b) := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb0).mp hi).const_mul _
        have hval : (n : ℝ)⁻¹ * ∫ s in (0 : ℝ)..b, stepWeight (harmonicTime n - s) =
            ∫ u in Ioc 0 b, (n : ℝ)⁻¹ * stepWeight (harmonicTime n - u) := by
          rw [intervalIntegral.integral_of_le hb0, ← integral_const_mul]
        have h1 := ENNReal.ofReal_le_ofReal (htail n hge)
        rw [hval, ofReal_integral_eq_lintegral_ofReal hint
          (Filter.Eventually.of_forall fun _ ↦ mul_nonneg (by positivity) (stepWeight_pos _).le),
          setLIntegral_congr Ioo_ae_eq_Ioc.symm,
          ← Measure.restrict_restrict_of_subset (Ioo_subset_Ico_self.trans Ico_subset_Ici_self),
          ← lintegral_indicator measurableSet_Ioo] at h1
        refine h1.trans (setLIntegral_mono' measurableSet_Ici fun u _ ↦ ?_)
        by_cases hu : u ∈ Ioo (0 : ℝ) b
        · have hub : u < harmonicTime n := lt_of_lt_of_le hu.2 (min_le_left _ _)
          have hcoe : (Real.toNNReal u : ℝ) = u := Real.coe_toNNReal u hu.1.le
          have hmem : Real.toNNReal u ∈ Icc (0 : ℝ≥0) (Real.toNNReal b) :=
            ⟨bot_le, Real.toNNReal_mono hu.2.le⟩
          rw [indicator_of_mem hu, indicator_of_mem hmem, harmonicDiscountDensity_apply]
          simp [hcoe, hub]
        · simp [hu]
      have htot : (harmonicDiscountProb hn : Measure ℝ≥0) (Icc 0 T) +
          (harmonicDiscountProb hn : Measure ℝ≥0) (Icc 0 T)ᶜ = 1 := by
        rw [measure_add_measure_compl measurableSet_Icc, measure_univ]
      have hsum_le : ENNReal.ofReal (1 - δ) +
          (harmonicDiscountProb hn : Measure ℝ≥0) (Icc 0 T)ᶜ ≤
          ENNReal.ofReal (1 - δ) + ENNReal.ofReal δ := by
        calc ENNReal.ofReal (1 - δ) + (harmonicDiscountProb hn : Measure ℝ≥0) (Icc 0 T)ᶜ
            ≤ (harmonicDiscountProb hn : Measure ℝ≥0) (Icc 0 T) +
                (harmonicDiscountProb hn : Measure ℝ≥0) (Icc 0 T)ᶜ := by gcongr
          _ = 1 := htot
          _ = ENNReal.ofReal ((1 - δ) + δ) := by ring_nf; simp
          _ = ENNReal.ofReal (1 - δ) + ENNReal.ofReal δ :=
              ENNReal.ofReal_add (sub_nonneg.mpr hδ_le_one) hδ_pos.le
      calc (harmonicDiscountProb hn : Measure ℝ≥0) (Icc 0 T)ᶜ
          ≤ ENNReal.ofReal δ := (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp hsum_le
        _ ≤ ENNReal.ofReal ε.toReal :=
            ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans (half_le_self hε_pos.le))
        _ = ε := ENNReal.ofReal_toReal htop

/-- Compact subset of `ProbabilityMeasure (Y × ℝ≥0)` whose time marginal belongs to the closure of
$\{w_n(s)\,ds : n \ge 1\}$. -/
noncomputable def compactDiscountedProduct (Y : Type*) [TopologicalSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] : Set (ProbabilityMeasure (Y × ℝ≥0)) :=
  closure {γ : ProbabilityMeasure (Y × ℝ≥0) | ∃ (n : ℕ) (hn : 1 ≤ n),
    (γ : Measure (Y × ℝ≥0)).map Prod.snd = (harmonicDiscountProb hn : Measure ℝ≥0)}

theorem isCompact_compactDiscountedProduct (Y : Type*) [Finite Y] [TopologicalSpace Y]
    [DiscreteTopology Y] [MeasurableSpace Y] [BorelSpace Y] :
    IsCompact (compactDiscountedProduct Y) := by
  refine isCompact_closure_of_isTightMeasureSet ?_
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]; intro ε hε
  obtain ⟨K, hK_comp, hK_tight⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    isTightMeasureSet_harmonicDiscountProb ε hε
  refine ⟨univ ×ˢ K, isCompact_univ.prod hK_comp, ?_⟩
  rintro _ ⟨γ, ⟨n, hn, hmap⟩, rfl⟩
  rw [show ((univ : Set Y) ×ˢ K)ᶜ = Prod.snd ⁻¹' Kᶜ by ext ⟨_, _⟩; simp,
    ← Measure.map_apply measurable_snd hK_comp.isClosed.measurableSet.compl, hmap]
  exact hK_tight _ ⟨n, hn, rfl⟩

/-- Compact subset of `ProbabilityMeasure (S × S × ℝ≥0)` whose time marginal belongs to the closure
of $\{w_n(s)\,ds : n \ge 1\}$. -/
noncomputable def compactDiscountedPairTime (S : Type*) [Finite S] [TopologicalSpace S]
    [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S] :
    Set (ProbabilityMeasure (S × S × ℝ≥0)) :=
  closure {β : ProbabilityMeasure (S × S × ℝ≥0) | ∃ (n : ℕ) (hn : 1 ≤ n),
    (β : Measure (S × S × ℝ≥0)).map (fun q ↦ q.2.2) = (harmonicDiscountProb hn : Measure ℝ≥0)}

theorem isCompact_compactDiscountedPairTime (S : Type*) [Finite S] [TopologicalSpace S]
    [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S] :
    IsCompact (compactDiscountedPairTime S) := by
  refine isCompact_closure_of_isTightMeasureSet ?_
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]; intro ε hε
  obtain ⟨K, hK_comp, hK_tight⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    isTightMeasureSet_harmonicDiscountProb ε hε
  refine ⟨univ ×ˢ (univ ×ˢ K), isCompact_univ.prod (isCompact_univ.prod hK_comp), ?_⟩
  rintro _ ⟨β, ⟨n, hn, hmap⟩, rfl⟩
  have hm3 : Measurable (fun q : S × S × ℝ≥0 ↦ q.2.2) := measurable_snd.comp measurable_snd
  rw [show ((univ : Set S) ×ˢ ((univ : Set S) ×ˢ K))ᶜ = (fun q : S × S × ℝ≥0 ↦ q.2.2) ⁻¹' Kᶜ by
      ext ⟨_, _, _⟩; simp,
    ← Measure.map_apply hm3 hK_comp.isClosed.measurableSet.compl, hmap]
  exact hK_tight _ ⟨n, hn, rfl⟩

/-- Deterministic compact subset of `ControlledTupleSpace S` containing every realization of
`controlledTuple` across all horizons $n \ge 1$ and all sample paths $\omega$. -/
noncomputable def compactControlledTupleSet (S : Type*) [Fintype S] [TopologicalSpace S]
    [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S] : Set (ControlledTupleSpace S) :=
  compactL1LipschitzPaths S ×ˢ (compactL1LipschitzPaths (S × S) ×ˢ
    (compactBoundedLambda S ×ˢ (compactDiscountedProduct S ×ˢ
      (compactDiscountedPairTime S ×ˢ compactDiscountedPairTime S))))

theorem isCompact_compactControlledTupleSet (S : Type*) [Fintype S] [TopologicalSpace S]
    [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S] :
    IsCompact (compactControlledTupleSet S) :=
  (isCompact_compactL1LipschitzPaths S).prod <|
    (isCompact_compactL1LipschitzPaths (S × S)).prod <|
      (isCompact_compactBoundedLambda S).prod <| (isCompact_compactDiscountedProduct S).prod <|
        (isCompact_compactDiscountedPairTime S).prod (isCompact_compactDiscountedPairTime S)

theorem controlledTuple_mem_compactControlledTupleSet {S : Type*} [Fintype S]
    [TopologicalSpace S] [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S]
    (G : ProbabilityMeasure S → Matrix S S ℝ) (hG : ∀ m, IsStochasticMatrix (G m))
    {Ω' : Type*} (Xbar : ℕ → Ω' → S) (mubar : ℕ → Ω' → ProbabilityMeasure S)
    {n : ℕ} (hn : 1 ≤ n) (ω : Ω') :
    controlledTuple G hG Xbar mubar hn ω ∈ compactControlledTupleSet S :=
  ⟨fun s t ↦ l1Dist_controlledRevL_le Xbar n ω s t,
   fun s t ↦ l1Dist_controlledRevT_le Xbar n ω s t,
   controlledRevLambda_mem_compactBoundedLambda Xbar n ω,
   subset_closure ⟨n, hn, map_snd_controlledGamma Xbar hn ω⟩,
   subset_closure ⟨n, hn, map_snd_snd_controlledBeta Xbar mubar hn ω⟩,
   subset_closure ⟨n, hn, map_snd_snd_controlledTheta G hG Xbar hn ω⟩⟩

/-- **Lemma 4.3**: for any collection of controlled processes across
horizons $n \ge 1$, the joint laws of
$(\check{\mathbf{L}}^n, \check{\boldsymbol{\mathcal{T}}}^n, \check\Lambda^n, \gamma^n, \beta^n,
\theta^n)$ form a tight set of probability measures on `ControlledTupleSpace S`. -/
theorem isTightMeasureSet_controlledTupleLaw {S : Type*} [Fintype S] [TopologicalSpace S]
    [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S]
    (G : ProbabilityMeasure S → Matrix S S ℝ) (hG : ∀ m, IsStochasticMatrix (G m))
    {ι : Type*} {Ω' : ι → Type*} [∀ i, MeasurableSpace (Ω' i)]
    (P' : ∀ i, Measure (Ω' i)) [∀ i, IsProbabilityMeasure (P' i)]
    {Xbar : ∀ i, ℕ → Ω' i → S} (hX : ∀ i k, Measurable (Xbar i k))
    {mubar : ∀ i, ℕ → Ω' i → ProbabilityMeasure S} (hmu : ∀ i k, Measurable (mubar i k))
    {n : ι → ℕ} (hn : ∀ i, 1 ≤ n i) :
    IsTightMeasureSet {Q : Measure (ControlledTupleSpace S) |
      ∃ i : ι, Q = (controlledTupleLaw G hG (P' i) (hX i) (hmu i) (hn i) :
        Measure (ControlledTupleSpace S))} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]; intro ε _
  refine ⟨compactControlledTupleSet S, isCompact_compactControlledTupleSet S, ?_⟩
  rintro _ ⟨i, rfl⟩
  change ((P' i).map (controlledTuple G hG (Xbar i) (mubar i) (hn i)))
      (compactControlledTupleSet S)ᶜ ≤ ε
  rw [Measure.map_apply (measurable_controlledTuple G hG (hX i) (hmu i) (hn i))
    (isCompact_compactControlledTupleSet S).isClosed.measurableSet.compl,
    show controlledTuple G hG (Xbar i) (mubar i) (hn i) ⁻¹' (compactControlledTupleSet S)ᶜ = ∅ by
      ext ω; simp [controlledTuple_mem_compactControlledTupleSet], measure_empty]
  exact bot_le

/-- **Lemma 4.3 (`\label{lem:lemtight}`, $\mathcal{V}^d$ formulation)**: tightness of the
$\mathcal{V}^d$-indexed laws in `UnitCoordControlledTupleSpace S`. -/
theorem isTightMeasureSet_unitCoordControlledTupleLaw {S : Type*} [Fintype S] [TopologicalSpace S]
    [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S]
    (G : ProbabilityMeasure S → Matrix S S ℝ) (hG : ∀ m, IsStochasticMatrix (G m))
    {ι : Type*} {Ω' : ι → Type*} [∀ i, MeasurableSpace (Ω' i)]
    (P' : ∀ i, Measure (Ω' i)) [∀ i, IsProbabilityMeasure (P' i)]
    {Xbar : ∀ i, ℕ → Ω' i → S} (hX : ∀ i k, Measurable (Xbar i k))
    {mubar : ∀ i, ℕ → Ω' i → ProbabilityMeasure S} (hmu : ∀ i k, Measurable (mubar i k))
    {n : ι → ℕ} (hn : ∀ i, 1 ≤ n i) :
    IsTightMeasureSet {Q : Measure (UnitCoordControlledTupleSpace S) |
      ∃ i : ι, Q = ((controlledTupleLaw G hG (P' i) (hX i) (hmu i) (hn i) :
        Measure (ControlledTupleSpace S)).map (controlledTupleUnitCoordHomeomorph S))} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]; intro ε _
  let e := controlledTupleUnitCoordHomeomorph S
  let K : Set (UnitCoordControlledTupleSpace S) := e '' compactControlledTupleSet S
  have hK_comp : IsCompact K := (isCompact_compactControlledTupleSet S).image e.continuous
  refine ⟨K, hK_comp, ?_⟩
  rintro _ ⟨i, rfl⟩
  change (((P' i).map (controlledTuple G hG (Xbar i) (mubar i) (hn i))).map e) Kᶜ ≤ ε
  rw [Measure.map_apply e.continuous.measurable hK_comp.isClosed.measurableSet.compl,
    Measure.map_apply (measurable_controlledTuple G hG (hX i) (hmu i) (hn i))
      (hK_comp.isClosed.measurableSet.compl.preimage e.continuous.measurable),
    show controlledTuple G hG (Xbar i) (mubar i) (hn i) ⁻¹' (e ⁻¹' Kᶜ) = ∅ by
      ext ω; simp [K, controlledTuple_mem_compactControlledTupleSet], measure_empty]
  exact bot_le

/-- **Sequential relative compactness from Lemma 4.3**: every sequence of `controlledTupleLaw`s
at horizons $n_k \ge 1$ admits a weakly convergent subsequence in
`ProbabilityMeasure (ControlledTupleSpace S)`. -/
theorem exists_subseq_tendsto_controlledTupleLaw {S : Type*} [Fintype S] [TopologicalSpace S]
    [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S]
    (G : ProbabilityMeasure S → Matrix S S ℝ) (hG : ∀ m, IsStochasticMatrix (G m))
    {Ω' : ℕ → Type*} [∀ k, MeasurableSpace (Ω' k)]
    (P' : ∀ k, Measure (Ω' k)) [∀ k, IsProbabilityMeasure (P' k)]
    {Xbar : ∀ k, ℕ → Ω' k → S} (hX : ∀ k j, Measurable (Xbar k j))
    {mubar : ∀ k, ℕ → Ω' k → ProbabilityMeasure S} (hmu : ∀ k j, Measurable (mubar k j))
    {n : ℕ → ℕ} (hn : ∀ k, 1 ≤ n k) :
    ∃ (Qstar : ProbabilityMeasure (ControlledTupleSpace S)) (ρ : ℕ → ℕ),
      StrictMono ρ ∧ Tendsto (fun j ↦
        controlledTupleLaw G hG (P' (ρ j)) (hX (ρ j)) (hmu (ρ j)) (hn (ρ j)))
        atTop (𝓝 Qstar) := by
  let Q : ℕ → ProbabilityMeasure (ControlledTupleSpace S) :=
    fun k ↦ controlledTupleLaw G hG (P' k) (hX k) (hmu k) (hn k)
  have hcomp : IsCompact (closure (Set.range Q)) :=
    isCompact_closure_of_isTightMeasureSet <|
      (isTightMeasureSet_controlledTupleLaw G hG P' hX hmu hn).subset <| by
        rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨k, rfl⟩
  obtain ⟨Qstar, _, ρ, hρ, htend⟩ :=
    hcomp.tendsto_subseq (fun k ↦ subset_closure (mem_range_self k))
  exact ⟨Qstar, ρ, hρ, htend⟩

end Tightness

/-! ### 3. Zero-Skorohod Weak-Limit Helpers, Fiber Test Measures, and $\check\Lambda^*$
Disintegration -/

section WeakLimitHelpers

private theorem ae_eq_zero_of_tendsto_integral_min_abs {Z : Type*} [TopologicalSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] {Qs : ℕ → ProbabilityMeasure Z}
    {Qstar : ProbabilityMeasure Z} (hQ : Tendsto Qs atTop (𝓝 Qstar))
    {Φ : Z → ℝ} (hΦ : Continuous Φ)
    (hint : Tendsto (fun k ↦ ∫ z, min |Φ z| 1 ∂(Qs k : Measure Z)) atTop (𝓝 0)) :
    ∀ᵐ z ∂(Qstar : Measure Z), Φ z = 0 := by
  let g : Z →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z ↦ min |Φ z| 1) ((continuous_abs.comp hΦ).min continuous_const) 1
    (fun z ↦ by
      rw [Real.norm_of_nonneg (le_min (abs_nonneg _) zero_le_one)]
      exact min_le_right _ _)
  have hzero : ∫ z, g z ∂(Qstar : Measure Z) = 0 :=
    tendsto_nhds_unique ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hQ) g) hint
  have hae_g : (fun z ↦ g z) =ᵐ[(Qstar : Measure Z)] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ le_min (abs_nonneg _) zero_le_one)
      (g.integrable (μ := (Qstar : Measure Z)))).mp hzero
  filter_upwards [hae_g] with z hz
  change min |Φ z| 1 = 0 at hz
  rcases min_cases |Φ z| 1 with ⟨h1, _⟩ | ⟨h2, _⟩
  · exact abs_eq_zero.mp (h1 ▸ hz)
  · linarith

theorem ae_eq_zero_of_tendsto_ae_bound {Z : Type*} [TopologicalSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] {Ω' : ℕ → Type*} [∀ k, MeasurableSpace (Ω' k)]
    {P' : ∀ k, Measure (Ω' k)} [∀ k, IsProbabilityMeasure (P' k)]
    {ξ : ∀ k, Ω' k → Z} (hξ : ∀ k, Measurable (ξ k)) {Qs : ℕ → ProbabilityMeasure Z}
    (hQs : ∀ k, (Qs k : Measure Z) = (P' k).map (ξ k)) {Qstar : ProbabilityMeasure Z}
    (hQ : Tendsto Qs atTop (𝓝 Qstar)) {Φ : Z → ℝ} (hΦ : Continuous Φ) {b : ℕ → ℝ}
    (hb : Tendsto b atTop (𝓝 0)) (hae : ∀ᶠ k in atTop, ∀ᵐ ω ∂P' k, |Φ (ξ k ω)| ≤ b k) :
    ∀ᵐ z ∂(Qstar : Measure Z), Φ z = 0 := by
  refine ae_eq_zero_of_tendsto_integral_min_abs hQ hΦ <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
      (Filter.Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦
        le_min (abs_nonneg _) zero_le_one) (hae.mono fun k hk ↦ ?_)
  have hc : Continuous (fun z : Z ↦ min |Φ z| 1) := (continuous_abs.comp hΦ).min continuous_const
  rw [hQs k, integral_map (hξ k).aemeasurable hc.aestronglyMeasurable]
  have hint_lhs : Integrable (fun ω ↦ min |Φ (ξ k ω)| 1) (P' k) :=
    Integrable.of_bound (hc.measurable.comp (hξ k)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun _ ↦ by
        rw [Real.norm_of_nonneg (le_min (abs_nonneg _) zero_le_one)]; exact min_le_right _ _)
  exact (integral_mono_ae hint_lhs (integrable_const _)
    (hk.mono fun _ hω ↦ (min_le_left _ _).trans hω)).trans_eq (by simp)

theorem ae_eq_zero_of_tendsto_l2_bound {Z : Type*} [TopologicalSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] {Ω' : ℕ → Type*} [∀ k, MeasurableSpace (Ω' k)]
    {P' : ∀ k, Measure (Ω' k)} [∀ k, IsProbabilityMeasure (P' k)]
    {ξ : ∀ k, Ω' k → Z} (hξ : ∀ k, Measurable (ξ k)) {Qs : ℕ → ProbabilityMeasure Z}
    (hQs : ∀ k, (Qs k : Measure Z) = (P' k).map (ξ k)) {Qstar : ProbabilityMeasure Z}
    (hQ : Tendsto Qs atTop (𝓝 Qstar)) {Φ : Z → ℝ} (hΦ : Continuous Φ) {b : ℕ → ℝ}
    (hb : Tendsto b atTop (𝓝 0))
    (hl2 : ∀ᶠ k in atTop, Integrable (fun ω ↦ (Φ (ξ k ω)) ^ 2) (P' k) ∧
      ∫ ω, (Φ (ξ k ω)) ^ 2 ∂P' k ≤ b k) :
    ∀ᵐ z ∂(Qstar : Measure Z), Φ z = 0 := by
  refine ae_eq_zero_of_tendsto_integral_min_abs hQ hΦ (Metric.tendsto_atTop.mpr fun ε hε ↦ ?_)
  let δ : ℝ := min (ε / 2) 1
  have hδ_pos : 0 < δ := lt_min (half_pos hε) zero_lt_one
  have hδ2_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ_pos
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hb (δ ^ 2 * (ε / 2)) (mul_pos hδ2_pos (half_pos hε))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hl2
  refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
  obtain ⟨hint2, hbk_le⟩ := hN₂ k ((le_max_right _ _).trans hk)
  have hc : Continuous (fun z : Z ↦ min |Φ z| 1) := (continuous_abs.comp hΦ).min continuous_const
  have hnn : 0 ≤ ∫ z, min |Φ z| 1 ∂(Qs k : Measure Z) :=
    integral_nonneg fun _ ↦ le_min (abs_nonneg _) zero_le_one
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn, hQs k,
    integral_map (hξ k).aemeasurable hc.aestronglyMeasurable]
  have hint_lhs : Integrable (fun ω ↦ min |Φ (ξ k ω)| 1) (P' k) :=
    Integrable.of_bound (hc.measurable.comp (hξ k)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun _ ↦ by
        rw [Real.norm_of_nonneg (le_min (abs_nonneg _) zero_le_one)]; exact min_le_right _ _)
  have hpwise : ∀ u : ℝ, min |u| 1 ≤ δ + (δ ^ 2)⁻¹ * u ^ 2 := fun u ↦ by
    by_cases hu : |u| ≤ δ
    · exact ((min_le_left _ _).trans hu).trans (le_add_of_nonneg_right (by positivity))
    · push Not at hu
      have hdu : δ ^ 2 ≤ u ^ 2 := by rw [← sq_abs u]; exact pow_le_pow_left₀ hδ_pos.le hu.le 2
      have h1 : 1 ≤ (δ ^ 2)⁻¹ * u ^ 2 :=
        (inv_mul_cancel₀ hδ2_pos.ne').symm.trans_le (mul_le_mul_of_nonneg_left hdu (by positivity))
      exact (min_le_right _ _).trans (h1.trans (le_add_of_nonneg_left hδ_pos.le))
  have hbk : b k < δ ^ 2 * (ε / 2) := by
    have h := hN₁ k ((le_max_left _ _).trans hk)
    rw [Real.dist_eq, sub_zero] at h; exact (le_abs_self _).trans_lt h
  calc ∫ ω, min |Φ (ξ k ω)| 1 ∂P' k
      ≤ ∫ ω, (δ + (δ ^ 2)⁻¹ * (Φ (ξ k ω)) ^ 2) ∂P' k :=
        integral_mono hint_lhs ((integrable_const δ).add (hint2.const_mul _)) fun _ ↦ hpwise _
    _ = δ + (δ ^ 2)⁻¹ * ∫ ω, (Φ (ξ k ω)) ^ 2 ∂P' k := by
        rw [integral_add (integrable_const _) (hint2.const_mul _), integral_const_mul]; simp
    _ ≤ ε / 2 + (δ ^ 2)⁻¹ * b k :=
        add_le_add (min_le_left _ _) (mul_le_mul_of_nonneg_left hbk_le (by positivity))
    _ < ε / 2 + (δ ^ 2)⁻¹ * (δ ^ 2 * (ε / 2)) :=
        add_lt_add_right (mul_lt_mul_of_pos_left hbk (inv_pos.mpr hδ2_pos)) _
    _ = ε := by field_simp; ring

theorem ae_mem_of_isClosed_of_forall_ae {Z : Type*} [TopologicalSpace Z]
    [TopologicalSpace.PseudoMetrizableSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {Ω' : ℕ → Type*} [∀ k, MeasurableSpace (Ω' k)] {P' : ∀ k, Measure (Ω' k)}
    {ξ : ∀ k, Ω' k → Z} (hξ : ∀ k, Measurable (ξ k)) {Qs : ℕ → ProbabilityMeasure Z}
    (hQs : ∀ k, (Qs k : Measure Z) = (P' k).map (ξ k)) {Qstar : ProbabilityMeasure Z}
    (hQ : Tendsto Qs atTop (𝓝 Qstar)) {F : Set Z} (hF : IsClosed F)
    (hae : ∀ k, ∀ᵐ ω ∂P' k, ξ k ω ∈ F) :
    ∀ᵐ z ∂(Qstar : Measure Z), z ∈ F := by
  have h1 : ∀ k, (Qs k : Measure Z) F = 1 := fun k ↦ by
    have hc : (Qs k : Measure Z) Fᶜ = 0 := by
      rw [hQs k, Measure.map_apply (hξ k) hF.measurableSet.compl]; exact ae_iff.mp (hae k)
    have hsum : (Qs k : Measure Z) F + (Qs k : Measure Z) Fᶜ = 1 := by
      rw [measure_add_measure_compl hF.measurableSet, measure_univ]
    rwa [hc, add_zero] at hsum
  have hle := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hQ hF
  simp_rw [h1, limsup_const] at hle
  have hQ1 : (Qstar : Measure Z) F = 1 := le_antisymm (prob_le_one) hle
  rw [ae_iff]
  have htot : (Qstar : Measure Z) F + (Qstar : Measure Z) Fᶜ = 1 := by
    rw [measure_add_measure_compl hF.measurableSet, measure_univ]
  rw [hQ1] at htot
  nth_rw 2 [← add_zero (1 : ℝ≥0∞)] at htot
  exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp htot

/-- Uniform-in-$\sigma$ upgrade of `tendsto_integral_mul_sub_stepIndex_succ`. -/
theorem uniform_tendsto_integral_mul_sub_stepIndex_succ {h : ℝ → ℝ} (hh : Continuous h)
    {t : ℝ} (ht : 0 ≤ t) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ σ : ℕ → ℝ, (∀ j, |σ j| ≤ 1) →
      |∫ s in (0 : ℝ)..t,
        h s * (σ (stepIndex (harmonicTime n - s) + 1) - σ (stepIndex (harmonicTime n - s)))| <
        ε := by
  classical
  by_contra! H
  let P_bad : ℕ → (ℕ → ℝ) → Prop := fun n σ ↦ (∀ j, |σ j| ≤ 1) ∧
    ε ≤ |∫ s in (0 : ℝ)..t,
      h s * (σ (stepIndex (harmonicTime n - s) + 1) - σ (stepIndex (harmonicTime n - s)))|
  let σseq : ℕ → ℕ → ℝ := fun n ↦
    if hex : ∃ σ, P_bad n σ then Classical.choose hex else fun _ ↦ 0
  have hσ_bdd : ∀ n j, |σseq n j| ≤ 1 := fun n j ↦ by
    dsimp [σseq]; split_ifs with hex
    · exact (Classical.choose_spec hex).1 j
    · simp
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    (tendsto_integral_mul_sub_stepIndex_succ hσ_bdd hh ht) ε hε
  obtain ⟨n, hn, σ, hσ1, hσ2⟩ := H N
  have hex : ∃ σ', P_bad n σ' := ⟨σ, hσ1, hσ2⟩
  have hspec : P_bad n (σseq n) := by
    dsimp [σseq]; split_ifs; exact Classical.choose_spec hex
  have hlt := hN n hn
  rw [Real.dist_eq, sub_zero] at hlt
  linarith [hspec.2, hlt]

/-- Single-state time slice $\mu(\{x\} \times \cdot)$ as a `LocallyFiniteMeasure ℝ≥0`. -/
noncomputable def fiberMeasure1 {S : Type*} [Finite S] [TopologicalSpace S] [DiscreteTopology S]
    [MeasurableSpace S] [BorelSpace S] (μ : Measure (S × ℝ≥0)) [IsLocallyFiniteMeasure μ]
    (x : S) : LocallyFiniteMeasure ℝ≥0 :=
  ⟨(μ.restrict ({x} ×ˢ univ)).map Prod.snd, ⟨fun t ↦ by
    refine ⟨Iio (t + 1), isOpen_Iio.mem_nhds (lt_add_one t), ?_⟩
    rw [Measure.map_apply measurable_snd isOpen_Iio.measurableSet,
      Measure.restrict_apply (isOpen_Iio.measurableSet.preimage measurable_snd)]
    have hsub : Prod.snd ⁻¹' Iio (t + 1) ∩ ({x} ×ˢ univ) ⊆ univ ×ˢ Icc (0 : ℝ≥0) (t + 1) := by
      rintro ⟨_, s⟩ ⟨hs, _⟩; exact ⟨trivial, bot_le, le_of_lt hs⟩
    exact (measure_mono hsub).trans_lt (isCompact_univ.prod isCompact_Icc).measure_lt_top⟩⟩

@[simp] theorem fiberMeasure1_apply {S : Type*} [Finite S] [TopologicalSpace S]
    [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S] (μ : Measure (S × ℝ≥0))
    [IsLocallyFiniteMeasure μ] (x : S) {B : Set ℝ≥0} (hB : MeasurableSet B) :
    (fiberMeasure1 μ x : Measure ℝ≥0) B = μ ({x} ×ˢ B) := by
  change ((μ.restrict ({x} ×ˢ univ)).map Prod.snd) B = _
  rw [Measure.map_apply measurable_snd hB, Measure.restrict_apply (hB.preimage measurable_snd)]
  congr 1; ext ⟨y, s⟩; simp [and_comm]

/-- Pair-state time slice $\xi(\{x\} \times \{y\} \times \cdot)$ as a `LocallyFiniteMeasure ℝ≥0`. -/
noncomputable def fiberMeasure2 {S : Type*} [MeasurableSpace S] (ξ : Measure (S × S × ℝ≥0))
    [IsFiniteMeasure ξ] (x y : S) : LocallyFiniteMeasure ℝ≥0 :=
  ⟨(ξ.restrict ({x} ×ˢ ({y} ×ˢ univ))).map (fun q ↦ q.2.2),
    ⟨fun _ ↦ ⟨univ, Filter.univ_mem, measure_lt_top _ _⟩⟩⟩

@[simp] theorem fiberMeasure2_apply {S : Type*} [MeasurableSpace S] (ξ : Measure (S × S × ℝ≥0))
    [IsFiniteMeasure ξ] (x y : S) {B : Set ℝ≥0} (hB : MeasurableSet B) :
    (fiberMeasure2 ξ x y : Measure ℝ≥0) B = ξ ({x} ×ˢ ({y} ×ˢ B)) := by
  have hm : Measurable (fun q : S × S × ℝ≥0 ↦ q.2.2) := measurable_snd.comp measurable_snd
  change ((ξ.restrict ({x} ×ˢ ({y} ×ˢ univ))).map (fun q ↦ q.2.2)) B = _
  rw [Measure.map_apply hm hB, Measure.restrict_apply (hB.preimage hm)]
  congr 1; ext ⟨a, b, s⟩; simp; tauto

section FiberTestFunctions

variable {S : Type*} [Finite S] [TopologicalSpace S] [DiscreteTopology S]
  [MeasurableSpace S] [BorelSpace S]

/-- Lift of $h \in C_c(\mathbb{R}_{\ge 0}, \mathbb{R})$ to $\{x\} \times \mathbb{R}_{\ge 0}$ inside
$C_c(S \times \mathbb{R}_{\ge 0}, \mathbb{R})$. -/
noncomputable def liftCc1 (x : S) (h : C_c(ℝ≥0, ℝ)) : C_c(S × ℝ≥0, ℝ) where
  toFun w := ({x} : Set S).indicator (fun _ ↦ h w.2) w.1
  continuous_toFun := by
    let ind : S → ℝ := ({x} : Set S).indicator 1
    have hc : Continuous (fun w : S × ℝ≥0 ↦ ind w.1 * h w.2) :=
      ((continuous_of_discreteTopology (f := ind)).comp continuous_fst).mul
        ((map_continuous h).comp continuous_snd)
    refine hc.congr fun w ↦ ?_
    by_cases hw : w.1 = x <;> simp [ind, hw]
  hasCompactSupport' := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((isCompact_singleton (x := x)).prod h.hasCompactSupport) fun ⟨y, s⟩ hw ↦ ?_
    simp only [Function.mem_support, ne_eq] at hw
    by_cases hy : y = x
    · subst hy
      simp only [mem_singleton_iff, indicator_of_mem] at hw
      exact ⟨rfl, subset_tsupport h hw⟩
    · simp [hy] at hw

theorem integral_fiberMeasure1 (μ : Measure (S × ℝ≥0)) [IsLocallyFiniteMeasure μ] (x : S)
    (h : C_c(ℝ≥0, ℝ)) :
    ∫ s, h s ∂(fiberMeasure1 μ x : Measure ℝ≥0) = ∫ w, liftCc1 x h w ∂μ := by
  change ∫ s, h s ∂((μ.restrict ({x} ×ˢ univ)).map Prod.snd) = _
  rw [integral_map measurable_snd.aemeasurable (map_continuous h).aestronglyMeasurable,
    ← integral_indicator ((measurableSet_singleton x).prod MeasurableSet.univ)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ⟨y, s⟩ ↦ ?_)
  change ({x} ×ˢ univ).indicator (fun w : S × ℝ≥0 ↦ h w.2) (y, s) =
    ({x} : Set S).indicator (fun _ ↦ h s) y
  by_cases hy : y = x <;> simp [hy]

/-- Lift of $h \in C_c(\mathbb{R}_{\ge 0}, \mathbb{R})$ to a bounded continuous function on
$S \times \mathbb{R}_{\ge 0}$. -/
noncomputable def liftBcf1 (x : S) (h : C_c(ℝ≥0, ℝ)) : (S × ℝ≥0) →ᵇ ℝ :=
  (liftCc1 x h).toBoundedContinuousFunction

theorem integral_fiberMeasure1_prob (ν : ProbabilityMeasure (S × ℝ≥0)) (x : S)
    (h : C_c(ℝ≥0, ℝ)) :
    ∫ s, h s ∂(fiberMeasure1 (ν : Measure (S × ℝ≥0)) x : Measure ℝ≥0) =
      ∫ w, liftBcf1 x h w ∂(ν : Measure (S × ℝ≥0)) :=
  integral_fiberMeasure1 (ν : Measure (S × ℝ≥0)) x h

/-- Lift of $h \in C_c(\mathbb{R}_{\ge 0}, \mathbb{R})$ to a bounded continuous function on
$S \times S \times \mathbb{R}_{\ge 0}$ supported on $\{x\} \times \{y\} \times \mathbb{R}_{\ge 0}$.
-/
noncomputable def liftBcf2 (x y : S) (h : C_c(ℝ≥0, ℝ)) : (S × S × ℝ≥0) →ᵇ ℝ :=
  let hb := h.toBoundedContinuousFunction
  let ind : S × S → ℝ := ({(x, y)} : Set (S × S)).indicator 1
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun q ↦ ind (q.1, q.2.1) * h q.2.2)
    (((continuous_of_discreteTopology (f := ind)).comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).mul
      ((map_continuous h).comp (continuous_snd.comp continuous_snd)))
    ‖hb‖ (fun q ↦ by
      by_cases hq : (q.1, q.2.1) = (x, y)
      · simp only [ind, mem_singleton_iff, hq, indicator_of_mem, Pi.one_apply, one_mul]
        exact hb.norm_coe_le_norm q.2.2
      · simp [ind, hq])

theorem integral_fiberMeasure2 (ξ : ProbabilityMeasure (S × S × ℝ≥0)) (x y : S)
    (h : C_c(ℝ≥0, ℝ)) :
    ∫ s, h s ∂(fiberMeasure2 (ξ : Measure (S × S × ℝ≥0)) x y : Measure ℝ≥0) =
      ∫ q, liftBcf2 x y h q ∂(ξ : Measure (S × S × ℝ≥0)) := by
  have hm : Measurable (fun q : S × S × ℝ≥0 ↦ q.2.2) := measurable_snd.comp measurable_snd
  change ∫ s, h s ∂(((ξ : Measure _).restrict ({x} ×ˢ ({y} ×ˢ univ))).map (fun q ↦ q.2.2)) = _
  rw [integral_map hm.aemeasurable (map_continuous h).aestronglyMeasurable,
    ← integral_indicator ((measurableSet_singleton x).prod
      ((measurableSet_singleton y).prod MeasurableSet.univ))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ⟨a, b, s⟩ ↦ ?_)
  change ({x} ×ˢ ({y} ×ˢ univ)).indicator (fun q : S × S × ℝ≥0 ↦ h q.2.2) (a, b, s) =
    ({(x, y)} : Set (S × S)).indicator (1 : S × S → ℝ) (a, b) * h s
  by_cases ha : a = x <;> by_cases hb : b = y <;> simp [ha, hb]

end FiberTestFunctions

/-- Multiplication by $s \mapsto \exp(-s)$ on $C_c(\mathbb{R}_{\ge 0}, \mathbb{R})$. -/
noncomputable def expNegMulCc (h : C_c(ℝ≥0, ℝ)) : C_c(ℝ≥0, ℝ) where
  toFun s := Real.exp (-(s : ℝ)) * h s
  continuous_toFun := (Real.continuous_exp.comp NNReal.continuous_coe.neg).mul (map_continuous h)
  hasCompactSupport' := HasCompactSupport.of_support_subset_isCompact h.hasCompactSupport
    fun _ hs ↦ subset_tsupport h (right_ne_zero_of_mul hs)

/-- Outer tent function in $C_c(\mathbb{R}_{\ge 0}, \mathbb{R})$ equal to $1$ on $[0, t]$ and
supported in $[0, t + (m + 1)^{-1}]$. -/
noncomputable def tentOuter (t : ℝ≥0) (m : ℕ) : C_c(ℝ≥0, ℝ) where
  toFun s := max 0 (min 1 (1 - ((m : ℝ) + 1) * ((s : ℝ) - (t : ℝ))))
  continuous_toFun := continuous_const.max <| continuous_const.min <|
    continuous_const.sub (continuous_const.mul (NNReal.continuous_coe.sub continuous_const))
  hasCompactSupport' := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := (0 : ℝ≥0)) (b := t + 1)) fun s hs ↦ ⟨bot_le, ?_⟩
    simp only [Function.mem_support, ne_eq] at hs
    by_contra! hgt
    have hgt' : (t : ℝ) + 1 < (s : ℝ) := mod_cast hgt
    have hle : 1 - ((m : ℝ) + 1) * ((s : ℝ) - (t : ℝ)) ≤ 0 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    exact hs (max_eq_left ((min_le_right _ _).trans hle))

theorem tentOuter_eq_one_of_le {t s : ℝ≥0} (m : ℕ) (hs : s ≤ t) :
    tentOuter t m s = 1 := by
  dsimp [tentOuter]
  have hst : (s : ℝ) - (t : ℝ) ≤ 0 := by linarith [NNReal.coe_le_coe.mpr hs]
  have hge1 : 1 ≤ 1 - ((m : ℝ) + 1) * ((s : ℝ) - (t : ℝ)) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  rw [min_eq_left hge1, max_eq_right zero_le_one]

theorem tentOuter_bounds (t : ℝ≥0) (m : ℕ) (s : ℝ≥0) :
    0 ≤ tentOuter t m s ∧ tentOuter t m s ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem tentOuter_eq_zero_of_gt {t s : ℝ≥0} {m : ℕ}
    (hs : (t : ℝ) + ((m : ℝ) + 1)⁻¹ < (s : ℝ)) : tentOuter t m s = 0 := by
  dsimp [tentOuter]
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hprod : 1 < ((m : ℝ) + 1) * ((s : ℝ) - (t : ℝ)) := by
    calc (1 : ℝ) = ((m : ℝ) + 1) * ((m : ℝ) + 1)⁻¹ := (mul_inv_cancel₀ hm_pos.ne').symm
      _ < ((m : ℝ) + 1) * ((s : ℝ) - (t : ℝ)) := mul_lt_mul_of_pos_left (by linarith) hm_pos
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

/-- Finite upper bound $T \in \mathbb{R}_{\ge 0}$ strictly dominating $\mathrm{tsupport}(h)$. -/
noncomputable def ccSupportBound (h : C_c(ℝ≥0, ℝ)) : ℝ≥0 :=
  Real.toNNReal (sSup ((Subtype.val : ℝ≥0 → ℝ) '' tsupport h)) + 1

theorem apply_eq_zero_of_ge_ccSupportBound (h : C_c(ℝ≥0, ℝ)) {s : ℝ≥0}
    (hs : ccSupportBound h ≤ s) : h s = 0 := by
  by_contra hne
  have hcomp : IsCompact ((Subtype.val : ℝ≥0 → ℝ) '' tsupport h) :=
    h.hasCompactSupport.image NNReal.continuous_coe
  have hle_sup : (s : ℝ) ≤ sSup ((Subtype.val : ℝ≥0 → ℝ) '' tsupport h) :=
    le_csSup hcomp.bddAbove ⟨s, subset_tsupport h hne, rfl⟩
  have hmax : sSup ((Subtype.val : ℝ≥0 → ℝ) '' tsupport h) ≤
      max (sSup ((Subtype.val : ℝ≥0 → ℝ) '' tsupport h)) 0 := le_max_left _ _
  have hbound : (ccSupportBound h : ℝ) ≤ (s : ℝ) := mod_cast hs
  dsimp [ccSupportBound] at hbound
  linarith

section DisintegrateLambda

variable {S : Type*} [Fintype S] [TopologicalSpace S] [DiscreteTopology S]
  [MeasurableSpace S] [BorelSpace S]

/-- Disintegration kernel $\check\Lambda^*(\cdot \mid s) \in \mathcal{P}(S)$ of a locally finite
measure $\Lambda$ on $S \times \mathbb{R}_{\ge 0}$ with respect to `nnrealLebesgue`. -/
noncomputable def disintegrateLambda (x₀ : S) (Λ : LocallyFiniteMeasure (S × ℝ≥0))
    (s : ℝ≥0) : ProbabilityMeasure S :=
  let w : S → ℝ := fun x ↦
    ((fiberMeasure1 (Λ : Measure (S × ℝ≥0)) x : Measure ℝ≥0).rnDeriv nnrealLebesgue s).toReal
  if hw : (∀ x, 0 ≤ w x) ∧ ∑ x, w x = 1 then probOfWeights w hw.1 hw.2
  else diracProba x₀

theorem measurable_disintegrateLambda (x₀ : S) (Λ : LocallyFiniteMeasure (S × ℝ≥0)) :
    Measurable (disintegrateLambda x₀ Λ) := by
  classical
  rw [measurable_iff_forall_probMass]
  intro y
  let w : S → ℝ≥0 → ℝ := fun x s ↦
    ((fiberMeasure1 (Λ : Measure (S × ℝ≥0)) x : Measure ℝ≥0).rnDeriv nnrealLebesgue s).toReal
  have hw_meas : ∀ x, Measurable (w x) := fun _ ↦ (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hset : MeasurableSet {s : ℝ≥0 | (∀ x, 0 ≤ w x s) ∧ ∑ x, w x s = 1} := by
    have heq_s : {s : ℝ≥0 | (∀ x, 0 ≤ w x s) ∧ ∑ x, w x s = 1} =
        (⋂ x, w x ⁻¹' Ici 0) ∩ (fun s ↦ ∑ x, w x s) ⁻¹' {1} := by ext s; simp
    rw [heq_s]
    exact (MeasurableSet.iInter fun x ↦ measurableSet_Ici.preimage (hw_meas x)).inter
      ((Finset.measurable_sum _ fun x _ ↦ hw_meas x) (measurableSet_singleton 1))
  have heq : (fun s ↦ probMass (disintegrateLambda x₀ Λ s) y) = fun s ↦
      if (∀ x, 0 ≤ w x s) ∧ ∑ x, w x s = 1 then w y s else probMass (diracProba x₀) y := by
    ext s; dsimp [disintegrateLambda, w]
    split_ifs with hs
    · exact probMass_probOfWeights _ hs.1 hs.2 y
    · rfl
  rw [heq]
  exact Measurable.ite hset (hw_meas y) measurable_const

theorem disintegrateLambda_spec (x₀ : S) (Λ : LocallyFiniteMeasure (S × ℝ≥0))
    (hsum : ∀ (B : Set ℝ≥0), MeasurableSet B →
      ∑ x : S, (fiberMeasure1 (Λ : Measure (S × ℝ≥0)) x : Measure ℝ≥0) B = nnrealLebesgue B) :
    ∀ (x : S) {B : Set ℝ≥0}, MeasurableSet B →
      (Λ : Measure (S × ℝ≥0)) ({x} ×ˢ B) =
        ∫⁻ s in B, ENNReal.ofReal (probMass (disintegrateLambda x₀ Λ s) x) ∂nnrealLebesgue := by
  classical
  let μx : S → Measure ℝ≥0 := fun x ↦ (fiberMeasure1 (Λ : Measure (S × ℝ≥0)) x : Measure ℝ≥0)
  have hsf : ∀ x, SigmaFinite (μx x) := fun _ ↦ inferInstance
  have hac : ∀ x, μx x ≪ nnrealLebesgue := fun x ↦
    Measure.AbsolutelyContinuous.mk fun B hB hB0 ↦ by
      have hle : μx x B ≤ ∑ y : S, μx y B :=
        Finset.single_le_sum (f := fun y ↦ μx y B) (fun _ _ ↦ bot_le) (Finset.mem_univ x)
      exact le_bot_iff.mp (hle.trans_eq ((hsum B hB).trans hB0))
  have hsum_meas : (∑ x : S, μx x) = nnrealLebesgue := Measure.ext fun B hB ↦ by
    simpa using hsum B hB
  have hrn_sum : ∀ᵐ s ∂nnrealLebesgue, ∑ x : S, (μx x).rnDeriv nnrealLebesgue s = 1 := by
    have hadd : ∀ (I : Finset S), SigmaFinite (∑ x ∈ I, μx x) ∧
        ((∑ x ∈ I, μx x).rnDeriv nnrealLebesgue =ᵐ[nnrealLebesgue]
          fun s ↦ ∑ x ∈ I, (μx x).rnDeriv nnrealLebesgue s) := fun I ↦ by
      induction I using Finset.induction with
      | empty =>
        refine ⟨by rw [Finset.sum_empty]; infer_instance, ?_⟩
        exact (Measure.rnDeriv_zero nnrealLebesgue).trans
          (Filter.Eventually.of_forall fun _ ↦ by simp)
      | @insert a I ha ih =>
        obtain ⟨hsfI, haeI⟩ := ih
        have hsf_ins : SigmaFinite (μx a + ∑ x ∈ I, μx x) := by infer_instance
        refine ⟨by simpa [Finset.sum_insert ha] using hsf_ins, ?_⟩
        filter_upwards [Measure.rnDeriv_add' (μx a) (∑ x ∈ I, μx x) nnrealLebesgue, haeI]
          with s hs1 hsI using by simp [Finset.sum_insert ha, hs1, hsI]
    have huniv := (hadd Finset.univ).2
    rw [hsum_meas] at huniv
    filter_upwards [huniv, Measure.rnDeriv_self nnrealLebesgue] with s hs1 hs2 using
      hs1.symm.trans hs2
  have hrn_lt : ∀ᵐ s ∂nnrealLebesgue, ∀ x : S, (μx x).rnDeriv nnrealLebesgue s < ∞ := by
    rw [eventually_all]; exact fun x ↦ Measure.rnDeriv_lt_top (μx x) nnrealLebesgue
  have hae_eq : ∀ x : S, ∀ᵐ s ∂nnrealLebesgue,
      ENNReal.ofReal (probMass (disintegrateLambda x₀ Λ s) x) =
        (μx x).rnDeriv nnrealLebesgue s := fun x ↦ by
    filter_upwards [hrn_sum, hrn_lt] with s hsum1 hlt
    let w : S → ℝ := fun y ↦ ((μx y).rnDeriv nnrealLebesgue s).toReal
    have hw0 : ∀ y, 0 ≤ w y := fun _ ↦ ENNReal.toReal_nonneg
    have hw1 : ∑ y, w y = 1 := by
      have htr := congrArg ENNReal.toReal hsum1
      rwa [ENNReal.toReal_sum (fun y _ ↦ (hlt y).ne), ENNReal.toReal_one] at htr
    have hdis : disintegrateLambda x₀ Λ s = probOfWeights w hw0 hw1 := by
      change (if hw : (∀ y, 0 ≤ w y) ∧ ∑ y, w y = 1 then probOfWeights w hw.1 hw.2
        else diracProba x₀) = _
      split_ifs with h
      · rfl
      · exact absurd ⟨hw0, hw1⟩ h
    rw [hdis, probMass_probOfWeights, ENNReal.ofReal_toReal (hlt x).ne]
  intro x B hB
  rw [← fiberMeasure1_apply (Λ : Measure (S × ℝ≥0)) x hB]
  change μx x B = _
  conv_lhs => rw [← Measure.withDensity_rnDeriv_eq (μx x) nnrealLebesgue (hac x)]
  rw [withDensity_apply _ hB]
  exact setLIntegral_congr_fun_ae hB ((hae_eq x).mono fun s hs _ ↦ hs.symm)

end DisintegrateLambda

/-- Locally finite measure on $\mathbb{R}_{\ge 0}$ with density $\rho \le 1$ against
`nnrealLebesgue`. -/
noncomputable def nnrealWithDensityLFM (ρ : ℝ≥0 → ℝ) (hρ : ∀ s, ρ s ≤ 1) :
    LocallyFiniteMeasure ℝ≥0 :=
  ⟨nnrealLebesgue.withDensity (fun s ↦ ENNReal.ofReal (ρ s)), ⟨fun t ↦ by
    refine ⟨Iio (t + 1), isOpen_Iio.mem_nhds (lt_add_one t), ?_⟩
    rw [withDensity_apply _ isOpen_Iio.measurableSet]
    refine (setLIntegral_mono' (g := fun _ ↦ (1 : ℝ≥0∞)) isOpen_Iio.measurableSet fun s _ ↦
      ENNReal.ofReal_le_one.mpr (hρ s)).trans_lt ?_
    simpa using (measure_mono Iio_subset_Iic_self).trans_lt
      ((nnrealLebesgue_Iic (t + 1)).trans_lt ENNReal.ofReal_lt_top)⟩⟩

theorem locallyFiniteMeasure_eq_of_forall_cc {G_test : ℕ → ℕ → C_c(ℝ≥0, ℝ)}
    (hEmb : Topology.IsEmbedding (fun (μ : LocallyFiniteMeasure ℝ≥0) (p : ℕ × ℕ) ↦
      ∫ s, G_test p.1 p.2 s ∂(μ : Measure ℝ≥0)))
    {μ ν : LocallyFiniteMeasure ℝ≥0}
    (h : ∀ i j, ∫ s, G_test i j s ∂(μ : Measure ℝ≥0) = ∫ s, G_test i j s ∂(ν : Measure ℝ≥0)) :
    (μ : Measure ℝ≥0) = (ν : Measure ℝ≥0) :=
  congrArg LocallyFiniteMeasure.toMeasure (hEmb.injective (funext fun ⟨i, j⟩ ↦ h i j))

theorem probMeasure_state_time_ext {S : Type*} [Finite S] [TopologicalSpace S]
    [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S]
    {μ ν : ProbabilityMeasure (S × ℝ≥0)}
    (h : ∀ x : S, (fiberMeasure1 (μ : Measure _) x : Measure ℝ≥0) =
      (fiberMeasure1 (ν : Measure _) x : Measure ℝ≥0)) : μ = ν := by
  cases nonempty_fintype S
  refine ProbabilityMeasure.toMeasure_injective (Measure.ext fun E hE ↦ ?_)
  have hpart : E = ⋃ x ∈ (Finset.univ : Finset S), ({x} : Set S) ×ˢ (Prod.mk x ⁻¹' E) := by
    ext ⟨x, s⟩; simp
  have hdisj : PairwiseDisjoint (↑(Finset.univ : Finset S))
      (fun x : S ↦ ({x} : Set S) ×ˢ (Prod.mk x ⁻¹' E)) := fun x _ y _ hxy ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hxy (h1.1.symm ▸ h2.1)
  have hm : ∀ x ∈ (Finset.univ : Finset S),
      MeasurableSet (({x} : Set S) ×ˢ (Prod.mk x ⁻¹' E)) :=
    fun x _ ↦ (measurableSet_singleton x).prod (measurable_prodMk_left hE)
  rw [hpart, measure_biUnion_finset hdisj hm, measure_biUnion_finset hdisj hm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hBx : MeasurableSet (Prod.mk x ⁻¹' E) := measurable_prodMk_left hE
  rw [← fiberMeasure1_apply (μ : Measure _) x hBx,
    ← fiberMeasure1_apply (ν : Measure _) x hBx, h x]

theorem intervalIntegrable_nnrealDensity_mul {ρ : ℝ≥0 → ℝ} (hρm : Measurable ρ)
    {M : ℝ} (hρ0 : ∀ s, 0 ≤ ρ s) (hρM : ∀ s, ρ s ≤ M) {g : ℝ → ℝ} (hg : Continuous g)
    (a b : ℝ) :
    IntervalIntegrable (fun u ↦ ρ (Real.toNNReal u) * g u) volume a b := by
  refine ((hg.intervalIntegrable a b).norm.const_mul (max M 0)).mono_fun'
    ((hρm.comp continuous_real_toNNReal.measurable).aestronglyMeasurable.mul
      hg.aestronglyMeasurable) (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ0 _)]
  exact mul_le_mul_of_nonneg_right ((hρM _).trans (le_max_left _ _)) (abs_nonneg _)

theorem integral_cc_of_nnrealDensity {ν : Measure ℝ≥0} {ρ : ℝ≥0 → ℝ}
    (hρm : Measurable ρ) (hρ0 : ∀ s, 0 ≤ ρ s)
    (hν : ∀ {B : Set ℝ≥0}, MeasurableSet B →
      ν B = ∫⁻ s in B, ENNReal.ofReal (ρ s) ∂nnrealLebesgue)
    (h : C_c(ℝ≥0, ℝ)) {T : ℝ≥0} (hT : ∀ ⦃s : ℝ≥0⦄, T < s → h s = 0) :
    (∫ s, h s ∂ν) = ∫ u in (0 : ℝ)..(T : ℝ), ρ (Real.toNNReal u) * h (Real.toNNReal u) := by
  have hwd : ν = nnrealLebesgue.withDensity (fun s ↦ ENNReal.ofReal (ρ s)) :=
    Measure.ext fun B hB ↦ (hν hB).trans (withDensity_apply _ hB).symm
  rw [hwd, TauCeti.Probability.integral_withDensity_ofReal hρm.aemeasurable
    (Filter.Eventually.of_forall hρ0), integral_nnrealLebesgue,
    intervalIntegral.integral_of_le (NNReal.coe_nonneg T)]
  have hae : (fun u : ℝ ↦ ρ (Real.toNNReal u) • h (Real.toNNReal u)) =ᵐ[volume.restrict (Ici 0)]
      (Ioc 0 (T : ℝ)).indicator (fun u ↦ ρ (Real.toNNReal u) * h (Real.toNNReal u)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ici,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)))] with u hu0 hu_ne0
    have hu_pos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu_ne0)
    by_cases huT : u ≤ (T : ℝ)
    · have hm : u ∈ Ioc 0 (T : ℝ) := ⟨hu_pos, huT⟩; simp [hm]
    · push Not at huT
      have hnmem : u ∉ Ioc 0 (T : ℝ) := fun hm ↦ huT.not_ge hm.2
      have hgt : T < Real.toNNReal u := by
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal u hu0]; exact huT
      simp [hnmem, hT hgt]
  rw [integral_congr_ae hae, integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict_of_subset (Ioc_subset_Icc_self.trans Icc_subset_Ici_self)]

theorem abs_integral_tentOuter_sub_le {ν : Measure ℝ≥0} {ρ : ℝ≥0 → ℝ}
    (hρm : Measurable ρ) (hρ0 : ∀ s, 0 ≤ ρ s) (hρ1 : ∀ s, ρ s ≤ 1)
    (hν : ∀ {B : Set ℝ≥0}, MeasurableSet B →
      ν B = ∫⁻ s in B, ENNReal.ofReal (ρ s) ∂nnrealLebesgue)
    (t : ℝ≥0) (m : ℕ) :
    |(∫ s, tentOuter t m s ∂ν) - ∫ u in (0 : ℝ)..(t : ℝ), ρ (Real.toNNReal u)| ≤
      ((m : ℝ) + 1)⁻¹ := by
  let δ : ℝ≥0 := ⟨((m : ℝ) + 1)⁻¹, by positivity⟩
  have hcont : Continuous (fun u : ℝ ↦ tentOuter t m (Real.toNNReal u)) :=
    (map_continuous (tentOuter t m)).comp continuous_real_toNNReal
  have h1 := integral_cc_of_nnrealDensity hρm hρ0 hν (tentOuter t m) (T := t + δ) fun s hs ↦ by
    have hs' : ((t + δ : ℝ≥0) : ℝ) < (s : ℝ) := NNReal.coe_lt_coe.mpr hs
    rw [NNReal.coe_add] at hs'
    exact tentOuter_eq_zero_of_gt hs'
  rw [h1, ← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_nnrealDensity_mul hρm hρ0 hρ1 hcont 0 (t : ℝ))
    (intervalIntegrable_nnrealDensity_mul hρm hρ0 hρ1 hcont (t : ℝ) ((t + δ : ℝ≥0) : ℝ))]
  have hleft : (∫ u in (0 : ℝ)..(t : ℝ), ρ (Real.toNNReal u) * tentOuter t m (Real.toNNReal u)) =
      ∫ u in (0 : ℝ)..(t : ℝ), ρ (Real.toNNReal u) :=
    intervalIntegral.integral_congr fun u hu ↦ by
      rw [uIcc_of_le (NNReal.coe_nonneg t)] at hu
      rw [tentOuter_eq_one_of_le m (Real.toNNReal_le_iff_le_coe.mpr hu.2), mul_one]
  rw [hleft, add_sub_cancel_left, NNReal.coe_add, ← Real.norm_eq_abs]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun u ↦ ρ (Real.toNNReal u) * tentOuter t m (Real.toNNReal u))
    (a := (t : ℝ)) (b := (t : ℝ) + (δ : ℝ)) (C := 1) fun u _ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ0 _),
        abs_of_nonneg (tentOuter_bounds t m (Real.toNNReal u)).1]
      exact (mul_le_of_le_one_right (hρ0 _) (tentOuter_bounds t m _).2).trans (hρ1 _)
  rwa [add_sub_cancel_left, abs_of_nonneg (NNReal.coe_nonneg δ), one_mul] at hb

end WeakLimitHelpers

/-! ### 4. Weak-Limit Characterization Predicate for Lemma 4.4 -/

section WeakLimitCharacterizationSection

/-- Pointwise properties `(a)`–`(g)` of Lemma 4.4 satisfied $Q^*$-almost
surely by any weak limit point $z \in \text{ControlledTupleSpace } S$. -/
structure WeakLimitCharacterization {S : Type*} [Fintype S] [TopologicalSpace S]
    [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S]
    (G : ProbabilityMeasure S → Matrix S S ℝ) (A : Matrix S S ℝ) (x₀ : S)
    (z : ControlledTupleSpace S) : Prop where
  /-- **(a)** (`\ref{lem:chara}`): Disintegration of $\check\Lambda^*$ with respect to
  `nnrealLebesgue` via the measurable kernel `disintegrateLambda x₀ (tupleLambda z)`. -/
  lambda_disintegration : ∀ (x : S) {B : Set ℝ≥0}, MeasurableSet B →
    (tupleLambda z : Measure (S × ℝ≥0)) ({x} ×ˢ B) =
      ∫⁻ s in B, ENNReal.ofReal (probMass (disintegrateLambda x₀ (tupleLambda z) s) x)
        ∂nnrealLebesgue
  /-- **(b)** (`\ref{lem:charb}`, `\eqref{eq:eq617}`): Integral evolution of $\check{\mathbf{L}}^*$
  driven by $\check\Lambda^*$. -/
  evol_L : ∀ (t : ℝ≥0) (x : S),
    probMass (tupleL z t) x = probMass (tupleL z 0) x -
      (∫ s in Icc (0 : ℝ) t,
        probMass (disintegrateLambda x₀ (tupleLambda z) (Real.toNNReal s)) x) +
      ∫ s in Icc (0 : ℝ) t, probMass (tupleL z (Real.toNNReal s)) x
  /-- **(c)** (`\ref{lem:charc}`): Marginal identities
  $\beta^*_{(1, 3)} = \beta^*_{(2, 3)} = \theta^*_{(1, 3)} = \gamma^*$. -/
  marginals_eq :
    marginal13Prob (tupleBeta z) = tupleGamma z ∧
    marginal23Prob (tupleBeta z) = tupleGamma z ∧
    marginal13Prob (tupleTheta z) = tupleGamma z
  /-- **(d)** (`\ref{lem:chard}`): Representation $\gamma^*(\{x\} \times B) =
  \int_B e^{-s} \check\Lambda^*(x \mid s)\,ds$. -/
  gamma_eq : ∀ (x : S) {B : Set ℝ≥0}, MeasurableSet B →
    (tupleGamma z : Measure (S × ℝ≥0)) ({x} ×ˢ B) =
      ∫⁻ s in B, ENNReal.ofReal
        (Real.exp (-(s : ℝ)) * probMass (disintegrateLambda x₀ (tupleLambda z) s) x)
        ∂nnrealLebesgue
  /-- **(e)** (`\ref{lem:chare}`): Off-$A_+$ support vanishing
  $\beta^*(\{x\} \times \{y\} \times B) = 0$ for $(x, y) \notin A_+$. -/
  beta_off_posSupport : ∀ p ∉ posSupport A, ∀ {B : Set ℝ≥0}, MeasurableSet B →
    (tupleBeta z : Measure (S × S × ℝ≥0)) ({p.1} ×ˢ ({p.2} ×ˢ B)) = 0
  /-- **(f)** (`\ref{lem:charf}`): Representation $\theta^*(\{x\} \times \{y\} \times B) =
  \int_B e^{-s} \check\Lambda^*(x \mid s) G(\check{\mathbf{L}}^*(s))_{x, y}\,ds$. -/
  theta_eq : ∀ (x y : S) {B : Set ℝ≥0}, MeasurableSet B →
    (tupleTheta z : Measure (S × S × ℝ≥0)) ({x} ×ˢ ({y} ×ˢ B)) =
      ∫⁻ s in B, ENNReal.ofReal (Real.exp (-(s : ℝ)) *
        probMass (disintegrateLambda x₀ (tupleLambda z) s) x * G (tupleL z s) x y)
        ∂nnrealLebesgue
  /-- **(g)** (`\ref{lem:charg}`): Marginal balance $(\check{\boldsymbol{\mathcal{T}}}^*(t))_{(1)} =
  (\check{\boldsymbol{\mathcal{T}}}^*(t))_{(2)} = \check{\mathbf{L}}^*(t)$, off-$A_+$ vanishing,
  and $2$-Lipschitz regularity of $\check{\boldsymbol{\mathcal{T}}}^*$. -/
  traj_T :
    (∀ t : ℝ≥0, fstProb (tupleT z t) = tupleL z t ∧ sndProb (tupleT z t) = tupleL z t) ∧
    (∀ t : ℝ≥0, ∀ p ∉ posSupport A, probMass (tupleT z t) p = 0) ∧
    (∀ s t : ℝ≥0, l1Dist (tupleT z t) (tupleT z s) ≤ 2 * |(t : ℝ) - (s : ℝ)|)

section WeakLimitAux

variable {S : Type*} [Fintype S] [TopologicalSpace S] [DiscreteTopology S]
  [MeasurableSpace S] [BorelSpace S]

/-- Indicator density on $\mathbb{R}_{\ge 0}$ of the single-state slice of $\check\Lambda^n$. -/
noncomputable def rhoLambda {Ω' : Type*} (Xbar : ℕ → Ω' → S) (n : ℕ) (ω : Ω')
    (x : S) (s : ℝ≥0) : ℝ :=
  {u : ℝ≥0 | (u : ℝ) < harmonicTime n ∧
    Xbar (stepIndex (harmonicTime n - (u : ℝ)) + 1) ω = x}.indicator (1 : ℝ≥0 → ℝ) s

omit [Fintype S] [TopologicalSpace S] [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S] in
theorem rhoLambda_apply {Ω' : Type*} (Xbar : ℕ → Ω' → S) (n : ℕ) (ω : Ω') (x : S) (s : ℝ≥0) :
    rhoLambda Xbar n ω x s = {u : ℝ≥0 | (u : ℝ) < harmonicTime n ∧
      Xbar (stepIndex (harmonicTime n - (u : ℝ)) + 1) ω = x}.indicator (1 : ℝ≥0 → ℝ) s := rfl

omit [Fintype S] [TopologicalSpace S] [DiscreteTopology S] [BorelSpace S] in
theorem measurable_rhoLambda [MeasurableSingletonClass S] {Ω' : Type*}
    (Xbar : ℕ → Ω' → S) (n : ℕ) (ω : Ω') (x : S) : Measurable (rhoLambda Xbar n ω x) :=
  measurable_const.indicator ((measurableSet_lt measurable_coe_nnreal_real measurable_const).inter
    (((Measurable.of_discrete (f := fun j ↦ Xbar (j + 1) ω)).comp
      (measurable_stepIndex.comp (measurable_const.sub measurable_coe_nnreal_real)))
      (measurableSet_singleton x)))

omit [Fintype S] [TopologicalSpace S] [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S] in
theorem rhoLambda_bounds {Ω' : Type*} (Xbar : ℕ → Ω' → S) (n : ℕ) (ω : Ω')
    (x : S) (s : ℝ≥0) : 0 ≤ rhoLambda Xbar n ω x s ∧ rhoLambda Xbar n ω x s ≤ 1 := by
  dsimp [rhoLambda]
  by_cases h : (s : ℝ) < harmonicTime n ∧
    Xbar (stepIndex (harmonicTime n - (s : ℝ)) + 1) ω = x <;> simp [h]

omit [Fintype S] in
theorem fiberMeasure1_controlledRevLambda_eq [Finite S] {Ω' : Type*} (Xbar : ℕ → Ω' → S) (n : ℕ)
    (ω : Ω') (x : S) {B : Set ℝ≥0} (hB : MeasurableSet B) :
    (fiberMeasure1 (controlledRevLambda Xbar n ω : Measure (S × ℝ≥0)) x : Measure ℝ≥0) B =
      ∫⁻ s in B, ENNReal.ofReal (rhoLambda Xbar n ω x s) ∂nnrealLebesgue := by
  rw [fiberMeasure1_apply _ x hB]
  change controlledRevLambdaMeasure Xbar n ω ({x} ×ˢ B) = _
  rw [controlledRevLambdaMeasure_apply_singleton_prod Xbar n ω x hB]
  refine setLIntegral_congr_fun hB fun s _ ↦ ?_
  dsimp [rhoLambda]
  by_cases h : (s : ℝ) < harmonicTime n ∧ Xbar (stepIndex (harmonicTime n - (s : ℝ)) + 1) ω = x <;>
    simp [h]

omit [Fintype S] in
/-- Second-marginal projection of $\Lambda \in \mathcal{M}(S \times \mathbb{R}_{\ge 0})$ as a
`LocallyFiniteMeasure ℝ≥0`. -/
noncomputable def sndLambdaLFM [Finite S] (Λ : LocallyFiniteMeasure (S × ℝ≥0)) :
    LocallyFiniteMeasure ℝ≥0 :=
  ⟨(Λ : Measure (S × ℝ≥0)).map Prod.snd, ⟨fun t ↦ by
    refine ⟨Iio (t + 1), isOpen_Iio.mem_nhds (lt_add_one t), ?_⟩
    rw [Measure.map_apply measurable_snd isOpen_Iio.measurableSet]
    have hsub : Prod.snd ⁻¹' Iio (t + 1) ⊆ (univ : Set S) ×ˢ Icc (0 : ℝ≥0) (t + 1) :=
      fun ⟨_, s⟩ hs ↦ ⟨trivial, bot_le, le_of_lt hs⟩
    exact (measure_mono hsub).trans_lt (isCompact_univ.prod isCompact_Icc).measure_lt_top⟩⟩

omit [Fintype S] in
theorem continuous_intL [Finite S] (t : ℝ≥0) (x : S) :
    Continuous (fun L : C(ℝ≥0, ProbabilityMeasure S) ↦
      ∫ u in (0 : ℝ)..(t : ℝ), probMass (L (Real.toNNReal u)) x) := by
  cases nonempty_fintype S
  let res : C(ℝ≥0, ProbabilityMeasure S) → C(Icc (0 : ℝ≥0) t, S → ℝ) :=
    ContinuousMap.restrict (Icc 0 t) ∘ probVecContinuousMap S
  have hres : Continuous res := (ContinuousMap.continuous_restrict (Icc 0 t)).comp
    (isClosedEmbedding_probVecContinuousMap S).continuous
  refine continuous_iff_continuousAt.mpr fun L₀ ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  refine (Metric.tendsto_nhds.mp hres.continuousAt (ε / ((t : ℝ) + 1))
    (div_pos hε (by positivity))).mono fun L hd ↦ ?_
  rw [dist_eq_norm] at hd
  have hcontL : ∀ M : C(ℝ≥0, ProbabilityMeasure S),
      Continuous (fun u : ℝ ↦ probMass (M (Real.toNNReal u)) x) :=
    fun M ↦ (continuous_probMass x).comp (M.continuous.comp continuous_real_toNNReal)
  rw [Real.dist_eq, ← intervalIntegral.integral_sub ((hcontL L).intervalIntegrable _ _)
    ((hcontL L₀).intervalIntegrable _ _), ← Real.norm_eq_abs]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun u : ℝ ↦ probMass (L (Real.toNNReal u)) x - probMass (L₀ (Real.toNNReal u)) x)
    (a := 0) (b := (t : ℝ)) (C := ‖res L - res L₀‖) fun u hu ↦ by
      rw [uIoc_of_le (NNReal.coe_nonneg t)] at hu
      have hmem : Real.toNNReal u ∈ Icc (0 : ℝ≥0) t :=
        ⟨bot_le, Real.toNNReal_le_iff_le_coe.mpr hu.2⟩
      change ‖((res L - res L₀) ⟨Real.toNNReal u, hmem⟩ : S → ℝ) x‖ ≤ _
      exact (norm_le_pi_norm ((res L - res L₀) ⟨Real.toNNReal u, hmem⟩ : S → ℝ) x).trans
        (ContinuousMap.norm_coe_le_norm (res L - res L₀) _)
  rw [sub_zero, abs_of_nonneg (NNReal.coe_nonneg t)] at hb
  calc ‖∫ u in (0 : ℝ)..(t : ℝ),
          (probMass (L (Real.toNNReal u)) x - probMass (L₀ (Real.toNNReal u)) x)‖
      ≤ ‖res L - res L₀‖ * (t : ℝ) := hb
    _ < (ε / ((t : ℝ) + 1)) * ((t : ℝ) + 1) := by
        nlinarith [NNReal.coe_nonneg t, norm_nonneg (res L - res L₀)]
    _ = ε := div_mul_cancel₀ ε (by positivity)

theorem dense_range_rat_toNNReal : Dense (Set.range fun q : ℚ ↦ Real.toNNReal (q : ℝ)) :=
  (Function.Surjective.denseRange fun t : ℝ≥0 ↦ ⟨(t : ℝ), Real.toNNReal_coe⟩).comp
    (Rat.denseRange_cast (𝕜 := ℝ)) continuous_real_toNNReal

end WeakLimitAux
end WeakLimitCharacterizationSection
end Papers.arxiv_2304_01384
