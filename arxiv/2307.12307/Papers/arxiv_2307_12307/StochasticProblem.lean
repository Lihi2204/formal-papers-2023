module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bojiang Li, Wen Chen, Zhendong Li, Qingqing
   Wu, Nan Cheng, Changle Li, Linglong Dai, "Robust Weighted Sum-Rate Maximization for
   Transmissive RIS Transmitter Enabled RSMA Networks", arXiv:2307.12307 (v1),
   https://arxiv.org/abs/2307.12307v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_12307/README.md.
-/

public import Papers.arxiv_2307_12307.SystemModel
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Imperfect CSI Model and Stochastic Problem (P1)

Formalization of the imperfect channel state information (CSI) model, ergodic and conditional
average rates, and the stochastic weighted average sum rate (WASR) maximization problem (P1) from
`arXiv:2307.12307v1` (Section II.A–II.B, Eqs. (5)–(7f)):

- **Imperfect CSI probability space (`ImperfectCSIModel`, `ImperfectCSIModel.trueChannel`)**:
  probability space `(Ω, F, P)` equipped with a channel-estimate sub-σ-algebra `F_est ≤ F`,
  `F_est`-measurable channel estimates `\hat{h}_k`, and `F`-measurable estimation errors
  `\tilde{h}_k`, yielding true channels `h_k = \hat{h}_k + \tilde{h}_k` (Eq. (5)), together with
  its canonical product-space instantiation `ImperfectCSIModel.ofProd`.
- **CSCG error instantiation (`cscgCoordLaw`, `cscgVectorLaw`, `cscgChannelLaw`)**: circularly
  symmetric complex Gaussian (CSCG) channel estimation error distribution
  `\tilde{h}_k ~ CN(0, σ_k^2 I)` with independent real and imaginary Gaussian coordinates,
  together with its finite second-moment proof `integrable_cscgChannelLaw_sq`.
- **Measurability and second-moment integrability**: measurability of `h_k ↦ commonRate σ2 h_k p F`
  and `h_k ↦ privateRate σ2 h_k p F k`, and Bochner integrability under finite second moments of
  `‖h_k‖^2` (`integrable_commonRate_of_secondMoment`, `integrable_privateRate_of_secondMoment`,
  `integrable_privateRate_policy_of_secondMoment`).
- **Conditional short-term average rates and WESR equivalence**: conditional expectations
  `avgCommonRate` and `avgPrivateRate` given `F_est`, weighted ergodic sum rate `wesr` (Eq. (6)),
  expected conditional WASR `wasrFromCondExp`, and total-expectation identities
  `wesr_eq_wasrFromCondExp` and `wesr_policy_eq_wasr_policy`.
- **Conditional-law average rates and Problem (P1)**: `condAvgCommonRate`, `condAvgPrivateRate`,
  `condChannelLaw`, additive shift formula `condAvgRate_map_add`, objective `wasr` (Eq. (7a)),
  feasibility `IsP1Feasible` (Eqs. (7b)–(7f)), `p1FeasibleSet`, `p1OptimalValue`, finite
  second-moment upper bound `wasr_le_upperBound_of_secondMoment`, and non-vacuity on
  non-degenerate multi-user channels (`exists_nondegenerate_p1Feasible`).

## Main declarations

- `ImperfectCSIModel`, `ImperfectCSIModel.isProb`, `ImperfectCSIModel.trueChannel`,
  `ImperfectCSIModel.trueChannel_def`, `ImperfectCSIModel.trueChannel_measurable`,
  `ImperfectCSIModel.ofProd`, `condChannelLaw`, `condChannelLaw_def`,
  `integrable_trueChannel_sq_ofProd`, `integrable_trueChannel_sq_ofProd_cscg`.
- `cscgCoordLaw`, `cscgVectorLaw`, `cscgChannelLaw`, `integrable_cscgChannelLaw_sq`.
- `measurable_commonRate`, `measurable_privateRate`, `integrable_commonRate_of_secondMoment`,
  `integrable_privateRate_of_secondMoment`, `integrable_privateRate_policy_of_secondMoment`.
- `avgCommonRate`, `avgCommonRate_def`, `avgPrivateRate`, `avgPrivateRate_def`, `wesr`, `wesr_def`,
  `wasrFromCondExp`, `wasrFromCondExp_def`, `wesr_eq_wasrFromCondExp`,
  `wesr_policy_eq_wasr_policy`.
- `condAvgCommonRate`, `condAvgCommonRate_def`, `condAvgPrivateRate`, `condAvgPrivateRate_def`,
  `condAvgRate_map_add`, `condAvgCommonRate_map_add`, `condAvgPrivateRate_map_add`,
  `wasr`, `wasr_def`, `IsP1Feasible`, `isP1Feasible_def`,
  `isP1Feasible_iff`, `p1FeasibleSet`, `p1OptimalValue`, `wasr_le_upperBound_of_secondMoment`,
  `bddAbove_wasr_on_p1FeasibleSet`, `wasr_le_p1OptimalValue`, `exists_nondegenerate_p1Feasible`.

## Source correspondence

- `arXiv:2307.12307v1`, Section II.A, Eq. (5): `ImperfectCSIModel`,
  `ImperfectCSIModel.trueChannel`, `ImperfectCSIModel.ofProd`, `cscgChannelLaw`,
  `integrable_cscgChannelLaw_sq`.
- `arXiv:2307.12307v1`, Section II.A, Eq. (6): `wesr`, `avgCommonRate`, `avgPrivateRate`,
  `wasrFromCondExp`, `wesr_eq_wasrFromCondExp`, `wesr_policy_eq_wasr_policy`.
- `arXiv:2307.12307v1`, Section II.B, Eqs. (7a)–(7f): `condChannelLaw`, `condAvgCommonRate`,
  `condAvgPrivateRate`, `wasr`, `IsP1Feasible`, `p1FeasibleSet`, `p1OptimalValue`,
  `wasr_le_upperBound_of_secondMoment`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_12307

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

/-! ### Borel Measurable Structures on Decision Variable Spaces -/

/-- Borel σ-algebra on `RISPrecoder N K` induced by its product topology. -/
instance instMeasurableSpaceRISPrecoder (N K : ℕ) :
    MeasurableSpace (RISPrecoder N K) := borel (RISPrecoder N K)

/-- `RISPrecoder N K` is a Borel space. -/
instance instBorelSpaceRISPrecoder (N K : ℕ) :
    BorelSpace (RISPrecoder N K) := ⟨rfl⟩

/-- `RISPrecoder N K` has a second-countable topology. -/
instance instSecondCountableTopologyRISPrecoder (N K : ℕ) :
    SecondCountableTopology (RISPrecoder N K) :=
  (RISPrecoder.homeomorphPi N K).isEmbedding.secondCountableTopology

/-- Borel σ-algebra on `PowerAllocation K` induced by its product topology. -/
instance instMeasurableSpacePowerAllocation (K : ℕ) :
    MeasurableSpace (PowerAllocation K) := borel (PowerAllocation K)

/-- `PowerAllocation K` is a Borel space. -/
instance instBorelSpacePowerAllocation (K : ℕ) :
    BorelSpace (PowerAllocation K) := ⟨rfl⟩

/-- `PowerAllocation K` has a second-countable topology. -/
instance instSecondCountableTopologyPowerAllocation (K : ℕ) :
    SecondCountableTopology (PowerAllocation K) :=
  (PowerAllocation.homeomorphProd K).isEmbedding.secondCountableTopology

/-- Borel σ-algebra on `CommonRateAllocation K` induced by its product topology. -/
instance instMeasurableSpaceCommonRateAllocation (K : ℕ) :
    MeasurableSpace (CommonRateAllocation K) := borel (CommonRateAllocation K)

/-- `CommonRateAllocation K` is a Borel space. -/
instance instBorelSpaceCommonRateAllocation (K : ℕ) :
    BorelSpace (CommonRateAllocation K) := ⟨rfl⟩

/-- `CommonRateAllocation K` has a second-countable topology. -/
instance instSecondCountableTopologyCommonRateAllocation (K : ℕ) :
    SecondCountableTopology (CommonRateAllocation K) :=
  (CommonRateAllocation.homeomorphFun K).isEmbedding.secondCountableTopology

/-! ### Imperfect CSI Probability Model (Section II.A, Eq. (5)) -/

/-- Probability-space model of imperfect channel state information (CSI) for `N` RIS sub-arrays
and `K` users (Eq. (5)): `h_k(ω) = \hat{h}_k(ω) + \tilde{h}_k(ω)`, where `\hat{h}_k` is
measurable with respect to the channel-estimate sub-σ-algebra `estimateSubAlgebra ≤ mΩ`
and `\tilde{h}_k` is measurable with respect to the ambient σ-algebra `mΩ`. -/
structure ImperfectCSIModel (Ω : Type*) [mΩ : MeasurableSpace Ω] (N K : ℕ) where
  /-- Underlying probability measure on the sample space `Ω`. -/
  measure : Measure Ω
  /-- Proof that `measure` is a probability measure. -/
  isProb : IsProbabilityMeasure measure
  /-- Sub-σ-algebra generated by the instantaneous channel estimates `\hat{h}`. -/
  estimateSubAlgebra : MeasurableSpace Ω
  /-- Containment `estimateSubAlgebra ≤ mΩ`. -/
  subAlgebra_le : estimateSubAlgebra ≤ mΩ
  /-- Estimated instantaneous channel vector `\hat{h}_k(ω) ∈ ℂ^N` of user `k`. -/
  channelEst : Fin K → Ω → EuclideanSpace ℂ (Fin N)
  /-- Channel estimation error vector `\tilde{h}_k(ω) ∈ ℂ^N` of user `k`. -/
  channelErr : Fin K → Ω → EuclideanSpace ℂ (Fin N)
  /-- `estimateSubAlgebra`-measurability of each user's channel estimate `\hat{h}_k`. -/
  channelEst_measurable : ∀ k, Measurable[estimateSubAlgebra] (channelEst k)
  /-- Ambient measurability of each user's channel estimation error `\tilde{h}_k`. -/
  channelErr_measurable : ∀ k, Measurable[mΩ] (channelErr k)

attribute [scoped instance] ImperfectCSIModel.isProb

/-- True channel vector `h_k(ω) = \hat{h}_k(ω) + \tilde{h}_k(ω)` of user `k` (Eq. (5)). -/
def ImperfectCSIModel.trueChannel {Ω : Type*} [MeasurableSpace Ω] {N K : ℕ}
    (csi : ImperfectCSIModel Ω N K) (k : Fin K) (ω : Ω) : EuclideanSpace ℂ (Fin N) :=
  csi.channelEst k ω + csi.channelErr k ω

/-- Definitional equality for `ImperfectCSIModel.trueChannel`. -/
theorem ImperfectCSIModel.trueChannel_def {Ω : Type*} [MeasurableSpace Ω] {N K : ℕ}
    (csi : ImperfectCSIModel Ω N K) (k : Fin K) (ω : Ω) :
    csi.trueChannel k ω = csi.channelEst k ω + csi.channelErr k ω := rfl

/-- Ambient measurability of the true channel `ω ↦ csi.trueChannel k ω`. -/
@[fun_prop]
theorem ImperfectCSIModel.trueChannel_measurable {Ω : Type*} [MeasurableSpace Ω] {N K : ℕ}
    (csi : ImperfectCSIModel Ω N K) (k : Fin K) :
    Measurable (csi.trueChannel k) :=
  ((csi.channelEst_measurable k).mono csi.subAlgebra_le le_rfl).add
    (csi.channelErr_measurable k)

/-- Canonical product-space instantiation of `ImperfectCSIModel` on
`ChannelEnsemble N K × ChannelEnsemble N K`, where the first coordinate is the channel estimate
`\hat{h}`, the second coordinate is the estimation error `\tilde{h}`, and `estimateSubAlgebra`
is the σ-algebra generated by `\hat{h}`. -/
def ImperfectCSIModel.ofProd (N K : ℕ)
    (estLaw errLaw : Measure (ChannelEnsemble N K))
    [IsProbabilityMeasure estLaw] [IsProbabilityMeasure errLaw] :
    ImperfectCSIModel (ChannelEnsemble N K × ChannelEnsemble N K) N K where
  measure := estLaw.prod errLaw
  isProb := inferInstance
  estimateSubAlgebra := MeasurableSpace.comap Prod.fst inferInstance
  subAlgebra_le := measurable_fst.comap_le
  channelEst k ω := ω.1 k
  channelErr k ω := ω.2 k
  channelEst_measurable k := (measurable_pi_apply k).comp (comap_measurable Prod.fst)
  channelErr_measurable k := (measurable_pi_apply k).comp measurable_snd

/-- Definitional measure projection for `ImperfectCSIModel.ofProd`. -/
@[simp]
theorem ImperfectCSIModel.ofProd_measure {N K : ℕ}
    (estLaw errLaw : Measure (ChannelEnsemble N K))
    [IsProbabilityMeasure estLaw] [IsProbabilityMeasure errLaw] :
    (ImperfectCSIModel.ofProd N K estLaw errLaw).measure = estLaw.prod errLaw := rfl

/-- Definitional sub-σ-algebra projection for `ImperfectCSIModel.ofProd`. -/
@[simp]
theorem ImperfectCSIModel.ofProd_estimateSubAlgebra {N K : ℕ}
    (estLaw errLaw : Measure (ChannelEnsemble N K))
    [IsProbabilityMeasure estLaw] [IsProbabilityMeasure errLaw] :
    (ImperfectCSIModel.ofProd N K estLaw errLaw).estimateSubAlgebra =
      MeasurableSpace.comap Prod.fst inferInstance := rfl

/-- Definitional channel-estimate projection for `ImperfectCSIModel.ofProd`. -/
@[simp]
theorem ImperfectCSIModel.ofProd_channelEst {N K : ℕ}
    (estLaw errLaw : Measure (ChannelEnsemble N K))
    [IsProbabilityMeasure estLaw] [IsProbabilityMeasure errLaw]
    (k : Fin K) (ω : ChannelEnsemble N K × ChannelEnsemble N K) :
    (ImperfectCSIModel.ofProd N K estLaw errLaw).channelEst k ω = ω.1 k := rfl

/-- Definitional channel-error projection for `ImperfectCSIModel.ofProd`. -/
@[simp]
theorem ImperfectCSIModel.ofProd_channelErr {N K : ℕ}
    (estLaw errLaw : Measure (ChannelEnsemble N K))
    [IsProbabilityMeasure estLaw] [IsProbabilityMeasure errLaw]
    (k : Fin K) (ω : ChannelEnsemble N K × ChannelEnsemble N K) :
    (ImperfectCSIModel.ofProd N K estLaw errLaw).channelErr k ω = ω.2 k := rfl

/-- Definitional true-channel evaluation for `ImperfectCSIModel.ofProd`. -/
@[simp]
theorem ImperfectCSIModel.ofProd_trueChannel {N K : ℕ}
    (estLaw errLaw : Measure (ChannelEnsemble N K))
    [IsProbabilityMeasure estLaw] [IsProbabilityMeasure errLaw]
    (k : Fin K) (ω : ChannelEnsemble N K × ChannelEnsemble N K) :
    (ImperfectCSIModel.ofProd N K estLaw errLaw).trueChannel k ω = ω.1 k + ω.2 k := rfl

/-! ### CSCG Estimation Error Law and Second-Moment Integrability -/

private lemma measurable_realProdToComplex :
    Measurable (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) :=
  ((Complex.continuous_ofReal.comp continuous_fst).add
    ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).measurable

private lemma norm_sq_realProdToComplex (p : ℝ × ℝ) :
    ‖(p.1 : ℂ) + (p.2 : ℂ) * Complex.I‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I,
    Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs]

/-- Circularly symmetric complex Gaussian (CSCG) scalar distribution `CN(0, σ_err2)` on `ℂ`,
realized with independent real and imaginary coordinates `N(0, σ_err2 / 2)`. -/
def cscgCoordLaw (σ_err2 : ℝ) : Measure ℂ :=
  let g := ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σ_err2 / 2))
  (g.prod g).map (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I)

/-- Definitional equality for `cscgCoordLaw`. -/
theorem cscgCoordLaw_def (σ_err2 : ℝ) :
    cscgCoordLaw σ_err2 =
      ((ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σ_err2 / 2))).prod
        (ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σ_err2 / 2)))).map
        (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) := rfl

/-- `cscgCoordLaw σ_err2` is a probability measure on `ℂ`. -/
theorem isProbabilityMeasure_cscgCoordLaw (σ_err2 : ℝ) :
    IsProbabilityMeasure (cscgCoordLaw σ_err2) := by
  let g := ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σ_err2 / 2))
  have : IsProbabilityMeasure (g.prod g) := inferInstance
  exact (Measure.isProbabilityMeasure_map_iff measurable_realProdToComplex.aemeasurable).mpr this

/-- Finite second moment of `cscgCoordLaw σ_err2` on `ℂ`. -/
theorem integrable_cscgCoordLaw_sq (σ_err2 : ℝ) :
    Integrable (fun z : ℂ => ‖z‖ ^ 2) (cscgCoordLaw σ_err2) := by
  let g := ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σ_err2 / 2))
  have : IsProbabilityMeasure g := inferInstance
  have hg : Integrable (fun x : ℝ => ‖x‖ ^ 2) g := by
    simpa [Real.norm_eq_abs, sq_abs] using (ProbabilityTheory.memLp_id_gaussianReal 2).integrable_sq
  have h1 : Integrable (fun p : ℝ × ℝ => ‖p.1‖ ^ 2) (g.prod g) := hg.comp_fst g
  have h2 : Integrable (fun p : ℝ × ℝ => ‖p.2‖ ^ 2) (g.prod g) := hg.comp_snd g
  have hsum : Integrable (fun p : ℝ × ℝ => ‖(p.1 : ℂ) + (p.2 : ℂ) * Complex.I‖ ^ 2)
      (g.prod g) := by
    simp_rw [norm_sq_realProdToComplex]
    exact h1.add h2
  rw [cscgCoordLaw_def]
  exact (integrable_map_measure (continuous_norm.pow 2).measurable.aestronglyMeasurable
    measurable_realProdToComplex.aemeasurable).mpr hsum

/-- Circularly symmetric complex Gaussian (CSCG) error vector distribution `CN(0, σ_err2 I_N)` on
`EuclideanSpace ℂ (Fin N)` with independent `cscgCoordLaw σ_err2` coordinates. -/
def cscgVectorLaw (N : ℕ) (σ_err2 : ℝ) : Measure (EuclideanSpace ℂ (Fin N)) :=
  (Measure.pi fun _ : Fin N => cscgCoordLaw σ_err2).map (EuclideanSpace.equiv (Fin N) ℂ).symm

/-- Definitional equality for `cscgVectorLaw`. -/
theorem cscgVectorLaw_def (N : ℕ) (σ_err2 : ℝ) :
    cscgVectorLaw N σ_err2 =
      (Measure.pi fun _ : Fin N => cscgCoordLaw σ_err2).map
        (EuclideanSpace.equiv (Fin N) ℂ).symm := rfl

/-- `cscgVectorLaw N σ_err2` is a probability measure on `EuclideanSpace ℂ (Fin N)`. -/
theorem isProbabilityMeasure_cscgVectorLaw (N : ℕ) (σ_err2 : ℝ) :
    IsProbabilityMeasure (cscgVectorLaw N σ_err2) := by
  have : ∀ _ : Fin N, IsProbabilityMeasure (cscgCoordLaw σ_err2) :=
    fun _ => isProbabilityMeasure_cscgCoordLaw σ_err2
  have hmeas : Measurable (EuclideanSpace.equiv (Fin N) ℂ).symm :=
    (EuclideanSpace.equiv (Fin N) ℂ).symm.continuous.measurable
  exact (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance

/-- Finite second moment `∫ ‖v‖^2 < ∞` for `cscgVectorLaw N σ_err2`. -/
theorem integrable_cscgVectorLaw_sq (N : ℕ) (σ_err2 : ℝ) :
    Integrable (fun v : EuclideanSpace ℂ (Fin N) => ‖v‖ ^ 2) (cscgVectorLaw N σ_err2) := by
  have : IsProbabilityMeasure (cscgCoordLaw σ_err2) := isProbabilityMeasure_cscgCoordLaw σ_err2
  have hmeas : Measurable (EuclideanSpace.equiv (Fin N) ℂ).symm :=
    (EuclideanSpace.equiv (Fin N) ℂ).symm.continuous.measurable
  have hcoord : ∀ n : Fin N,
      Integrable (fun x : Fin N → ℂ => ‖x n‖ ^ 2)
        (Measure.pi fun _ : Fin N => cscgCoordLaw σ_err2) := fun n =>
    (measurePreserving_eval (fun _ : Fin N => cscgCoordLaw σ_err2) n).integrable_comp_of_integrable
      (integrable_cscgCoordLaw_sq σ_err2)
  have hpi : Integrable (fun x : Fin N → ℂ =>
      ‖(EuclideanSpace.equiv (Fin N) ℂ).symm x‖ ^ 2)
      (Measure.pi fun _ : Fin N => cscgCoordLaw σ_err2) := by
    have hnorm : ∀ x : Fin N → ℂ,
        ‖(EuclideanSpace.equiv (Fin N) ℂ).symm x‖ ^ 2 = ∑ n : Fin N, ‖x n‖ ^ 2 := fun x => by
      rw [EuclideanSpace.norm_sq_eq]
      rfl
    simp_rw [hnorm]
    exact integrable_finsetSum Finset.univ fun n _ => hcoord n
  rw [cscgVectorLaw_def]
  exact (integrable_map_measure (continuous_norm.pow 2).measurable.aestronglyMeasurable
    hmeas.aemeasurable).mpr hpi

/-- Independent per-user CSCG channel estimation error distribution
`\tilde{h}_k ~ CN(0, σ_err2 k I_N)` on `ChannelEnsemble N K` (Section II.A, Eq. (5)). -/
def cscgChannelLaw (N : ℕ) {K : ℕ} (σ_err2 : Fin K → ℝ) : Measure (ChannelEnsemble N K) :=
  Measure.pi fun k : Fin K => cscgVectorLaw N (σ_err2 k)

/-- Definitional equality for `cscgChannelLaw`. -/
theorem cscgChannelLaw_def (N : ℕ) {K : ℕ} (σ_err2 : Fin K → ℝ) :
    cscgChannelLaw N σ_err2 = Measure.pi fun k : Fin K => cscgVectorLaw N (σ_err2 k) := rfl

/-- `cscgChannelLaw N σ_err2` is a probability measure on `ChannelEnsemble N K`. -/
theorem isProbabilityMeasure_cscgChannelLaw (N : ℕ) {K : ℕ} (σ_err2 : Fin K → ℝ) :
    IsProbabilityMeasure (cscgChannelLaw N σ_err2) := by
  have : ∀ k : Fin K, IsProbabilityMeasure (cscgVectorLaw N (σ_err2 k)) :=
    fun k => isProbabilityMeasure_cscgVectorLaw N (σ_err2 k)
  rw [cscgChannelLaw_def]
  infer_instance

/-- Finite second moment `∫ ‖h k‖^2 < ∞` for every user `k` under `cscgChannelLaw N σ_err2`. -/
theorem integrable_cscgChannelLaw_sq (N : ℕ) {K : ℕ} (σ_err2 : Fin K → ℝ) (k : Fin K) :
    Integrable (fun h : ChannelEnsemble N K => ‖h k‖ ^ 2) (cscgChannelLaw N σ_err2) := by
  have : ∀ j : Fin K, IsProbabilityMeasure (cscgVectorLaw N (σ_err2 j)) :=
    fun j => isProbabilityMeasure_cscgVectorLaw N (σ_err2 j)
  rw [cscgChannelLaw_def]
  exact (measurePreserving_eval (fun j : Fin K => cscgVectorLaw N (σ_err2 j))
    k).integrable_comp_of_integrable (integrable_cscgVectorLaw_sq N (σ_err2 k))

/-- Finite coordinate second moments of `estLaw` and `errLaw` imply finite second moments for
`(ImperfectCSIModel.ofProd N K estLaw errLaw).trueChannel k`. -/
theorem integrable_trueChannel_sq_ofProd {N K : ℕ}
    (estLaw errLaw : Measure (ChannelEnsemble N K))
    [IsProbabilityMeasure estLaw] [IsProbabilityMeasure errLaw]
    (hest_mom : ∀ k, Integrable (fun h => ‖h k‖ ^ 2) estLaw)
    (herr_mom : ∀ k, Integrable (fun e => ‖e k‖ ^ 2) errLaw) (k : Fin K) :
    Integrable (fun ω => ‖(ImperfectCSIModel.ofProd N K estLaw errLaw).trueChannel k ω‖ ^ 2)
      (ImperfectCSIModel.ofProd N K estLaw errLaw).measure := by
  have h1 : Integrable (fun ω : ChannelEnsemble N K × ChannelEnsemble N K => ‖ω.1 k‖ ^ 2)
      (estLaw.prod errLaw) := (hest_mom k).comp_fst errLaw
  have h2 : Integrable (fun ω : ChannelEnsemble N K × ChannelEnsemble N K => ‖ω.2 k‖ ^ 2)
      (estLaw.prod errLaw) := (herr_mom k).comp_snd estLaw
  have hdom : Integrable (fun ω : ChannelEnsemble N K × ChannelEnsemble N K =>
      2 * ‖ω.1 k‖ ^ 2 + 2 * ‖ω.2 k‖ ^ 2) (estLaw.prod errLaw) :=
    (h1.const_mul 2).add (h2.const_mul 2)
  refine hdom.mono' ?_ ?_
  · exact ((continuous_norm.pow 2).measurable.comp
      ((ImperfectCSIModel.ofProd N K estLaw errLaw).trueChannel_measurable k)).aestronglyMeasurable
  · filter_upwards with ω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have htri : ‖ω.1 k + ω.2 k‖ ≤ ‖ω.1 k‖ + ‖ω.2 k‖ := norm_add_le _ _
    have hsq : (‖ω.1 k‖ + ‖ω.2 k‖) ^ 2 ≤ 2 * ‖ω.1 k‖ ^ 2 + 2 * ‖ω.2 k‖ ^ 2 := by
      nlinarith [sq_nonneg (‖ω.1 k‖ - ‖ω.2 k‖)]
    calc ‖(ImperfectCSIModel.ofProd N K estLaw errLaw).trueChannel k ω‖ ^ 2
        = ‖ω.1 k + ω.2 k‖ ^ 2 := rfl
      _ ≤ (‖ω.1 k‖ + ‖ω.2 k‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ 2 * ‖ω.1 k‖ ^ 2 + 2 * ‖ω.2 k‖ ^ 2 := hsq

/-- Under CSCG estimation errors `cscgChannelLaw N σ_err2`, finite second moments of `estLaw` imply
finite second moments for `trueChannel` in `ImperfectCSIModel.ofProd`. -/
theorem integrable_trueChannel_sq_ofProd_cscg {N K : ℕ}
    (estLaw : Measure (ChannelEnsemble N K)) [IsProbabilityMeasure estLaw]
    (σ_err2 : Fin K → ℝ)
    (hest_mom : ∀ k, Integrable (fun h => ‖h k‖ ^ 2) estLaw) (k : Fin K) :
    let : IsProbabilityMeasure (cscgChannelLaw N σ_err2) :=
      isProbabilityMeasure_cscgChannelLaw N σ_err2
    Integrable
      (fun ω =>
        ‖(ImperfectCSIModel.ofProd N K estLaw (cscgChannelLaw N σ_err2)).trueChannel k ω‖ ^ 2)
      (ImperfectCSIModel.ofProd N K estLaw (cscgChannelLaw N σ_err2)).measure := by
  have : IsProbabilityMeasure (cscgChannelLaw N σ_err2) :=
    isProbabilityMeasure_cscgChannelLaw N σ_err2
  exact integrable_trueChannel_sq_ofProd estLaw (cscgChannelLaw N σ_err2) hest_mom
    (integrable_cscgChannelLaw_sq N σ_err2) k

/-! ### Measurability and Second-Moment Integrability of Rates -/

private lemma continuous_finset_sum_local {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma measurable_joint_commonRate {N K : ℕ} (σ2 : ℝ) :
    Measurable (fun x : EuclideanSpace ℂ (Fin N) × PowerAllocation K × RISPrecoder N K =>
      commonRate σ2 x.1 x.2.1 x.2.2) := by
  have h1 : Continuous (fun x : EuclideanSpace ℂ (Fin N) × PowerAllocation K × RISPrecoder N K =>
      commonSignalPower x.1 x.2.1 x.2.2) := by
    simp only [commonSignalPower_def]
    exact ((PowerAllocation.continuous_common.comp continuous_fst).comp continuous_snd).mul
      (Complex.continuous_normSq.comp
        (continuous_fst.inner
          ((RISPrecoder.continuous_common.comp continuous_snd).comp continuous_snd)))
  have h2 : Continuous (fun x : EuclideanSpace ℂ (Fin N) × PowerAllocation K × RISPrecoder N K =>
      interfCommonPower σ2 x.1 x.2.1 x.2.2) := by
    simp only [interfCommonPower_def]
    refine Continuous.add ?_ continuous_const
    exact continuous_finset_sum_local Finset.univ
      (fun j (x : EuclideanSpace ℂ (Fin N) × PowerAllocation K × RISPrecoder N K) =>
        x.2.1.priv j * Complex.normSq ⟪x.1, x.2.2.priv j⟫_ℂ)
      fun j _ =>
        (((PowerAllocation.continuous_priv j).comp continuous_fst).comp continuous_snd).mul
          (Complex.continuous_normSq.comp
            (continuous_fst.inner
              (((RISPrecoder.continuous_priv j).comp continuous_snd).comp continuous_snd)))
  have hsinr : Measurable
      (fun x : EuclideanSpace ℂ (Fin N) × PowerAllocation K × RISPrecoder N K =>
        commonSINR σ2 x.1 x.2.1 x.2.2) := by
    simp only [commonSINR_def]
    exact h1.measurable.div h2.measurable
  simp only [commonRate_def, Real.logb]
  exact (Real.measurable_log.comp (measurable_const.add hsinr)).div_const _

private lemma measurable_joint_privateRate {N K : ℕ} (σ2 : ℝ) (k : Fin K) :
    Measurable (fun x : EuclideanSpace ℂ (Fin N) × PowerAllocation K × RISPrecoder N K =>
      privateRate σ2 x.1 x.2.1 x.2.2 k) := by
  have h1 : Continuous (fun x : EuclideanSpace ℂ (Fin N) × PowerAllocation K × RISPrecoder N K =>
      privateSignalPower x.1 x.2.1 x.2.2 k) := by
    simp only [privateSignalPower_def]
    exact (((PowerAllocation.continuous_priv k).comp continuous_fst).comp continuous_snd).mul
      (Complex.continuous_normSq.comp
        (continuous_fst.inner
          (((RISPrecoder.continuous_priv k).comp continuous_snd).comp continuous_snd)))
  have h2 : Continuous (fun x : EuclideanSpace ℂ (Fin N) × PowerAllocation K × RISPrecoder N K =>
      interfPrivatePower σ2 x.1 x.2.1 x.2.2 k) := by
    simp only [interfPrivatePower_def]
    refine Continuous.add ?_ continuous_const
    exact continuous_finset_sum_local (Finset.univ.erase k)
      (fun j (x : EuclideanSpace ℂ (Fin N) × PowerAllocation K × RISPrecoder N K) =>
        x.2.1.priv j * Complex.normSq ⟪x.1, x.2.2.priv j⟫_ℂ)
      fun j _ =>
        (((PowerAllocation.continuous_priv j).comp continuous_fst).comp continuous_snd).mul
          (Complex.continuous_normSq.comp
            (continuous_fst.inner
              (((RISPrecoder.continuous_priv j).comp continuous_snd).comp continuous_snd)))
  have hsinr : Measurable
      (fun x : EuclideanSpace ℂ (Fin N) × PowerAllocation K × RISPrecoder N K =>
        privateSINR σ2 x.1 x.2.1 x.2.2 k) := by
    simp only [privateSINR_def]
    exact h1.measurable.div h2.measurable
  simp only [privateRate_def, Real.logb]
  exact (Real.measurable_log.comp (measurable_const.add hsinr)).div_const _

/-- Measurability of `h_k ↦ commonRate σ2 h_k p F` on `EuclideanSpace ℂ (Fin N)`. -/
@[fun_prop]
theorem measurable_commonRate {N K : ℕ} (σ2 : ℝ) (p : PowerAllocation K) (F : RISPrecoder N K) :
    Measurable (fun h_k : EuclideanSpace ℂ (Fin N) => commonRate σ2 h_k p F) :=
  (measurable_joint_commonRate σ2).comp
    (measurable_id.prodMk (measurable_const.prodMk measurable_const))

/-- Measurability of `h_k ↦ privateRate σ2 h_k p F k` on `EuclideanSpace ℂ (Fin N)`. -/
@[fun_prop]
theorem measurable_privateRate {N K : ℕ} (σ2 : ℝ) (p : PowerAllocation K) (F : RISPrecoder N K)
    (k : Fin K) :
    Measurable (fun h_k : EuclideanSpace ℂ (Fin N) => privateRate σ2 h_k p F k) :=
  (measurable_joint_privateRate σ2 k).comp
    (measurable_id.prodMk (measurable_const.prodMk measurable_const))

/-- Bochner integrability of `ω ↦ commonRate σ2 (h ω) p F` whenever `‖h ω‖^2` is integrable,
`0 < σ2`, `p` is feasible, and `F` is unit-modulus. -/
theorem integrable_commonRate_of_secondMoment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N K : ℕ} {σ2 P_t : ℝ} (hσ : 0 < σ2) {p : PowerAllocation K} (hp : p.IsFeasible P_t)
    {F : RISPrecoder N K} (hF : F.IsUnitModulus) {h : Ω → EuclideanSpace ℂ (Fin N)}
    (hh : AEMeasurable h μ) (hmom : Integrable (fun ω => ‖h ω‖ ^ 2) μ) :
    Integrable (fun ω => commonRate σ2 (h ω) p F) μ := by
  have hdom : Integrable (fun ω => (P_t * N / (σ2 * Real.log 2)) * ‖h ω‖ ^ 2) μ :=
    hmom.const_mul _
  refine hdom.mono' ((measurable_commonRate σ2 p F).comp_aemeasurable hh).aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_of_nonneg (commonRate_nonneg hσ.le (h ω) hp.1 hp.2.1 F)]
  calc commonRate σ2 (h ω) p F
      ≤ P_t * N * ‖h ω‖ ^ 2 / (σ2 * Real.log 2) := commonRate_le_linear_bound hσ (h ω) hp hF
    _ = (P_t * N / (σ2 * Real.log 2)) * ‖h ω‖ ^ 2 := by ring

/-- Bochner integrability of `ω ↦ privateRate σ2 (h ω) p F k` whenever `‖h ω‖^2` is integrable,
`0 < σ2`, `p` is feasible, and `F` is unit-modulus. -/
theorem integrable_privateRate_of_secondMoment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N K : ℕ} {σ2 P_t : ℝ} (hσ : 0 < σ2) {p : PowerAllocation K} (hp : p.IsFeasible P_t)
    {F : RISPrecoder N K} (hF : F.IsUnitModulus) {h : Ω → EuclideanSpace ℂ (Fin N)}
    (hh : AEMeasurable h μ) (hmom : Integrable (fun ω => ‖h ω‖ ^ 2) μ) (k : Fin K) :
    Integrable (fun ω => privateRate σ2 (h ω) p F k) μ := by
  have hdom : Integrable (fun ω => (P_t * N / (σ2 * Real.log 2)) * ‖h ω‖ ^ 2) μ :=
    hmom.const_mul _
  refine hdom.mono'
    ((measurable_privateRate σ2 p F k).comp_aemeasurable hh).aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_of_nonneg (privateRate_nonneg hσ.le (h ω) hp.2.1 F k)]
  calc privateRate σ2 (h ω) p F k
      ≤ P_t * N * ‖h ω‖ ^ 2 / (σ2 * Real.log 2) := privateRate_le_linear_bound hσ (h ω) hp hF k
    _ = (P_t * N / (σ2 * Real.log 2)) * ‖h ω‖ ^ 2 := by ring

/-- Bochner integrability of policy-valued private rate `ω ↦ privateRate σ2 (h ω) (p ω) (F ω) k`
under finite second moment `‖h ω‖^2`, measurable feasible policies `(p, F)`, and `0 < σ2`. -/
theorem integrable_privateRate_policy_of_secondMoment {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {N K : ℕ} {σ2 P_t : ℝ} (hσ : 0 < σ2)
    {p : Ω → PowerAllocation K} (hp_meas : Measurable p) (hp_feas : ∀ ω, (p ω).IsFeasible P_t)
    {F : Ω → RISPrecoder N K} (hF_meas : Measurable F) (hF_unit : ∀ ω, (F ω).IsUnitModulus)
    {h : Ω → EuclideanSpace ℂ (Fin N)} (hh : Measurable h)
    (hmom : Integrable (fun ω => ‖h ω‖ ^ 2) μ) (k : Fin K) :
    Integrable (fun ω => privateRate σ2 (h ω) (p ω) (F ω) k) μ := by
  have hmeas : Measurable (fun ω => privateRate σ2 (h ω) (p ω) (F ω) k) :=
    (measurable_joint_privateRate σ2 k).comp (hh.prodMk (hp_meas.prodMk hF_meas))
  have hdom : Integrable (fun ω => (P_t * N / (σ2 * Real.log 2)) * ‖h ω‖ ^ 2) μ :=
    hmom.const_mul _
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_of_nonneg (privateRate_nonneg hσ.le (h ω) (hp_feas ω).2.1 (F ω) k)]
  calc privateRate σ2 (h ω) (p ω) (F ω) k
      ≤ P_t * N * ‖h ω‖ ^ 2 / (σ2 * Real.log 2) :=
        privateRate_le_linear_bound hσ (h ω) (hp_feas ω) (hF_unit ω) k
    _ = (P_t * N / (σ2 * Real.log 2)) * ‖h ω‖ ^ 2 := by ring

/-! ### Conditional Short-Term Average Rates and WESR–WASR Equivalence (Eq. (6)) -/

/-- Conditional short-term average common-stream rate
`\bar{R}_{c,k}(\hat{h}_k) = E[R_{c,k} | F_est]` at user `k` (Section II.A). -/
def avgCommonRate {Ω : Type*} [MeasurableSpace Ω] {N K : ℕ}
    (csi : ImperfectCSIModel Ω N K) (σ2 : ℝ) (p : PowerAllocation K) (F : RISPrecoder N K)
    (k : Fin K) : Ω → ℝ :=
  MeasureTheory.condExp csi.estimateSubAlgebra csi.measure
    (fun ω => commonRate σ2 (csi.trueChannel k ω) p F)

/-- Definitional equality for `avgCommonRate`. -/
theorem avgCommonRate_def {Ω : Type*} [MeasurableSpace Ω] {N K : ℕ}
    (csi : ImperfectCSIModel Ω N K) (σ2 : ℝ) (p : PowerAllocation K) (F : RISPrecoder N K)
    (k : Fin K) :
    avgCommonRate csi σ2 p F k =
      MeasureTheory.condExp csi.estimateSubAlgebra csi.measure
        (fun ω => commonRate σ2 (csi.trueChannel k ω) p F) := rfl

/-- Conditional short-term average private-stream rate
`\bar{R}_{p,k}(\hat{h}_k) = E[R_{p,k} | F_est]` at user `k` (Section II.A). -/
def avgPrivateRate {Ω : Type*} [MeasurableSpace Ω] {N K : ℕ}
    (csi : ImperfectCSIModel Ω N K) (σ2 : ℝ) (p : PowerAllocation K) (F : RISPrecoder N K)
    (k : Fin K) : Ω → ℝ :=
  MeasureTheory.condExp csi.estimateSubAlgebra csi.measure
    (fun ω => privateRate σ2 (csi.trueChannel k ω) p F k)

/-- Definitional equality for `avgPrivateRate`. -/
theorem avgPrivateRate_def {Ω : Type*} [MeasurableSpace Ω] {N K : ℕ}
    (csi : ImperfectCSIModel Ω N K) (σ2 : ℝ) (p : PowerAllocation K) (F : RISPrecoder N K)
    (k : Fin K) :
    avgPrivateRate csi σ2 p F k =
      MeasureTheory.condExp csi.estimateSubAlgebra csi.measure
        (fun ω => privateRate σ2 (csi.trueChannel k ω) p F k) := rfl

/-- Weighted ergodic sum rate `WESR = ∑ k, u_k E[R_{p,k}(h_k) + C_k]` for fixed
`(p, F, c)` (Eq. (6)). -/
def wesr {Ω : Type*} [MeasurableSpace Ω] {N K : ℕ}
    (csi : ImperfectCSIModel Ω N K) (σ2 : ℝ) (u : Fin K → ℝ)
    (p : PowerAllocation K) (F : RISPrecoder N K) (c : CommonRateAllocation K) : ℝ :=
  ∑ k : Fin K, u k *
    ∫ ω, (privateRate σ2 (csi.trueChannel k ω) p F k + c.rate k) ∂csi.measure

/-- Definitional equality for `wesr`. -/
theorem wesr_def {Ω : Type*} [MeasurableSpace Ω] {N K : ℕ}
    (csi : ImperfectCSIModel Ω N K) (σ2 : ℝ) (u : Fin K → ℝ)
    (p : PowerAllocation K) (F : RISPrecoder N K) (c : CommonRateAllocation K) :
    wesr csi σ2 u p F c =
      ∑ k : Fin K, u k *
        ∫ ω, (privateRate σ2 (csi.trueChannel k ω) p F k + c.rate k) ∂csi.measure := rfl

/-- Expected conditional-expectation weighted average sum rate (WASR)
`E[∑ k, u_k (\bar{R}_{p,k}(\hat{h}_k) + C_k)]` built from `avgPrivateRate`
(Section II.A–II.B). -/
def wasrFromCondExp {Ω : Type*} [MeasurableSpace Ω] {N K : ℕ}
    (csi : ImperfectCSIModel Ω N K) (σ2 : ℝ) (u : Fin K → ℝ)
    (p : PowerAllocation K) (F : RISPrecoder N K) (c : CommonRateAllocation K) : ℝ :=
  ∫ ω, ∑ k : Fin K, u k * (avgPrivateRate csi σ2 p F k ω + c.rate k) ∂csi.measure

/-- Definitional equality for `wasrFromCondExp`. -/
theorem wasrFromCondExp_def {Ω : Type*} [MeasurableSpace Ω] {N K : ℕ}
    (csi : ImperfectCSIModel Ω N K) (σ2 : ℝ) (u : Fin K → ℝ)
    (p : PowerAllocation K) (F : RISPrecoder N K) (c : CommonRateAllocation K) :
    wasrFromCondExp csi σ2 u p F c =
      ∫ ω, ∑ k : Fin K, u k * (avgPrivateRate csi σ2 p F k ω + c.rate k) ∂csi.measure := rfl

/-- Conditional expectation of the user sum rate `R_{p,k}(h_k) + C_k` equals
`E[R_{p,k}(h_k) | F_est] + C_k` a.e. when `(p, F, c)` is `F_est`-measurable. -/
theorem condExp_userSumRate_policy_ae {Ω : Type*} [MeasurableSpace Ω] {N K : ℕ}
    (csi : ImperfectCSIModel Ω N K) {σ2 P_t : ℝ} (hσ : 0 < σ2)
    {p : Ω → PowerAllocation K} (hp_meas : Measurable[csi.estimateSubAlgebra] p)
    (hp_feas : ∀ ω, (p ω).IsFeasible P_t)
    {F : Ω → RISPrecoder N K} (hF_meas : Measurable[csi.estimateSubAlgebra] F)
    (hF_unit : ∀ ω, (F ω).IsUnitModulus)
    {c : Ω → CommonRateAllocation K} (hc_meas : Measurable[csi.estimateSubAlgebra] c)
    (hc_int : ∀ k, Integrable (fun ω => (c ω).rate k) csi.measure)
    (hmom : ∀ k, Integrable (fun ω => ‖csi.trueChannel k ω‖ ^ 2) csi.measure) (k : Fin K) :
    MeasureTheory.condExp csi.estimateSubAlgebra csi.measure
        (fun ω => privateRate σ2 (csi.trueChannel k ω) (p ω) (F ω) k + (c ω).rate k)
      =ᵐ[csi.measure]
      fun ω => MeasureTheory.condExp csi.estimateSubAlgebra csi.measure
        (fun ω' => privateRate σ2 (csi.trueChannel k ω') (p ω') (F ω') k) ω +
        (c ω).rate k := by
  have hp_amb : Measurable p := hp_meas.mono csi.subAlgebra_le le_rfl
  have hF_amb : Measurable F := hF_meas.mono csi.subAlgebra_le le_rfl
  have hpriv_int :
      Integrable (fun ω => privateRate σ2 (csi.trueChannel k ω) (p ω) (F ω) k) csi.measure :=
    integrable_privateRate_policy_of_secondMoment hσ hp_amb hp_feas hF_amb hF_unit
      (csi.trueChannel_measurable k) (hmom k) k
  have hc_sm : StronglyMeasurable[csi.estimateSubAlgebra] (fun ω => (c ω).rate k) :=
    ((CommonRateAllocation.continuous_rate k).measurable.comp hc_meas).stronglyMeasurable
  have hadd := MeasureTheory.condExp_add hpriv_int (hc_int k) csi.estimateSubAlgebra
  filter_upwards [hadd] with ω hω
  change csi.measure[(fun ω => privateRate σ2 (csi.trueChannel k ω) (p ω) (F ω) k) +
      (fun ω => (c ω).rate k) | csi.estimateSubAlgebra] ω = _
  rw [hω, Pi.add_apply,
    MeasureTheory.condExp_of_stronglyMeasurable csi.subAlgebra_le hc_sm (hc_int k)]

private lemma wesr_policy_eq_wasr_policy_of_integrable {Ω : Type*} [MeasurableSpace Ω] {N K : ℕ}
    (csi : ImperfectCSIModel Ω N K) {σ2 P_t : ℝ} (hσ : 0 < σ2) (u : Fin K → ℝ)
    {p : Ω → PowerAllocation K} (hp_meas : Measurable[csi.estimateSubAlgebra] p)
    (hp_feas : ∀ ω, (p ω).IsFeasible P_t)
    {F : Ω → RISPrecoder N K} (hF_meas : Measurable[csi.estimateSubAlgebra] F)
    (hF_unit : ∀ ω, (F ω).IsUnitModulus)
    {c : Ω → CommonRateAllocation K}
    (hc_int : ∀ k, Integrable (fun ω => (c ω).rate k) csi.measure)
    (hmom : ∀ k, Integrable (fun ω => ‖csi.trueChannel k ω‖ ^ 2) csi.measure) :
    (∑ k : Fin K, u k *
      ∫ ω, (privateRate σ2 (csi.trueChannel k ω) (p ω) (F ω) k + (c ω).rate k) ∂csi.measure) =
      ∫ ω, ∑ k : Fin K, u k *
        (MeasureTheory.condExp csi.estimateSubAlgebra csi.measure
          (fun ω' => privateRate σ2 (csi.trueChannel k ω') (p ω') (F ω') k) ω +
          (c ω).rate k) ∂csi.measure := by
  have hp_amb : Measurable p := hp_meas.mono csi.subAlgebra_le le_rfl
  have hF_amb : Measurable F := hF_meas.mono csi.subAlgebra_le le_rfl
  have hpriv_int : ∀ k,
      Integrable (fun ω => privateRate σ2 (csi.trueChannel k ω) (p ω) (F ω) k) csi.measure :=
    fun k => integrable_privateRate_policy_of_secondMoment hσ hp_amb hp_feas hF_amb hF_unit
      (csi.trueChannel_measurable k) (hmom k) k
  have hce_int : ∀ k,
      Integrable (MeasureTheory.condExp csi.estimateSubAlgebra csi.measure
        (fun ω => privateRate σ2 (csi.trueChannel k ω) (p ω) (F ω) k)) csi.measure :=
    fun _ => integrable_condExp
  have hterm_int : ∀ k ∈ Finset.univ,
      Integrable (fun ω => u k *
        (MeasureTheory.condExp csi.estimateSubAlgebra csi.measure
          (fun ω' => privateRate σ2 (csi.trueChannel k ω') (p ω') (F ω') k) ω +
          (c ω).rate k)) csi.measure :=
    fun k _ => ((hce_int k).add (hc_int k)).const_mul (u k)
  rw [integral_finsetSum Finset.univ hterm_int]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul]
  congr 1
  rw [integral_add (hce_int k) (hc_int k), integral_add (hpriv_int k) (hc_int k),
    MeasureTheory.integral_condExp csi.subAlgebra_le]

/-- Equivalence between WESR and expected conditional-expectation WASR for
`estimateSubAlgebra`-measurable Problem (P1)-feasible policies `(p, F, c)` via the law of total
expectation. -/
theorem wesr_policy_eq_wasr_policy {Ω : Type*} [MeasurableSpace Ω] {N K : ℕ}
    (csi : ImperfectCSIModel Ω N K) {σ2 P_t : ℝ} (hσ : 0 < σ2) (u : Fin K → ℝ)
    {p : Ω → PowerAllocation K} (hp_meas : Measurable[csi.estimateSubAlgebra] p)
    (hp_feas : ∀ ω, (p ω).IsFeasible P_t)
    {F : Ω → RISPrecoder N K} (hF_meas : Measurable[csi.estimateSubAlgebra] F)
    (hF_unit : ∀ ω, (F ω).IsUnitModulus)
    {c : Ω → CommonRateAllocation K} (hc_meas : Measurable[csi.estimateSubAlgebra] c)
    (hc_nonneg : ∀ ω, (c ω).IsNonneg)
    (hc_common : ∀ ω k, (c ω).total ≤ MeasureTheory.condExp csi.estimateSubAlgebra csi.measure
      (fun ω' => commonRate σ2 (csi.trueChannel k ω') (p ω') (F ω')) ω)
    (hmom : ∀ k, Integrable (fun ω => ‖csi.trueChannel k ω‖ ^ 2) csi.measure) :
    (∑ k : Fin K, u k *
      ∫ ω, (privateRate σ2 (csi.trueChannel k ω) (p ω) (F ω) k + (c ω).rate k) ∂csi.measure) =
      ∫ ω, ∑ k : Fin K, u k *
        (MeasureTheory.condExp csi.estimateSubAlgebra csi.measure
          (fun ω' => privateRate σ2 (csi.trueChannel k ω') (p ω') (F ω') k) ω +
          (c ω).rate k) ∂csi.measure := by
  have hc_amb : Measurable c := hc_meas.mono csi.subAlgebra_le le_rfl
  have hc_int : ∀ k, Integrable (fun ω => (c ω).rate k) csi.measure := by
    intro k
    have hce_int : Integrable (MeasureTheory.condExp csi.estimateSubAlgebra csi.measure
        (fun ω' => commonRate σ2 (csi.trueChannel k ω') (p ω') (F ω'))) csi.measure :=
      integrable_condExp
    have hmeas : Measurable (fun ω => (c ω).rate k) :=
      (CommonRateAllocation.continuous_rate k).measurable.comp hc_amb
    refine hce_int.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (hc_nonneg ω k)]
    have hle : (c ω).rate k ≤ (c ω).total := by
      rw [CommonRateAllocation.total_def]
      exact Finset.single_le_sum (fun j _ => hc_nonneg ω j) (Finset.mem_univ k)
    exact hle.trans (hc_common ω k)
  exact wesr_policy_eq_wasr_policy_of_integrable csi hσ u hp_meas hp_feas hF_meas hF_unit
    hc_int hmom

/-- Equivalence `wesr csi σ2 u p F c = wasrFromCondExp csi σ2 u p F c` via
`MeasureTheory.integral_condExp csi.subAlgebra_le`. -/
theorem wesr_eq_wasrFromCondExp {Ω : Type*} [MeasurableSpace Ω] {N K : ℕ}
    (csi : ImperfectCSIModel Ω N K) {σ2 P_t : ℝ} (hσ : 0 < σ2) (u : Fin K → ℝ)
    {p : PowerAllocation K} (hp : p.IsFeasible P_t)
    {F : RISPrecoder N K} (hF : F.IsUnitModulus) (c : CommonRateAllocation K)
    (hmom : ∀ k, Integrable (fun ω => ‖csi.trueChannel k ω‖ ^ 2) csi.measure) :
    wesr csi σ2 u p F c = wasrFromCondExp csi σ2 u p F c := by
  rw [wesr_def, wasrFromCondExp_def]
  exact wesr_policy_eq_wasr_policy_of_integrable csi hσ u measurable_const (fun _ => hp)
    measurable_const (fun _ => hF) (fun _ => integrable_const _) hmom

/-! ### Conditional-Law Average Rates and Problem (P1) (Eqs. (7a)–(7f)) -/

/-- Conditional-law average common-stream rate
`\bar{R}_{c,k} = \int R_{c,k}(h_k, p, F) d\nu_k(h_k)` for user `k` (Section II.A–II.B). -/
def condAvgCommonRate {N K : ℕ} (σ2 : ℝ)
    (condLaw : Fin K → Measure (EuclideanSpace ℂ (Fin N)))
    (p : PowerAllocation K) (F : RISPrecoder N K) (k : Fin K) : ℝ :=
  ∫ h_k, commonRate σ2 h_k p F ∂(condLaw k)

/-- Definitional equality for `condAvgCommonRate`. -/
theorem condAvgCommonRate_def {N K : ℕ} (σ2 : ℝ)
    (condLaw : Fin K → Measure (EuclideanSpace ℂ (Fin N)))
    (p : PowerAllocation K) (F : RISPrecoder N K) (k : Fin K) :
    condAvgCommonRate σ2 condLaw p F k = ∫ h_k, commonRate σ2 h_k p F ∂(condLaw k) := rfl

/-- Conditional-law average private-stream rate
`\bar{R}_{p,k} = \int R_{p,k}(h_k, p, F) d\nu_k(h_k)` for user `k` (Section II.A–II.B). -/
def condAvgPrivateRate {N K : ℕ} (σ2 : ℝ)
    (condLaw : Fin K → Measure (EuclideanSpace ℂ (Fin N)))
    (p : PowerAllocation K) (F : RISPrecoder N K) (k : Fin K) : ℝ :=
  ∫ h_k, privateRate σ2 h_k p F k ∂(condLaw k)

/-- Definitional equality for `condAvgPrivateRate`. -/
theorem condAvgPrivateRate_def {N K : ℕ} (σ2 : ℝ)
    (condLaw : Fin K → Measure (EuclideanSpace ℂ (Fin N)))
    (p : PowerAllocation K) (F : RISPrecoder N K) (k : Fin K) :
    condAvgPrivateRate σ2 condLaw p F k = ∫ h_k, privateRate σ2 h_k p F k ∂(condLaw k) := rfl

/-- Pushforward formula expressing conditional average common and private rates under
`condLaw j = (errLaw j).map (fun e => hHat j + e)` as integrals over the error law `errLaw k`. -/
theorem condAvgRate_map_add {N K : ℕ} (σ2 : ℝ)
    (errLaw : Fin K → Measure (EuclideanSpace ℂ (Fin N)))
    (hHat : ChannelEnsemble N K) (p : PowerAllocation K) (F : RISPrecoder N K) (k : Fin K) :
    condAvgCommonRate σ2 (fun j => (errLaw j).map (fun e => hHat j + e)) p F k =
      (∫ e, commonRate σ2 (hHat k + e) p F ∂(errLaw k)) ∧
    condAvgPrivateRate σ2 (fun j => (errLaw j).map (fun e => hHat j + e)) p F k =
      (∫ e, privateRate σ2 (hHat k + e) p F k ∂(errLaw k)) := by
  have hadd : AEMeasurable (fun e : EuclideanSpace ℂ (Fin N) => hHat k + e) (errLaw k) :=
    (measurable_const_add (hHat k)).aemeasurable
  refine ⟨?_, ?_⟩
  · rw [condAvgCommonRate_def]
    exact integral_map hadd (measurable_commonRate σ2 p F).aestronglyMeasurable
  · rw [condAvgPrivateRate_def]
    exact integral_map hadd (measurable_privateRate σ2 p F k).aestronglyMeasurable

/-- Pushforward formula for `condAvgCommonRate` under an additive channel-error shift. -/
theorem condAvgCommonRate_map_add {N K : ℕ} (σ2 : ℝ)
    (errLaw : Fin K → Measure (EuclideanSpace ℂ (Fin N)))
    (hHat : ChannelEnsemble N K) (p : PowerAllocation K) (F : RISPrecoder N K) (k : Fin K) :
    condAvgCommonRate σ2 (fun j => (errLaw j).map (fun e => hHat j + e)) p F k =
      ∫ e, commonRate σ2 (hHat k + e) p F ∂(errLaw k) :=
  (condAvgRate_map_add σ2 errLaw hHat p F k).1

/-- Pushforward formula for `condAvgPrivateRate` under an additive channel-error shift. -/
theorem condAvgPrivateRate_map_add {N K : ℕ} (σ2 : ℝ)
    (errLaw : Fin K → Measure (EuclideanSpace ℂ (Fin N)))
    (hHat : ChannelEnsemble N K) (p : PowerAllocation K) (F : RISPrecoder N K) (k : Fin K) :
    condAvgPrivateRate σ2 (fun j => (errLaw j).map (fun e => hHat j + e)) p F k =
      ∫ e, privateRate σ2 (hHat k + e) p F k ∂(errLaw k) :=
  (condAvgRate_map_add σ2 errLaw hHat p F k).2

/-- Conditional channel distribution `k ↦ errLaw.map (fun e => hHat k + e k)` given an
estimated channel ensemble `hHat` under estimation error law `errLaw` on `ChannelEnsemble N K`. -/
def condChannelLaw {N K : ℕ} (errLaw : Measure (ChannelEnsemble N K))
    (hHat : ChannelEnsemble N K) : Fin K → Measure (EuclideanSpace ℂ (Fin N)) :=
  fun k => errLaw.map fun e => hHat k + e k

/-- Definitional equality for `condChannelLaw`. -/
theorem condChannelLaw_def {N K : ℕ} (errLaw : Measure (ChannelEnsemble N K))
    (hHat : ChannelEnsemble N K) (k : Fin K) :
    condChannelLaw errLaw hHat k = errLaw.map (fun e => hHat k + e k) := rfl

/-- When `errLaw` is a probability measure, each conditional law `condChannelLaw errLaw hHat k`
is a probability measure. -/
theorem isProbabilityMeasure_condChannelLaw {N K : ℕ} (errLaw : Measure (ChannelEnsemble N K))
    [IsProbabilityMeasure errLaw] (hHat : ChannelEnsemble N K) (k : Fin K) :
    IsProbabilityMeasure (condChannelLaw errLaw hHat k) := by
  rw [condChannelLaw_def]
  have hmeas : Measurable fun e : ChannelEnsemble N K => hHat k + e k :=
    (measurable_const_add (hHat k)).comp (measurable_pi_apply k)
  exact (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance

/-- Finite coordinate second moments of `errLaw` imply finite second moments for
`condChannelLaw errLaw hHat k`. -/
theorem integrable_sq_condChannelLaw {N K : ℕ} (errLaw : Measure (ChannelEnsemble N K))
    [IsProbabilityMeasure errLaw]
    (herr_mom : ∀ k, Integrable (fun e : ChannelEnsemble N K => ‖e k‖ ^ 2) errLaw)
    (hHat : ChannelEnsemble N K) (k : Fin K) :
    Integrable (fun h_k : EuclideanSpace ℂ (Fin N) => ‖h_k‖ ^ 2)
      (condChannelLaw errLaw hHat k) := by
  have hmeas : Measurable fun e : ChannelEnsemble N K => hHat k + e k :=
    (measurable_const_add (hHat k)).comp (measurable_pi_apply k)
  have hdom : Integrable (fun e : ChannelEnsemble N K => 2 * ‖hHat k‖ ^ 2 + 2 * ‖e k‖ ^ 2)
      errLaw := (integrable_const _).add ((herr_mom k).const_mul 2)
  have hint : Integrable (fun e : ChannelEnsemble N K => ‖hHat k + e k‖ ^ 2) errLaw := by
    refine hdom.mono' ((continuous_norm.pow 2).measurable.comp hmeas).aestronglyMeasurable ?_
    filter_upwards with e
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have htri : ‖hHat k + e k‖ ≤ ‖hHat k‖ + ‖e k‖ := norm_add_le _ _
    have hsq : (‖hHat k‖ + ‖e k‖) ^ 2 ≤ 2 * ‖hHat k‖ ^ 2 + 2 * ‖e k‖ ^ 2 := by
      nlinarith [sq_nonneg (‖hHat k‖ - ‖e k‖)]
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hsq
  rw [condChannelLaw_def]
  exact (integrable_map_measure (continuous_norm.pow 2).measurable.aestronglyMeasurable
    hmeas.aemeasurable).mpr hint

/-- Evaluation of `condAvgCommonRate` on `condChannelLaw errLaw hHat`. -/
theorem condAvgCommonRate_condChannelLaw_eq {N K : ℕ} (σ2 : ℝ)
    (errLaw : Measure (ChannelEnsemble N K)) (hHat : ChannelEnsemble N K)
    (p : PowerAllocation K) (F : RISPrecoder N K) (k : Fin K) :
    condAvgCommonRate σ2 (condChannelLaw errLaw hHat) p F k =
      ∫ e, commonRate σ2 (hHat k + e k) p F ∂errLaw := by
  rw [condAvgCommonRate_def, condChannelLaw_def]
  have hmeas : Measurable fun e : ChannelEnsemble N K => hHat k + e k :=
    (measurable_const_add (hHat k)).comp (measurable_pi_apply k)
  exact integral_map hmeas.aemeasurable (measurable_commonRate σ2 p F).aestronglyMeasurable

/-- Evaluation of `condAvgPrivateRate` on `condChannelLaw errLaw hHat`. -/
theorem condAvgPrivateRate_condChannelLaw_eq {N K : ℕ} (σ2 : ℝ)
    (errLaw : Measure (ChannelEnsemble N K)) (hHat : ChannelEnsemble N K)
    (p : PowerAllocation K) (F : RISPrecoder N K) (k : Fin K) :
    condAvgPrivateRate σ2 (condChannelLaw errLaw hHat) p F k =
      ∫ e, privateRate σ2 (hHat k + e k) p F k ∂errLaw := by
  rw [condAvgPrivateRate_def, condChannelLaw_def]
  have hmeas : Measurable fun e : ChannelEnsemble N K => hHat k + e k :=
    (measurable_const_add (hHat k)).comp (measurable_pi_apply k)
  exact integral_map hmeas.aemeasurable (measurable_privateRate σ2 p F k).aestronglyMeasurable

/-- Weighted average sum rate (WASR) objective `∑ k, u_k (\bar{R}_{p,k} + C_k)` of Problem (P1)
under conditional channel laws `condLaw` (Eq. (7a)). -/
def wasr {N K : ℕ} (σ2 : ℝ) (u : Fin K → ℝ)
    (condLaw : Fin K → Measure (EuclideanSpace ℂ (Fin N)))
    (p : PowerAllocation K) (F : RISPrecoder N K) (c : CommonRateAllocation K) : ℝ :=
  ∑ k : Fin K, u k * (condAvgPrivateRate σ2 condLaw p F k + c.rate k)

/-- Definitional equality for `wasr`. -/
theorem wasr_def {N K : ℕ} (σ2 : ℝ) (u : Fin K → ℝ)
    (condLaw : Fin K → Measure (EuclideanSpace ℂ (Fin N)))
    (p : PowerAllocation K) (F : RISPrecoder N K) (c : CommonRateAllocation K) :
    wasr σ2 u condLaw p F c =
      ∑ k : Fin K, u k * (condAvgPrivateRate σ2 condLaw p F k + c.rate k) := rfl

/-- Feasibility predicate for Problem (P1) under conditional channel laws `condLaw`
(Eqs. (7b)–(7f)):
- (7b): `c.total ≤ condAvgCommonRate σ2 condLaw p F k` for every user `k`;
- (7c): `qos k ≤ c.rate k + condAvgPrivateRate σ2 condLaw p F k` for every user `k`;
- (7d): `c.IsNonneg`;
- (7e): `p.IsFeasible P_t`;
- (7f): `F.IsUnitModulus`. -/
def IsP1Feasible {N K : ℕ} (σ2 P_t : ℝ) (qos : Fin K → ℝ)
    (condLaw : Fin K → Measure (EuclideanSpace ℂ (Fin N)))
    (p : PowerAllocation K) (F : RISPrecoder N K) (c : CommonRateAllocation K) : Prop :=
  (∀ k, c.total ≤ condAvgCommonRate σ2 condLaw p F k) ∧
  (∀ k, qos k ≤ c.rate k + condAvgPrivateRate σ2 condLaw p F k) ∧
  c.IsNonneg ∧
  p.IsFeasible P_t ∧
  F.IsUnitModulus

/-- Definitional equality for `IsP1Feasible`. -/
theorem isP1Feasible_def {N K : ℕ} (σ2 P_t : ℝ) (qos : Fin K → ℝ)
    (condLaw : Fin K → Measure (EuclideanSpace ℂ (Fin N)))
    (p : PowerAllocation K) (F : RISPrecoder N K) (c : CommonRateAllocation K) :
    IsP1Feasible σ2 P_t qos condLaw p F c =
      ((∀ k, c.total ≤ condAvgCommonRate σ2 condLaw p F k) ∧
       (∀ k, qos k ≤ c.rate k + condAvgPrivateRate σ2 condLaw p F k) ∧
       c.IsNonneg ∧
       p.IsFeasible P_t ∧
       F.IsUnitModulus) := rfl

/-- Logical equivalence unfolding `IsP1Feasible`. -/
@[simp]
theorem isP1Feasible_iff {N K : ℕ} (σ2 P_t : ℝ) (qos : Fin K → ℝ)
    (condLaw : Fin K → Measure (EuclideanSpace ℂ (Fin N)))
    (p : PowerAllocation K) (F : RISPrecoder N K) (c : CommonRateAllocation K) :
    IsP1Feasible σ2 P_t qos condLaw p F c ↔
      (∀ k, c.total ≤ condAvgCommonRate σ2 condLaw p F k) ∧
      (∀ k, qos k ≤ c.rate k + condAvgPrivateRate σ2 condLaw p F k) ∧
      c.IsNonneg ∧
      p.IsFeasible P_t ∧
      F.IsUnitModulus := Iff.rfl

/-- Feasible decision-variable set `{(p, F, c) | IsP1Feasible σ2 P_t qos condLaw p F c}` for
Problem (P1) (Eqs. (7b)–(7f)). -/
def p1FeasibleSet {N K : ℕ} (σ2 P_t : ℝ) (qos : Fin K → ℝ)
    (condLaw : Fin K → Measure (EuclideanSpace ℂ (Fin N))) :
    Set (PowerAllocation K × RISPrecoder N K × CommonRateAllocation K) :=
  {q | IsP1Feasible σ2 P_t qos condLaw q.1 q.2.1 q.2.2}

/-- Membership characterization of `p1FeasibleSet`. -/
@[simp]
theorem mem_p1FeasibleSet_iff {N K : ℕ} (σ2 P_t : ℝ) (qos : Fin K → ℝ)
    (condLaw : Fin K → Measure (EuclideanSpace ℂ (Fin N)))
    (q : PowerAllocation K × RISPrecoder N K × CommonRateAllocation K) :
    q ∈ p1FeasibleSet σ2 P_t qos condLaw ↔
      IsP1Feasible σ2 P_t qos condLaw q.1 q.2.1 q.2.2 := Iff.rfl

/-- Optimal value `sup_{(p, F, c) ∈ p1FeasibleSet} wasr σ2 u condLaw p F c` of Problem (P1)
(Eq. (7a)). -/
def p1OptimalValue {N K : ℕ} (σ2 P_t : ℝ) (u qos : Fin K → ℝ)
    (condLaw : Fin K → Measure (EuclideanSpace ℂ (Fin N))) : ℝ :=
  sSup ((fun q : PowerAllocation K × RISPrecoder N K × CommonRateAllocation K =>
    wasr σ2 u condLaw q.1 q.2.1 q.2.2) '' p1FeasibleSet σ2 P_t qos condLaw)

/-- Definitional equality for `p1OptimalValue`. -/
theorem p1OptimalValue_def {N K : ℕ} (σ2 P_t : ℝ) (u qos : Fin K → ℝ)
    (condLaw : Fin K → Measure (EuclideanSpace ℂ (Fin N))) :
    p1OptimalValue σ2 P_t u qos condLaw =
      sSup ((fun q : PowerAllocation K × RISPrecoder N K × CommonRateAllocation K =>
        wasr σ2 u condLaw q.1 q.2.1 q.2.2) '' p1FeasibleSet σ2 P_t qos condLaw) := rfl

private lemma integral_logb_bound_le_jensen {N : ℕ} {σ2 P_t : ℝ} (hσ : 0 < σ2) (hPt : 0 ≤ P_t)
    {μ : Measure (EuclideanSpace ℂ (Fin N))} [IsProbabilityMeasure μ]
    (hmom : Integrable (fun h_k : EuclideanSpace ℂ (Fin N) => ‖h_k‖ ^ 2) μ) :
    (∫ h_k, Real.logb 2 (1 + P_t * N * ‖h_k‖ ^ 2 / σ2) ∂μ) ≤
      Real.logb 2 (1 + P_t * N * (∫ h_k, ‖h_k‖ ^ 2 ∂μ) / σ2) := by
  let g : EuclideanSpace ℂ (Fin N) → ℝ := fun h_k => (1 : ℝ) + (P_t * N / σ2) * ‖h_k‖ ^ 2
  have hg_eq : ∀ h_k, 1 + P_t * N * ‖h_k‖ ^ 2 / σ2 = g h_k := fun h_k => by
    simp only [g]
    ring
  simp_rw [hg_eq]
  have hg_ge_one : ∀ h_k, 1 ≤ g h_k := fun h_k => by
    have hnonneg : 0 ≤ (P_t * N / σ2) * ‖h_k‖ ^ 2 :=
      mul_nonneg (div_nonneg (mul_nonneg hPt (Nat.cast_nonneg N)) hσ.le) (sq_nonneg _)
    linarith
  have hg_mem : ∀ᵐ h_k ∂μ, g h_k ∈ Set.Ici (1 : ℝ) :=
    Filter.Eventually.of_forall hg_ge_one
  have hg_int : Integrable g μ :=
    (integrable_const (1 : ℝ)).add (hmom.const_mul (P_t * N / σ2))
  have hlog_int : Integrable (Real.log ∘ g) μ := by
    refine hg_int.mono' ?_ ?_
    · exact (Real.measurable_log.comp_aemeasurable hg_int.aemeasurable).aestronglyMeasurable
    · filter_upwards with h_k
      have hpos : 0 < g h_k := lt_of_lt_of_le zero_lt_one (hg_ge_one h_k)
      have hnn : 0 ≤ Real.log (g h_k) := Real.log_nonneg (hg_ge_one h_k)
      rw [Function.comp_apply, Real.norm_of_nonneg hnn]
      linarith [Real.log_le_sub_one_of_pos hpos, hg_ge_one h_k]
  have hconcave : ConcaveOn ℝ (Set.Ici (1 : ℝ)) Real.log :=
    ConcaveOn.subset strictConcaveOn_log_Ioi.concaveOn
      (Set.Ici_subset_Ioi.2 zero_lt_one) (convex_Ici 1)
  have hcont : ContinuousOn Real.log (Set.Ici (1 : ℝ)) :=
    Real.continuousOn_log.mono fun x hx => ne_of_gt (lt_of_lt_of_le zero_lt_one hx)
  have hjensen := hconcave.le_map_integral hcont isClosed_Ici hg_mem hg_int hlog_int
  have hg_integral : ∫ h_k, g h_k ∂μ = 1 + P_t * N * (∫ h_k, ‖h_k‖ ^ 2 ∂μ) / σ2 := by
    rw [integral_add (integrable_const (1 : ℝ)) (hmom.const_mul (P_t * N / σ2)),
      integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul,
      integral_const_mul]
    ring
  rw [hg_integral] at hjensen
  simp only [Real.logb]
  rw [integral_div]
  exact div_le_div_of_nonneg_right hjensen (Real.log_pos (by norm_num)).le

/-- Finite second-moment upper bound on the WASR objective over the Problem (P1) feasible set
whenever every conditional channel law `condLaw k` is a probability measure with finite second
moment `∫ ‖h_k‖^2 d(condLaw k) < ∞`. -/
theorem wasr_le_upperBound_of_secondMoment {N K : ℕ} {σ2 P_t : ℝ} {u qos : Fin K → ℝ}
    {condLaw : Fin K → Measure (EuclideanSpace ℂ (Fin N))}
    (hσ : 0 < σ2) (hu : ∀ k, 0 ≤ u k)
    (hprob : ∀ k, IsProbabilityMeasure (condLaw k))
    (hmom : ∀ k, Integrable (fun h_k => ‖h_k‖ ^ 2) (condLaw k))
    {q : PowerAllocation K × RISPrecoder N K × CommonRateAllocation K}
    (hq : q ∈ p1FeasibleSet σ2 P_t qos condLaw) :
    wasr σ2 u condLaw q.1 q.2.1 q.2.2 ≤
      ∑ k : Fin K, 2 * u k * Real.logb 2
        (1 + P_t * N * (∫ h_k, ‖h_k‖ ^ 2 ∂(condLaw k)) / σ2) := by
  rcases q with ⟨p, F, c⟩
  rw [mem_p1FeasibleSet_iff, isP1Feasible_iff] at hq
  rcases hq with ⟨h7b, _h7c, h7d, h7e, h7f⟩
  have hPt : 0 ≤ P_t := by
    have hsum : 0 ≤ ∑ j : Fin K, p.priv j := Finset.sum_nonneg fun j _ => h7e.2.1 j
    linarith [h7e.1, h7e.2.2]
  rw [wasr_def]
  refine Finset.sum_le_sum fun k _ => ?_
  have := hprob k
  have hlogb_int : Integrable
      (fun h_k : EuclideanSpace ℂ (Fin N) => Real.logb 2 (1 + P_t * N * ‖h_k‖ ^ 2 / σ2))
      (condLaw k) := by
    have hdom : Integrable (fun h_k : EuclideanSpace ℂ (Fin N) =>
        (P_t * N / (σ2 * Real.log 2)) * ‖h_k‖ ^ 2) (condLaw k) := (hmom k).const_mul _
    refine hdom.mono' ?_ ?_
    · have hm : Measurable (fun h_k : EuclideanSpace ℂ (Fin N) =>
          Real.log (1 + P_t * N * ‖h_k‖ ^ 2 / σ2) / Real.log 2) :=
        (Real.measurable_log.comp (measurable_const.add
          (((continuous_norm.pow 2).measurable.const_mul _).div_const _))).div_const _
      exact hm.aestronglyMeasurable
    · filter_upwards with h_k
      have hx : 0 ≤ P_t * N * ‖h_k‖ ^ 2 / σ2 :=
        div_nonneg (mul_nonneg (mul_nonneg hPt (Nat.cast_nonneg N)) (sq_nonneg _)) hσ.le
      have hnn : 0 ≤ Real.logb 2 (1 + P_t * N * ‖h_k‖ ^ 2 / σ2) :=
        Real.logb_nonneg (by norm_num) (by linarith)
      rw [Real.norm_of_nonneg hnn]
      have h1x : 0 < 1 + P_t * N * ‖h_k‖ ^ 2 / σ2 := by linarith
      calc Real.logb 2 (1 + P_t * N * ‖h_k‖ ^ 2 / σ2)
          = Real.log (1 + P_t * N * ‖h_k‖ ^ 2 / σ2) / Real.log 2 := rfl
        _ ≤ ((1 + P_t * N * ‖h_k‖ ^ 2 / σ2) - 1) / Real.log 2 :=
            div_le_div_of_nonneg_right (Real.log_le_sub_one_of_pos h1x)
              (Real.log_pos (by norm_num)).le
        _ = (P_t * N / (σ2 * Real.log 2)) * ‖h_k‖ ^ 2 := by ring
  have hcomm_int : Integrable (fun h_k => commonRate σ2 h_k p F) (condLaw k) :=
    integrable_commonRate_of_secondMoment hσ h7e h7f aemeasurable_id (hmom k)
  have hpriv_int : Integrable (fun h_k => privateRate σ2 h_k p F k) (condLaw k) :=
    integrable_privateRate_of_secondMoment hσ h7e h7f aemeasurable_id (hmom k) k
  have hjensen := integral_logb_bound_le_jensen hσ hPt (hmom k)
  have hcomm_le : condAvgCommonRate σ2 condLaw p F k ≤
      Real.logb 2 (1 + P_t * N * (∫ h_k, ‖h_k‖ ^ 2 ∂(condLaw k)) / σ2) := by
    rw [condAvgCommonRate_def]
    exact (integral_mono hcomm_int hlogb_int fun h_k =>
      commonRate_le_logb_bound hσ h_k h7e h7f).trans hjensen
  have hpriv_le : condAvgPrivateRate σ2 condLaw p F k ≤
      Real.logb 2 (1 + P_t * N * (∫ h_k, ‖h_k‖ ^ 2 ∂(condLaw k)) / σ2) := by
    rw [condAvgPrivateRate_def]
    exact (integral_mono hpriv_int hlogb_int fun h_k =>
      privateRate_le_logb_bound hσ h_k h7e h7f k).trans hjensen
  have hc_le_tot : c.rate k ≤ c.total := by
    rw [CommonRateAllocation.total_def]
    exact Finset.single_le_sum (fun j _ => h7d j) (Finset.mem_univ k)
  have hc_le : c.rate k ≤ Real.logb 2 (1 + P_t * N * (∫ h_k, ‖h_k‖ ^ 2 ∂(condLaw k)) / σ2) :=
    hc_le_tot.trans ((h7b k).trans hcomm_le)
  have hsum_le : condAvgPrivateRate σ2 condLaw p F k + c.rate k ≤
      2 * Real.logb 2 (1 + P_t * N * (∫ h_k, ‖h_k‖ ^ 2 ∂(condLaw k)) / σ2) := by linarith
  calc u k * (condAvgPrivateRate σ2 condLaw p F k + c.rate k)
      ≤ u k * (2 * Real.logb 2 (1 + P_t * N * (∫ h_k, ‖h_k‖ ^ 2 ∂(condLaw k)) / σ2)) :=
        mul_le_mul_of_nonneg_left hsum_le (hu k)
    _ = 2 * u k * Real.logb 2 (1 + P_t * N * (∫ h_k, ‖h_k‖ ^ 2 ∂(condLaw k)) / σ2) := by ring

/-- Boundedness above of the WASR objective image on `p1FeasibleSet` under finite second
moments. -/
theorem bddAbove_wasr_on_p1FeasibleSet {N K : ℕ} {σ2 P_t : ℝ} {u qos : Fin K → ℝ}
    {condLaw : Fin K → Measure (EuclideanSpace ℂ (Fin N))}
    (hσ : 0 < σ2) (hu : ∀ k, 0 ≤ u k)
    (hprob : ∀ k, IsProbabilityMeasure (condLaw k))
    (hmom : ∀ k, Integrable (fun h_k => ‖h_k‖ ^ 2) (condLaw k)) :
    BddAbove ((fun q : PowerAllocation K × RISPrecoder N K × CommonRateAllocation K =>
      wasr σ2 u condLaw q.1 q.2.1 q.2.2) '' p1FeasibleSet σ2 P_t qos condLaw) := by
  refine ⟨∑ k : Fin K, 2 * u k * Real.logb 2
    (1 + P_t * N * (∫ h_k, ‖h_k‖ ^ 2 ∂(condLaw k)) / σ2), ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  exact wasr_le_upperBound_of_secondMoment hσ hu hprob hmom hq

/-- Every feasible point `(p, F, c) ∈ p1FeasibleSet` achieves WASR at most `p1OptimalValue`
under finite second moments. -/
theorem wasr_le_p1OptimalValue {N K : ℕ} {σ2 P_t : ℝ} {u qos : Fin K → ℝ}
    {condLaw : Fin K → Measure (EuclideanSpace ℂ (Fin N))}
    (hσ : 0 < σ2) (hu : ∀ k, 0 ≤ u k)
    (hprob : ∀ k, IsProbabilityMeasure (condLaw k))
    (hmom : ∀ k, Integrable (fun h_k => ‖h_k‖ ^ 2) (condLaw k))
    {q : PowerAllocation K × RISPrecoder N K × CommonRateAllocation K}
    (hq : q ∈ p1FeasibleSet σ2 P_t qos condLaw) :
    wasr σ2 u condLaw q.1 q.2.1 q.2.2 ≤ p1OptimalValue σ2 P_t u qos condLaw := by
  rw [p1OptimalValue_def]
  exact le_csSup (bddAbove_wasr_on_p1FeasibleSet hσ hu hprob hmom) ⟨q, hq, rfl⟩

/-! ### Non-Vacuity on Non-Degenerate Multi-User Channels -/

/-- Non-vacuity of Problem (P1) on a non-degenerate `2`-subarray, `2`-user system (`N = 2`, `K = 2`,
`σ^2 = 1`, `P_t = 2`, `u_k = 1`, `R_k^{th} = 1/2`): there exist conditional channel laws and a
feasible triple `(p, F, c) ∈ p1FeasibleSet` with strictly positive WASR. -/
theorem exists_nondegenerate_p1Feasible :
    ∃ (condLaw : Fin 2 → Measure (EuclideanSpace ℂ (Fin 2)))
      (p : PowerAllocation 2) (F : RISPrecoder 2 2) (c : CommonRateAllocation 2),
      (∀ k, IsProbabilityMeasure (condLaw k)) ∧
      (∀ k, Integrable (fun h_k => ‖h_k‖ ^ 2) (condLaw k)) ∧
      (p, F, c) ∈ p1FeasibleSet (1 : ℝ) (2 : ℝ) (fun _ => (1 / 2 : ℝ)) condLaw ∧
      0 < wasr (1 : ℝ) (fun _ => (1 : ℝ)) condLaw p F c := by
  let e : Fin 2 → EuclideanSpace ℂ (Fin 2) := fun k =>
    (EuclideanSpace.equiv (Fin 2) ℂ).symm (fun n => if n = k then 1 else 0)
  let condLaw : Fin 2 → Measure (EuclideanSpace ℂ (Fin 2)) := fun k => Measure.dirac (e k)
  let p : PowerAllocation 2 := ⟨0, fun _ => 1⟩
  let F : RISPrecoder 2 2 := ⟨e 0, e⟩
  let c : CommonRateAllocation 2 := ⟨fun _ => 0⟩
  have hinner : ∀ j k : Fin 2, ⟪e j, e k⟫_ℂ = if j = k then 1 else 0 := by
    intro j k
    rw [PiLp.inner_apply]
    fin_cases j <;> fin_cases k <;> simp [e]
  have hpriv : ∀ k : Fin 2, condAvgPrivateRate (1 : ℝ) condLaw p F k = 1 := by
    intro k
    rw [condAvgPrivateRate_def, integral_dirac, privateRate_def, privateSINR_def,
      privateSignalPower_def, interfPrivatePower_def]
    have hself : ⟪e k, F.priv k⟫_ℂ = 1 := by
      change ⟪e k, e k⟫_ℂ = 1
      rw [hinner]
      simp
    have herase : ∑ j ∈ Finset.univ.erase k,
        p.priv j * Complex.normSq ⟪e k, F.priv j⟫_ℂ = 0 := by
      fin_cases k <;> simp [p, F, hinner]
    rw [hself, herase]
    simp [p]
    norm_num
  refine ⟨condLaw, p, F, c, fun _ => inferInstance, ?_, ?_, ?_⟩
  · intro k
    exact integrable_dirac (by simp)
  · rw [mem_p1FeasibleSet_iff, isP1Feasible_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro k
      rw [CommonRateAllocation.total_def]
      simp only [c, Finset.sum_const_zero]
      rw [condAvgCommonRate_def, integral_dirac]
      exact commonRate_nonneg zero_le_one (e k) le_rfl (fun _ => zero_le_one) F
    · intro k
      simp only [c, hpriv]
      norm_num
    · intro k
      simp [c]
    · refine ⟨le_rfl, fun _ => zero_le_one, ?_⟩
      simp [p]
    · refine ⟨fun n => ?_, fun k n => ?_⟩
      · fin_cases n <;> simp [F, e]
      · fin_cases k <;> fin_cases n <;> simp [F, e]
  · rw [wasr_def]
    simp [c, hpriv]

end

end Papers.arxiv_2307_12307
