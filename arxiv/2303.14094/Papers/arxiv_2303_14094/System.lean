module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emilien Flayac, Karim Dahia, Bruno Hérissé,
   Frédéric Jean, "Dual Particle Output Feedback Control based on Lyapunov drifts for nonlinear
   syst", arXiv:2303.14094 (v1), https://arxiv.org/abs/2303.14094v1, DOI:
   https://doi.org/10.1109/CDC.2018.8619640. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Kernel.Defs
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Probability.Kernel.Basic

/-!
# Controlled Stochastic Dynamical System and Nonlinear Filtering

This module formalizes Sections 2 and 3.1 of Flayac, Dahia, Hérissé, and Jean
(`arXiv:2303.14094v1`): the discrete-time controlled stochastic dynamical system
`X_{k+1} = f(X_k, U_k, ξ_k)`, the partial observation model `Y_k = h(X_k, η_k)`, the controlled
Markov transition kernel `K`, the observation likelihood density `ρ` with respect to Lebesgue
measure, the information vector `I_k`, the nonlinear filtering prediction operator `G` and Bayes
update operator `F`, and output-feedback control policies.

## Main declarations

* `Papers.arxiv_2303_14094.StateVec`: state space `EuclideanSpace ℝ (Fin nx)`.
* `Papers.arxiv_2303_14094.controlledTransitionKernel`: controlled Markov kernel `K` induced by
  `f` and disturbance law `pXi`.
* `Papers.arxiv_2303_14094.observationKernel`: observation Markov kernel induced by `h` and
  `pEta`.
* `Papers.arxiv_2303_14094.HasObservationLikelihood`: Lebesgue density condition `ρ` for the
  observation kernel.
* `Papers.arxiv_2303_14094.InformationVector`: information history `I_k = (Y_0, U_0, ..., Y_k)`.
* `Papers.arxiv_2303_14094.filterPredict`: nonlinear filtering prediction step `G(μ, u)`.
* `Papers.arxiv_2303_14094.bayesCorrect` and `Papers.arxiv_2303_14094.filterUpdate`: Bayes
  correction and full nonlinear filtering update `F(μ, y, u)`.
* `Papers.arxiv_2303_14094.openLoopPredict` and `Papers.arxiv_2303_14094.filteredBelief`:
  multi-step prediction `μ_{k+i|k}` and posterior belief recursion `μ_k`.

## Source correspondence

* `sample.tex`: Section 2 (`\label{section_notation}`, lines 89–92)
  and Section 3.1 (`\label{section_setup}`, lines 94–145), equations `(\ref{sys_dyn})`,
  `(\ref{eq_obs})`, `(\ref{inf_vec})`, `(\ref{filtering_equation_red})`, and
  `(\ref{filtering_prop_red})`.

## Formalization Notes

None.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

public section

namespace Papers.arxiv_2303_14094

/-- Euclidean state space `ℝ^n` equipped with its standard inner product and Borel measurable
structure. -/
abbrev StateVec (n : ℕ) := EuclideanSpace ℝ (Fin n)

section SystemAndObservation

variable {nx nu nxi ny neta : ℕ}

/-- Discrete-time controlled transition Markov kernel `K` on `ℝ^{n_x} × ℝ^{n_u}` sending `(x, u)`
to the pushforward of the disturbance law `pXi` along `ξ ↦ f(x, u, ξ)`. -/
noncomputable def controlledTransitionKernel
    (f : StateVec nx → StateVec nu → StateVec nxi → StateVec nx)
    (pXi : Measure (StateVec nxi)) :
    Kernel (StateVec nx × StateVec nu) (StateVec nx) :=
  (Kernel.id ×ₖ Kernel.const (StateVec nx × StateVec nu) pXi).map
    (fun p : (StateVec nx × StateVec nu) × StateVec nxi => f p.1.1 p.1.2 p.2)

/-- Evaluation of `controlledTransitionKernel` at a state-control pair `(x, u)`. -/
@[simp]
theorem controlledTransitionKernel_apply
    (f : StateVec nx → StateVec nu → StateVec nxi → StateVec nx)
    (hf : Measurable (fun p : StateVec nx × StateVec nu × StateVec nxi => f p.1 p.2.1 p.2.2))
    (pXi : Measure (StateVec nxi)) [IsProbabilityMeasure pXi]
    (x : StateVec nx) (u : StateVec nu) :
    controlledTransitionKernel f pXi (x, u) = pXi.map (fun ξ => f x u ξ) := by
  have hmeasG : Measurable (fun p : (StateVec nx × StateVec nu) × StateVec nxi =>
      f p.1.1 p.1.2 p.2) :=
    hf.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have hmeasF : Measurable (fun ξ : StateVec nxi => ((x, u), ξ)) :=
    measurable_const.prodMk measurable_id
  rw [controlledTransitionKernel, Kernel.map_apply _ hmeasG, Kernel.prod_apply,
    Kernel.id_apply, Kernel.const_apply]
  rw [Measure.dirac_prod, Measure.map_map hmeasG hmeasF]
  rfl

/-- `controlledTransitionKernel` is a Markov kernel whenever `f` is measurable and `pXi` is a
probability measure. -/
theorem isMarkovKernel_controlledTransitionKernel
    {f : StateVec nx → StateVec nu → StateVec nxi → StateVec nx}
    (hf : Measurable (fun p : StateVec nx × StateVec nu × StateVec nxi => f p.1 p.2.1 p.2.2))
    (pXi : Measure (StateVec nxi)) [IsProbabilityMeasure pXi] :
    IsMarkovKernel (controlledTransitionKernel f pXi) where
  isProbabilityMeasure p := by
    rcases p with ⟨x, u⟩
    rw [controlledTransitionKernel_apply f hf pXi x u]
    exact (Measure.isProbabilityMeasure_map_iff
      (hf.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).aemeasurable).mpr
      inferInstance

/-- Observation Markov kernel sending a state `x ∈ ℝ^{n_x}` to the conditional distribution of
`Y_k = h(x, η_k)` under the observation noise law `pEta`. -/
noncomputable def observationKernel
    (h : StateVec nx → StateVec neta → StateVec ny)
    (pEta : Measure (StateVec neta)) :
    Kernel (StateVec nx) (StateVec ny) :=
  (Kernel.id ×ₖ Kernel.const (StateVec nx) pEta).map
    (fun p : StateVec nx × StateVec neta => h p.1 p.2)

/-- Evaluation of `observationKernel` at a state `x`. -/
@[simp]
theorem observationKernel_apply
    (h : StateVec nx → StateVec neta → StateVec ny)
    (hh : Measurable (fun p : StateVec nx × StateVec neta => h p.1 p.2))
    (pEta : Measure (StateVec neta)) [IsProbabilityMeasure pEta]
    (x : StateVec nx) :
    observationKernel h pEta x = pEta.map (fun η => h x η) := by
  have hmeasF : Measurable (fun η : StateVec neta => (x, η)) :=
    measurable_const.prodMk measurable_id
  rw [observationKernel, Kernel.map_apply _ hh, Kernel.prod_apply,
    Kernel.id_apply, Kernel.const_apply]
  rw [Measure.dirac_prod, Measure.map_map hh hmeasF]
  rfl

/-- `observationKernel` is a Markov kernel whenever `h` is measurable and `pEta` is a probability
measure. -/
theorem isMarkovKernel_observationKernel
    {h : StateVec nx → StateVec neta → StateVec ny}
    (hh : Measurable (fun p : StateVec nx × StateVec neta => h p.1 p.2))
    (pEta : Measure (StateVec neta)) [IsProbabilityMeasure pEta] :
    IsMarkovKernel (observationKernel h pEta) where
  isProbabilityMeasure x := by
    rw [observationKernel_apply h hh pEta x]
    exact (Measure.isProbabilityMeasure_map_iff
      (hh.comp (measurable_const.prodMk measurable_id)).aemeasurable).mpr inferInstance

/-- Observation likelihood density condition: for every state `x ∈ ℝ^{n_x}`, `y ↦ ρ(y, x)` is
non-negative, measurable, and serves as a Radon–Nikodym density of the conditional observation law
with respect to Lebesgue measure `volume` on `ℝ^{n_y}`. -/
def HasObservationLikelihood
    (h : StateVec nx → StateVec neta → StateVec ny)
    (pEta : Measure (StateVec neta))
    (ρ : StateVec ny → StateVec nx → ℝ) : Prop :=
  ∀ x : StateVec nx,
    (∀ y : StateVec ny, 0 ≤ ρ y x) ∧
    Measurable (fun y : StateVec ny => ρ y x) ∧
    pEta.map (fun η => h x η) = volume.withDensity (fun y => ENNReal.ofReal (ρ y x))

/-- Unfolding characterization of `HasObservationLikelihood`. -/
@[simp]
theorem hasObservationLikelihood_iff
    (h : StateVec nx → StateVec neta → StateVec ny)
    (pEta : Measure (StateVec neta))
    (ρ : StateVec ny → StateVec nx → ℝ) :
    HasObservationLikelihood h pEta ρ ↔
      ∀ x : StateVec nx,
        (∀ y : StateVec ny, 0 ≤ ρ y x) ∧
        Measurable (fun y : StateVec ny => ρ y x) ∧
        pEta.map (fun η => h x η) = volume.withDensity (fun y => ENNReal.ofReal (ρ y x)) :=
  Iff.rfl

/-- Under `HasObservationLikelihood`, the probability of `Y_k ∈ B` given `X_k = x` equals the
Lebesgue integral `∫⁻ y in B, ENNReal.ofReal (ρ y x) ∂volume`. -/
theorem HasObservationLikelihood.measure_apply
    {h : StateVec nx → StateVec neta → StateVec ny}
    {pEta : Measure (StateVec neta)}
    {ρ : StateVec ny → StateVec nx → ℝ}
    (hLik : HasObservationLikelihood h pEta ρ)
    (x : StateVec nx) {B : Set (StateVec ny)} (hB : MeasurableSet B) :
    pEta.map (fun η => h x η) B = ∫⁻ y in B, ENNReal.ofReal (ρ y x) ∂volume := by
  rw [(hLik x).2.2, withDensity_apply _ hB]

end SystemAndObservation

section InformationAndFiltering

variable {nx nu ny : ℕ}

/-- Information vector `I_k = (Y_0, U_0, ..., Y_{k-1}, U_{k-1}, Y_k)` available at time `k`. -/
structure InformationVector (ny nu k : ℕ) where
  /-- Observed outputs `Y_0, ..., Y_k`. -/
  observations : Fin (k + 1) → StateVec ny
  /-- Applied control inputs `U_0, ..., U_{k-1}`. -/
  controls : Fin k → StateVec nu

/-- Appending a new control `u` and observation `y` advances `I_k` to `I_{k+1}`. -/
def InformationVector.append {k : ℕ} (info : InformationVector ny nu k)
    (u : StateVec nu) (y : StateVec ny) : InformationVector ny nu (k + 1) where
  observations := Fin.snoc info.observations y
  controls := Fin.snoc info.controls u

@[simp]
theorem InformationVector.append_observations_castSucc {k : ℕ}
    (info : InformationVector ny nu k) (u : StateVec nu) (y : StateVec ny) (i : Fin (k + 1)) :
    (info.append u y).observations i.castSucc = info.observations i := by
  simp [InformationVector.append]

@[simp]
theorem InformationVector.append_observations_last {k : ℕ}
    (info : InformationVector ny nu k) (u : StateVec nu) (y : StateVec ny) :
    (info.append u y).observations (Fin.last (k + 1)) = y := by
  simp [InformationVector.append]

@[simp]
theorem InformationVector.append_controls_castSucc {k : ℕ}
    (info : InformationVector ny nu k) (u : StateVec nu) (y : StateVec ny) (i : Fin k) :
    (info.append u y).controls i.castSucc = info.controls i := by
  simp [InformationVector.append]

@[simp]
theorem InformationVector.append_controls_last {k : ℕ}
    (info : InformationVector ny nu k) (u : StateVec nu) (y : StateVec ny) :
    (info.append u y).controls (Fin.last k) = u := by
  simp [InformationVector.append]

/-- One-step nonlinear filtering prediction operator `G(μ, u)` propagating a state distribution `μ`
through the transition kernel `K(·, ·, u)`. -/
noncomputable def filterPredict
    (K : Kernel (StateVec nx × StateVec nu) (StateVec nx))
    (μ : Measure (StateVec nx)) (u : StateVec nu) :
    Measure (StateVec nx) :=
  (K.comap (fun x : StateVec nx => (x, u)) (measurable_id.prodMk measurable_const)) ∘ₘ μ

/-- Unfolding definition of `filterPredict`. -/
theorem filterPredict_def
    (K : Kernel (StateVec nx × StateVec nu) (StateVec nx))
    (μ : Measure (StateVec nx)) (u : StateVec nu) :
    filterPredict K μ u =
      (K.comap (fun x : StateVec nx => (x, u)) (measurable_id.prodMk measurable_const)) ∘ₘ μ := by
  rw [filterPredict]

/-- `filterPredict` maps probability measures to probability measures for every Markov kernel `K`
and control `u`. -/
instance instIsProbabilityMeasure_filterPredict
    (K : Kernel (StateVec nx × StateVec nu) (StateVec nx)) [IsMarkovKernel K]
    (μ : Measure (StateVec nx)) [IsProbabilityMeasure μ] (u : StateVec nu) :
    IsProbabilityMeasure (filterPredict K μ u) := by
  rw [filterPredict_def]
  infer_instance

/-- Unnormalized Bayes likelihood-weighted measure `ρ(y, ·) • μPred`. -/
noncomputable def bayesUnnorm
    (ρ : StateVec ny → StateVec nx → ℝ)
    (μPred : Measure (StateVec nx)) (y : StateVec ny) :
    Measure (StateVec nx) :=
  μPred.withDensity (fun x => ENNReal.ofReal (ρ y x))

/-- Normalizing marginal likelihood `∫⁻ x, ENNReal.ofReal (ρ y x) ∂μPred`. -/
noncomputable def bayesNormConst
    (ρ : StateVec ny → StateVec nx → ℝ)
    (μPred : Measure (StateVec nx)) (y : StateVec ny) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (ρ y x) ∂μPred

/-- Bayes measurement update normalizing `ρ(y, ·) • μPred` by its marginal likelihood. -/
noncomputable def bayesCorrect
    (ρ : StateVec ny → StateVec nx → ℝ)
    (μPred : Measure (StateVec nx)) (y : StateVec ny) :
    Measure (StateVec nx) :=
  (bayesNormConst ρ μPred y)⁻¹ • bayesUnnorm ρ μPred y

/-- Full one-step nonlinear filtering update `F(μ, y, u)` combining prediction `G(μ, u)` with
Bayes measurement correction at observation `y`. -/
noncomputable def filterUpdate
    (K : Kernel (StateVec nx × StateVec nu) (StateVec nx))
    (ρ : StateVec ny → StateVec nx → ℝ)
    (μ : Measure (StateVec nx)) (y : StateVec ny) (u : StateVec nu) :
    Measure (StateVec nx) :=
  bayesCorrect ρ (filterPredict K μ u) y

/-- When the normalizing likelihood constant is strictly positive and finite, `bayesCorrect`
produces a probability measure. -/
theorem isProbabilityMeasure_bayesCorrect
    {ρ : StateVec ny → StateVec nx → ℝ}
    {μPred : Measure (StateVec nx)} {y : StateVec ny}
    (hPos : bayesNormConst ρ μPred y ≠ 0)
    (hFin : bayesNormConst ρ μPred y ≠ ⊤) :
    IsProbabilityMeasure (bayesCorrect ρ μPred y) where
  measure_univ := by
    change ((bayesNormConst ρ μPred y)⁻¹ • bayesUnnorm ρ μPred y) Set.univ = 1
    rw [smul_apply, smul_eq_mul, bayesUnnorm,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact ENNReal.inv_mul_cancel hPos hFin

/-- Multi-step open-loop belief prediction `μ_{k+i|k}` defined recursively by
`μ_{k|k} = μ` and `μ_{k+i+1|k} = G(μ_{k+i|k}, u_i)`. -/
noncomputable def openLoopPredict
    (K : Kernel (StateVec nx × StateVec nu) (StateVec nx))
    (μ : Measure (StateVec nx)) (u : ℕ → StateVec nu) : ℕ → Measure (StateVec nx)
  | 0 => μ
  | i + 1 => filterPredict K (openLoopPredict K μ u i) (u i)

@[simp]
theorem openLoopPredict_zero
    (K : Kernel (StateVec nx × StateVec nu) (StateVec nx))
    (μ : Measure (StateVec nx)) (u : ℕ → StateVec nu) :
    openLoopPredict K μ u 0 = μ := by
  rw [openLoopPredict]

@[simp]
theorem openLoopPredict_succ
    (K : Kernel (StateVec nx × StateVec nu) (StateVec nx))
    (μ : Measure (StateVec nx)) (u : ℕ → StateVec nu) (i : ℕ) :
    openLoopPredict K μ u (i + 1) = filterPredict K (openLoopPredict K μ u i) (u i) := by
  rw [openLoopPredict]

/-- Closed-loop recursive nonlinear filter belief `μ_k` driven by observations `Y_{k+1}` and
controls `U_k`: `μ_0 = μ₀` and `μ_{k+1} = F(μ_k, Y_{k+1}, U_k)`. -/
noncomputable def filteredBelief
    (K : Kernel (StateVec nx × StateVec nu) (StateVec nx))
    (ρ : StateVec ny → StateVec nx → ℝ)
    (μ₀ : Measure (StateVec nx))
    (Y : ℕ → StateVec ny) (U : ℕ → StateVec nu) : ℕ → Measure (StateVec nx)
  | 0 => μ₀
  | k + 1 => filterUpdate K ρ (filteredBelief K ρ μ₀ Y U k) (Y (k + 1)) (U k)

@[simp]
theorem filteredBelief_zero
    (K : Kernel (StateVec nx × StateVec nu) (StateVec nx))
    (ρ : StateVec ny → StateVec nx → ℝ)
    (μ₀ : Measure (StateVec nx))
    (Y : ℕ → StateVec ny) (U : ℕ → StateVec nu) :
    filteredBelief K ρ μ₀ Y U 0 = μ₀ := by
  rw [filteredBelief]

@[simp]
theorem filteredBelief_succ
    (K : Kernel (StateVec nx × StateVec nu) (StateVec nx))
    (ρ : StateVec ny → StateVec nx → ℝ)
    (μ₀ : Measure (StateVec nx))
    (Y : ℕ → StateVec ny) (U : ℕ → StateVec nu) (k : ℕ) :
    filteredBelief K ρ μ₀ Y U (k + 1) =
      filterUpdate K ρ (filteredBelief K ρ μ₀ Y U k) (Y (k + 1)) (U k) := by
  rw [filteredBelief]

/-- Belief-space output-feedback control policy at time `k`, mapping the conditional state
distribution `μ_k` to a control input `U_k ∈ ℝ^{n_u}`. -/
abbrev BeliefControlPolicy (nx nu : ℕ) := Measure (StateVec nx) → StateVec nu

/-- Finite-horizon sequence of belief-space control policies `π_{i:j} = (π_i, ..., π_j)` for
`i ≤ j`. -/
abbrev PolicySequence (nx nu : ℕ) (i j : ℕ) :=
  Fin (j - i + 1) → BeliefControlPolicy nx nu

end InformationAndFiltering

end Papers.arxiv_2303_14094
