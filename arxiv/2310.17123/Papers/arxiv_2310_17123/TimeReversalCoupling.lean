module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro F. Ramírez, Santiago Saglietti,
   Lingyun Shao, "A non-oriented first passage percolation model and statistical invariance by
   time reversal", arXiv:2310.17123, https://arxiv.org/abs/2310.17123, DOI:
   https://doi.org/10.1016/j.spa.2024.104413. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomWalk.DirichletEnvironment.TimeReversal
public import Mathlib.MeasureTheory.Measure.Tight
public import Papers.arxiv_2310_17123.ClosedLoop

import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Time-Reversal Coupling for Generalized Bernoulli--Exponential Percolation

Formalization of the main time-reversal coupling theorem via small-scale rescaled Dirichlet random
environments, tightness, and Prokhorov's theorem for Ramírez, Saglietti, and Shao, *A non-oriented
first passage percolation model and statistical invariance by time reversal*
(`nofpp-submitted.tex`).

## Main declarations

- `envLogMap`, `upsilonPotential`, `upsilonTripleMap`,
  `isTimeRevBalanced_envLogMap_timeRevEnv`,
  `upsilonPotential_balance_of_mem_posSimplexEnv`, `upsilonMeasure`,
  `isProbabilityMeasure_upsilonMeasure`, `upsilonProbMeasure`,
  `coe_upsilonProbMeasure_of_pos`: rescaled maps, stationary coboundary potential, and laws.
- `envLogProbMeasure`, `coe_envLogProbMeasure_of_pos`,
  `tendsto_envLogProbMeasure`, `tendsto_envLogProbMeasure_seq`,
  `map_fst_upsilonMeasure`, `map_snd_fst_upsilonMeasure`:
  small-scale Dirichlet weak limit to `beEnvMeasure` and forward/dual marginal laws.
- `isTightMeasureSet_upsilonMeasure_seq`, `isTightMeasureSet_upsilonProbMeasure_seq`,
  `exists_subseq_tendsto_upsilonProbMeasure`: sequential tightness and Prokhorov limit.
- `exists_beEnvMeasure_timeRev_coupling`,
  `exists_beEnvMeasure_timeRev_coupling_of_reflTransGen`,
  `exists_hasLaw_beEnvMeasure_timeRev_coupling`,
  `map_pi_firstPassageTime_return_beEnvMeasure_eq`,
  `map_firstPassageTime_return_beEnvMeasure_eq`:
  time-reversal coupling and distributional invariance of first passage return times `T(x, x)`.
- `bidirCycleFin3_beEnvMeasure_coupling_witness`,
  `exists_pos_weights_not_beEnvMeasure_timeRev_coupling`:
  asymmetric `[Nontrivial]` witness on `Fin 3` and sharpness of `Digraph.divergence a = 0`.

## Source correspondence

- Section 2, `\label{tone}` (lines 351--368): `exists_beEnvMeasure_timeRev_coupling`,
  `exists_beEnvMeasure_timeRev_coupling_of_reflTransGen`,
  `exists_hasLaw_beEnvMeasure_timeRev_coupling`,
  `map_pi_firstPassageTime_return_beEnvMeasure_eq`,
  `map_firstPassageTime_return_beEnvMeasure_eq`.
- Section 4, `\eqref{eone}`, `\eqref{two}`, Lemma 4.1 `\label{l:two}`, `\eqref{eq:convlim}`
  (lines 489--540): `envLogMap`, `upsilonPotential`, `upsilonTripleMap`,
  `upsilonMeasure`, `upsilonProbMeasure`, `tendsto_envLogProbMeasure`,
  `map_snd_fst_upsilonMeasure`, `isTightMeasureSet_upsilonMeasure_seq`,
  `exists_subseq_tendsto_upsilonProbMeasure`.

-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Relation Set Topology
open scoped BigOperators Digraph ENNReal NNReal

namespace Papers.arxiv_2310_17123

/-- `BorelSpace` instance on `EuclideanSpace ℝ ι` for finite index types. -/
local instance instBorelSpaceEuclideanSpace {ι : Type*} [Finite ι] :
    BorelSpace (EuclideanSpace ℝ ι) := PiLp.borelSpace 2
/-- `SecondCountableTopology` instance on `EuclideanSpace ℝ ι` for finite index types. -/
local instance instSecondCountableTopologyEuclideanSpace {ι : Type*} [Finite ι] :
    SecondCountableTopology (EuclideanSpace ℝ ι) := PiLp.secondCountableTopology 2 (fun _ : ι ↦ ℝ)
/-- `BorelSpace` instance on `ProbabilityTheory.Env G` for a finite vertex type. -/
local instance instBorelSpaceEnv {V : Type*} [Finite V] (G : Digraph V) : BorelSpace (Env G) :=
  Pi.borelSpace
/-- `OpensMeasurableSpace` instance on `ProbabilityTheory.Env G` for a finite vertex type. -/
local instance instOpensMeasurableSpaceEnv {V : Type*} [Finite V] (G : Digraph V) :
    OpensMeasurableSpace (Env G) := BorelSpace.opensMeasurable
/-- `SecondCountableTopology` instance on `ProbabilityTheory.Env G` for a finite vertex type. -/
local instance instSecondCountableTopologyEnv {V : Type*} [Finite V] (G : Digraph V) :
    SecondCountableTopology (Env G) := inferInstance

/-! ### Section 1: Rescaled Maps, Stationary Potential, and Finite-Scale Balance -/

section RescaledMaps

/-- Vertexwise `-ε log` transformation on digraph environments `Env G`. -/
noncomputable def envLogMap {V : Type*} (G : Digraph V) (ε : ℝ) (ω : Env G) : Env G :=
  fun x ↦ dirichletLogMap ε (ω x)
/-- Definitional unfolding of `envLogMap`. -/
theorem envLogMap_def {V : Type*} (G : Digraph V) (ε : ℝ) :
    envLogMap G ε = fun ω x ↦ dirichletLogMap ε (ω x) := rfl
/-- Coordinate evaluation of `envLogMap` at vertex `x`. -/
@[simp, grind =] theorem envLogMap_apply {V : Type*} (G : Digraph V) (ε : ℝ) (ω : Env G) (x : V) :
    envLogMap G ε ω x = dirichletLogMap ε (ω x) := rfl

/-- Measurability of `envLogMap G ε` on a finite vertex type. -/
@[fun_prop] theorem measurable_envLogMap {V : Type*} [Finite V] (G : Digraph V) (ε : ℝ) :
    Measurable (envLogMap G ε) :=
  measurable_pi_iff.mpr fun x ↦ (measurable_dirichletLogMap ε).comp (measurable_pi_apply x)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Logarithmic stationary-distribution coboundary potential `-ε log π^ω(x) + ε log π^ω(y)`. -/
noncomputable def upsilonPotential (G : Digraph V) [DecidableRel G.Adj] (ε : ℝ) (ω : Env G)
    (e : G.Edge) : ℝ :=
  -ε * Real.log (stationaryVec (envMatrix G ω) e.1.1) +
    ε * Real.log (stationaryVec (envMatrix G ω) e.1.2)
/-- Definitional unfolding of `upsilonPotential`. -/
theorem upsilonPotential_def (G : Digraph V) [DecidableRel G.Adj] (ε : ℝ) :
    upsilonPotential G ε = fun ω e ↦ -ε * Real.log (stationaryVec (envMatrix G ω) e.1.1) +
      ε * Real.log (stationaryVec (envMatrix G ω) e.1.2) := rfl
/-- Coordinate evaluation of `upsilonPotential` at edge `e`. -/
@[simp, grind =] theorem upsilonPotential_apply (G : Digraph V) [DecidableRel G.Adj] (ε : ℝ)
    (ω : Env G) (e : G.Edge) : upsilonPotential G ε ω e =
      -ε * Real.log (stationaryVec (envMatrix G ω) e.1.1) +
        ε * Real.log (stationaryVec (envMatrix G ω) e.1.2) := rfl

/-- Global Borel measurability of `upsilonPotential G ε`. -/
@[fun_prop] theorem measurable_upsilonPotential (G : Digraph V) [DecidableRel G.Adj] (ε : ℝ) :
    Measurable (upsilonPotential G ε) := by
  refine measurable_pi_iff.mpr fun e ↦ ?_
  have hstat (z : V) : Measurable fun ω : Env G ↦ stationaryVec (envMatrix G ω) z :=
    (measurable_stationaryVec_apply z).comp (measurable_envMatrix G)
  exact (measurable_const.mul (Real.measurable_log.comp (hstat e.1.1))).add
    (measurable_const.mul (Real.measurable_log.comp (hstat e.1.2)))

/-- Every `upsilonPotential G ε ω` satisfies the closed-loop property on `G`. -/
theorem hasClosedLoopProperty_upsilonPotential (G : Digraph V) [DecidableRel G.Adj] (ε : ℝ)
    (ω : Env G) : HasClosedLoopProperty G (upsilonPotential G ε ω) :=
  hasClosedLoopProperty_of_potential
    (g := fun v ↦ ε * Real.log (stationaryVec (envMatrix G ω) v))
    fun e ↦ by rw [upsilonPotential_apply]; ring

/-- Rescaled triple map `(envLogMap G ε ω, envLogMap G.reverse ε (timeRevEnv G ω), upsilonPotential
G ε ω)`. -/
noncomputable def upsilonTripleMap (G : Digraph V) [DecidableRel G.Adj] (ε : ℝ) (ω : Env G) :
    Env G × Env G.reverse × (G.Edge → ℝ) :=
  (envLogMap G ε ω, envLogMap G.reverse ε (timeRevEnv G ω), upsilonPotential G ε ω)
/-- Definitional unfolding of `upsilonTripleMap`. -/
theorem upsilonTripleMap_def (G : Digraph V) [DecidableRel G.Adj] (ε : ℝ) :
    upsilonTripleMap G ε = fun ω ↦
      (envLogMap G ε ω, envLogMap G.reverse ε (timeRevEnv G ω), upsilonPotential G ε ω) := rfl
/-- First projection of `upsilonTripleMap`. -/
@[simp, grind =] theorem upsilonTripleMap_fst (G : Digraph V) [DecidableRel G.Adj] (ε : ℝ)
    (ω : Env G) : (upsilonTripleMap G ε ω).1 = envLogMap G ε ω := rfl
/-- Second projection of `upsilonTripleMap`. -/
@[simp, grind =] theorem upsilonTripleMap_snd_fst (G : Digraph V) [DecidableRel G.Adj] (ε : ℝ)
    (ω : Env G) : (upsilonTripleMap G ε ω).2.1 = envLogMap G.reverse ε (timeRevEnv G ω) := rfl
/-- Third projection of `upsilonTripleMap`. -/
@[simp, grind =] theorem upsilonTripleMap_snd_snd (G : Digraph V) [DecidableRel G.Adj] (ε : ℝ)
    (ω : Env G) : (upsilonTripleMap G ε ω).2.2 = upsilonPotential G ε ω := rfl

/-- Global Borel measurability of `upsilonTripleMap G ε`. -/
@[fun_prop] theorem measurable_upsilonTripleMap (G : Digraph V) [DecidableRel G.Adj] (ε : ℝ) :
    Measurable (upsilonTripleMap G ε) :=
  (measurable_envLogMap G ε).prodMk
    (((measurable_envLogMap G.reverse ε).comp (measurable_timeRevEnv G)).prodMk
      (measurable_upsilonPotential G ε))

/-- Finite-scale Sabot--Tarrès balance for `envLogMap G ε ω` and `timeRevEnv G ω` on
`posSimplexEnv G`. -/
theorem isTimeRevBalanced_envLogMap_timeRevEnv [Nonempty V] {G : Digraph V} [DecidableRel G.Adj]
    (hconn : ∀ x y : V, TransGen G.Adj x y) {ω : Env G} (hω : ω ∈ posSimplexEnv G) (ε : ℝ) :
    IsTimeRevBalanced G (envLogMap G ε ω) (envLogMap G.reverse ε (timeRevEnv G ω))
      (-upsilonPotential G ε ω) := by
  have hpot : -upsilonPotential G ε ω = fun e ↦
      ε * Real.log (stationaryVec (envMatrix G ω) e.1.1) -
        ε * Real.log (stationaryVec (envMatrix G ω) e.1.2) := by
    ext e; rw [Pi.neg_apply, upsilonPotential_apply]; ring
  exact hpot ▸ isTimeRevBalanced_dirichletLogMap_timeRevEnv hconn hω ε

/-- Additive finite-scale balance on `posSimplexEnv G`. -/
theorem upsilonPotential_balance_of_mem_posSimplexEnv [Nonempty V] {G : Digraph V}
    [DecidableRel G.Adj] (hconn : ∀ x y : V, TransGen G.Adj x y) {ω : Env G}
    (hω : ω ∈ posSimplexEnv G) (ε : ℝ) :
    HasClosedLoopProperty G (upsilonPotential G ε ω) ∧
      ∀ (x : V) (e : G.OutEdge x),
        envLogMap G.reverse ε (timeRevEnv G ω) e.1.1.2 ⟨G.edgeRev e.1, rfl⟩ =
          upsilonPotential G ε ω e.1 + envLogMap G ε ω x e :=
  isTimeRevBalanced_neg_iff.mp (isTimeRevBalanced_envLogMap_timeRevEnv hconn hω ε)

/-- Joint law pushing `dirichletEnvMeasure G (ε • a)` forward along `upsilonTripleMap G ε`. -/
noncomputable def upsilonMeasure (G : Digraph V) [DecidableRel G.Adj] (a : G.Edge → ℝ) (ε : ℝ) :
    Measure (Env G × Env G.reverse × (G.Edge → ℝ)) :=
  (dirichletEnvMeasure G (ε • a)).map (upsilonTripleMap G ε)
/-- Definitional unfolding of `upsilonMeasure`. -/
theorem upsilonMeasure_def (G : Digraph V) [DecidableRel G.Adj] (a : G.Edge → ℝ) (ε : ℝ) :
    upsilonMeasure G a ε = (dirichletEnvMeasure G (ε • a)).map (upsilonTripleMap G ε) := rfl

/-- Under `∀ x y, TransGen G.Adj x y`, `0 < a e`, and `0 < ε`, `upsilonMeasure G a ε` is a
probability measure. -/
theorem isProbabilityMeasure_upsilonMeasure {G : Digraph V} [DecidableRel G.Adj]
    (hconn : ∀ x y : V, TransGen G.Adj x y) {a : G.Edge → ℝ} (ha : ∀ e, 0 < a e) {ε : ℝ}
    (hε : 0 < ε) : IsProbabilityMeasure (upsilonMeasure G a ε) := by
  rw [upsilonMeasure_def]
  let _ : IsProbabilityMeasure (dirichletEnvMeasure G (ε • a)) :=
    isProbabilityMeasure_dirichletEnvMeasure_of_transGen hconn fun e ↦ mul_pos hε (ha e)
  infer_instance

/-- Totalized `ProbabilityMeasure` wrapper around `upsilonMeasure G a ε`. -/
noncomputable def upsilonProbMeasure (G : Digraph V) [DecidableRel G.Adj] (a : G.Edge → ℝ)
    (ε : ℝ) : ProbabilityMeasure (Env G × Env G.reverse × (G.Edge → ℝ)) := by
  classical
  exact if h : IsProbabilityMeasure (upsilonMeasure G a ε) then
    ⟨upsilonMeasure G a ε, h⟩ else ⟨Measure.dirac 0, inferInstance⟩
/-- Definitional unfolding of `upsilonProbMeasure`. -/
theorem upsilonProbMeasure_def (G : Digraph V) [DecidableRel G.Adj] (a : G.Edge → ℝ) (ε : ℝ) :
    upsilonProbMeasure G a ε =
      let _ := Classical.propDecidable (IsProbabilityMeasure (upsilonMeasure G a ε))
      if h : IsProbabilityMeasure (upsilonMeasure G a ε) then
        ⟨upsilonMeasure G a ε, h⟩ else ⟨Measure.dirac 0, inferInstance⟩ := by classical rfl
/-- Coercion of `upsilonProbMeasure G a ε` to `Measure` in the valid positive regime. -/
@[simp, grind =] theorem coe_upsilonProbMeasure_of_pos {G : Digraph V} [DecidableRel G.Adj]
    (hconn : ∀ x y : V, TransGen G.Adj x y) {a : G.Edge → ℝ} (ha : ∀ e, 0 < a e) {ε : ℝ}
    (hε : 0 < ε) :
    (upsilonProbMeasure G a ε : Measure (Env G × Env G.reverse × (G.Edge → ℝ))) =
      upsilonMeasure G a ε := by
  simp [upsilonProbMeasure_def, isProbabilityMeasure_upsilonMeasure hconn ha hε]

end RescaledMaps

/-! ### Section 2: Environment-Level Small-Scale Limit and Sabot--Tournier Dual Marginal -/

section EnvironmentLimitAndMarginals

private lemma eq_of_isProbabilityMeasure_of_subsingleton {α : Type*} [MeasurableSpace α]
    [Subsingleton α] (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    μ = ν := by
  ext s _; rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · have hsu : s = Set.univ := Set.eq_univ_of_forall fun y ↦ Subsingleton.elim y x ▸ hx
    rw [hsu, measure_univ, measure_univ]

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Totalized probability measure on `Env G` pushing `dirichletEnvMeasure G (ε • a)` forward under
`envLogMap G ε` in the probability-measure regime, and `Measure.dirac 0` otherwise. -/
noncomputable def envLogProbMeasure (G : Digraph V) [DecidableRel G.Adj] (a : G.Edge → ℝ) (ε : ℝ) :
    ProbabilityMeasure (Env G) := by
  classical
  exact if h : IsProbabilityMeasure ((dirichletEnvMeasure G (ε • a)).map (envLogMap G ε)) then
    ⟨(dirichletEnvMeasure G (ε • a)).map (envLogMap G ε), h⟩ else ⟨Measure.dirac 0, inferInstance⟩
/-- Definitional unfolding of `envLogProbMeasure`. -/
theorem envLogProbMeasure_def (G : Digraph V) [DecidableRel G.Adj] (a : G.Edge → ℝ) (ε : ℝ) :
    envLogProbMeasure G a ε =
      let _ := Classical.propDecidable
        (IsProbabilityMeasure ((dirichletEnvMeasure G (ε • a)).map (envLogMap G ε)))
      if h : IsProbabilityMeasure ((dirichletEnvMeasure G (ε • a)).map (envLogMap G ε)) then
        ⟨(dirichletEnvMeasure G (ε • a)).map (envLogMap G ε), h⟩
      else ⟨Measure.dirac 0, inferInstance⟩ := by classical rfl
/-- Coercion of `envLogProbMeasure G a ε` to `Measure` in the valid positive regime. -/
@[simp, grind =] theorem coe_envLogProbMeasure_of_pos {G : Digraph V} [DecidableRel G.Adj]
    (hconn : ∀ x y : V, TransGen G.Adj x y) {a : G.Edge → ℝ} (ha : ∀ e, 0 < a e) {ε : ℝ}
    (hε : 0 < ε) :
    (envLogProbMeasure G a ε : Measure (Env G)) =
      (dirichletEnvMeasure G (ε • a)).map (envLogMap G ε) := by
  let _ : IsProbabilityMeasure (dirichletEnvMeasure G (ε • a)) :=
    isProbabilityMeasure_dirichletEnvMeasure_of_transGen hconn fun e ↦ mul_pos hε (ha e)
  have hprob : IsProbabilityMeasure ((dirichletEnvMeasure G (ε • a)).map (envLogMap G ε)) :=
    inferInstance
  simp [envLogProbMeasure_def, hprob]

private lemma tendsto_pi_dirichletLogProbMeasure {G : Digraph V} [DecidableRel G.Adj]
    [∀ x, Nonempty (G.OutEdge x)] {a : G.Edge → ℝ} (ha : ∀ e, 0 < a e) :
    let _ (x : V) := isProbabilityMeasure_bernoulliExpMeasure (fun e : G.OutEdge x ↦ ha e.1)
    Tendsto (fun ε ↦
        ProbabilityMeasure.pi fun x ↦ dirichletLogProbMeasure (fun e : G.OutEdge x ↦ a e.1) ε)
      (𝓝[>] 0) (𝓝 (ProbabilityMeasure.pi fun x ↦
        (bernoulliExpMeasure (fun e : G.OutEdge x ↦ a e.1)).toProbabilityMeasure)) := by
  intro _
  let raw_ε (ε : ℝ) (x : V) : ProbabilityMeasure (G.OutEdge x → ℝ) :=
    (dirichletLogProbMeasure (fun e : G.OutEdge x ↦ a e.1) ε).map
      (WithLp.ofLp : EuclideanSpace ℝ (G.OutEdge x) → (G.OutEdge x → ℝ))
  let raw_0 (x : V) : ProbabilityMeasure (G.OutEdge x → ℝ) :=
    ((bernoulliExpMeasure (fun e : G.OutEdge x ↦ a e.1)).toProbabilityMeasure).map
      (WithLp.ofLp : EuclideanSpace ℝ (G.OutEdge x) → (G.OutEdge x → ℝ))
  have hraw_pi : Tendsto (fun ε ↦ ProbabilityMeasure.pi (raw_ε ε)) (𝓝[>] 0)
      (𝓝 (ProbabilityMeasure.pi raw_0)) :=
    (ProbabilityMeasure.continuous_pi.tendsto _).comp (tendsto_pi_nhds.mpr fun x ↦
      ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
        (tendsto_dirichletLogProbMeasure (fun e : G.OutEdge x ↦ ha e.1))
        (PiLp.continuous_ofLp 2 (fun _ : G.OutEdge x ↦ ℝ)))
  let toEnv : (∀ x : V, G.OutEdge x → ℝ) → Env G := fun f x ↦ WithLp.toLp 2 (f x)
  have hcont_toEnv : Continuous toEnv :=
    continuous_pi fun x ↦ (PiLp.continuous_toLp 2 (fun _ : G.OutEdge x ↦ ℝ)).comp
      (continuous_apply x)
  have hpush := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hraw_pi hcont_toEnv
  have hid_pi (ν : ∀ x : V, ProbabilityMeasure (EuclideanSpace ℝ (G.OutEdge x))) :
      (ProbabilityMeasure.pi fun x ↦
        (ν x).map (WithLp.ofLp : EuclideanSpace ℝ (G.OutEdge x) → (G.OutEdge x → ℝ))).map toEnv =
      ProbabilityMeasure.pi ν := ProbabilityMeasure.toMeasure_injective <| by
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_pi,
      ProbabilityMeasure.toMeasure_pi]
    have h2 := Measure.pi_map_pi
      (μ := fun x : V ↦ (ν x).toMeasure.map
        (WithLp.ofLp : EuclideanSpace ℝ (G.OutEdge x) → (G.OutEdge x → ℝ)))
      (f := fun x : V ↦ (WithLp.toLp 2 : (G.OutEdge x → ℝ) → EuclideanSpace ℝ (G.OutEdge x)))
      (fun _ ↦ (WithLp.measurable_toLp 2 _).aemeasurable)
    have hfactors : (fun x : V ↦ ((ν x).map
          (WithLp.ofLp : EuclideanSpace ℝ (G.OutEdge x) → (G.OutEdge x → ℝ))).toMeasure) =
        fun x : V ↦ (ν x).toMeasure.map WithLp.ofLp :=
      funext fun _ ↦ ProbabilityMeasure.toMeasure_map _
    rw [hfactors, h2]
    exact congrArg Measure.pi (funext fun x ↦
      (Measure.map_map (WithLp.measurable_toLp 2 _) (WithLp.measurable_ofLp 2 _)).trans
        Measure.map_id)
  have heq_seq : (fun ε ↦ (ProbabilityMeasure.pi (raw_ε ε)).map toEnv) = fun ε ↦
      ProbabilityMeasure.pi fun x ↦ dirichletLogProbMeasure (fun e : G.OutEdge x ↦ a e.1) ε :=
    funext fun _ ↦ hid_pi _
  rwa [heq_seq, hid_pi] at hpush

/-- Environment-level small-scale Dirichlet limit: under `∀ x y, TransGen G.Adj x y` and positive
weights `a`, `envLogProbMeasure G a ε` converges weakly along `𝓝[>] 0` to `beEnvMeasure G a`. -/
theorem tendsto_envLogProbMeasure {G : Digraph V} [DecidableRel G.Adj]
    (hconn : ∀ x y : V, TransGen G.Adj x y) {a : G.Edge → ℝ} (ha : ∀ e, 0 < a e) :
    Tendsto (envLogProbMeasure G a) (𝓝[>] 0)
      (𝓝 ⟨beEnvMeasure G a, isProbabilityMeasure_beEnvMeasure_of_transGen hconn ha⟩) := by
  let _ (x : V) : Nonempty (G.OutEdge x) := G.nonempty_outEdge_of_transGen hconn x
  let _ (x : V) := isProbabilityMeasure_bernoulliExpMeasure (fun e : G.OutEdge x ↦ ha e.1)
  let target : ProbabilityMeasure (Env G) := ProbabilityMeasure.pi fun x ↦
    (bernoulliExpMeasure (fun e : G.OutEdge x ↦ a e.1)).toProbabilityMeasure
  have hlim : Tendsto (fun ε ↦
        ProbabilityMeasure.pi fun x ↦ dirichletLogProbMeasure (fun e : G.OutEdge x ↦ a e.1) ε)
      (𝓝[>] 0) (𝓝 target) := tendsto_pi_dirichletLogProbMeasure ha
  have htarget : target =
      ⟨beEnvMeasure G a, isProbabilityMeasure_beEnvMeasure_of_transGen hconn ha⟩ := by
    apply ProbabilityMeasure.toMeasure_injective; change target.toMeasure = beEnvMeasure G a
    rw [ProbabilityMeasure.toMeasure_pi, beEnvMeasure_def]; rfl
  rw [htarget] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  replace hε : 0 < ε := mem_Ioi.mp hε
  apply ProbabilityMeasure.toMeasure_injective
  have hsmul : ε • a = fun e ↦ ε * a e := rfl
  rw [ProbabilityMeasure.toMeasure_pi, coe_envLogProbMeasure_of_pos hconn ha hε, hsmul,
    dirichletEnvMeasure_def, envLogMap_def]
  let _ (x : V) := TauCeti.Probability.isProbabilityMeasure_dirichletMeasure
    (a := fun e : G.OutEdge x ↦ ε * a e.1) fun e ↦ mul_pos hε (ha e.1)
  have hpi := Measure.pi_map_pi
    (μ := fun x : V ↦ TauCeti.Probability.dirichletMeasure fun e : G.OutEdge x ↦ ε * a e.1)
    (f := fun (x : V) ↦ dirichletLogMap (ι := G.OutEdge x) ε)
    (fun _ ↦ (measurable_dirichletLogMap ε).aemeasurable)
  have hfactors : (fun x : V ↦ (dirichletLogProbMeasure (fun e : G.OutEdge x ↦ a e.1) ε :
        Measure (EuclideanSpace ℝ (G.OutEdge x)))) =
      fun x : V ↦ (TauCeti.Probability.dirichletMeasure fun e : G.OutEdge x ↦ ε * a e.1).map
        (dirichletLogMap ε) :=
    funext fun x ↦ coe_dirichletLogProbMeasure_of_pos (fun e : G.OutEdge x ↦ ha e.1) hε
  rw [hfactors]; exact hpi.symm

/-- Sequential environment-level small-scale Dirichlet limit along any positive null sequence. -/
theorem tendsto_envLogProbMeasure_seq {G : Digraph V} [DecidableRel G.Adj]
    (hconn : ∀ x y : V, TransGen G.Adj x y) {a : G.Edge → ℝ} (ha : ∀ e, 0 < a e) {ε : ℕ → ℝ}
    (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n ↦ envLogProbMeasure G a (ε n)) atTop
      (𝓝 ⟨beEnvMeasure G a, isProbabilityMeasure_beEnvMeasure_of_transGen hconn ha⟩) :=
  (tendsto_envLogProbMeasure hconn ha).comp
    (tendsto_nhdsWithin_iff.mpr ⟨hε_lim, Eventually.of_forall hε_pos⟩)

/-- First marginal of `upsilonMeasure G a ε`. -/
theorem map_fst_upsilonMeasure (G : Digraph V) [DecidableRel G.Adj] (a : G.Edge → ℝ) (ε : ℝ) :
    (upsilonMeasure G a ε).map Prod.fst = (dirichletEnvMeasure G (ε • a)).map (envLogMap G ε) := by
  rw [upsilonMeasure_def, Measure.map_map measurable_fst (measurable_upsilonTripleMap G ε)]; rfl

/-- Second marginal of `upsilonMeasure G a ε` under strong connectivity, positive
divergence-free weights, and `0 < ε`. -/
theorem map_snd_fst_upsilonMeasure {G : Digraph V} [DecidableRel G.Adj]
    (hconn : ∀ x y : V, TransGen G.Adj x y) {a : G.Edge → ℝ} (ha : ∀ e, 0 < a e)
    (hdiv : ∀ x, G.divergence a x = 0) {ε : ℝ} (hε : 0 < ε) :
    (upsilonMeasure G a ε).map (fun p ↦ p.2.1) =
      (dirichletEnvMeasure G.reverse (ε • G.revWeight a)).map (envLogMap G.reverse ε) := by
  have hm21 : Measurable (fun p : Env G × Env G.reverse × (G.Edge → ℝ) ↦ p.2.1) := by fun_prop
  rcases isEmpty_or_nonempty V with hV | hV
  · let _ : Subsingleton (Env G.reverse) := ⟨fun _ _ ↦ funext fun y ↦ isEmptyElim y⟩
    let _ : IsProbabilityMeasure (upsilonMeasure G a ε) :=
      isProbabilityMeasure_upsilonMeasure hconn ha hε
    let _ : IsProbabilityMeasure (dirichletEnvMeasure G.reverse (ε • G.revWeight a)) :=
      isProbabilityMeasure_dirichletEnvMeasure_of_transGen
        (G.forall_transGen_reverse_iff.mpr hconn) fun er ↦ mul_pos hε (ha (G.edgeRev.symm er))
    exact eq_of_isProbabilityMeasure_of_subsingleton _ _
  · rw [upsilonMeasure_def, Measure.map_map hm21 (measurable_upsilonTripleMap G ε),
      show ((fun p : Env G × Env G.reverse × (G.Edge → ℝ) ↦ p.2.1) ∘ upsilonTripleMap G ε) =
        envLogMap G.reverse ε ∘ timeRevEnv G from rfl,
      ← Measure.map_map (measurable_envLogMap G.reverse ε) (measurable_timeRevEnv G),
      map_timeRevEnv_dirichletEnvMeasure_smul hconn ha hdiv hε]

end EnvironmentLimitAndMarginals

/-! ### Section 3: Sequential Tightness and Prokhorov Subsequential Limit -/

section TightnessAndProkhorov

private lemma isTightMeasureSet_range_of_tendsto {𝓧 : Type*} [PseudoMetricSpace 𝓧]
    [CompleteSpace 𝓧] [SecondCountableTopology 𝓧] [MeasurableSpace 𝓧] [BorelSpace 𝓧]
    {ν : ℕ → ProbabilityMeasure 𝓧} {ν₀ : ProbabilityMeasure 𝓧} (hν : Tendsto ν atTop (𝓝 ν₀)) :
    IsTightMeasureSet (Set.range fun n ↦ (ν n : Measure 𝓧)) := by
  have htight := isTightMeasureSet_of_isCompact_closure (S := Set.range ν)
    (IsCompact.closure_of_subset hν.isCompact_insert_range (Set.subset_insert ν₀ (Set.range ν)))
  rwa [show {((μ : ProbabilityMeasure 𝓧) : Measure 𝓧) | μ ∈ Set.range ν} =
      Set.range fun n ↦ (ν n : Measure 𝓧) by ext; simp] at htight

private lemma map_eq_of_tendsto_probMeasure {α β : Type*} [MeasurableSpace α] [TopologicalSpace α]
    [OpensMeasurableSpace α] [MeasurableSpace β] [TopologicalSpace β] [BorelSpace β]
    [T2Space (ProbabilityMeasure β)] {ν : ℕ → ProbabilityMeasure α}
    {Υ : ProbabilityMeasure α} (hν : Tendsto ν atTop (𝓝 Υ)) {f : α → β} (hf : Continuous f)
    {ρ : ℕ → ProbabilityMeasure β} {ρ₀ : ProbabilityMeasure β} (hρ : Tendsto ρ atTop (𝓝 ρ₀))
    (heq : ∀ n, (ν n).toMeasure.map f = (ρ n).toMeasure) :
    Υ.toMeasure.map f = ρ₀.toMeasure := by
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous ν Υ hν hf
  have hfun : (fun n ↦ (ν n).map f) = ρ := funext fun n ↦ ProbabilityMeasure.toMeasure_injective <|
    (ProbabilityMeasure.toMeasure_map _).trans (heq n)
  rw [hfun] at hmap
  simpa [ProbabilityMeasure.toMeasure_map] using
    congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hmap hρ)

private def reconstructUpsilonTriple {V : Type*} (G : Digraph V)
    (q : Env G × Env G.reverse) : Env G × Env G.reverse × (G.Edge → ℝ) :=
  (q.1, q.2, fun e ↦ q.2 e.1.2 ⟨G.edgeRev e, rfl⟩ - q.1 e.1.1 ⟨e, rfl⟩)

private lemma continuous_reconstructUpsilonTriple {V : Type*} (G : Digraph V) :
    Continuous (reconstructUpsilonTriple G) :=
  continuous_fst.prodMk <| continuous_snd.prodMk <| continuous_pi fun e ↦
    ((PiLp.continuous_apply 2 (fun _ : G.reverse.OutEdge e.1.2 ↦ ℝ) ⟨G.edgeRev e, rfl⟩).comp
      ((continuous_apply e.1.2).comp continuous_snd)).sub
    ((PiLp.continuous_apply 2 (fun _ : G.OutEdge e.1.1 ↦ ℝ) ⟨e, rfl⟩).comp
      ((continuous_apply e.1.1).comp continuous_fst))

private lemma isClosed_balanceLocus {V : Type*} (G : Digraph V) :
    IsClosed {p : Env G × Env G.reverse × (G.Edge → ℝ) |
      HasClosedLoopProperty G p.2.2 ∧
        ∀ (x : V) (e : G.OutEdge x), p.2.1 e.1.1.2 ⟨G.edgeRev e.1, rfl⟩ = p.2.2 e.1 + p.1 x e} := by
  have heq :
      {p : Env G × Env G.reverse × (G.Edge → ℝ) | HasClosedLoopProperty G p.2.2 ∧
        ∀ (x : V) (e : G.OutEdge x), p.2.1 e.1.1.2 ⟨G.edgeRev e.1, rfl⟩ = p.2.2 e.1 + p.1 x e} =
      (fun p ↦ (p.1, p.2.1, -p.2.2)) ⁻¹' {q | IsTimeRevBalanced G q.1 q.2.1 q.2.2} :=
    Set.ext fun _ ↦ isTimeRevBalanced_neg_iff.symm
  rw [heq]
  exact (isClosed_setOf_isTimeRevBalanced G).preimage
    (continuous_fst.prodMk
      ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_snd).neg))

variable {V : Type*} [Fintype V] [DecidableEq V]

private noncomputable def upsilonPairMap (G : Digraph V) [DecidableRel G.Adj] (ε : ℝ)
    (ω : Env G) : Env G × Env G.reverse :=
  (envLogMap G ε ω, envLogMap G.reverse ε (timeRevEnv G ω))

private lemma measurable_upsilonPairMap (G : Digraph V) [DecidableRel G.Adj] (ε : ℝ) :
    Measurable (upsilonPairMap G ε) :=
  (measurable_envLogMap G ε).prodMk
    ((measurable_envLogMap G.reverse ε).comp (measurable_timeRevEnv G))

private lemma upsilonMeasure_eq_map_reconstructUpsilonTriple {G : Digraph V} [DecidableRel G.Adj]
    (hconn : ∀ x y : V, TransGen G.Adj x y) (a : G.Edge → ℝ) (ε : ℝ) :
    upsilonMeasure G a ε =
      ((dirichletEnvMeasure G (ε • a)).map (upsilonPairMap G ε)).map
        (reconstructUpsilonTriple G) := by
  rw [upsilonMeasure_def, Measure.map_map (continuous_reconstructUpsilonTriple G).measurable
    (measurable_upsilonPairMap G ε)]
  refine Measure.map_congr ?_
  rcases isEmpty_or_nonempty V with hV | hV
  · exact Eventually.of_forall fun _ ↦
      Prod.ext rfl (Prod.ext rfl (funext fun e ↦ isEmptyElim e.1.1))
  · filter_upwards [ae_mem_posSimplexEnv_dirichletEnvMeasure G (ε • a)] with ω hω
    have hbal := (upsilonPotential_balance_of_mem_posSimplexEnv hconn hω ε).2
    refine Prod.ext rfl (Prod.ext rfl (funext fun e ↦ ?_))
    have he := hbal e.1.1 ⟨e, rfl⟩
    dsimp only [Function.comp_apply, reconstructUpsilonTriple, upsilonPairMap, upsilonTripleMap]
    linarith

/-- Sequential tightness of `upsilonMeasure G a (ε n)` along any positive null sequence. -/
theorem isTightMeasureSet_upsilonMeasure_seq {G : Digraph V} [DecidableRel G.Adj]
    (hconn : ∀ x y : V, TransGen G.Adj x y) {a : G.Edge → ℝ} (ha : ∀ e, 0 < a e)
    (hdiv : ∀ x, G.divergence a x = 0) {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n)
    (hε_lim : Tendsto ε atTop (𝓝 0)) :
    IsTightMeasureSet (Set.range fun n ↦ upsilonMeasure G a (ε n)) := by
  let pairMeas (n : ℕ) : Measure (Env G × Env G.reverse) :=
    (dirichletEnvMeasure G (ε n • a)).map (upsilonPairMap G (ε n))
  have hfst_eq (n : ℕ) : (pairMeas n).fst = (envLogProbMeasure G a (ε n) : Measure _) := by
    rw [Measure.fst, Measure.map_map measurable_fst (measurable_upsilonPairMap G (ε n)),
      coe_envLogProbMeasure_of_pos hconn ha (hε_pos n)]; rfl
  have hconn_rev := G.forall_transGen_reverse_iff.mpr hconn
  have ha_rev : ∀ er : G.reverse.Edge, 0 < G.revWeight a er := fun er ↦ ha (G.edgeRev.symm er)
  have hm21 : Measurable (fun p : Env G × Env G.reverse × (G.Edge → ℝ) ↦ p.2.1) := by fun_prop
  have hsnd_eq (n : ℕ) :
      (pairMeas n).snd = (envLogProbMeasure G.reverse (G.revWeight a) (ε n) : Measure _) := by
    rw [Measure.snd, Measure.map_map measurable_snd (measurable_upsilonPairMap G (ε n)),
      coe_envLogProbMeasure_of_pos hconn_rev ha_rev (hε_pos n), ← map_snd_fst_upsilonMeasure
        hconn ha hdiv (hε_pos n), upsilonMeasure_def, Measure.map_map hm21
        (measurable_upsilonTripleMap G (ε n))]; rfl
  have htight₁ : IsTightMeasureSet (Measure.fst '' Set.range pairMeas) := by
    rw [show Measure.fst '' Set.range pairMeas =
      Set.range fun n ↦ (envLogProbMeasure G a (ε n) : Measure _) by ext; simp [hfst_eq]]
    exact isTightMeasureSet_range_of_tendsto (tendsto_envLogProbMeasure_seq hconn ha hε_pos hε_lim)
  have htight₂ : IsTightMeasureSet (Measure.snd '' Set.range pairMeas) := by
    rw [show Measure.snd '' Set.range pairMeas =
      Set.range fun n ↦ (envLogProbMeasure G.reverse (G.revWeight a) (ε n) : Measure _) by
        ext; simp [hsnd_eq]]
    exact isTightMeasureSet_range_of_tendsto
      (tendsto_envLogProbMeasure_seq hconn_rev ha_rev hε_pos hε_lim)
  have htight_map := (IsTightMeasureSet.prodMk htight₁ htight₂).map
    (continuous_reconstructUpsilonTriple G)
  rwa [show Measure.map (reconstructUpsilonTriple G) '' Set.range pairMeas =
    Set.range fun n ↦ upsilonMeasure G a (ε n) by
      ext; simp [pairMeas, ← upsilonMeasure_eq_map_reconstructUpsilonTriple hconn a]] at htight_map

/-- `ProbabilityMeasure`-coercion form of sequential tightness for `upsilonProbMeasure`. -/
theorem isTightMeasureSet_upsilonProbMeasure_seq {G : Digraph V} [DecidableRel G.Adj]
    (hconn : ∀ x y : V, TransGen G.Adj x y) {a : G.Edge → ℝ} (ha : ∀ e, 0 < a e)
    (hdiv : ∀ x, G.divergence a x = 0) {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n)
    (hε_lim : Tendsto ε atTop (𝓝 0)) :
    IsTightMeasureSet {((μ : ProbabilityMeasure (Env G × Env G.reverse × (G.Edge → ℝ))) :
      Measure (Env G × Env G.reverse × (G.Edge → ℝ))) |
      μ ∈ Set.range fun n ↦ upsilonProbMeasure G a (ε n)} := by
  convert isTightMeasureSet_upsilonMeasure_seq hconn ha hdiv hε_pos hε_lim using 1
  ext m; simp [coe_upsilonProbMeasure_of_pos hconn ha (hε_pos _)]

private lemma ae_upsilonMeasure_balance {G : Digraph V} [DecidableRel G.Adj]
    (hconn : ∀ x y : V, TransGen G.Adj x y) (a : G.Edge → ℝ) (ε : ℝ) :
    ∀ᵐ p ∂upsilonMeasure G a ε, HasClosedLoopProperty G p.2.2 ∧
      ∀ (x : V) (e : G.OutEdge x), p.2.1 e.1.1.2 ⟨G.edgeRev e.1, rfl⟩ = p.2.2 e.1 + p.1 x e := by
  rcases isEmpty_or_nonempty V with hV | hV
  · refine Eventually.of_forall fun _ ↦ ⟨?_, fun x ↦ isEmptyElim x⟩
    rw [hasClosedLoopProperty_def]; exact fun x ↦ isEmptyElim x
  · rw [upsilonMeasure_def, ae_map_iff (measurable_upsilonTripleMap G ε).aemeasurable
      (isClosed_balanceLocus G).measurableSet]
    filter_upwards [ae_mem_posSimplexEnv_dirichletEnvMeasure G (ε • a)] with ω hω
    exact upsilonPotential_balance_of_mem_posSimplexEnv hconn hω ε

/-- Prokhorov subsequential weak limit of `upsilonProbMeasure G a (ε n)` concentrating almost
everywhere on the closed-loop additive balance locus with forward/dual `beEnvMeasure` marginals. -/
theorem exists_subseq_tendsto_upsilonProbMeasure {G : Digraph V} [DecidableRel G.Adj]
    (hconn : ∀ x y : V, TransGen G.Adj x y) {a : G.Edge → ℝ} (ha : ∀ e, 0 < a e)
    (hdiv : ∀ x, G.divergence a x = 0) {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n)
    (hε_lim : Tendsto ε atTop (𝓝 0)) :
    ∃ (k : ℕ → ℕ) (Υ : ProbabilityMeasure (Env G × Env G.reverse × (G.Edge → ℝ))),
      StrictMono k ∧ Tendsto (fun n ↦ upsilonProbMeasure G a (ε (k n))) atTop (𝓝 Υ) ∧
      Υ.toMeasure.map Prod.fst = beEnvMeasure G a ∧
      Υ.toMeasure.map (fun p ↦ p.2.1) = beEnvMeasure G.reverse (G.revWeight a) ∧
      (∀ᵐ p ∂Υ.toMeasure, HasClosedLoopProperty G p.2.2 ∧
        ∀ (x : V) (e : G.OutEdge x),
          p.2.1 e.1.1.2 ⟨G.edgeRev e.1, rfl⟩ = p.2.2 e.1 + p.1 x e) := by
  obtain ⟨Υ, -, k, hk_mono, hk_lim⟩ := (isCompact_closure_of_isTightMeasureSet
    (isTightMeasureSet_upsilonProbMeasure_seq hconn ha hdiv hε_pos hε_lim)).isSeqCompact
    fun n ↦ subset_closure (Set.mem_range_self n)
  have hk_lim' : Tendsto (fun n ↦ upsilonProbMeasure G a (ε (k n))) atTop (𝓝 Υ) := hk_lim
  have hfst : Υ.toMeasure.map Prod.fst = beEnvMeasure G a :=
    map_eq_of_tendsto_probMeasure hk_lim' continuous_fst
      ((tendsto_envLogProbMeasure_seq hconn ha hε_pos hε_lim).comp hk_mono.tendsto_atTop) fun n ↦ by
        rw [coe_upsilonProbMeasure_of_pos hconn ha (hε_pos (k n)), map_fst_upsilonMeasure,
          Function.comp_apply, coe_envLogProbMeasure_of_pos hconn ha (hε_pos (k n))]
  have hconn_rev := G.forall_transGen_reverse_iff.mpr hconn
  have ha_rev : ∀ er : G.reverse.Edge, 0 < G.revWeight a er := fun er ↦ ha (G.edgeRev.symm er)
  have hsnd : Υ.toMeasure.map (fun p ↦ p.2.1) = beEnvMeasure G.reverse (G.revWeight a) :=
    map_eq_of_tendsto_probMeasure hk_lim'
      (by fun_prop : Continuous fun p : Env G × Env G.reverse × (G.Edge → ℝ) ↦ p.2.1)
      ((tendsto_envLogProbMeasure_seq hconn_rev ha_rev hε_pos hε_lim).comp hk_mono.tendsto_atTop)
      fun n ↦ by
        rw [coe_upsilonProbMeasure_of_pos hconn ha (hε_pos (k n)),
          map_snd_fst_upsilonMeasure hconn ha hdiv (hε_pos (k n)), Function.comp_apply,
          coe_envLogProbMeasure_of_pos hconn_rev ha_rev (hε_pos (k n))]
  let F := {p : Env G × Env G.reverse × (G.Edge → ℝ) | HasClosedLoopProperty G p.2.2 ∧
    ∀ (x : V) (e : G.OutEdge x), p.2.1 e.1.1.2 ⟨G.edgeRev e.1, rfl⟩ = p.2.2 e.1 + p.1 x e}
  have hF_closed : IsClosed F := isClosed_balanceLocus G
  have hF_one (n : ℕ) : (upsilonProbMeasure G a (ε (k n)) : Measure _) F = 1 := by
    rw [coe_upsilonProbMeasure_of_pos hconn ha (hε_pos (k n))]
    let _ := isProbabilityMeasure_upsilonMeasure hconn ha (hε_pos (k n))
    have hcompl : upsilonMeasure G a (ε (k n)) Fᶜ = 0 :=
      ae_iff.mp (ae_upsilonMeasure_balance hconn a (ε (k n)))
    have huniv := prob_compl_eq_one_sub (μ := upsilonMeasure G a (ε (k n))) hF_closed.measurableSet
    rw [hcompl] at huniv; exact le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp huniv.symm)
  have hlimsup := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hk_lim' hF_closed
  have hseq : (fun n ↦ (upsilonProbMeasure G a (ε (k n)) : Measure _) F) = fun _ ↦ (1 : ℝ≥0∞) :=
    funext hF_one
  rw [hseq, Filter.limsup_const] at hlimsup
  have hΥ_compl : Υ.toMeasure Fᶜ = 0 := by
    rw [prob_compl_eq_one_sub hF_closed.measurableSet, le_antisymm prob_le_one hlimsup, tsub_self]
  exact ⟨k, Υ, hk_mono, hk_lim', hfst, hsnd, ae_iff.mpr hΥ_compl⟩

end TightnessAndProkhorov

/-! ### Section 4: Main Time-Reversal Coupling, Return-Time Invariance, and Sharpness -/

section MainTheoremAndCorollaries
universe u

/-- **Time-reversal coupling for generalized Bernoulli--Exponential environments**: on any finite
strongly connected digraph `G` with positive divergence-free edge weights `a`, there exists a
probability measure `μ` coupling `beEnvMeasure G a` and `beEnvMeasure G.reverse (G.revWeight a)`
via an almost-surely closed-loop edge potential with additive edge balance and closed-walk
passage-time invariance. -/
theorem exists_beEnvMeasure_timeRev_coupling {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj] (hconn : ∀ x y : V, TransGen G.Adj x y)
    {a : G.Edge → ℝ} (ha : ∀ e, 0 < a e) (hdiv : ∀ x, G.divergence a x = 0) :
    ∃ μ : Measure (Env G × Env G.reverse × (G.Edge → ℝ)),
      IsProbabilityMeasure μ ∧ μ.map Prod.fst = beEnvMeasure G a ∧
      μ.map (fun p ↦ p.2.1) = beEnvMeasure G.reverse (G.revWeight a) ∧
      (∀ᵐ p ∂μ, HasClosedLoopProperty G p.2.2) ∧
      (∀ᵐ p ∂μ, ∀ (x : V) (e : G.OutEdge x),
        p.2.1 e.1.1.2 ⟨G.edgeRev e.1, rfl⟩ = p.2.2 e.1 + p.1 x e) ∧
      (∀ᵐ p ∂μ, IsTimeRevBalanced G p.1 p.2.1 (-p.2.2)) ∧
      (∀ᵐ p ∂μ, ∀ (x : V) (w : TauCeti.ArrowWalk G.AdjHom x x),
        walkPassageTime G p.1 w = walkPassageTime G.reverse p.2.1 (reverseArrowWalk w)) := by
  obtain ⟨ε, -, hε_pos, hε_lim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  obtain ⟨_, Υ, -, -, hfst, hsnd, hae⟩ :=
    exists_subseq_tendsto_upsilonProbMeasure hconn ha hdiv hε_pos hε_lim
  have hbal : ∀ᵐ p ∂Υ.toMeasure, IsTimeRevBalanced G p.1 p.2.1 (-p.2.2) :=
    hae.mono fun _ hp ↦ isTimeRevBalanced_neg_iff.mpr hp
  exact ⟨Υ.toMeasure, Υ.prop, hfst, hsnd, hae.mono fun _ hp ↦ hp.1, hae.mono fun _ hp ↦ hp.2, hbal,
    hbal.mono fun _ hp _ w ↦ (walkPassageTime_reverseArrowWalk_eq hp w).symm⟩

/-- Reflexive-transitive connectivity variant of `exists_beEnvMeasure_timeRev_coupling` on a
nontrivial finite digraph (`[Nontrivial V]` and `∀ x y, ReflTransGen G.Adj x y`). -/
theorem exists_beEnvMeasure_timeRev_coupling_of_reflTransGen {V : Type*} [Fintype V]
    [DecidableEq V] [Nontrivial V] {G : Digraph V} [DecidableRel G.Adj]
    (hconn : ∀ x y : V, ReflTransGen G.Adj x y) {a : G.Edge → ℝ} (ha : ∀ e, 0 < a e)
    (hdiv : ∀ x, G.divergence a x = 0) :
    ∃ μ : Measure (Env G × Env G.reverse × (G.Edge → ℝ)),
      IsProbabilityMeasure μ ∧ μ.map Prod.fst = beEnvMeasure G a ∧
      μ.map (fun p ↦ p.2.1) = beEnvMeasure G.reverse (G.revWeight a) ∧
      (∀ᵐ p ∂μ, HasClosedLoopProperty G p.2.2) ∧
      (∀ᵐ p ∂μ, ∀ (x : V) (e : G.OutEdge x),
        p.2.1 e.1.1.2 ⟨G.edgeRev e.1, rfl⟩ = p.2.2 e.1 + p.1 x e) ∧
      (∀ᵐ p ∂μ, IsTimeRevBalanced G p.1 p.2.1 (-p.2.2)) ∧
      (∀ᵐ p ∂μ, ∀ (x : V) (w : TauCeti.ArrowWalk G.AdjHom x x),
        walkPassageTime G p.1 w = walkPassageTime G.reverse p.2.1 (reverseArrowWalk w)) :=
  exists_beEnvMeasure_timeRev_coupling (G.forall_transGen_iff_forall_reflTransGen.mpr hconn) ha hdiv

/-- Random-variable (`HasLaw`) formulation of `exists_beEnvMeasure_timeRev_coupling`. -/
theorem exists_hasLaw_beEnvMeasure_timeRev_coupling {V : Type u} [Fintype V] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj] (hconn : ∀ x y : V, TransGen G.Adj x y)
    {a : G.Edge → ℝ} (ha : ∀ e, 0 < a e) (hdiv : ∀ x, G.divergence a x = 0) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ω : Ω → Env G) (ωr : Ω → Env G.reverse) (φ : Ω → G.Edge → ℝ),
      Measurable ω ∧ Measurable ωr ∧ Measurable φ ∧ HasLaw ω (beEnvMeasure G a) P ∧
      HasLaw ωr (beEnvMeasure G.reverse (G.revWeight a)) P ∧
      (∀ᵐ z ∂P, HasClosedLoopProperty G (φ z)) ∧
      (∀ᵐ z ∂P, ∀ (x : V) (e : G.OutEdge x),
        ωr z e.1.1.2 ⟨G.edgeRev e.1, rfl⟩ = φ z e.1 + ω z x e) ∧
      (∀ᵐ z ∂P, IsTimeRevBalanced G (ω z) (ωr z) (-φ z)) ∧
      (∀ᵐ z ∂P, ∀ (x : V) (w : TauCeti.ArrowWalk G.AdjHom x x),
        walkPassageTime G (ω z) w = walkPassageTime G.reverse (ωr z) (reverseArrowWalk w)) := by
  obtain ⟨μ, hprob, hfst, hsnd, hclp, hedge, hbal, hwalk⟩ :=
    exists_beEnvMeasure_timeRev_coupling hconn ha hdiv
  have hm21 : Measurable (fun p : Env G × Env G.reverse × (G.Edge → ℝ) ↦ p.2.1) := by fun_prop
  have hm22 : Measurable (fun p : Env G × Env G.reverse × (G.Edge → ℝ) ↦ p.2.2) := by fun_prop
  exact ⟨Env G × Env G.reverse × (G.Edge → ℝ), inferInstance, μ, hprob, Prod.fst, fun p ↦ p.2.1,
    fun p ↦ p.2.2, measurable_fst, hm21, hm22, ⟨measurable_fst.aemeasurable, hfst⟩,
    ⟨hm21.aemeasurable, hsnd⟩, hclp, hedge, hbal, hwalk⟩

private lemma measurableSet_nonnegEnv {V : Type*} [Finite V] (G : Digraph V) :
    MeasurableSet {ω : Env G | ∀ (v : V) (e : G.OutEdge v), 0 ≤ ω v e} := by
  rw [show {ω : Env G | ∀ (v : V) (e : G.OutEdge v), 0 ≤ ω v e} =
      ⋂ (v : V) (e : G.OutEdge v), {ω | 0 ≤ ω v e} by ext; simp]
  exact MeasurableSet.iInter fun v ↦ MeasurableSet.iInter fun e ↦
    (isClosed_le continuous_const
      ((PiLp.continuous_apply 2 (fun _ : G.OutEdge v ↦ ℝ) e).comp
        (continuous_apply v))).measurableSet

private lemma ae_pi_firstPassageTime_eq_shortFirstPassageTime {V : Type*} [Fintype V]
    [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hconn : ∀ x y : V, TransGen G.Adj x y) (a : G.Edge → ℝ) :
    (fun ω (x : V) ↦ firstPassageTime G ω x x) =ᵐ[beEnvMeasure G a]
      fun ω x ↦ shortFirstPassageTime G ω x x :=
  (eventually_all.mpr fun x ↦
    ae_firstPassageTime_eq_shortFirstPassageTime_beEnvMeasure a (hconn x x)).mono
    fun _ hω ↦ funext hω

/-- Joint distributional invariance of all first passage return times `(T(x, x))_{x ∈ V}` between
`beEnvMeasure G a` and `beEnvMeasure G.reverse (G.revWeight a)`. -/
theorem map_pi_firstPassageTime_return_beEnvMeasure_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj] (hconn : ∀ x y : V, TransGen G.Adj x y)
    {a : G.Edge → ℝ} (ha : ∀ e, 0 < a e) (hdiv : ∀ x, G.divergence a x = 0) :
    (beEnvMeasure G a).map (fun ω x ↦ firstPassageTime G ω x x) =
      (beEnvMeasure G.reverse (G.revWeight a)).map
        (fun ωr x ↦ firstPassageTime G.reverse ωr x x) := by
  have hconn_rev := G.forall_transGen_reverse_iff.mpr hconn
  rw [Measure.map_congr (ae_pi_firstPassageTime_eq_shortFirstPassageTime hconn a),
    Measure.map_congr (ae_pi_firstPassageTime_eq_shortFirstPassageTime hconn_rev (G.revWeight a))]
  obtain ⟨μ, -, hfst, hsnd, -, -, hbal, -⟩ := exists_beEnvMeasure_timeRev_coupling hconn ha hdiv
  have hm21 : Measurable (fun p : Env G × Env G.reverse × (G.Edge → ℝ) ↦ p.2.1) := by fun_prop
  have hae_nn₁ : ∀ᵐ p ∂μ, ∀ (v : V) (e : G.OutEdge v), 0 ≤ p.1 v e := by
    rw [← ae_map_iff measurable_fst.aemeasurable (measurableSet_nonnegEnv G), hfst]
    exact ae_nonneg_beEnvMeasure G a
  have hae_nn₂ : ∀ᵐ p ∂μ, ∀ (v : V) (er : G.reverse.OutEdge v), 0 ≤ p.2.1 v er := by
    rw [← ae_map_iff hm21.aemeasurable (measurableSet_nonnegEnv G.reverse), hsnd]
    exact ae_nonneg_beEnvMeasure G.reverse (G.revWeight a)
  rw [← hfst, ← hsnd,
    Measure.map_map (measurable_pi_iff.mpr fun x ↦ measurable_shortFirstPassageTime G x x)
      measurable_fst,
    Measure.map_map (measurable_pi_iff.mpr fun x ↦ measurable_shortFirstPassageTime G.reverse x x)
      hm21]
  refine Measure.map_congr ?_
  filter_upwards [hbal, hae_nn₁, hae_nn₂] with p hp hnn₁ hnn₂
  funext x; change shortFirstPassageTime G p.1 x x = shortFirstPassageTime G.reverse p.2.1 x x
  rw [← firstPassageTime_eq_shortFirstPassageTime_of_nonneg hnn₁ (hconn x x),
    ← firstPassageTime_eq_shortFirstPassageTime_of_nonneg hnn₂ (hconn_rev x x),
    firstPassageTime_reverse_eq_of_isTimeRevBalanced hp x]

/-- Single-vertex return-time distributional invariance for `firstPassageTime G · x x`. -/
theorem map_firstPassageTime_return_beEnvMeasure_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj] (hconn : ∀ x y : V, TransGen G.Adj x y)
    {a : G.Edge → ℝ} (ha : ∀ e, 0 < a e) (hdiv : ∀ x, G.divergence a x = 0) (x : V) :
    (beEnvMeasure G a).map (fun ω ↦ firstPassageTime G ω x x) =
      (beEnvMeasure G.reverse (G.revWeight a)).map
        (fun ωr ↦ firstPassageTime G.reverse ωr x x) := by
  have hconn_rev := G.forall_transGen_reverse_iff.mpr hconn
  rw [Measure.map_congr (ae_firstPassageTime_eq_shortFirstPassageTime_beEnvMeasure a (hconn x x)),
    Measure.map_congr
      (ae_firstPassageTime_eq_shortFirstPassageTime_beEnvMeasure (G.revWeight a) (hconn_rev x x))]
  have hpi := congrArg (Measure.map (Function.eval x))
    (map_pi_firstPassageTime_return_beEnvMeasure_eq hconn ha hdiv)
  rw [Measure.map_congr (ae_pi_firstPassageTime_eq_shortFirstPassageTime hconn a),
    Measure.map_congr (ae_pi_firstPassageTime_eq_shortFirstPassageTime hconn_rev (G.revWeight a)),
    Measure.map_map (measurable_pi_apply x)
      (measurable_pi_iff.mpr fun y ↦ measurable_shortFirstPassageTime G y y),
    Measure.map_map (measurable_pi_apply x)
      (measurable_pi_iff.mpr fun y ↦ measurable_shortFirstPassageTime G.reverse y y)] at hpi
  exact hpi

end MainTheoremAndCorollaries

/-! ### Section 5: Concrete `[Nontrivial]` Witness and Sharpness of Zero Divergence -/

section WitnessesAndSharpness

private lemma transGen_bidirCycleFin3_witness (x y : Fin 3) :
    TransGen bidirCycleFin3.Adj x y := by
  by_cases hxy : x = y
  · subst hxy
    exact (TransGen.single (b := x + 1) (by fin_cases x <;> decide)).tail
      (by fin_cases x <;> decide)
  · exact TransGen.single hxy

private lemma transGen_unbalancedWitnessDigraph_witness (x y : Fin 3) :
    TransGen unbalancedWitnessDigraph.Adj x y := by
  have h01 : unbalancedWitnessDigraph.Adj 0 1 := by decide
  have h12 : unbalancedWitnessDigraph.Adj 1 2 := by decide
  have h20 : unbalancedWitnessDigraph.Adj 2 0 := by decide
  fin_cases x <;> fin_cases y
  exacts [((TransGen.single h01).tail h12).tail h20, TransGen.single h01,
    (TransGen.single h01).tail h12, (TransGen.single h12).tail h20,
    ((TransGen.single h12).tail h20).tail h01, TransGen.single h12,
    TransGen.single h20, (TransGen.single h20).tail h01, ((TransGen.single h20).tail h01).tail h12]

private lemma bernoulliExpMeasure_coord_eq_zero {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {b : ι → ℝ} (hb : ∀ i, 0 < b i) (k : ι) :
    bernoulliExpMeasure b {u | u k = 0} = ENNReal.ofReal (b k / ∑ i, b i) := by
  let _ := isProbabilityMeasure_expMeasure (Finset.sum_pos (fun i _ ↦ hb i) Finset.univ_nonempty)
  let _ := isProbabilityMeasure_bernoulliExpMeasure hb
  have hmap : (Measure.pi fun i ↦ expMeasure (b i)).map expExcess = bernoulliExpMeasure b := by
    rw [show expExcess = Prod.snd ∘ fun e : ι → ℝ ↦ (expMin e, expExcess e) from rfl,
      ← Measure.map_map measurable_snd (measurable_expMin.prodMk measurable_expExcess),
      map_expMin_expExcess_pi_expMeasure hb, Measure.map_snd_prod, measure_univ, one_smul]
  rw [← hmap, Measure.map_apply measurable_expExcess
      (isClosed_eq (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) k) continuous_const).measurableSet,
    show expExcess ⁻¹' {u : EuclideanSpace ℝ ι | u k = 0} = {e : ι → ℝ | e k = expMin e} by
      ext; simp [sub_eq_zero],
    pi_expMeasure_argmin_eq hb k]

private lemma beEnvMeasure_eval_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj] [∀ y, Nonempty (G.OutEdge y)] {a : G.Edge → ℝ}
    (ha : ∀ e, 0 < a e) (u : V) (e : G.OutEdge u) :
    beEnvMeasure G a {ω | ω u e = 0} = ENNReal.ofReal (a e.1 / G.outWeightSum a u) := by
  rw [show {ω : Env G | ω u e = 0} = Function.eval u ⁻¹' {w | w e = 0} from rfl,
    ← Measure.map_apply (measurable_pi_apply u)
      (isClosed_eq (PiLp.continuous_apply 2 (fun _ : G.OutEdge u ↦ ℝ) e)
        continuous_const).measurableSet,
    eval_beEnvMeasure G ha u,
    bernoulliExpMeasure_coord_eq_zero (fun eo : G.OutEdge u ↦ ha eo.1) e, G.outWeightSum_def]

/-- Concrete `[Nontrivial]` witness on `ProbabilityTheory.bidirCycleFin3` with asymmetric positive
divergence-free edge weights (`a ≠ revWeight a`) verifying all hypotheses and conclusions of
`exists_beEnvMeasure_timeRev_coupling`. -/
theorem bidirCycleFin3_beEnvMeasure_coupling_witness :
    (∀ x y : Fin 3, TransGen bidirCycleFin3.Adj x y) ∧
    ∃ a : bidirCycleFin3.Edge → ℝ, (∀ e, 0 < a e) ∧
      (∀ x : Fin 3, bidirCycleFin3.divergence a x = 0) ∧
      (∃ (i j : Fin 3) (h1 : bidirCycleFin3.Adj i j) (h2 : bidirCycleFin3.reverse.Adj i j),
        a ⟨(i, j), h1⟩ ≠ bidirCycleFin3.revWeight a ⟨(i, j), h2⟩) ∧
      ∃ μ : Measure (Env bidirCycleFin3 × Env bidirCycleFin3.reverse × (bidirCycleFin3.Edge → ℝ)),
        IsProbabilityMeasure μ ∧ μ.map Prod.fst = beEnvMeasure bidirCycleFin3 a ∧
        μ.map (fun p ↦ p.2.1) =
          beEnvMeasure bidirCycleFin3.reverse (bidirCycleFin3.revWeight a) ∧
        (∀ᵐ p ∂μ, IsTimeRevBalanced bidirCycleFin3 p.1 p.2.1 (-p.2.2)) ∧
        (∀ᵐ p ∂μ, ∀ (x : Fin 3) (w : TauCeti.ArrowWalk bidirCycleFin3.AdjHom x x),
          walkPassageTime bidirCycleFin3 p.1 w =
            walkPassageTime bidirCycleFin3.reverse p.2.1 (reverseArrowWalk w)) := by
  let a : bidirCycleFin3.Edge → ℝ := fun e ↦ if e.1.2 = e.1.1 + 1 then 2 else 1
  have ha : ∀ e, 0 < a e := fun e ↦ by dsimp [a]; split_ifs <;> norm_num
  have hdiv : ∀ x : Fin 3, bidirCycleFin3.divergence a x = 0 := by
    rw [bidirCycleFin3.divergence_eq_zero_iff_isWeightBalanced]; intro x
    rw [Matrix.outWeight_def, Matrix.inWeight_def]
    fin_cases x <;> simp [Fin.sum_univ_three, Digraph.weightMatrix_def, a] <;> norm_num
  obtain ⟨μ, hprob, hfst, hsnd, -, -, hbal, hwalk⟩ :=
    exists_beEnvMeasure_timeRev_coupling transGen_bidirCycleFin3_witness ha hdiv
  exact ⟨transGen_bidirCycleFin3_witness, a, ha, hdiv,
    ⟨0, 1, by decide, by decide, by simp [Digraph.revWeight_apply, a]⟩,
    μ, hprob, hfst, hsnd, hbal, hwalk⟩

/-- **Sharpness of zero divergence**: on `ProbabilityTheory.unbalancedWitnessDigraph`, there exist
strictly positive weights `a` with `divergence a ≠ 0` admitting **no** closed-walk passage-time
coupling between `beEnvMeasure G a` and `beEnvMeasure G.reverse (G.revWeight a)`. -/
theorem exists_pos_weights_not_beEnvMeasure_timeRev_coupling :
    let G := unbalancedWitnessDigraph
    (∀ x y : Fin 3, TransGen G.Adj x y) ∧
    ∃ a : G.Edge → ℝ, (∀ e, 0 < a e) ∧ (∃ x : Fin 3, G.divergence a x ≠ 0) ∧
      ¬ ∃ μ : Measure (Env G × Env G.reverse × (G.Edge → ℝ)),
        IsProbabilityMeasure μ ∧ μ.map Prod.fst = beEnvMeasure G a ∧
        μ.map (fun p ↦ p.2.1) = beEnvMeasure G.reverse (G.revWeight a) ∧
        (∀ᵐ p ∂μ, ∀ (x : Fin 3) (w : TauCeti.ArrowWalk G.AdjHom x x),
          walkPassageTime G p.1 w = walkPassageTime G.reverse p.2.1 (reverseArrowWalk w)) := by
  intro G
  let a : G.Edge → ℝ := fun e ↦ if e.1 = (0, 1) then 2 else 1
  have ha : ∀ e, 0 < a e := fun e ↦ by dsimp [a]; split_ifs <;> norm_num
  have h02 : G.Adj 0 2 := by decide
  have h20 : G.Adj 2 0 := by decide
  have hdiv_ne : ∃ x : Fin 3, G.divergence a x ≠ 0 := ⟨0, by
    rw [G.divergence_def, ← G.outWeight_weightMatrix, ← G.inWeight_weightMatrix,
      Matrix.outWeight_def, Matrix.inWeight_def]
    simp [G, Fin.sum_univ_three, Digraph.weightMatrix_def, a]⟩
  refine ⟨transGen_unbalancedWitnessDigraph_witness, a, ha, hdiv_ne, ?_⟩
  rintro ⟨μ, -, hfst, hsnd, hwalk⟩
  have hconn := transGen_unbalancedWitnessDigraph_witness
  have hconn_rev := G.forall_transGen_reverse_iff.mpr hconn
  let _ (v : Fin 3) := G.nonempty_outEdge_of_transGen hconn v
  let _ (v : Fin 3) := G.reverse.nonempty_outEdge_of_transGen hconn_rev v
  have ha_rev : ∀ er : G.reverse.Edge, 0 < G.revWeight a er := fun er ↦ ha (G.edgeRev.symm er)
  let e02 : G.OutEdge 0 := ⟨⟨(0, 2), h02⟩, rfl⟩
  let e20 : G.OutEdge 2 := ⟨⟨(2, 0), h20⟩, rfl⟩
  let er02 : G.reverse.OutEdge 0 := ⟨⟨(0, 2), (G.reverse_adj 0 2).mpr h20⟩, rfl⟩
  let er20 : G.reverse.OutEdge 2 := ⟨⟨(2, 0), (G.reverse_adj 2 0).mpr h02⟩, rfl⟩
  have hout2 (e : G.OutEdge 2) : e.1.1.2 = 0 := by
    rcases (unbalancedWitnessDigraph_adj 2 _).mp (Digraph.OutEdge.adj_target e)
      with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> first | simp at h | exact h
  let _ : Subsingleton (G.OutEdge 2) := ⟨fun e₁ e₂ ↦
    Subtype.ext (Subtype.ext (Prod.ext (e₁.2.trans e₂.2.symm) ((hout2 e₁).trans (hout2 e₂).symm)))⟩
  have hout0_rev (e : G.reverse.OutEdge 0) : e.1.1.2 = 2 := by
    rcases (unbalancedWitnessDigraph_adj _ 0).mp
      ((G.reverse_adj 0 _).mp (Digraph.OutEdge.adj_target e))
      with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> first | simp at h | exact h
  let _ : Subsingleton (G.reverse.OutEdge 0) := ⟨fun e₁ e₂ ↦ Subtype.ext (Subtype.ext
    (Prod.ext (e₁.2.trans e₂.2.symm) ((hout0_rev e₁).trans (hout0_rev e₂).symm)))⟩
  let w₂ : TauCeti.ArrowWalk G.AdjHom 0 0 := ((TauCeti.ArrowWalk.nil 0).cons ⟨h02⟩).cons ⟨h20⟩
  have hprob_fwd :
      (beEnvMeasure G a) {ω | walkPassageTime G ω w₂ = 0} = ENNReal.ofReal (1 / 3) := by
    have hae_eq : ({ω : Env G | walkPassageTime G ω w₂ = 0} : Set _) =ᵐ[beEnvMeasure G a]
        {ω | ω 0 e02 = 0} := by
      filter_upwards [ae_eq_zero_of_subsingleton_outEdge_beEnvMeasure G a 2] with ω hω2
      change walkPassageTime G ω w₂ = 0 ↔ ω 0 e02 = 0
      simp only [w₂, walkPassageTime_cons, walkPassageTime_nil, zero_add]
      change ω 0 e02 + ω 2 e20 = 0 ↔ ω 0 e02 = 0; rw [hω2 e20, add_zero]
    have hsum0 : G.outWeightSum a 0 = 3 := by
      rw [← G.outWeight_weightMatrix, Matrix.outWeight_def, Fin.sum_univ_three]
      simp [G, a]; norm_num
    rw [measure_congr hae_eq, beEnvMeasure_eval_eq_zero ha 0 e02, hsum0]; simp [e02, a]
  have hprob_rev : (beEnvMeasure G.reverse (G.revWeight a))
      {ωr | walkPassageTime G.reverse ωr (reverseArrowWalk w₂) = 0} = ENNReal.ofReal (1 / 2) := by
    have hae_eq : ({ωr : Env G.reverse |
          walkPassageTime G.reverse ωr (reverseArrowWalk w₂) = 0} : Set _) =ᵐ[
        beEnvMeasure G.reverse (G.revWeight a)] {ωr | ωr 2 er20 = 0} := by
      filter_upwards [ae_eq_zero_of_subsingleton_outEdge_beEnvMeasure G.reverse (G.revWeight a) 0]
        with ωr hωr0
      change walkPassageTime G.reverse ωr (reverseArrowWalk w₂) = 0 ↔ ωr 2 er20 = 0
      simp only [w₂, reverseArrowWalk_cons, reverseArrowWalk_nil, walkPassageTime_append,
        walkPassageTime_cons, walkPassageTime_nil, zero_add, add_zero]
      change ωr 0 er02 + ωr 2 er20 = 0 ↔ ωr 2 er20 = 0; rw [hωr0 er02, zero_add]
    have hsum2 : G.reverse.outWeightSum (G.revWeight a) 2 = 2 := by
      rw [G.outWeightSum_reverse, ← G.inWeight_weightMatrix, Matrix.inWeight_def,
        Fin.sum_univ_three]
      simp [G, a]; norm_num
    rw [measure_congr hae_eq, beEnvMeasure_eval_eq_zero ha_rev 2 er20, hsum2]
    simp [er20, Digraph.revWeight_apply, a]
  have hm21 : Measurable (fun p : Env G × Env G.reverse × (G.Edge → ℝ) ↦ p.2.1) := by fun_prop
  have hμ_eq : (beEnvMeasure G a) {ω | walkPassageTime G ω w₂ = 0} =
      (beEnvMeasure G.reverse (G.revWeight a))
        {ωr | walkPassageTime G.reverse ωr (reverseArrowWalk w₂) = 0} := by
    rw [← hfst, ← hsnd,
      Measure.map_apply measurable_fst
        (isClosed_eq (continuous_walkPassageTime G w₂) continuous_const).measurableSet,
      Measure.map_apply hm21 (isClosed_eq
        (continuous_walkPassageTime G.reverse (reverseArrowWalk w₂))
        continuous_const).measurableSet]
    refine measure_congr ?_
    filter_upwards [hwalk] with p hp
    exact ⟨fun h ↦ (hp 0 w₂).symm.trans h, fun h ↦ (hp 0 w₂).trans h⟩
  rw [hprob_fwd, hprob_rev] at hμ_eq
  have hreal := congrArg ENNReal.toReal hμ_eq
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at hreal
  norm_num at hreal

end WitnessesAndSharpness

end Papers.arxiv_2310_17123
