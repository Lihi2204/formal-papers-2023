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

public import Papers.arxiv_2303_14094.System
public import Papers.arxiv_2303_14094.ParticleFilter
public import Papers.arxiv_2303_14094.LyapunovDrift
public import PaperLib.Probability.MarkovChain.FosterLyapunovDrift
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Terrain-Based Navigation Application and Errata Counterexample

This module formalizes Section 6 of Flayac, Dahia, Hérissé, and Jean
(`arXiv:2303.14094v1`) on 3D drone guidance and localization via Terrain-Based Navigation (TBN),
instantiates the geometric Foster–Lyapunov drift condition on a concrete 6D bounded-control linear
drone system with exponential-norm Lyapunov potential `V(X) = exp ‖X‖` and compact target ball `C`,
and provides a compiling counterexample documenting the extra `1 / N` factor in the displayed
particle empirical mean formula on line 228 of `sample.tex`.

## Main declarations

* `Papers.arxiv_2303_14094.DroneState` and `Papers.arxiv_2303_14094.DroneControl`: 6D position
  and velocity state `(x, y, z, v^x, v^y, v^z)` and 3D acceleration control `(u^x, u^y, u^z)`.
* `Papers.arxiv_2303_14094.tbnLinearDynamics` and `Papers.arxiv_2303_14094.tbnControlSet`:
  linear dynamics `X_{k+1} = A X_k + B U_k + ξ_k` with bounded control `‖U_k‖ ≤ U_max`
  (`(\ref{sys_lin})`).
* `Papers.arxiv_2303_14094.tbnLyapunov` and `Papers.arxiv_2303_14094.tbnTargetBall`:
  exponential-norm potential `V(X) = exp ‖X‖` and compact target ball `Metric.closedBall 0 R`.
* `Papers.arxiv_2303_14094.tbnObservation`: 4D TBN observation map
  `h(X, η) = (z - h_m(x, y), v^x, v^y, v^z)^T + η` and flatness non-identifiability theorem
  `tbnObservation_eq_on_flat_terrain`.
* `Papers.arxiv_2303_14094.tbn_exponential_lyapunov_drift_witness`: concrete non-degenerate 6D
  bounded-control TBN model satisfying all geometric Foster–Lyapunov drift hypotheses with
  `V(X) = exp ‖X‖`, compact ball `C`, bounded control `‖α(X)‖ ≤ U_max`, `λ_min ∈ [0, 1)`, and
  `b = sup_{x ∈ C} E_x[V(X_1)] > 0`.
* `Papers.arxiv_2303_14094.errata_empirical_mean_prefactor_counterexample`: compiling
  counterexample to the extra `1 / N` factor in `x̂_k^N = (1 / N) ∑_{l=1}^N ω_k^l x_k^l`
  (`sample.tex` line 228).

## Source correspondence

* `sample.tex`: Section 6.1 (`Description of the application`,
  lines 358–372), equation `(\ref{sys_lin})`, and Section 4 line 228
  (`README.md#formalization-notes` item 1).

## Formalization Notes

* Line 228 of `sample.tex` writes `x̂_k^N = (1 / N) ∑_{l=1}^N ω_k^l x_k^l` for normalized weights
  `∑_{l=1}^N ω_k^l = 1`; `errata_empirical_mean_prefactor_counterexample` proves that for `N = 2`
  with uniform normalized weights `ω^l = 1 / 2` at `e_0 ≠ 0`, `(1 / 2) ∑_{l=1}^2 ω^l x^l =
  (1 / 2) e_0 ≠ e_0 = ∫ x, x ∂μ_k^N`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

public section

namespace Papers.arxiv_2303_14094

section TerrainBasedNavigationModel

/-- 6D drone state vector `X_k = (x_k, y_k, z_k, v_k^x, v_k^y, v_k^z)^T ∈ ℝ^6`. -/
abbrev DroneState := StateVec 6

/-- 3D drone acceleration control vector `U_k = (u_k^x, u_k^y, u_k^z)^T ∈ ℝ^3`. -/
abbrev DroneControl := StateVec 3

/-- 4D TBN observation vector `(z_k - h_m(x_k, y_k), v_k^x, v_k^y, v_k^z)^T + η_k ∈ ℝ^4`. -/
abbrev DroneObservation := StateVec 4

/-- Horizontal position `(x_k, y_k) ∈ ℝ^2` extracted from a 6D drone state `X`. -/
def droneHorizPos (X : DroneState) : StateVec 2 :=
  WithLp.toLp 2 fun i : Fin 2 =>
    match i with
    | ⟨0, _⟩ => X.ofLp 0
    | ⟨1, _⟩ => X.ofLp 1

/-- Altitude `z_k ∈ ℝ` extracted from a 6D drone state `X`. -/
def droneAltitude (X : DroneState) : ℝ :=
  X.ofLp 2

/-- 3D velocity `(v_k^x, v_k^y, v_k^z) ∈ ℝ^3` extracted from a 6D drone state `X`. -/
def droneVelocity (X : DroneState) : DroneControl :=
  WithLp.toLp 2 fun i : Fin 3 =>
    match i with
    | ⟨0, _⟩ => X.ofLp 3
    | ⟨1, _⟩ => X.ofLp 4
    | ⟨2, _⟩ => X.ofLp 5

/-- Continuity of `droneHorizPos`. -/
theorem continuous_droneHorizPos : Continuous droneHorizPos := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)
  · exact (continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)

/-- Measurability of `droneHorizPos`. -/
theorem measurable_droneHorizPos : Measurable droneHorizPos :=
  continuous_droneHorizPos.measurable

/-- Continuity of `droneAltitude`. -/
theorem continuous_droneAltitude : Continuous droneAltitude :=
  (continuous_apply 2).comp (PiLp.continuous_ofLp 2 _)

/-- Measurability of `droneAltitude`. -/
theorem measurable_droneAltitude : Measurable droneAltitude :=
  continuous_droneAltitude.measurable

/-- Continuity of `droneVelocity`. -/
theorem continuous_droneVelocity : Continuous droneVelocity := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact (continuous_apply 3).comp (PiLp.continuous_ofLp 2 _)
  · exact (continuous_apply 4).comp (PiLp.continuous_ofLp 2 _)
  · exact (continuous_apply 5).comp (PiLp.continuous_ofLp 2 _)

/-- Linear discrete-time drone dynamics `X_{k+1} = A X_k + B U_k + ξ_k` from equation
`(\ref{sys_lin})`. -/
def tbnLinearDynamics
    (A : Matrix (Fin 6) (Fin 6) ℝ)
    (B : Matrix (Fin 6) (Fin 3) ℝ)
    (X : DroneState) (U : DroneControl) (ξ : DroneState) : DroneState :=
  WithLp.toLp 2 (Matrix.mulVec A X.ofLp + Matrix.mulVec B U.ofLp) + ξ

/-- Joint measurability of `tbnLinearDynamics` on `ℝ^6 × ℝ^3 × ℝ^6`. -/
theorem measurable_tbnLinearDynamics
    (A : Matrix (Fin 6) (Fin 6) ℝ)
    (B : Matrix (Fin 6) (Fin 3) ℝ) :
    Measurable (fun p : DroneState × DroneControl × DroneState =>
      tbnLinearDynamics A B p.1 p.2.1 p.2.2) := by
  have hToLp : Measurable (WithLp.toLp 2 : (Fin 6 → ℝ) → DroneState) :=
    (PiLp.continuous_toLp 2 _).measurable
  have hOfLp6 : Measurable (WithLp.ofLp : DroneState → Fin 6 → ℝ) :=
    (PiLp.continuous_ofLp 2 _).measurable
  have hOfLp3 : Measurable (WithLp.ofLp : DroneControl → Fin 3 → ℝ) :=
    (PiLp.continuous_ofLp 2 _).measurable
  refine Measurable.add ?_ measurable_snd.snd
  refine hToLp.comp (measurable_pi_iff.mpr fun i => ?_)
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
  refine Measurable.add ?_ ?_
  · exact Finset.measurable_sum _ fun j _ =>
      measurable_const.mul (((measurable_pi_apply j).comp hOfLp6).comp measurable_fst)
  · exact Finset.measurable_sum _ fun j _ =>
      measurable_const.mul (((measurable_pi_apply j).comp hOfLp3).comp measurable_snd.fst)

/-- Norm-bounded acceleration control set `{U ∈ ℝ^3 | ‖U‖ ≤ uMax}` from `(\ref{sys_lin})`. -/
noncomputable def tbnControlSet (uMax : ℝ) : Set DroneControl :=
  {U : DroneControl | ‖U‖ ≤ uMax}

@[simp]
theorem mem_tbnControlSet_iff (uMax : ℝ) (U : DroneControl) :
    U ∈ tbnControlSet uMax ↔ ‖U‖ ≤ uMax := by
  rw [tbnControlSet]
  rfl

/-- Exponential-norm Lyapunov potential `V(X) = exp ‖X‖` used for bounded-control TBN guidance
(`sample.tex` line 364). -/
noncomputable def tbnLyapunov (X : DroneState) : ℝ :=
  Real.exp ‖X‖

@[simp]
theorem tbnLyapunov_apply (X : DroneState) :
    tbnLyapunov X = Real.exp ‖X‖ := by
  rw [tbnLyapunov]

/-- Strict positivity `0 < tbnLyapunov X` for every `X ∈ ℝ^6`. -/
theorem tbnLyapunov_pos (X : DroneState) : 0 < tbnLyapunov X := by
  rw [tbnLyapunov_apply]
  exact Real.exp_pos ‖X‖

/-- Lower bound `1 ≤ tbnLyapunov X` for every `X ∈ ℝ^6`. -/
theorem one_le_tbnLyapunov (X : DroneState) : 1 ≤ tbnLyapunov X := by
  rw [tbnLyapunov_apply]
  exact Real.one_le_exp (norm_nonneg X)

/-- Nonnegativity `0 ≤ tbnLyapunov X` for every `X ∈ ℝ^6`. -/
theorem tbnLyapunov_nonneg (X : DroneState) : 0 ≤ tbnLyapunov X :=
  (tbnLyapunov_pos X).le

/-- Borel measurability of `tbnLyapunov`. -/
theorem measurable_tbnLyapunov : Measurable tbnLyapunov := by
  have hEq : tbnLyapunov = fun X : DroneState => Real.exp ‖X‖ :=
    funext tbnLyapunov_apply
  rw [hEq]
  exact (Real.continuous_exp.comp continuous_norm).measurable

/-- Compact target ball `C = Metric.closedBall 0 R ⊂ ℝ^6` centered at `0` (`sample.tex`
line 364). -/
noncomputable def tbnTargetBall (R : ℝ) : Set DroneState :=
  Metric.closedBall 0 R

@[simp]
theorem mem_tbnTargetBall_iff (R : ℝ) (X : DroneState) :
    X ∈ tbnTargetBall R ↔ ‖X‖ ≤ R := by
  simp [tbnTargetBall]

/-- Every closed ball `tbnTargetBall R` in `ℝ^6` is compact. -/
theorem isCompact_tbnTargetBall (R : ℝ) : IsCompact (tbnTargetBall R) := by
  rw [tbnTargetBall]
  exact isCompact_closedBall 0 R

/-- Nonlinear TBN observation function
`h(X, η) = (z - h_m(x, y), v^x, v^y, v^z)^T + η` (`sample.tex` line 368). -/
def tbnObservation
    (hm : StateVec 2 → ℝ) (X : DroneState) (η : DroneObservation) : DroneObservation :=
  (WithLp.toLp 2 fun i : Fin 4 =>
    match i with
    | ⟨0, _⟩ => droneAltitude X - hm (droneHorizPos X)
    | ⟨1, _⟩ => X.ofLp 3
    | ⟨2, _⟩ => X.ofLp 4
    | ⟨3, _⟩ => X.ofLp 5) + η

/-- Joint measurability of `tbnObservation hm` whenever the terrain map `hm : ℝ^2 → ℝ` is Borel
measurable. -/
theorem measurable_tbnObservation {hm : StateVec 2 → ℝ} (hhm : Measurable hm) :
    Measurable (fun p : DroneState × DroneObservation => tbnObservation hm p.1 p.2) := by
  refine Measurable.add ?_ measurable_snd
  have hToLp : Measurable (WithLp.toLp 2 : (Fin 4 → ℝ) → DroneObservation) :=
    (PiLp.continuous_toLp 2 _).measurable
  have hOfLp : Measurable (WithLp.ofLp : DroneState → Fin 6 → ℝ) :=
    (PiLp.continuous_ofLp 2 _).measurable
  refine hToLp.comp (measurable_pi_iff.mpr fun i => ?_)
  fin_cases i
  · exact (measurable_droneAltitude.comp measurable_fst).sub
      (hhm.comp (measurable_droneHorizPos.comp measurable_fst))
  · exact ((measurable_pi_apply 3).comp hOfLp).comp measurable_fst
  · exact ((measurable_pi_apply 4).comp hOfLp).comp measurable_fst
  · exact ((measurable_pi_apply 5).comp hOfLp).comp measurable_fst

/-- Over a flat terrain region where `h_m(x_1, y_1) = h_m(x_2, y_2)`, two drone states sharing
the same altitude and 3D velocity produce identical observations for every noise realization `η`,
capturing the horizontal unobservability discussed in Section 6.1 (`sample.tex` lines 370–371). -/
theorem tbnObservation_eq_on_flat_terrain
    (hm : StateVec 2 → ℝ) {X₁ X₂ : DroneState}
    (hFlat : hm (droneHorizPos X₁) = hm (droneHorizPos X₂))
    (hAlt : droneAltitude X₁ = droneAltitude X₂)
    (hVel : droneVelocity X₁ = droneVelocity X₂)
    (η : DroneObservation) :
    tbnObservation hm X₁ η = tbnObservation hm X₂ η := by
  have h3 : X₁.ofLp 3 = X₂.ofLp 3 := by
    simpa [droneVelocity] using congrArg (fun v : DroneControl => v.ofLp 0) hVel
  have h4 : X₁.ofLp 4 = X₂.ofLp 4 := by
    simpa [droneVelocity] using congrArg (fun v : DroneControl => v.ofLp 1) hVel
  have h5 : X₁.ofLp 5 = X₂.ofLp 5 := by
    simpa [droneVelocity] using congrArg (fun v : DroneControl => v.ofLp 2) hVel
  simp only [tbnObservation, hAlt, hFlat, h3, h4, h5]

end TerrainBasedNavigationModel

section ConcreteTBNDriftInstantiation

/-- Concrete damped 6D linear state matrix `A = (1 / 2) I_6`. -/
noncomputable def tbnExampleA : Matrix (Fin 6) (Fin 6) ℝ :=
  (1 / 2 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ)

/-- Concrete 6×3 acceleration input matrix `B` acting on the 3D velocity coordinates. -/
noncomputable def tbnExampleB : Matrix (Fin 6) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    if i.val = j.val + 3 then (-1 / 4 : ℝ) else 0

/-- Concrete bounded nonlinear saturation feedback policy `α : ℝ^6 → ℝ^3` on velocity coordinates:
`α(X) = (1 + ‖v‖)⁻¹ • v`, which satisfies `‖α(X)‖ ≤ 1` everywhere on `ℝ^6` and `α(0) = 0`. -/
noncomputable def tbnExampleFeedback (X : DroneState) : DroneControl :=
  (1 + ‖droneVelocity X‖)⁻¹ • droneVelocity X

/-- Measurability of `tbnExampleFeedback`. -/
theorem measurable_tbnExampleFeedback : Measurable tbnExampleFeedback := by
  have hNormPos : ∀ X : DroneState, 1 + ‖droneVelocity X‖ ≠ 0 := fun X => by
    have := norm_nonneg (droneVelocity X)
    linarith
  exact ((continuous_const.add continuous_droneVelocity.norm).inv₀ hNormPos).smul
    continuous_droneVelocity |>.measurable

/-- Every output of `tbnExampleFeedback` satisfies the hard control bound `‖α(X)‖ ≤ 1`. -/
theorem norm_tbnExampleFeedback_le_one (X : DroneState) :
    ‖tbnExampleFeedback X‖ ≤ 1 := by
  have hPos : 0 < 1 + ‖droneVelocity X‖ := by
    have := norm_nonneg (droneVelocity X)
    linarith
  rw [tbnExampleFeedback, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hPos.le),
    inv_mul_le_iff₀ hPos]
  linarith [norm_nonneg (droneVelocity X)]

/-- Norm identity `‖A X‖ = (1 / 2) ‖X‖` for `A = (1 / 2) I_6`. -/
private theorem norm_tbnExampleA_mulVec (X : DroneState) :
    ‖(WithLp.toLp 2 (Matrix.mulVec tbnExampleA X.ofLp) : DroneState)‖ = (1 / 2 : ℝ) * ‖X‖ := by
  have hEq : (WithLp.toLp 2 (Matrix.mulVec tbnExampleA X.ofLp) : DroneState) =
      (1 / 2 : ℝ) • X := by
    ext i
    simp [tbnExampleA, Matrix.smul_mulVec]
  rw [hEq, norm_smul, Real.norm_of_nonneg (by norm_num)]

/-- Concrete non-zero disturbance vector `(1 / 2) e_0 ∈ ℝ^6`. -/
noncomputable def tbnExampleDisturbanceVec : DroneState :=
  (1 / 2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)

/-- Symmetric two-point Rademacher disturbance law `p_ξ = (1/2) δ_{ξ₀} + (1/2) δ_{-ξ₀}` on `ℝ^6`. -/
noncomputable def tbnExampleDisturbanceLaw : Measure DroneState :=
  ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac tbnExampleDisturbanceVec +
    ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (-tbnExampleDisturbanceVec)

/-- `tbnExampleDisturbanceLaw` is a probability measure on `ℝ^6`. -/
instance instIsProbabilityMeasure_tbnExampleDisturbanceLaw :
    IsProbabilityMeasure tbnExampleDisturbanceLaw where
  measure_univ := by
    rw [tbnExampleDisturbanceLaw]
    simp only [FunLike.coe_add, Pi.add_apply, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num

/-- Closed-loop transition kernel on `ℝ^6` for the concrete damped TBN system under
`tbnExampleFeedback` and `tbnExampleDisturbanceLaw`, defined via `closedLoopKernel`. -/
noncomputable def tbnExampleClosedLoopKernel : Kernel DroneState DroneState :=
  closedLoopKernel (tbnLinearDynamics tbnExampleA 0) tbnExampleDisturbanceLaw
    tbnExampleFeedback measurable_tbnExampleFeedback

/-- `tbnExampleClosedLoopKernel` is a Markov transition kernel on `ℝ^6`. -/
instance instIsMarkovKernel_tbnExampleClosedLoopKernel :
    IsMarkovKernel tbnExampleClosedLoopKernel := by
  rw [tbnExampleClosedLoopKernel]
  exact isMarkovKernel_closedLoopKernel
    (measurable_tbnLinearDynamics tbnExampleA 0) tbnExampleDisturbanceLaw
    measurable_tbnExampleFeedback

/-- Evaluation of `tbnExampleClosedLoopKernel` at state `x`. -/
theorem tbnExampleClosedLoopKernel_apply (x : DroneState) :
    tbnExampleClosedLoopKernel x =
      tbnExampleDisturbanceLaw.map
        (fun ξ => tbnLinearDynamics tbnExampleA 0 x (tbnExampleFeedback x) ξ) := by
  rw [tbnExampleClosedLoopKernel,
    closedLoopKernel_apply (tbnLinearDynamics tbnExampleA 0)
      (measurable_tbnLinearDynamics tbnExampleA 0) tbnExampleDisturbanceLaw
      tbnExampleFeedback measurable_tbnExampleFeedback x]

/-- Closed-loop transition measure at state `x` decomposes as the equal mixture of two Dirac
masses at `f(x, α(x), ξ₀)` and `f(x, α(x), -ξ₀)`. -/
private theorem tbnExampleClosedLoopKernel_eq_add_dirac (x : DroneState) :
    tbnExampleClosedLoopKernel x =
      ENNReal.ofReal (1 / 2 : ℝ) •
        Measure.dirac (tbnLinearDynamics tbnExampleA 0 x (tbnExampleFeedback x)
          tbnExampleDisturbanceVec) +
      ENNReal.ofReal (1 / 2 : ℝ) •
        Measure.dirac (tbnLinearDynamics tbnExampleA 0 x (tbnExampleFeedback x)
          (-tbnExampleDisturbanceVec)) := by
  have hMeasStep : Measurable (fun ξ : DroneState =>
      tbnLinearDynamics tbnExampleA 0 x (tbnExampleFeedback x) ξ) := by
    change Measurable fun ξ : DroneState =>
      WithLp.toLp 2 (Matrix.mulVec tbnExampleA x.ofLp +
        Matrix.mulVec 0 (tbnExampleFeedback x).ofLp) + ξ
    exact measurable_const.add measurable_id
  ext s hs
  rw [tbnExampleClosedLoopKernel_apply, Measure.map_apply hMeasStep hs, tbnExampleDisturbanceLaw]
  simp only [FunLike.coe_add, Pi.add_apply, smul_apply,
    Measure.dirac_apply' _ (hMeasStep hs), Measure.dirac_apply' _ hs]
  rfl

/-- Integrability of `tbnLyapunov` under `tbnExampleClosedLoopKernel x`. -/
private theorem integrable_tbnLyapunov_closedLoop (x : DroneState) :
    Integrable tbnLyapunov (tbnExampleClosedLoopKernel x) := by
  rw [tbnExampleClosedLoopKernel_eq_add_dirac]
  refine Integrable.add_measure ?_ ?_
  · exact (integrable_dirac' measurable_tbnLyapunov.stronglyMeasurable
      eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  · exact (integrable_dirac' measurable_tbnLyapunov.stronglyMeasurable
      eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top

/-- Explicit formula for the one-step expected Lyapunov potential under
`tbnExampleClosedLoopKernel`. -/
private theorem integral_tbnLyapunov_closedLoop (x : DroneState) :
    ∫ y, tbnLyapunov y ∂tbnExampleClosedLoopKernel x =
      (1 / 2 : ℝ) * tbnLyapunov
        (tbnLinearDynamics tbnExampleA 0 x (tbnExampleFeedback x) tbnExampleDisturbanceVec) +
      (1 / 2 : ℝ) * tbnLyapunov
        (tbnLinearDynamics tbnExampleA 0 x (tbnExampleFeedback x) (-tbnExampleDisturbanceVec)) := by
  set z₁ := tbnLinearDynamics tbnExampleA 0 x (tbnExampleFeedback x) tbnExampleDisturbanceVec
  set z₂ := tbnLinearDynamics tbnExampleA 0 x (tbnExampleFeedback x) (-tbnExampleDisturbanceVec)
  have hInt1 : Integrable tbnLyapunov (ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac z₁) :=
    (integrable_dirac' measurable_tbnLyapunov.stronglyMeasurable
      eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  have hInt2 : Integrable tbnLyapunov (ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac z₂) :=
    (integrable_dirac' measurable_tbnLyapunov.stronglyMeasurable
      eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  rw [tbnExampleClosedLoopKernel_eq_add_dirac, integral_add_measure hInt1 hInt2,
    integral_smul_measure, integral_smul_measure,
    integral_dirac' tbnLyapunov z₁ measurable_tbnLyapunov.stronglyMeasurable,
    integral_dirac' tbnLyapunov z₂ measurable_tbnLyapunov.stronglyMeasurable,
    ENNReal.toReal_ofReal (by norm_num)]
  simp only [smul_eq_mul]

/-- Concrete intended-domain verification on `ℝ^6` with `V(X) = exp ‖X‖`, compact ball
`C = closedBall 0 4`, bounded control `‖α(X)‖ ≤ 1` (`IsAdmissibleFeedbackPolicy`), non-zero
disturbance `p_ξ`, contraction rate `λ_min = exp (-1/2) ∈ (0, 1)`, and
`b = sup_{x ∈ C} E_x[V(X_1)] > 0`: all hypotheses hold jointly and yield the multi-step
Proposition 1 bound `E_x[V(X_k)] ≤ λ^k V(x) + b (1 - λ)⁻¹` along the canonical closed-loop Markov
chain on `ℝ^6`. -/
theorem tbn_exponential_lyapunov_drift_witness :
    let g : DroneState → ℝ := fun x => ∫ y, tbnLyapunov y ∂tbnExampleClosedLoopKernel x
    let b : ℝ := sSup (g '' tbnTargetBall 4)
    IsCompact (tbnTargetBall 4) ∧
      IsAdmissibleFeedbackPolicy (tbnControlSet 1) tbnExampleFeedback ∧
      0 < b ∧
      0 ≤ Real.exp (-1 / 2 : ℝ) ∧ Real.exp (-1 / 2 : ℝ) < 1 ∧
      BddAbove (g '' tbnTargetBall 4) ∧
      tbnExampleClosedLoopKernel.HasGeometricDrift
        tbnLyapunov (tbnTargetBall 4) (Real.exp (-1 / 2 : ℝ)) b ∧
      (∀ lam ∈ Set.Ico (Real.exp (-1 / 2 : ℝ)) 1, ∀ (k : ℕ) (x : DroneState),
        ∫ w, tbnLyapunov (w k) ∂TauCeti.Probability.markovChainLaw
            (Measure.dirac x) tbnExampleClosedLoopKernel ≤
          lam ^ k * tbnLyapunov x + b * (1 - lam)⁻¹) := by
  intro g b
  have hξnorm : ‖tbnExampleDisturbanceVec‖ = 1 / 2 := by
    simp [tbnExampleDisturbanceVec, norm_smul]
  have hfStep : ∀ (x ξ : DroneState),
      ‖tbnLinearDynamics tbnExampleA 0 x (tbnExampleFeedback x) ξ‖ ≤
        (1 / 2 : ℝ) * ‖x‖ + ‖ξ‖ := by
    intro x ξ
    have hEq : tbnLinearDynamics tbnExampleA 0 x (tbnExampleFeedback x) ξ =
        WithLp.toLp 2 (Matrix.mulVec tbnExampleA x.ofLp) + ξ := by
      simp [tbnLinearDynamics]
    rw [hEq]
    exact le_trans (norm_add_le _ _) (by rw [norm_tbnExampleA_mulVec])
  have hgBound : ∀ x : DroneState, g x ≤ Real.exp ((1 / 2 : ℝ) * ‖x‖ + 1 / 2) := by
    intro x
    change (∫ y, tbnLyapunov y ∂tbnExampleClosedLoopKernel x) ≤ _
    rw [integral_tbnLyapunov_closedLoop x]
    have h1 : tbnLyapunov (tbnLinearDynamics tbnExampleA 0 x (tbnExampleFeedback x)
        tbnExampleDisturbanceVec) ≤ Real.exp ((1 / 2 : ℝ) * ‖x‖ + 1 / 2) := by
      rw [tbnLyapunov_apply]
      exact Real.exp_le_exp.mpr (le_trans (hfStep x tbnExampleDisturbanceVec) (by rw [hξnorm]))
    have h2 : tbnLyapunov (tbnLinearDynamics tbnExampleA 0 x (tbnExampleFeedback x)
        (-tbnExampleDisturbanceVec)) ≤ Real.exp ((1 / 2 : ℝ) * ‖x‖ + 1 / 2) := by
      rw [tbnLyapunov_apply]
      exact Real.exp_le_exp.mpr
        (le_trans (hfStep x (-tbnExampleDisturbanceVec)) (by rw [norm_neg, hξnorm]))
    linarith
  have hBdd : BddAbove (g '' tbnTargetBall 4) := by
    refine ⟨Real.exp (5 / 2 : ℝ), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hxNorm : ‖x‖ ≤ 4 := (mem_tbnTargetBall_iff 4 x).mp hx
    exact le_trans (hgBound x) (Real.exp_le_exp.mpr (by linarith))
  have h0mem : (0 : DroneState) ∈ tbnTargetBall 4 := by
    rw [mem_tbnTargetBall_iff]
    simp
  have hbPos : 0 < b := by
    have hg0pos : 0 < g 0 := by
      change 0 < ∫ y, tbnLyapunov y ∂tbnExampleClosedLoopKernel 0
      rw [integral_tbnLyapunov_closedLoop 0]
      have hpos1 := tbnLyapunov_pos
        (tbnLinearDynamics tbnExampleA 0 0 (tbnExampleFeedback 0) tbnExampleDisturbanceVec)
      have hpos2 := tbnLyapunov_pos
        (tbnLinearDynamics tbnExampleA 0 0 (tbnExampleFeedback 0) (-tbnExampleDisturbanceVec))
      linarith
    exact lt_of_lt_of_le hg0pos (le_csSup hBdd ⟨0, h0mem, rfl⟩)
  have hLamNonneg : 0 ≤ Real.exp (-1 / 2 : ℝ) := (Real.exp_pos _).le
  have hLamLtOne : Real.exp (-1 / 2 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hDrift : tbnExampleClosedLoopKernel.HasGeometricDrift
      tbnLyapunov (tbnTargetBall 4) (Real.exp (-1 / 2 : ℝ)) b := by
    rw [Kernel.hasGeometricDrift_iff]
    refine ⟨tbnLyapunov_nonneg, hLamNonneg, hLamLtOne, hbPos.le, ?_, ?_⟩
    · intro x hx
      refine ⟨integrable_tbnLyapunov_closedLoop x, ?_⟩
      have hxGt : 4 < ‖x‖ := lt_of_not_ge fun hle => hx ((mem_tbnTargetBall_iff 4 x).mpr hle)
      calc
        ∫ y, tbnLyapunov y ∂tbnExampleClosedLoopKernel x = g x := rfl
        _ ≤ Real.exp ((1 / 2 : ℝ) * ‖x‖ + 1 / 2) := hgBound x
        _ ≤ Real.exp (-1 / 2 + ‖x‖) := Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp (-1 / 2 : ℝ) * tbnLyapunov x := by
            rw [tbnLyapunov_apply, ← Real.exp_add]
    · intro x hx
      exact ⟨integrable_tbnLyapunov_closedLoop x, le_csSup hBdd ⟨x, hx, rfl⟩⟩
  refine ⟨isCompact_tbnTargetBall 4,
    (isAdmissibleFeedbackPolicy_iff _ _).mpr fun x =>
      (mem_tbnControlSet_iff 1 _).mpr (norm_tbnExampleFeedback_le_one x),
    hbPos, hLamNonneg, hLamLtOne, hBdd, hDrift, ?_⟩
  intro lam hlam k x
  exact (hDrift.mono hlam.1 hlam.2).integral_markovChainLaw_le measurable_tbnLyapunov k x

end ConcreteTBNDriftInstantiation

section EmpiricalMeanErrataCounterexample

/-- Compiling counterexample for `README.md#formalization-notes` (`sample.tex` line 228): for
`N = 2` particles at
`e_0 = (1, 0, ..., 0) ∈ ℝ^6` with uniform normalized weights `ω^l = 1 / 2` (`∑_{l=1}^2 ω^l = 1`),
the true expectation `∫ x, x ∂μ_k^2` of `μ_k^2 = ∑_{l=1}^2 ω^l δ_{x^l}` is `e_0`, whereas the
displayed formula `(1 / N) ∑_{l=1}^N ω^l x^l` evaluates to `(1 / 2) e_0 ≠ e_0`. -/
theorem errata_empirical_mean_prefactor_counterexample :
    let e0 : DroneState := EuclideanSpace.single 0 (1 : ℝ)
    let particles : Fin 2 → DroneState := fun _ => e0
    let weights : Fin 2 → ℝ := particleFilterInitWeights 2
    IsNormalizedWeights weights ∧
      ∫ x, x ∂particleApproxMeasure particles weights = e0 ∧
      ((2 : ℝ)⁻¹ • ∑ l : Fin 2, weights l • particles l) ≠
        ∫ x, x ∂particleApproxMeasure particles weights := by
  intro e0 particles weights
  have hw : IsNormalizedWeights weights :=
    isNormalizedWeights_particleFilterInitWeights (by decide)
  have hSum : ∑ l : Fin 2, weights l • particles l = e0 := by
    rw [Fin.sum_univ_two]
    dsimp [weights, particles]
    rw [particleFilterInitWeights_apply, particleFilterInitWeights_apply, ← add_smul]
    norm_num
  have hMean : ∫ x, x ∂particleApproxMeasure particles weights = e0 := by
    rw [integral_id_particleApproxMeasure particles hw.nonneg, particleEmpiricalMean_apply, hSum]
  refine ⟨hw, hMean, ?_⟩
  rw [hMean, hSum]
  intro hEq
  have hCoord := congrArg (fun v : DroneState => v.ofLp 0) hEq
  simp [e0] at hCoord

end EmpiricalMeanErrataCounterexample

end Papers.arxiv_2303_14094
