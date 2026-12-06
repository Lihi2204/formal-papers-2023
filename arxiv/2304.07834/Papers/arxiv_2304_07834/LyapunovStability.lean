module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Schmidt, "Open Maps Preserve
   Stability", arXiv:2304.07834, https://arxiv.org/abs/2304.07834v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Geometry.Manifold.ContMDiffMap
public import Mathlib.Topology.Metrizable.Basic
public import Papers.arxiv_2304_07834.DynamicalSystems
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.Metrizable.Uniformity
import PaperLib.Topology.ProperMetric.Vaughan

/-!
# Lyapunov Stability, Forward-Supremum Extended Metrics, and Continuous Moduli

This module formalizes Lyapunov stability, general trajectory stability, forward-boundedness, and
metric-independence of the trajectory topology at precompact forward orbits in Lean with standard
axioms, corresponding to Section 3 together with the continuous/smooth modulus lemma and proof of
metric-invariance from Section 4 of James Schmidt, "Open Maps Preserve Stability"
(`arXiv:2304.07834`).

## Main declarations

* `Papers.arxiv_2304_07834.metrizableSpace_of_secondCountable_manifold`,
  `Papers.arxiv_2304_07834.exists_compatible_metricSpace`,
  `Papers.arxiv_2304_07834.exists_complete_compatible_metricSpace`: metrizability of
  finite-dimensional Hausdorff second-countable real manifolds and realization by a (complete)
  compatible `MetricSpace`.
* `Papers.arxiv_2304_07834.forwardSupEDist`,
  `Papers.arxiv_2304_07834.continuousMapForwardPseudoEMetric`,
  `Papers.arxiv_2304_07834.exists_ne_continuousMap_forwardSupEDist_eq_zero`: the forward-time
  supremum extended pseudometric $\sup_{t \ge 0} d_M(\gamma(t), \eta(t))$ on curves and on
  $C(\mathbb{R}, M)$.
* `Papers.arxiv_2304_07834.integralCurveEMetric`,
  `Papers.arxiv_2304_07834.instEMetricSpaceIntegralCurveSpace`,
  `Papers.arxiv_2304_07834.edist_solutionMap_eq_zero_iff`,
  `Papers.arxiv_2304_07834.integralCurveOpenBall`,
  `Papers.arxiv_2304_07834.nhds_hasBasis_integralCurveOpenBall`: the `EMetricSpace` structure on
  $\mathscr{M}_X$, zero-distance separation of `solutionMap`, open-ball neighborhood basis,
  discrete-topology criterion, and the infinite distance witness
  `Papers.arxiv_2304_07834.expandingLinearVectorField` ($\dot{x} = x$).
* `Papers.arxiv_2304_07834.IsStablePoint`, `Papers.arxiv_2304_07834.IsStableSystem`,
  `Papers.arxiv_2304_07834.IsLyapunovStable`, `Papers.arxiv_2304_07834.IsStablePointWRT`:
  continuity of the solution map at a point, global system stability, Lyapunov stability at an
  equilibrium, $\delta$-$\varepsilon$ characterizations, and the benchmarks $(\mathbb{R}, -x)$
  (`Papers.arxiv_2304_07834.decayLinearVectorField`) and $(\mathbb{R}, 1)$
  (`Papers.arxiv_2304_07834.unitTimeVectorField`).
* `Papers.arxiv_2304_07834.forwardOrbit`, `Papers.arxiv_2304_07834.forwardOrbitClosure`,
  `Papers.arxiv_2304_07834.IsBoundedCurve`, `Papers.arxiv_2304_07834.IsBoundedPoint`,
  `Papers.arxiv_2304_07834.HasPrecompactForwardOrbit`: forward trajectories, total boundedness,
  precompact closures $\mathcal{L}_\varphi$, and their equivalences under completeness and on
  finite-dimensional normed spaces.
* `Papers.arxiv_2304_07834.exists_continuous_pos_delta`,
  `Papers.arxiv_2304_07834.exists_contMDiff_pos_delta`: positive continuous and smooth
  $\varepsilon$-$\delta$ moduli $\delta_\varepsilon : M \to (0, \infty)$ for continuous maps of
  metric spaces.
* `Papers.arxiv_2304_07834.exists_integralCurveEMetric_ball_subset_of_hasPrecompactForwardOrbit`,
  `Papers.arxiv_2304_07834.nhds_integralCurveEMetric_eq_of_hasPrecompactForwardOrbit`,
  `Papers.arxiv_2304_07834.nhds_integralCurveEMetric_eq_of_isBoundedCurveWRT`,
  `Papers.arxiv_2304_07834.isStablePointWRT_iff_of_hasPrecompactForwardOrbitPoint`,
  `Papers.arxiv_2304_07834.isStablePointWRT_iff_of_isBoundedPointWRT`: equivalence of induced
  local bases, neighborhood filters, and stability across compatible metrizing metrics.

## Source correspondence

* Fact 3.1 (`OpenMaps.tex:140-142`): `metrizableSpace_of_secondCountable_manifold`,
  `exists_compatible_metricSpace`, `exists_complete_compatible_metricSpace`.
* Lemma 3.1 (`OpenMaps.tex:153-156`) and Remark 3.2 (`OpenMaps.tex:159-161`):
  `forwardSupEDist`, `continuousMapForwardPseudoEMetric`,
  `exists_ne_continuousMap_forwardSupEDist_eq_zero`, `integralCurveEMetric`,
  `instEMetricSpaceIntegralCurveSpace`, `edist_solutionMap_eq_zero_iff`,
  `expandingLinearVectorField`, `edist_solutionMap_expandingLinearVectorField_zero_one`.
* Remark 3.3 and Eq. (1) (`OpenMaps.tex:169-170`): `integralCurveOpenBall`,
  `isOpen_integralCurveOpenBall`, `nhds_hasBasis_integralCurveOpenBall`,
  `discreteTopology_integralCurveSpace_of_forall_exists_ball_eq_singleton`.
* Definition 3.1 (`OpenMaps.tex:174-176`), Remark 3.4 (`OpenMaps.tex:180-182`), and Definition 3.2
  (`OpenMaps.tex:184-185`): `IsStablePoint`, `IsStableSystem`, `isStableSystem_iff_continuous`,
  `IsLyapunovStable`, `IsStablePointWRT`, `isStablePoint_iff_edist`,
  `isStablePoint_iff_forall_nonneg_dist`, `isLyapunovStable_iff_forall_nonneg_dist`.
* Remark 3.5 (`OpenMaps.tex:186-188`): `decayLinearVectorField`,
  `isStableSystem_decayLinearVectorField`, `isLyapunovStable_decayLinearVectorField_zero`,
  `isStableSystem_unitTimeVectorField`, `not_isBounded_forwardOrbit_unitTimeVectorField`.
* Definition 3.3 (`OpenMaps.tex:192-194`) and Remark 3.6 (`OpenMaps.tex:195`): `forwardOrbit`,
  `forwardOrbitClosure`, `IsBoundedCurve`, `IsBoundedPoint`, `IsBoundedCurveWRT`,
  `IsBoundedPointWRT`, `HasPrecompactForwardOrbit`, `HasPrecompactForwardOrbitPoint`,
  `isBoundedCurve_iff_hasPrecompactForwardOrbit`, `hasPrecompactForwardOrbit_iff_isBounded`,
  `isBoundedPoint_decayLinearVectorField_one`, `not_isBounded_range_decayLinearVectorField_one`.
* Lemma 4.2 (`OpenMaps.tex:228-230`): `exists_continuous_pos_delta`, `exists_contMDiff_pos_delta`.
* Proposition 3.1 (`OpenMaps.tex:201-203`) and its proof (`OpenMaps.tex:248-249`):
  `exists_integralCurveEMetric_ball_subset_of_hasPrecompactForwardOrbit`,
  `nhds_integralCurveEMetric_eq_of_hasPrecompactForwardOrbit`,
  `nhds_integralCurveEMetric_eq_of_isBoundedCurveWRT`,
  `isStablePointWRT_iff_of_hasPrecompactForwardOrbitPoint`,
  `isStablePointWRT_iff_of_isBoundedPointWRT`.

## Formalization Notes

* In Remark 3.6 (`OpenMaps.tex:195`) and Proposition 3.1 (`OpenMaps.tex:201-203`) of
  `arXiv:2304.07834v1`, total boundedness of the forward orbit $\{\varphi_{X, x_0}(t) : t \ge 0\}$
  in $(M, d_M)$ implies compactness of its closure $\mathcal{L}_{\varphi_{x_0}}$ when $(M, d_M)$
  is complete (or directly when the forward orbit is precompact in $M$), which can fail for
  incomplete metrizing metrics on noncompact manifolds. Accordingly,
  `isBoundedCurve_iff_hasPrecompactForwardOrbit` and
  `nhds_integralCurveEMetric_eq_of_isBoundedCurveWRT` make `[CompleteSpace M]` explicit, while
  `nhds_integralCurveEMetric_eq_of_hasPrecompactForwardOrbit` holds unconditionally for all
  compatible metrics once precompactness of $\mathcal{L}_\gamma$ is assumed.
* In the proof of Proposition 3.1 (`OpenMaps.tex:249`), the text sets
  $x_* := \lim_{t \to \infty} \varphi_x(t) \in \mathcal{L}_\varphi$, although a precompact
  trajectory need not converge as $t \to \infty$; compactness of $\mathcal{L}_\varphi$ alone
  ensures that the positive continuous modulus attains a positive minimum on $\mathcal{L}_\varphi$.
-/

public section

open Bundle Filter Function Set TopologicalSpace
open scoped ContDiff Manifold Topology ENNReal NNReal

namespace Papers.arxiv_2304_07834

/-! ### Metrizability of second-countable Hausdorff manifolds -/

section Metrizability

/-- Every second-countable Hausdorff topological manifold over a finite-dimensional real normed
space is metrizable. -/
theorem metrizableSpace_of_secondCountable_manifold
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    [SecondCountableTopology M] : TopologicalSpace.MetrizableSpace M := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have : SigmaCompactSpace M := inferInstance
  exact Manifold.metrizableSpace I M

/-- Every second-countable Hausdorff topological manifold over a finite-dimensional real normed
space admits a `MetricSpace` structure inducing its manifold topology, realized by
`TopologicalSpace.metrizableSpaceMetric`. -/
theorem exists_compatible_metricSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [tM : TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    [SecondCountableTopology M] :
    ∃ dM : MetricSpace M, dM.toUniformSpace.toTopologicalSpace = tM := by
  have : TopologicalSpace.MetrizableSpace M := metrizableSpace_of_secondCountable_manifold I M
  refine ⟨TopologicalSpace.metrizableSpaceMetric M, ?_⟩
  with_reducible_and_instances rfl

/-- Every second-countable Hausdorff topological manifold over a finite-dimensional real normed
space admits a complete `MetricSpace` structure inducing its manifold topology, realized by
`TopologicalSpace.vaughanMetricSpace`. -/
theorem exists_complete_compatible_metricSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [tM : TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    [SecondCountableTopology M] :
    ∃ dM : MetricSpace M,
      dM.toUniformSpace.toTopologicalSpace = tM ∧ @CompleteSpace M dM.toUniformSpace := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  exact ⟨TopologicalSpace.vaughanMetricSpace M,
    TopologicalSpace.vaughanMetricSpace_toTopologicalSpace M,
    TopologicalSpace.completeSpace_vaughanMetricSpace M⟩

end Metrizability

/-! ### Forward-supremum extended metrics on curves and integral curve spaces -/

section ForwardSupEDist

variable {M : Type*} [PseudoEMetricSpace M]

/-- The forward-time supremum extended distance `⨆ t ≥ 0, edist (γ t) (η t)` between two
curves `γ, η : ℝ → M`. -/
@[expose] noncomputable def forwardSupEDist (γ η : ℝ → M) : ℝ≥0∞ :=
  ⨆ t : Set.Ici (0 : ℝ), edist (γ t) (η t)

theorem forwardSupEDist_def (γ η : ℝ → M) :
    forwardSupEDist γ η = ⨆ t : Set.Ici (0 : ℝ), edist (γ t) (η t) := rfl

/-- The forward-time supremum extended distance from any curve to itself is zero. -/
@[simp]
theorem forwardSupEDist_self (γ : ℝ → M) : forwardSupEDist γ γ = 0 := by
  simp [forwardSupEDist]

/-- Symmetry of the forward-time supremum extended distance. -/
theorem forwardSupEDist_comm (γ η : ℝ → M) : forwardSupEDist γ η = forwardSupEDist η γ := by
  simp only [forwardSupEDist, edist_comm]

/-- Pointwise bound on `edist (γ t) (η t)` for `t ≥ 0` by `forwardSupEDist γ η`. -/
theorem edist_le_forwardSupEDist_of_nonneg (γ η : ℝ → M) {t : ℝ} (ht : 0 ≤ t) :
    edist (γ t) (η t) ≤ forwardSupEDist γ η :=
  le_iSup (fun s : Set.Ici (0 : ℝ) ↦ edist (γ s) (η s)) ⟨t, ht⟩

/-- Characterization of `forwardSupEDist γ η ≤ r` in terms of all nonnegative times `t ≥ 0`. -/
theorem forwardSupEDist_le_iff {γ η : ℝ → M} {r : ℝ≥0∞} :
    forwardSupEDist γ η ≤ r ↔ ∀ t ≥ (0 : ℝ), edist (γ t) (η t) ≤ r := by
  simp only [forwardSupEDist, iSup_le_iff, Subtype.forall, mem_Ici]

/-- Triangle inequality for the forward-time supremum extended distance. -/
theorem forwardSupEDist_triangle (γ η θ : ℝ → M) :
    forwardSupEDist γ θ ≤ forwardSupEDist γ η + forwardSupEDist η θ := by
  rw [forwardSupEDist_le_iff]
  intro t ht
  exact (edist_triangle _ (η t) _).trans
    (add_le_add (edist_le_forwardSupEDist_of_nonneg _ _ ht)
      (edist_le_forwardSupEDist_of_nonneg _ _ ht))

/-- The forward-time supremum extended pseudometric on `C(ℝ, M)` induced by an extended
pseudometric on `M`. -/
@[expose, instance_reducible]
noncomputable def continuousMapForwardPseudoEMetric : PseudoEMetricSpace C(ℝ, M) :=
  PseudoEMetricSpace.ofEDist (fun f g ↦ forwardSupEDist f g)
    (fun f ↦ forwardSupEDist_self f)
    (fun f g ↦ forwardSupEDist_comm f g)
    (fun f g h ↦ forwardSupEDist_triangle f g h)

theorem edist_continuousMapForwardPseudoEMetric (f g : C(ℝ, M)) :
    @edist _ (continuousMapForwardPseudoEMetric (M := M)).toEDist f g = forwardSupEDist f g := rfl

end ForwardSupEDist

/-- On `C(ℝ, ℝ)`, distinct continuous curves can have zero `forwardSupEDist` whenever they agree
on `[0, ∞)` while differing on `(-∞, 0)`. -/
theorem exists_ne_continuousMap_forwardSupEDist_eq_zero :
    ∃ f g : C(ℝ, ℝ), f ≠ g ∧ forwardSupEDist f g = 0 := by
  refine ⟨⟨fun t ↦ min t 0, continuous_id.min continuous_const⟩, 0, ?_, ?_⟩
  · exact DFunLike.ne_iff.mpr ⟨-1, by norm_num⟩
  · rw [← nonpos_iff_eq_zero, forwardSupEDist_le_iff]
    intro t ht
    simp [min_eq_right ht]

section IntegralCurveEMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

/-- The extended metric on `IntegralCurveSpace X` induced by any `MetricSpace` structure `dM` on
`M`, defined by taking the supremum of `dM` over nonnegative times `t ≥ 0`. Uniqueness of
integral curves at `t = 0` ensures separation. -/
@[expose, instance_reducible]
noncomputable def integralCurveEMetric
    {M : Type*} [tM : TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M]
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (dM : MetricSpace M) : EMetricSpace (IntegralCurveSpace X) :=
  { @PseudoEMetricSpace.ofEDist (IntegralCurveSpace X)
      (fun γ η ↦ @forwardSupEDist M dM.toPseudoEMetricSpace γ η)
      (fun γ ↦ @forwardSupEDist_self M dM.toPseudoEMetricSpace γ)
      (fun γ η ↦ @forwardSupEDist_comm M dM.toPseudoEMetricSpace γ η)
      (fun γ η θ ↦ @forwardSupEDist_triangle M dM.toPseudoEMetricSpace γ η θ) with
    eq_of_edist_eq_zero := fun {γ η} h ↦ by
      have h0 : @edist M dM.toEDist (γ 0) (η 0) = 0 := by
        rw [← nonpos_iff_eq_zero, ← h]
        exact @edist_le_forwardSupEDist_of_nonneg M dM.toPseudoEMetricSpace γ η 0 le_rfl
      rw [@edist_dist M dM.toPseudoMetricSpace, ENNReal.ofReal_eq_zero] at h0
      exact IntegralCurveSpace.ext_zero
        (dM.eq_of_dist_eq_zero
          (le_antisymm h0 (@dist_nonneg M dM.toPseudoMetricSpace _ _))) }

theorem edist_integralCurveEMetric_eq
    {M : Type*} [tM : TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M]
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (dM : MetricSpace M) (γ η : IntegralCurveSpace X) :
    @edist _ (integralCurveEMetric X dM).toEDist γ η =
      ⨆ t : Set.Ici (0 : ℝ), @edist M dM.toEDist (γ t) (η t) := rfl

private lemma nhds_hasBasis_integralCurveEMetric
    {M : Type*} [tM : TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M]
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (dM : MetricSpace M) (γ : IntegralCurveSpace X) :
    (@nhds (IntegralCurveSpace X) (integralCurveEMetric X dM).toUniformSpace.toTopologicalSpace
      γ).HasBasis (fun ε : ℝ ↦ 0 < ε)
      (fun ε : ℝ ↦ {η : IntegralCurveSpace X |
        @edist _ (integralCurveEMetric X dM).toEDist γ η < ENNReal.ofReal ε}) := by
  let _ : EMetricSpace (IntegralCurveSpace X) := integralCurveEMetric X dM
  refine Metric.nhds_basis_eball.to_hasBasis ?_ ?_
  · intro r hr
    obtain ⟨q, hq0, hqr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hr
    refine ⟨(q : ℝ), NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hq0), fun η hη ↦ ?_⟩
    rw [Metric.mem_eball, edist_comm]
    have hη' : edist γ η < (q : ℝ≥0∞) := by
      simpa only [Set.mem_ofPred_eq, ENNReal.ofReal_coe_nnreal] using hη
    exact hη'.trans hqr
  · intro ε hε
    refine ⟨ENNReal.ofReal ε, ENNReal.ofReal_pos.mpr hε, fun η hη ↦ ?_⟩
    rwa [Metric.mem_eball, edist_comm] at hη

variable {M : Type*} [mM : MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M]
  {X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)}

/-- Canonical `EMetricSpace` instance on `IntegralCurveSpace X` when `M` is equipped with a
`MetricSpace` structure. -/
noncomputable instance instEMetricSpaceIntegralCurveSpace :
    EMetricSpace (IntegralCurveSpace X) :=
  integralCurveEMetric X mM

theorem edist_integralCurveSpace_eq (γ η : IntegralCurveSpace X) :
    edist γ η = forwardSupEDist γ η := rfl

/-- For any `t ≥ 0`, the distance `edist (γ t) (η t)` is bounded by `edist γ η`. -/
theorem edist_apply_le_of_nonneg (γ η : IntegralCurveSpace X) {t : ℝ} (ht : 0 ≤ t) :
    edist (γ t) (η t) ≤ edist γ η :=
  edist_le_forwardSupEDist_of_nonneg γ η ht

/-- Evaluating two integral curves at `t = 0` bounds `edist (γ 0) (η 0) ≤ edist γ η`. -/
theorem edist_eval_zero_le (γ η : IntegralCurveSpace X) :
    edist (γ 0) (η 0) ≤ edist γ η :=
  edist_apply_le_of_nonneg γ η le_rfl

/-- Characterization of `edist γ η ≤ r` on `IntegralCurveSpace X` over all `t ≥ 0`. -/
theorem edist_integralCurveSpace_le_iff {γ η : IntegralCurveSpace X} {r : ℝ≥0∞} :
    edist γ η ≤ r ↔ ∀ t ≥ (0 : ℝ), edist (γ t) (η t) ≤ r :=
  forwardSupEDist_le_iff

/-- Open ball of radius `ε` around `γ : IntegralCurveSpace X` in the forward-supremum extended
metric. -/
@[expose] def integralCurveOpenBall (γ : IntegralCurveSpace X) (ε : ℝ) :
    Set (IntegralCurveSpace X) :=
  {η : IntegralCurveSpace X | edist γ η < ENNReal.ofReal ε}

theorem integralCurveOpenBall_def (γ : IntegralCurveSpace X) (ε : ℝ) :
    integralCurveOpenBall γ ε = {η : IntegralCurveSpace X | edist γ η < ENNReal.ofReal ε} := rfl

@[simp, grind =]
theorem mem_integralCurveOpenBall {γ η : IntegralCurveSpace X} {ε : ℝ} :
    η ∈ integralCurveOpenBall γ ε ↔ edist γ η < ENNReal.ofReal ε := Iff.rfl

theorem integralCurveOpenBall_eq_eball (γ : IntegralCurveSpace X) (ε : ℝ) :
    integralCurveOpenBall γ ε = Metric.eball γ (ENNReal.ofReal ε) := by
  ext η
  simp only [mem_integralCurveOpenBall, Metric.mem_eball, edist_comm]

/-- Every forward-supremum open ball `integralCurveOpenBall γ ε` is open in
`IntegralCurveSpace X`. -/
theorem isOpen_integralCurveOpenBall (γ : IntegralCurveSpace X) (ε : ℝ) :
    IsOpen (integralCurveOpenBall γ ε) := by
  rw [integralCurveOpenBall_eq_eball]
  exact Metric.isOpen_eball

/-- The balls `integralCurveOpenBall γ ε` for `ε > 0` form a neighborhood basis at `γ` in
`IntegralCurveSpace X`. -/
theorem nhds_hasBasis_integralCurveOpenBall (γ : IntegralCurveSpace X) :
    (𝓝 γ).HasBasis (fun ε : ℝ ↦ 0 < ε) (integralCurveOpenBall γ) :=
  nhds_hasBasis_integralCurveEMetric X mM γ

/-- If every integral curve `γ ∈ 𝓜_X` has a positive-radius open ball equal to `{γ}`, then
`IntegralCurveSpace X` carries the discrete topology. -/
theorem discreteTopology_integralCurveSpace_of_forall_exists_ball_eq_singleton
    (h : ∀ γ : IntegralCurveSpace X, ∃ ε > (0 : ℝ), integralCurveOpenBall γ ε = {γ}) :
    DiscreteTopology (IntegralCurveSpace X) := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro γ
  obtain ⟨ε, _, hε⟩ := h γ
  rw [← hε]
  exact isOpen_integralCurveOpenBall γ ε

end IntegralCurveEMetric

/-! ### Expanding linear vector field witness for infinite extended distance -/

section ExpandingLinear

/-- The expanding linear vector field `x ↦ x` on `ℝ`, governing the ODE `x' = x`. -/
@[expose] def expandingLinearVectorField :
    ContMDiffSection 𝓘(ℝ, ℝ) ℝ ∞ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type) where
  toFun x := x
  contMDiff_toFun := by exact contMDiff_vectorSpace_iff_contDiff.mpr contDiff_id

@[simp, grind =]
theorem expandingLinearVectorField_apply (x : ℝ) : expandingLinearVectorField x = x := rfl

private lemma isMIntegralCurve_expandingLinear (x₀ : ℝ) :
    IsMIntegralCurve (fun s : ℝ ↦ x₀ * Real.exp s) expandingLinearVectorField := fun s ↦
  (((Real.hasDerivAt_exp s).const_mul x₀).hasFDerivAt).hasMFDerivAt

/-- The vector field `x ↦ x` on `ℝ` is complete, with global solutions `t ↦ x₀ * exp t`. -/
theorem isCompleteVectorField_expandingLinearVectorField :
    TauCeti.IsCompleteVectorField expandingLinearVectorField :=
  TauCeti.isCompleteVectorField_of_forall_exists_isMIntegralCurve fun x₀ ↦
    ⟨fun t ↦ x₀ * Real.exp t, by simp, isMIntegralCurve_expandingLinear x₀⟩

/-- Explicit solution formula for `x' = x` on `ℝ`: `solutionMap ... x₀ t = x₀ * Real.exp t`. -/
@[simp, grind =]
theorem solutionMap_expandingLinearVectorField_apply (x₀ t : ℝ) :
    solutionMap expandingLinearVectorField isCompleteVectorField_expandingLinearVectorField x₀ t =
      x₀ * Real.exp t := by
  rw [solutionMap_apply, ← (isMIntegralCurve_expandingLinear x₀).maximalIntegralCurve_eq
    (expandingLinearVectorField.contMDiff.of_le (by simp)) t]
  simp only [mul_one, Real.exp_zero]

/-- Even on `IntegralCurveSpace`, distinct solutions can have infinite extended distance `⊤`: for
`x' = x`, the solutions starting at `0` and `1` diverge exponentially. -/
theorem edist_solutionMap_expandingLinearVectorField_zero_one :
    edist
      (solutionMap expandingLinearVectorField isCompleteVectorField_expandingLinearVectorField 0)
      (solutionMap expandingLinearVectorField isCompleteVectorField_expandingLinearVectorField 1) =
      ⊤ := by
  rw [eq_top_iff]
  refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_gt r.toReal
  have hr_le : r ≤ ENNReal.ofReal (Real.exp (n : ℝ)) := by
    rw [← ENNReal.ofReal_toReal hr.ne]
    exact ENNReal.ofReal_le_ofReal (hn.le.trans (by linarith [Real.add_one_le_exp (n : ℝ)]))
  refine hr_le.trans ((le_of_eq ?_).trans (edist_apply_le_of_nonneg _ _ (Nat.cast_nonneg n)))
  simp only [solutionMap_expandingLinearVectorField_apply, edist_dist, Real.dist_eq,
    zero_mul, one_mul, zero_sub, abs_neg, abs_of_pos (Real.exp_pos _)]

end ExpandingLinear

/-! ### Stability, Lyapunov stability, and linear benchmarks -/

section Stability

section MetricStability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [mM : MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M]
  (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
  (hX : TauCeti.IsCompleteVectorField X)

/-- Two initial states `x, y : M` have zero forward-supremum extended distance between their
solutions `solutionMap X hX x` and `solutionMap X hX y` if and only if `x = y`. -/
theorem edist_solutionMap_eq_zero_iff (x y : M) :
    edist (solutionMap X hX x) (solutionMap X hX y) = 0 ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, edist_self]⟩
  have h0 : solutionMap X hX x 0 = solutionMap X hX y 0 :=
    DFunLike.congr_fun (edist_eq_zero.mp h) 0
  simpa only [solutionMap_zero] using h0

/-- A point `x₀ : M` is stable for a complete dynamical system `(M, X)` if the solution map
`solutionMap X hX : M → 𝓜_X` is continuous at `x₀`. -/
@[expose] def IsStablePoint (x₀ : M) : Prop := ContinuousAt (solutionMap X hX) x₀

theorem isStablePoint_def (x₀ : M) :
    IsStablePoint X hX x₀ ↔ ContinuousAt (solutionMap X hX) x₀ := Iff.rfl

/-- A complete dynamical system `(M, X)` is stable if every point `x₀ : M` is stable. -/
@[expose] def IsStableSystem : Prop := ∀ x₀ : M, IsStablePoint X hX x₀

theorem isStableSystem_def : IsStableSystem X hX ↔ ∀ x₀ : M, IsStablePoint X hX x₀ := Iff.rfl

/-- System stability is equivalent to global continuity of the solution map `M → 𝓜_X`. -/
theorem isStableSystem_iff_continuous : IsStableSystem X hX ↔ Continuous (solutionMap X hX) :=
  continuous_iff_continuousAt.symm

/-- An equilibrium point `x_e : M` is Lyapunov stable if it is an equilibrium (`X x_e = 0`) and
the solution map is continuous at `x_e`. -/
@[expose] def IsLyapunovStable (x_e : M) : Prop := IsEquilibriumPoint X x_e ∧ IsStablePoint X hX x_e

theorem isLyapunovStable_def (x_e : M) :
    IsLyapunovStable X hX x_e ↔ IsEquilibriumPoint X x_e ∧ IsStablePoint X hX x_e := Iff.rfl

/-- `δ`-`ε` characterization of `IsStablePoint` in terms of the extended distance on `𝓜_X`. -/
theorem isStablePoint_iff_edist (x₀ : M) :
    IsStablePoint X hX x₀ ↔
      ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x : M, dist x₀ x < δ →
        edist (solutionMap X hX x₀) (solutionMap X hX x) < ENNReal.ofReal ε := by
  rw [isStablePoint_def, ContinuousAt,
    (Metric.nhds_basis_ball (x := x₀)).tendsto_iff
      (nhds_hasBasis_integralCurveOpenBall (solutionMap X hX x₀))]
  simp only [Metric.mem_ball, dist_comm, mem_integralCurveOpenBall]

/-- Uniform-in-nonnegative-time `δ`-`ε` characterization of `IsStablePoint`. -/
theorem isStablePoint_iff_forall_nonneg_dist (x₀ : M) :
    IsStablePoint X hX x₀ ↔
      ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x : M, dist x₀ x < δ →
        ∀ t ≥ (0 : ℝ), dist (solutionMap X hX x₀ t) (solutionMap X hX x t) < ε := by
  rw [isStablePoint_iff_edist]
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hball⟩ := h ε hε
    refine ⟨δ, hδ, fun x hx t ht ↦ ?_⟩
    have hed : edist (solutionMap X hX x₀ t) (solutionMap X hX x t) < ENNReal.ofReal ε :=
      (edist_apply_le_of_nonneg _ _ ht).trans_lt (hball x hx)
    rwa [edist_dist, ENNReal.ofReal_lt_ofReal_iff hε] at hed
  · intro h ε hε
    obtain ⟨δ, hδ, hball⟩ := h (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun x hx ↦ ?_⟩
    have hle : edist (solutionMap X hX x₀) (solutionMap X hX x) ≤ ENNReal.ofReal (ε / 2) := by
      rw [edist_integralCurveSpace_le_iff]
      intro t ht
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal (hball x hx t ht).le
    exact hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self hε))

/-- Classical `δ`-`ε` characterization of Lyapunov stability at an equilibrium point `x_e`. -/
theorem isLyapunovStable_iff_forall_nonneg_dist (x_e : M) :
    IsLyapunovStable X hX x_e ↔
      IsEquilibriumPoint X x_e ∧ ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x : M, dist x_e x < δ →
        ∀ t ≥ (0 : ℝ), dist x_e (solutionMap X hX x t) < ε := by
  rw [isLyapunovStable_def]
  refine and_congr_right fun hx_e ↦ ?_
  have hstat : ∀ t : ℝ, solutionMap X hX x_e t = x_e :=
    (isEquilibriumPoint_iff_forall_solutionMap_eq X hX x_e).mp hx_e
  simp_rw [isStablePoint_iff_forall_nonneg_dist, hstat]

end MetricStability

section MultiMetricStability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [tM : TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M]
  (dM : MetricSpace M) (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
  (hX : TauCeti.IsCompleteVectorField X)

/-- Stability of an initial point `x₀ : M` with respect to an explicit metrizing metric `dM` on
`M`, defined as continuity of `solutionMap X hX` from `(M, tM)` into `𝓜_X` equipped with the
extended metric `integralCurveEMetric X dM`. -/
@[expose] def IsStablePointWRT (x₀ : M) : Prop :=
  @ContinuousAt M (IntegralCurveSpace X) tM
    (integralCurveEMetric X dM).toUniformSpace.toTopologicalSpace (solutionMap X hX) x₀

theorem isStablePointWRT_def (x₀ : M) :
    IsStablePointWRT dM X hX x₀ ↔
      @ContinuousAt M (IntegralCurveSpace X) tM
        (integralCurveEMetric X dM).toUniformSpace.toTopologicalSpace (solutionMap X hX) x₀ :=
  Iff.rfl

end MultiMetricStability

theorem isStablePointWRT_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [mM : MetricSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [BoundarylessManifold I M]
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (hX : TauCeti.IsCompleteVectorField X) (x₀ : M) :
    IsStablePointWRT mM X hX x₀ ↔ IsStablePoint X hX x₀ := Iff.rfl

section Benchmarks

/-- The contracting linear vector field `x ↦ -x` on `ℝ`, governing the ODE `x' = -x`. -/
@[expose] def decayLinearVectorField :
    ContMDiffSection 𝓘(ℝ, ℝ) ℝ ∞ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type) where
  toFun x := -x
  contMDiff_toFun := by exact contMDiff_vectorSpace_iff_contDiff.mpr contDiff_id.neg

@[simp, grind =]
theorem decayLinearVectorField_apply (x : ℝ) : decayLinearVectorField x = -x := rfl

private lemma isMIntegralCurve_decayLinear (x₀ : ℝ) :
    IsMIntegralCurve (fun s : ℝ ↦ x₀ * Real.exp (-s)) decayLinearVectorField := by
  intro s
  have hd : HasDerivAt (fun u : ℝ ↦ x₀ * Real.exp (-u)) (-(x₀ * Real.exp (-s))) s := by
    simpa only [mul_neg] using ((hasDerivAt_neg s).exp.const_mul x₀).congr_deriv (by ring)
  exact hd.hasFDerivAt.hasMFDerivAt

/-- The vector field `x ↦ -x` on `ℝ` is complete, with global solutions `t ↦ x₀ * exp (-t)`. -/
theorem isCompleteVectorField_decayLinearVectorField :
    TauCeti.IsCompleteVectorField decayLinearVectorField :=
  TauCeti.isCompleteVectorField_of_forall_exists_isMIntegralCurve fun x₀ ↦
    ⟨fun t ↦ x₀ * Real.exp (-t), by simp, isMIntegralCurve_decayLinear x₀⟩

/-- Explicit solution formula for `x' = -x` on `ℝ`: `solutionMap ... x₀ t = x₀ * Real.exp (-t)`. -/
@[simp, grind =]
theorem solutionMap_decayLinearVectorField_apply (x₀ t : ℝ) :
    solutionMap decayLinearVectorField isCompleteVectorField_decayLinearVectorField x₀ t =
      x₀ * Real.exp (-t) := by
  rw [solutionMap_apply, ← (isMIntegralCurve_decayLinear x₀).maximalIntegralCurve_eq
    (decayLinearVectorField.contMDiff.of_le (by simp)) t]
  simp only [neg_zero, Real.exp_zero, mul_one]

/-- The solution map of `(ℝ, -x)` is an isometry into `IntegralCurveSpace`: the forward-supremum
extended distance between any two trajectories equals `edist x₀ y₀`. -/
theorem edist_solutionMap_decayLinearVectorField (x₀ y₀ : ℝ) :
    edist
      (solutionMap decayLinearVectorField isCompleteVectorField_decayLinearVectorField x₀)
      (solutionMap decayLinearVectorField isCompleteVectorField_decayLinearVectorField y₀) =
      edist x₀ y₀ := by
  refine le_antisymm ?_ ?_
  · rw [edist_integralCurveSpace_le_iff]
    intro t ht
    rw [solutionMap_decayLinearVectorField_apply, solutionMap_decayLinearVectorField_apply,
      edist_dist, edist_dist]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.dist_eq, Real.dist_eq, ← sub_mul, abs_mul, abs_of_pos (Real.exp_pos (-t))]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr (by linarith))
  · simpa only [solutionMap_zero] using edist_eval_zero_le
      (solutionMap decayLinearVectorField isCompleteVectorField_decayLinearVectorField x₀)
      (solutionMap decayLinearVectorField isCompleteVectorField_decayLinearVectorField y₀)

/-- Every point of `(ℝ, -x)` is stable. -/
theorem isStableSystem_decayLinearVectorField :
    IsStableSystem decayLinearVectorField isCompleteVectorField_decayLinearVectorField := by
  intro x₀
  rw [isStablePoint_iff_edist]
  intro ε hε
  refine ⟨ε, hε, fun x hx ↦ ?_⟩
  rw [edist_solutionMap_decayLinearVectorField, edist_dist, ENNReal.ofReal_lt_ofReal_iff hε]
  exact hx

/-- The origin `0 : ℝ` is a Lyapunov stable equilibrium point of `(ℝ, -x)`. -/
theorem isLyapunovStable_decayLinearVectorField_zero :
    IsLyapunovStable decayLinearVectorField isCompleteVectorField_decayLinearVectorField 0 :=
  ⟨isEquilibriumPoint_iff.mpr (by rw [decayLinearVectorField_apply, neg_zero]; rfl),
    isStableSystem_decayLinearVectorField 0⟩

/-- Explicit solution formula for `(ℝ, d/dt)`: `solutionMap ... x₀ t = x₀ + t`. -/
@[simp, grind =]
theorem solutionMap_unitTimeVectorField_apply (x₀ t : ℝ) :
    solutionMap unitTimeVectorField isCompleteVectorField_unitTimeVectorField x₀ t = x₀ + t := by
  have hγ : IsMIntegralCurve (fun s : ℝ ↦ x₀ + s) unitTimeVectorField := fun s ↦
    ((hasDerivAt_id' s).const_add x₀).hasFDerivAt.hasMFDerivAt
  rw [solutionMap_apply, ← hγ.maximalIntegralCurve_eq
    (unitTimeVectorField.contMDiff.of_le (by simp)) t]
  simp only [add_zero]

/-- The solution map of `(ℝ, d/dt)` preserves distances between trajectories. -/
theorem edist_solutionMap_unitTimeVectorField (x₀ y₀ : ℝ) :
    edist
      (solutionMap unitTimeVectorField isCompleteVectorField_unitTimeVectorField x₀)
      (solutionMap unitTimeVectorField isCompleteVectorField_unitTimeVectorField y₀) =
      edist x₀ y₀ := by
  refine le_antisymm ?_ ?_
  · rw [edist_integralCurveSpace_le_iff]
    intro t _
    simp only [solutionMap_unitTimeVectorField_apply, edist_dist, Real.dist_eq,
      add_sub_add_right_eq_sub]
    rfl
  · simpa only [solutionMap_zero] using edist_eval_zero_le
      (solutionMap unitTimeVectorField isCompleteVectorField_unitTimeVectorField x₀)
      (solutionMap unitTimeVectorField isCompleteVectorField_unitTimeVectorField y₀)

/-- Every point of `(ℝ, d/dt)` is stable, even though every trajectory is unbounded. -/
theorem isStableSystem_unitTimeVectorField :
    IsStableSystem unitTimeVectorField isCompleteVectorField_unitTimeVectorField := by
  intro x₀
  rw [isStablePoint_iff_edist]
  intro ε hε
  refine ⟨ε, hε, fun x hx ↦ ?_⟩
  rw [edist_solutionMap_unitTimeVectorField, edist_dist, ENNReal.ofReal_lt_ofReal_iff hε]
  exact hx

/-- Every forward trajectory of `(ℝ, d/dt)` is unbounded. -/
theorem not_isBounded_forwardOrbit_unitTimeVectorField (x₀ : ℝ) :
    ¬ Bornology.IsBounded
      ((solutionMap unitTimeVectorField isCompleteVectorField_unitTimeVectorField x₀) ''
        Set.Ici (0 : ℝ)) := by
  intro hb
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall x₀).mp hb
  have ht : 0 ≤ max r 0 + 1 := by positivity
  have hmem :
      solutionMap unitTimeVectorField isCompleteVectorField_unitTimeVectorField x₀
        (max r 0 + 1) ∈
      (solutionMap unitTimeVectorField isCompleteVectorField_unitTimeVectorField x₀) ''
        Set.Ici (0 : ℝ) := ⟨max r 0 + 1, ht, rfl⟩
  have hdist : dist (x₀ + (max r 0 + 1)) x₀ ≤ r := by
    simpa only [Metric.mem_closedBall, solutionMap_unitTimeVectorField_apply] using hr hmem
  rw [Real.dist_eq, add_sub_cancel_left, abs_of_nonneg ht] at hdist
  linarith [le_max_left r 0]

end Benchmarks

end Stability

/-! ### Forward orbits, bounded trajectories, and precompactness -/

section Boundedness

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

/-- The forward orbit `{γ t | t ≥ 0}` of a curve `γ : ℝ → M`. -/
@[expose] def forwardOrbit {M : Type*} (γ : ℝ → M) : Set M := γ '' Set.Ici (0 : ℝ)

theorem forwardOrbit_def {M : Type*} (γ : ℝ → M) : forwardOrbit γ = γ '' Set.Ici (0 : ℝ) := rfl

@[simp, grind =]
theorem mem_forwardOrbit {M : Type*} {γ : ℝ → M} {x : M} :
    x ∈ forwardOrbit γ ↔ ∃ t ≥ (0 : ℝ), γ t = x := Iff.rfl

/-- Every forward orbit contains `γ 0` and is therefore nonempty. -/
theorem forwardOrbit_nonempty {M : Type*} (γ : ℝ → M) : (forwardOrbit γ).Nonempty :=
  ⟨γ 0, 0, le_rfl, rfl⟩

/-- The closure `ℒ_γ = closure (forwardOrbit γ)` of the forward orbit of `γ : ℝ → M`. -/
@[expose] def forwardOrbitClosure {M : Type*} [TopologicalSpace M] (γ : ℝ → M) : Set M :=
  closure (forwardOrbit γ)

theorem forwardOrbitClosure_def {M : Type*} [TopologicalSpace M] (γ : ℝ → M) :
    forwardOrbitClosure γ = closure (forwardOrbit γ) := rfl

/-- The closure of every forward orbit is nonempty, containing `γ 0`. -/
theorem forwardOrbitClosure_nonempty {M : Type*} [TopologicalSpace M] (γ : ℝ → M) :
    (forwardOrbitClosure γ).Nonempty :=
  (forwardOrbit_nonempty γ).closure

section MetricBounded

variable {M : Type*} [mM : MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- An integral curve `γ ∈ 𝓜_X` is bounded (in the sense of total boundedness) if its forward
orbit `γ '' [0, ∞)` is totally bounded in `(M, dM)`. -/
@[expose] def IsBoundedCurve {X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)}
    (γ : IntegralCurveSpace X) : Prop := TotallyBounded (forwardOrbit γ)

theorem isBoundedCurve_def {X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)}
    (γ : IntegralCurveSpace X) : IsBoundedCurve γ ↔ TotallyBounded (forwardOrbit γ) := Iff.rfl

/-- An initial state `x₀ : M` is bounded if its forward trajectory `solutionMap X hX x₀` is
totally bounded in `(M, dM)`. -/
@[expose] def IsBoundedPoint [CompleteSpace E] [BoundarylessManifold I M]
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (hX : TauCeti.IsCompleteVectorField X) (x₀ : M) : Prop :=
  IsBoundedCurve (solutionMap X hX x₀)

theorem isBoundedPoint_def [CompleteSpace E] [BoundarylessManifold I M]
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (hX : TauCeti.IsCompleteVectorField X) (x₀ : M) :
    IsBoundedPoint X hX x₀ ↔ IsBoundedCurve (solutionMap X hX x₀) := Iff.rfl

end MetricBounded

section TopoBounded

variable {M : Type*} [tM : TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Total boundedness of the forward orbit of `γ ∈ 𝓜_X` with respect to an explicit metric
`dM` on `M`. -/
@[expose] def IsBoundedCurveWRT (dM : MetricSpace M)
    {X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)} (γ : IntegralCurveSpace X) : Prop :=
  @TotallyBounded M dM.toUniformSpace (forwardOrbit γ)

theorem isBoundedCurveWRT_def (dM : MetricSpace M)
    {X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)} (γ : IntegralCurveSpace X) :
    IsBoundedCurveWRT dM γ ↔ @TotallyBounded M dM.toUniformSpace (forwardOrbit γ) := Iff.rfl

/-- Total boundedness of the forward trajectory through `x₀` with respect to an explicit metric
`dM` on `M`. -/
@[expose] def IsBoundedPointWRT [CompleteSpace E] [BoundarylessManifold I M] [T2Space M]
    (dM : MetricSpace M) (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (hX : TauCeti.IsCompleteVectorField X) (x₀ : M) : Prop :=
  IsBoundedCurveWRT dM (solutionMap X hX x₀)

theorem isBoundedPointWRT_def [CompleteSpace E] [BoundarylessManifold I M] [T2Space M]
    (dM : MetricSpace M) (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (hX : TauCeti.IsCompleteVectorField X) (x₀ : M) :
    IsBoundedPointWRT dM X hX x₀ ↔ IsBoundedCurveWRT dM (solutionMap X hX x₀) := Iff.rfl

/-- Topological forward precompactness of an integral curve `γ ∈ 𝓜_X`: the closure
`ℒ_γ = closure (γ '' [0, ∞))` is compact in `M`. -/
@[expose] def HasPrecompactForwardOrbit {X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)}
    (γ : IntegralCurveSpace X) : Prop := IsCompact (forwardOrbitClosure γ)

theorem hasPrecompactForwardOrbit_def {X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)}
    (γ : IntegralCurveSpace X) :
    HasPrecompactForwardOrbit γ ↔ IsCompact (forwardOrbitClosure γ) := Iff.rfl

/-- Topological forward precompactness of the trajectory starting at `x₀ : M`. -/
@[expose] def HasPrecompactForwardOrbitPoint [CompleteSpace E] [BoundarylessManifold I M]
    [T2Space M]
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (hX : TauCeti.IsCompleteVectorField X) (x₀ : M) : Prop :=
  HasPrecompactForwardOrbit (solutionMap X hX x₀)

theorem hasPrecompactForwardOrbitPoint_def [CompleteSpace E] [BoundarylessManifold I M] [T2Space M]
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (hX : TauCeti.IsCompleteVectorField X) (x₀ : M) :
    HasPrecompactForwardOrbitPoint X hX x₀ ↔
      HasPrecompactForwardOrbit (solutionMap X hX x₀) := Iff.rfl

/-- A precompact forward orbit is totally bounded in any metric inducing the manifold topology. -/
theorem HasPrecompactForwardOrbit.isBoundedCurveWRT
    {X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)}
    {γ : IntegralCurveSpace X} (hγ : HasPrecompactForwardOrbit γ)
    {dM : MetricSpace M} (hdM : dM.toUniformSpace.toTopologicalSpace = tM) :
    IsBoundedCurveWRT dM γ :=
  @TotallyBounded.subset M dM.toUniformSpace _ _ (@subset_closure M tM _)
    (@IsCompact.totallyBounded M dM.toUniformSpace (forwardOrbitClosure γ) (hdM.symm ▸ hγ))

/-- Total boundedness with respect to a complete compatible metric `dM` implies topological
precompactness of the forward orbit closure. -/
theorem IsBoundedCurveWRT.hasPrecompactForwardOrbit
    {X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)}
    {dM : MetricSpace M} {γ : IntegralCurveSpace X}
    (hdM : dM.toUniformSpace.toTopologicalSpace = tM)
    (hc : @CompleteSpace M dM.toUniformSpace) (hγ : IsBoundedCurveWRT dM γ) :
    HasPrecompactForwardOrbit γ := by
  have hcompact : @IsCompact M dM.toUniformSpace.toTopologicalSpace
      (@closure M dM.toUniformSpace.toTopologicalSpace (forwardOrbit γ)) :=
    (@isCompact_iff_totallyBounded_isComplete M dM.toUniformSpace _).mpr
      ⟨@TotallyBounded.closure M dM.toUniformSpace _ hγ,
        @IsClosed.isComplete M dM.toUniformSpace hc _
          (@isClosed_closure M dM.toUniformSpace.toTopologicalSpace _)⟩
  rwa [hdM] at hcompact

end TopoBounded

section MetricPrecompact

variable {M : Type*} [mM : MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem isBoundedCurveWRT_self {X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)}
    (γ : IntegralCurveSpace X) : IsBoundedCurveWRT mM γ ↔ IsBoundedCurve γ := Iff.rfl

theorem isBoundedPointWRT_self [CompleteSpace E] [BoundarylessManifold I M]
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (hX : TauCeti.IsCompleteVectorField X) (x₀ : M) :
    IsBoundedPointWRT mM X hX x₀ ↔ IsBoundedPoint X hX x₀ := Iff.rfl

/-- A precompact forward orbit is totally bounded. -/
theorem HasPrecompactForwardOrbit.isBoundedCurve
    {X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)}
    {γ : IntegralCurveSpace X} (hγ : HasPrecompactForwardOrbit γ) : IsBoundedCurve γ :=
  hγ.isBoundedCurveWRT rfl

/-- In a complete metric manifold, total boundedness of the forward orbit is equivalent to
compactness of its closure `ℒ_γ`. -/
theorem isBoundedCurve_iff_hasPrecompactForwardOrbit [CompleteSpace M]
    {X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)} (γ : IntegralCurveSpace X) :
    IsBoundedCurve γ ↔ HasPrecompactForwardOrbit γ :=
  ⟨fun h ↦ (isBoundedCurveWRT_self γ |>.mpr h).hasPrecompactForwardOrbit rfl ‹_›,
    HasPrecompactForwardOrbit.isBoundedCurve⟩

/-- In a complete metric manifold, boundedness of an initial point `x₀` is equivalent to
compactness of the closure of its forward trajectory. -/
theorem isBoundedPoint_iff_hasPrecompactForwardOrbitPoint [CompleteSpace E] [CompleteSpace M]
    [BoundarylessManifold I M] (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (hX : TauCeti.IsCompleteVectorField X) (x₀ : M) :
    IsBoundedPoint X hX x₀ ↔ HasPrecompactForwardOrbitPoint X hX x₀ :=
  isBoundedCurve_iff_hasPrecompactForwardOrbit (solutionMap X hX x₀)

end MetricPrecompact

end General

/-- On a finite-dimensional real normed space `E`, forward precompactness of an integral curve is
equivalent to metric boundedness of its forward orbit. -/
theorem hasPrecompactForwardOrbit_iff_isBounded
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : ContMDiffSection 𝓘(ℝ, E) E ∞ (TangentSpace 𝓘(ℝ, E) : E → Type _)}
    (γ : IntegralCurveSpace X) :
    HasPrecompactForwardOrbit γ ↔ Bornology.IsBounded (forwardOrbit γ) := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  exact ⟨fun h ↦ h.isBounded.subset subset_closure, Bornology.IsBounded.isCompact_closure⟩

/-- For `(ℝ, -x)`, the trajectory starting at `x₀ = 1` has forward orbit `(0, 1] ⊆ [0, 1]`, hence
has compact closure in `ℝ`. -/
theorem hasPrecompactForwardOrbitPoint_decayLinearVectorField_one :
    HasPrecompactForwardOrbitPoint decayLinearVectorField
      isCompleteVectorField_decayLinearVectorField 1 := by
  rw [hasPrecompactForwardOrbitPoint_def, hasPrecompactForwardOrbit_iff_isBounded]
  refine (Metric.isBounded_Icc (0 : ℝ) 1).subset ?_
  rintro x ⟨t, ht, rfl⟩
  rw [solutionMap_decayLinearVectorField_apply, one_mul]
  exact ⟨(Real.exp_pos (-t)).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mem_Ici.mp ht))⟩

/-- For `(ℝ, -x)`, the point `x₀ = 1` is bounded in the sense of total boundedness of its forward
orbit. -/
theorem isBoundedPoint_decayLinearVectorField_one :
    IsBoundedPoint decayLinearVectorField isCompleteVectorField_decayLinearVectorField 1 :=
  (isBoundedPoint_iff_hasPrecompactForwardOrbitPoint _ _ _).mpr
    hasPrecompactForwardOrbitPoint_decayLinearVectorField_one

/-- For `(ℝ, -x)` at `x₀ = 1`, the forward orbit on `[0, ∞)` is bounded, whereas the full
trajectory over `ℝ` is unbounded as `t → -∞`. -/
theorem not_isBounded_range_decayLinearVectorField_one :
    ¬ Bornology.IsBounded
      (Set.range
        (solutionMap decayLinearVectorField isCompleteVectorField_decayLinearVectorField 1)) := by
  intro hb
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hb
  have hmem :
      solutionMap decayLinearVectorField isCompleteVectorField_decayLinearVectorField 1
        (-(|r| + 1)) ∈
      Set.range
        (solutionMap decayLinearVectorField isCompleteVectorField_decayLinearVectorField 1) :=
    ⟨-(|r| + 1), rfl⟩
  have hdist : dist (1 * Real.exp (-(-(|r| + 1)))) 0 ≤ r := by
    simpa only [Metric.mem_closedBall, solutionMap_decayLinearVectorField_apply] using hr hmem
  rw [one_mul, neg_neg, Real.dist_eq, sub_zero, abs_of_pos (Real.exp_pos _)] at hdist
  have hexp : |r| + 2 ≤ Real.exp (|r| + 1) := by linarith [Real.add_one_le_exp (|r| + 1)]
  linarith [le_abs_self r]

end Boundedness

/-! ### Positive continuous and smooth moduli of continuity -/

section ContinuousDelta

private lemma convex_delta_aux {M N : Type*} [MetricSpace M] [MetricSpace N]
    {f : M → N} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    (∀ y : M, Convex ℝ
      {r : ℝ | 0 < r ∧ ∀ x' : M, dist y x' < r → dist (f y) (f x') < ε}) ∧
    (∀ x : M, ∃ c : ℝ, ∀ᶠ y in 𝓝 x,
      c ∈ {r : ℝ | 0 < r ∧ ∀ x' : M, dist y x' < r → dist (f y) (f x') < ε}) := by
  refine ⟨fun y r₁ hr₁ r₂ hr₂ a b ha hb hab ↦ ?_, fun x ↦ ?_⟩
  · have hcomb_pos : 0 < a * r₁ + b * r₂ := by
      rcases eq_or_lt_of_le ha with rfl | ha'
      · simp only [zero_add] at hab
        simpa [hab] using hr₂.1
      · exact add_pos_of_pos_of_nonneg (mul_pos ha' hr₁.1) (mul_nonneg hb hr₂.1.le)
    refine ⟨hcomb_pos, fun x' hx' ↦ ?_⟩
    have hle : a * r₁ + b * r₂ ≤ max r₁ r₂ := by
      have := add_le_add (mul_le_mul_of_nonneg_left (le_max_left r₁ r₂) ha)
        (mul_le_mul_of_nonneg_left (le_max_right r₁ r₂) hb)
      rwa [← add_mul, hab, one_mul] at this
    rcases lt_max_iff.mp (hx'.trans_le hle) with h1 | h2
    · exact hr₁.2 x' h1
    · exact hr₂.2 x' h2
  · obtain ⟨η, hη, hball⟩ := Metric.continuousAt_iff.mp hf.continuousAt (ε / 2) (half_pos hε)
    refine ⟨η / 2, Filter.eventually_of_mem (Metric.ball_mem_nhds x (half_pos hη)) fun y hy ↦ ?_⟩
    have hyx : dist y x < η := (Metric.mem_ball.mp hy).trans (half_lt_self hη)
    refine ⟨half_pos hη, fun x' hx' ↦ ?_⟩
    have hx'x : dist x' x < η := by
      have := (dist_triangle x' y x).trans_lt
        (add_lt_add (by rwa [dist_comm]) (Metric.mem_ball.mp hy))
      rwa [add_halves] at this
    have := (dist_triangle (f y) (f x) (f x')).trans_lt
      (add_lt_add (hball hyx) (by rw [dist_comm]; exact hball hx'x))
    rwa [add_halves] at this

/-- For any continuous map `f : M → N` between metric spaces and any `ε > 0`, there exists a
strictly positive continuous function `δ : C(M, ℝ)` such that `dist x x' < δ x` implies
`dist (f x) (f x') < ε`. -/
theorem exists_continuous_pos_delta {M N : Type*} [MetricSpace M] [MetricSpace N]
    {f : M → N} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : C(M, ℝ), (∀ x : M, 0 < δ x) ∧ ∀ x x' : M, dist x x' < δ x → dist (f x) (f x') < ε := by
  have h := convex_delta_aux hf hε
  obtain ⟨δ, hδ⟩ := exists_continuous_forall_mem_convex_of_local_const h.1 h.2
  exact ⟨δ, fun x ↦ (hδ x).1, fun x x' hx ↦ (hδ x).2 x' hx⟩

/-- Smooth partition-of-unity version of `exists_continuous_pos_delta` on a finite-dimensional
second-countable smooth manifold `M`. -/
theorem exists_contMDiff_pos_delta
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [SecondCountableTopology M]
    {N : Type*} [MetricSpace N] {f : M → N} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯,
      (∀ x : M, 0 < δ x) ∧ ∀ x x' : M, dist x x' < δ x → dist (f x) (f x') < ε := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have : SigmaCompactSpace M := inferInstance
  have h := convex_delta_aux hf hε
  obtain ⟨δ, hδ⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const I (n := (⊤ : ℕ∞)) h.1 h.2
  exact ⟨δ, fun x ↦ (hδ x).1, fun x x' hx ↦ (hδ x).2 x' hx⟩

private lemma exists_pos_delta_fn {M N : Type*} (dM : MetricSpace M) (dN : MetricSpace N)
    {f : M → N}
    (hf : @Continuous M N dM.toUniformSpace.toTopologicalSpace
      dN.toUniformSpace.toTopologicalSpace f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : M → ℝ, @Continuous M ℝ dM.toUniformSpace.toTopologicalSpace _ δ ∧
      (∀ x : M, 0 < δ x) ∧
      ∀ x x' : M, @dist M dM.toDist x x' < δ x → @dist N dN.toDist (f x) (f x') < ε := by
  obtain ⟨δ, hδpos, hδ⟩ := @exists_continuous_pos_delta M N dM dN f hf ε hε
  exact ⟨δ, δ.continuous, hδpos, hδ⟩

end ContinuousDelta

/-! ### Metric-independence of the local topology at precompact forward orbits -/

section WellDefinedTopology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [tM : TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M]

/-- At an integral curve `γ` with precompact forward orbit closure, every `dM`-open ball around
`γ` contains a `dM'`-open ball around `γ`, for any two metrics `dM, dM'` inducing the manifold
topology `tM`. -/
theorem exists_integralCurveEMetric_ball_subset_of_hasPrecompactForwardOrbit
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (dM dM' : MetricSpace M)
    (hdM : dM.toUniformSpace.toTopologicalSpace = tM)
    (hdM' : dM'.toUniformSpace.toTopologicalSpace = tM)
    {γ : IntegralCurveSpace X} (hγ : HasPrecompactForwardOrbit γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ε' > (0 : ℝ),
      {η : IntegralCurveSpace X |
        @edist _ (integralCurveEMetric X dM').toEDist γ η < ENNReal.ofReal ε'} ⊆
      {η : IntegralCurveSpace X |
        @edist _ (integralCurveEMetric X dM).toEDist γ η < ENNReal.ofReal ε} := by
  have hid : @Continuous M M dM'.toUniformSpace.toTopologicalSpace
      dM.toUniformSpace.toTopologicalSpace id := by
    rw [hdM, hdM']
    exact @continuous_id M tM
  obtain ⟨δ, hδcont, hδpos, hδ⟩ := exists_pos_delta_fn dM' dM hid (half_pos hε)
  have hδ_cont : @Continuous M ℝ tM _ δ := hdM' ▸ hδcont
  obtain ⟨x_star, _, hx_min⟩ :=
    hγ.exists_isMinOn (forwardOrbitClosure_nonempty γ) hδ_cont.continuousOn
  refine ⟨δ x_star, hδpos x_star, fun η hη ↦ ?_⟩
  have hle : @forwardSupEDist M dM.toPseudoEMetricSpace γ η ≤ ENNReal.ofReal (ε / 2) := by
    rw [@forwardSupEDist_le_iff M dM.toPseudoEMetricSpace]
    intro t ht
    have ht' : @edist M dM'.toEDist (γ t) (η t) < ENNReal.ofReal (δ x_star) :=
      (@edist_le_forwardSupEDist_of_nonneg M dM'.toPseudoEMetricSpace γ η t ht).trans_lt hη
    have hdist' : @dist M dM'.toDist (γ t) (η t) < δ x_star := by
      rw [@edist_dist M dM'.toPseudoMetricSpace,
        ENNReal.ofReal_lt_ofReal_iff (hδpos x_star)] at ht'
      exact ht'
    have hmem_cl : γ t ∈ forwardOrbitClosure γ :=
      (@subset_closure M tM (forwardOrbit γ)) ⟨t, ht, rfl⟩
    have hdist_lt : @dist M dM.toDist (γ t) (η t) < ε / 2 :=
      hδ (γ t) (η t) (hdist'.trans_le (hx_min hmem_cl))
    rw [@edist_dist M dM.toPseudoMetricSpace]
    exact ENNReal.ofReal_le_ofReal hdist_lt.le
  exact hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self hε))

/-- Bidirectional local-base equivalence for `integralCurveEMetric X dM` and
`integralCurveEMetric X dM'` at any curve `γ` with precompact forward orbit. -/
theorem integralCurveEMetric_localBase_equiv_of_hasPrecompactForwardOrbit
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) (dM dM' : MetricSpace M)
    (hdM : dM.toUniformSpace.toTopologicalSpace = tM)
    (hdM' : dM'.toUniformSpace.toTopologicalSpace = tM)
    {γ : IntegralCurveSpace X} (hγ : HasPrecompactForwardOrbit γ) :
    (∀ ε > (0 : ℝ), ∃ ε' > (0 : ℝ),
      {η | @edist _ (integralCurveEMetric X dM').toEDist γ η < ENNReal.ofReal ε'} ⊆
      {η | @edist _ (integralCurveEMetric X dM).toEDist γ η < ENNReal.ofReal ε}) ∧
    (∀ ε' > (0 : ℝ), ∃ ε > (0 : ℝ),
      {η | @edist _ (integralCurveEMetric X dM).toEDist γ η < ENNReal.ofReal ε} ⊆
      {η | @edist _ (integralCurveEMetric X dM').toEDist γ η < ENNReal.ofReal ε'}) :=
  ⟨fun _ hε ↦ exists_integralCurveEMetric_ball_subset_of_hasPrecompactForwardOrbit
      X dM dM' hdM hdM' hγ hε,
   fun _ hε' ↦ exists_integralCurveEMetric_ball_subset_of_hasPrecompactForwardOrbit
      X dM' dM hdM' hdM hγ hε'⟩

/-- Two compatible metrics `dM, dM'` on `M` induce identical neighborhood filters at any integral
curve `γ ∈ 𝓜_X` with precompact forward orbit closure. -/
theorem nhds_integralCurveEMetric_eq_of_hasPrecompactForwardOrbit
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) (dM dM' : MetricSpace M)
    (hdM : dM.toUniformSpace.toTopologicalSpace = tM)
    (hdM' : dM'.toUniformSpace.toTopologicalSpace = tM)
    {γ : IntegralCurveSpace X} (hγ : HasPrecompactForwardOrbit γ) :
    @nhds (IntegralCurveSpace X) (integralCurveEMetric X dM).toUniformSpace.toTopologicalSpace γ =
      @nhds (IntegralCurveSpace X)
        (integralCurveEMetric X dM').toUniformSpace.toTopologicalSpace γ := by
  ext U
  rw [(nhds_hasBasis_integralCurveEMetric X dM γ).mem_iff,
    (nhds_hasBasis_integralCurveEMetric X dM' γ).mem_iff]
  refine ⟨fun ⟨ε, hε, hs⟩ ↦ ?_, fun ⟨ε', hε', hs⟩ ↦ ?_⟩
  · obtain ⟨ε', hε', hb⟩ :=
      exists_integralCurveEMetric_ball_subset_of_hasPrecompactForwardOrbit X dM dM' hdM hdM' hγ hε
    exact ⟨ε', hε', hb.trans hs⟩
  · obtain ⟨ε, hε, hb⟩ :=
      exists_integralCurveEMetric_ball_subset_of_hasPrecompactForwardOrbit X dM' dM hdM' hdM hγ hε'
    exact ⟨ε, hε, hb.trans hs⟩

/-- Assuming `dM` is complete and `γ` is forward totally bounded with respect to `dM`, every
`dM`-open ball around `γ` contains a `dM'`-open ball around `γ` and conversely, for any compatible
metric `dM'` (even if `dM'` is not complete). -/
theorem integralCurveEMetric_localBase_equiv_of_isBoundedCurveWRT
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) (dM dM' : MetricSpace M)
    (hdM : dM.toUniformSpace.toTopologicalSpace = tM)
    (hdM' : dM'.toUniformSpace.toTopologicalSpace = tM) (hc : @CompleteSpace M dM.toUniformSpace)
    {γ : IntegralCurveSpace X} (hγ : IsBoundedCurveWRT dM γ) :
    (∀ ε > (0 : ℝ), ∃ ε' > (0 : ℝ),
      {η | @edist _ (integralCurveEMetric X dM').toEDist γ η < ENNReal.ofReal ε'} ⊆
      {η | @edist _ (integralCurveEMetric X dM).toEDist γ η < ENNReal.ofReal ε}) ∧
    (∀ ε' > (0 : ℝ), ∃ ε > (0 : ℝ),
      {η | @edist _ (integralCurveEMetric X dM).toEDist γ η < ENNReal.ofReal ε} ⊆
      {η | @edist _ (integralCurveEMetric X dM').toEDist γ η < ENNReal.ofReal ε'}) :=
  integralCurveEMetric_localBase_equiv_of_hasPrecompactForwardOrbit X dM dM' hdM hdM'
    (hγ.hasPrecompactForwardOrbit hdM hc)

/-- Assuming `dM` is complete and `γ` is forward totally bounded with respect to `dM`, any metric
`dM'` inducing the same manifold topology `tM` yields the same neighborhood filter at `γ` in
`𝓜_X`. -/
theorem nhds_integralCurveEMetric_eq_of_isBoundedCurveWRT
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) (dM dM' : MetricSpace M)
    (hdM : dM.toUniformSpace.toTopologicalSpace = tM)
    (hdM' : dM'.toUniformSpace.toTopologicalSpace = tM) (hc : @CompleteSpace M dM.toUniformSpace)
    {γ : IntegralCurveSpace X} (hγ : IsBoundedCurveWRT dM γ) :
    @nhds (IntegralCurveSpace X) (integralCurveEMetric X dM).toUniformSpace.toTopologicalSpace γ =
      @nhds (IntegralCurveSpace X)
        (integralCurveEMetric X dM').toUniformSpace.toTopologicalSpace γ :=
  nhds_integralCurveEMetric_eq_of_hasPrecompactForwardOrbit X dM dM' hdM hdM'
    (hγ.hasPrecompactForwardOrbit hdM hc)

/-- Stability of a point `x₀` with precompact forward orbit is independent of the choice of
compatible metrizing metric on `M`. -/
theorem isStablePointWRT_iff_of_hasPrecompactForwardOrbitPoint [CompleteSpace E]
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (hX : TauCeti.IsCompleteVectorField X) (dM dM' : MetricSpace M)
    (hdM : dM.toUniformSpace.toTopologicalSpace = tM)
    (hdM' : dM'.toUniformSpace.toTopologicalSpace = tM)
    {x₀ : M} (hγ : HasPrecompactForwardOrbitPoint X hX x₀) :
    IsStablePointWRT dM X hX x₀ ↔ IsStablePointWRT dM' X hX x₀ := by
  simp only [IsStablePointWRT, ContinuousAt,
    nhds_integralCurveEMetric_eq_of_hasPrecompactForwardOrbit X dM dM' hdM hdM' hγ]

/-- Stability of a point `x₀` that is forward totally bounded with respect to a complete compatible
metric `dM` coincides with stability with respect to any compatible metric `dM'`. -/
theorem isStablePointWRT_iff_of_isBoundedPointWRT [CompleteSpace E]
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (hX : TauCeti.IsCompleteVectorField X) (dM dM' : MetricSpace M)
    (hdM : dM.toUniformSpace.toTopologicalSpace = tM)
    (hdM' : dM'.toUniformSpace.toTopologicalSpace = tM) (hc : @CompleteSpace M dM.toUniformSpace)
    {x₀ : M} (hγ : IsBoundedPointWRT dM X hX x₀) :
    IsStablePointWRT dM X hX x₀ ↔ IsStablePointWRT dM' X hX x₀ :=
  isStablePointWRT_iff_of_hasPrecompactForwardOrbitPoint X hX dM dM' hdM hdM'
    (hγ.hasPrecompactForwardOrbit hdM hc)

end WellDefinedTopology

end Papers.arxiv_2304_07834
