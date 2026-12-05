module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Schmidt, "Open Maps Preserve
   Stability", arXiv:2304.07834, https://arxiv.org/abs/2304.07834v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_07834.LyapunovStability

/-!
# Open Maps Preserve Stability

This module formalizes equilibrium preservation, continuity of trajectory pushforward at bounded and
precompact points, the open-map continuity transfer diagram, preservation of stability under open
maps of complete dynamical systems, and the smooth non-degenerate witness $x \mapsto x^3$ from
$(\mathbb{R}, -x)$ to $(\mathbb{R}, -3y)$ in Lean with standard axioms, corresponding to Section 4
of James Schmidt, "Open Maps Preserve Stability" (`arXiv:2304.07834`).

## Main declarations

* `Papers.arxiv_2304_07834.IsSystemMap.isEquilibriumPoint`,
  `Papers.arxiv_2304_07834.CompleteDynamicalSystem.Hom.isEquilibriumPoint`,
  `Papers.arxiv_2304_07834.IsSystemMap.map_solutionMap_eq_const_of_isEquilibriumPoint`,
  `Papers.arxiv_2304_07834.IsSystemMap.solutionMap_eq_of_isEquilibriumPoint`,
  `Papers.arxiv_2304_07834.IsSystemMap.isEquilibriumPoint_of_trajectory`: differential and
  trajectory proofs that maps of dynamical systems preserve equilibrium points.
* `Papers.arxiv_2304_07834.continuousAt_integralCurveSpaceMap_of_hasPrecompactForwardOrbit`,
  `Papers.arxiv_2304_07834.continuousAt_integralCurveSpaceMap_of_isBoundedCurve`,
  `Papers.arxiv_2304_07834.continuousAt_integralCurveSpaceMap_of_hasPrecompactForwardOrbitWRT`,
  `Papers.arxiv_2304_07834.continuousAt_integralCurveSpaceMap_of_isBoundedCurveWRT`: continuity
  of the trajectory pushforward $f_* : \mathscr{M}_X \to \mathscr{M}_Y$ at points with precompact
  or totally bounded forward orbits.
* `Papers.arxiv_2304_07834.continuousAt_comp_of_isOpenMap`: topological continuity transfer
  along a commutative square $g \circ f = h \circ k$ when $f$ is an open map.
* `Papers.arxiv_2304_07834.isStablePoint_map_of_hasPrecompactForwardOrbitPoint`,
  `Papers.arxiv_2304_07834.isStablePoint_map_of_openAt`,
  `Papers.arxiv_2304_07834.isStablePoint_map_of_openAt_of_isBoundedPoint`,
  `Papers.arxiv_2304_07834.isStablePoint_map_of_isBoundedPoint`,
  `Papers.arxiv_2304_07834.isLyapunovStable_map`,
  `Papers.arxiv_2304_07834.isStablePointWRT_map_of_hasPrecompactForwardOrbitPoint`,
  `Papers.arxiv_2304_07834.isStablePointWRT_map_of_isBoundedPointWRT`,
  `Papers.arxiv_2304_07834.CompleteDynamicalSystem.Hom.isStablePoint_of_isBoundedPoint`,
  `Papers.arxiv_2304_07834.isStableSystem_map_of_surjective_of_forall_isBoundedPoint`, and
  `CompleteDynamicalSystem.Hom.isStablePoint_of_hasPrecompactForwardOrbitPoint`: open maps of
  dynamical systems preserve stability of points with precompact or bounded forward orbits,
  Lyapunov stability of equilibria, and global system stability.
* `Papers.arxiv_2304_07834.cubicLinearDecayVectorField`,
  `Papers.arxiv_2304_07834.isSystemMap_cube_decayLinear_cubicLinearDecay`,
  `Papers.arxiv_2304_07834.isOpenMap_cube`,
  `Papers.arxiv_2304_07834.isStablePoint_cubicLinearDecayVectorField_one`,
  `Papers.arxiv_2304_07834.isLyapunovStable_cubicLinearDecayVectorField_zero`,
  `Papers.arxiv_2304_07834.isBoundedPoint_decayLinearVectorField`,
  `Papers.arxiv_2304_07834.isStableSystem_cubicLinearDecayVectorField`,
  `Papers.arxiv_2304_07834.decayLinearCompleteSystem`,
  `Papers.arxiv_2304_07834.cubicLinearDecayCompleteSystem`,
  `Papers.arxiv_2304_07834.cubeCompleteSystemHom`,
  `Papers.arxiv_2304_07834.isStablePointWRT_cubeCompleteSystemHom_one`: smooth open system
  map $x \mapsto x^3$ pushing point stability, Lyapunov stability at $0$, global system
  stability, and `CompleteDynamicalSystem` morphism stability from $(\mathbb{R}, -x)$ to
  $(\mathbb{R}, -3y)$.

## Source correspondence

* Section 4, opening paragraph (`OpenMaps.tex:214`): `IsSystemMap.isEquilibriumPoint`,
  `CompleteDynamicalSystem.Hom.isEquilibriumPoint`,
  `IsSystemMap.map_solutionMap_eq_const_of_isEquilibriumPoint`,
  `IsSystemMap.solutionMap_eq_of_isEquilibriumPoint`,
  `IsSystemMap.isEquilibriumPoint_of_trajectory`.
* `\label{lemma:pushForwardContinuousAtBounded}` (`OpenMaps.tex:223-225`, proof `251-252`):
  `continuousAt_integralCurveSpaceMap_of_hasPrecompactForwardOrbit`,
  `continuousAt_integralCurveSpaceMap_of_isBoundedCurve`,
  `continuousAt_integralCurveSpaceMap_of_hasPrecompactForwardOrbitWRT`,
  `continuousAt_integralCurveSpaceMap_of_isBoundedCurveWRT`.
* `\label{prop:pushStableToStable}`, `\label{theorem:pushStableToStable}`
  (`OpenMaps.tex:218-220`, proof `256-260`): `continuousAt_comp_of_isOpenMap`,
  `isStablePoint_map_of_hasPrecompactForwardOrbitPoint`, `isStablePoint_map_of_openAt`,
  `isStablePoint_map_of_openAt_of_isBoundedPoint`, `isStablePoint_map_of_isBoundedPoint`,
  `isLyapunovStable_map`, `isStablePointWRT_map_of_hasPrecompactForwardOrbitPoint`,
  `isStablePointWRT_map_of_isBoundedPointWRT`,
  `CompleteDynamicalSystem.Hom.isStablePoint_of_isBoundedPoint`,
  `isStableSystem_map_of_surjective_of_forall_isBoundedPoint`, and
  `CompleteDynamicalSystem.Hom.isStablePoint_of_hasPrecompactForwardOrbitPoint`.

## Formalization Notes

* In the proof of `\label{lemma:pushForwardContinuousAtBounded}` (`OpenMaps.tex:251`), the text
  writes $x_* := \lim_{t \to \infty} \varphi(t) \in \mathcal{L}_\varphi$, although a trajectory with
  compact forward orbit closure $\mathcal{L}_\varphi$ need not converge as $t \to \infty$ (for
  example, periodic orbits). Compactness of $\mathcal{L}_\varphi$ alone ensures that the positive
  continuous modulus $\delta_\varepsilon$ attains a positive minimum $\hat{\delta}$ on
  $\mathcal{L}_\varphi$.
* As in `\label{remark:total-bounded}`, total boundedness of the forward orbit in $(M, d_M)$
  (`IsBoundedCurve` / `IsBoundedPoint`) implies compactness of $\mathcal{L}_\varphi$ when
  $(M, d_M)$ is complete; both the unconditional precompact-orbit formulations and the
  complete-metric bounded-orbit formulations are provided below.
-/

public section

open Bundle Function Set TopologicalSpace
open scoped CategoryTheory ContDiff Manifold Topology ENNReal NNReal

namespace Papers.arxiv_2304_07834

/-! ### Preservation of equilibrium points -/

section EquilibriumPreservation

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
  {X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)}
  {Y : ContMDiffSection J E' ∞ (TangentSpace J : N → Type _)}

/-- A map of dynamical systems sends equilibrium points of `(M, X)` to equilibrium points of
`(N, Y)`, via `Y (f x_e) = Tf (X x_e) = Tf 0 = 0`. -/
theorem IsSystemMap.isEquilibriumPoint {f : M → N} (hf : IsSystemMap I J f X Y) {x_e : M}
    (hx : IsEquilibriumPoint X x_e) : IsEquilibriumPoint Y (f x_e) :=
  hf.areRelatedVectorFields.isEquilibriumPoint hx

/-- A morphism in the category `DynamicalSystem` sends equilibrium points to equilibrium
points. -/
theorem DynamicalSystem.Hom.isEquilibriumPoint {S T : DynamicalSystem.{u}} (f : S ⟶ T)
    {x_e : S.Carrier} (hx : IsEquilibriumPoint S.vectorField x_e) :
    IsEquilibriumPoint T.vectorField (f x_e) :=
  f.isSystemMap.isEquilibriumPoint hx

/-- A morphism in the category `DySys` of complete dynamical systems sends equilibrium points to
equilibrium points. -/
theorem CompleteDynamicalSystem.Hom.isEquilibriumPoint {S T : CompleteDynamicalSystem.{u}}
    (f : S ⟶ T) {x_e : S.Carrier} (hx : IsEquilibriumPoint S.vectorField x_e) :
    IsEquilibriumPoint T.vectorField (f x_e) :=
  f.isSystemMap.isEquilibriumPoint hx

section TrajectoryProof

variable [CompleteSpace E] [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M]
  [IsManifold J ∞ N]

/-- Pushing forward the trajectory starting at an equilibrium point `x_e` along a system map `f`
produces the constant trajectory at `f x_e`. -/
theorem IsSystemMap.map_solutionMap_eq_const_of_isEquilibriumPoint
    (hX : TauCeti.IsCompleteVectorField X) {f : M → N} (hf : IsSystemMap I J f X Y) {x_e : M}
    (hx : IsEquilibriumPoint X x_e) (t : ℝ) :
    (solutionMap X hX x_e).map hf t = f x_e := by
  rw [IntegralCurveSpace.map_apply,
    (isEquilibriumPoint_iff_forall_solutionMap_eq X hX x_e).mp hx t]

/-- The trajectory of `(N, Y)` starting at the image `f x_e` of an equilibrium point `x_e` under
a system map `f` is constant at `f x_e` for all `t : ℝ`. -/
theorem IsSystemMap.solutionMap_eq_of_isEquilibriumPoint
    [CompleteSpace E'] [BoundarylessManifold J N] [T2Space N]
    (hX : TauCeti.IsCompleteVectorField X) (hY : TauCeti.IsCompleteVectorField Y)
    {f : M → N} (hf : IsSystemMap I J f X Y) {x_e : M}
    (hx : IsEquilibriumPoint X x_e) (t : ℝ) :
    solutionMap Y hY (f x_e) t = f x_e := by
  rw [← hf.map_solutionMap hX hY x_e]
  exact hf.map_solutionMap_eq_const_of_isEquilibriumPoint hX hx t

/-- Trajectory proof that a map of dynamical systems preserves equilibrium points: the
pushed-forward trajectory `(solutionMap X hX x_e).map hf` is a global integral curve of `Y` equal
to the constant curve at `f x_e`, hence `Y (f x_e) = 0`. -/
theorem IsSystemMap.isEquilibriumPoint_of_trajectory
    (hX : TauCeti.IsCompleteVectorField X) {f : M → N} (hf : IsSystemMap I J f X Y) {x_e : M}
    (hx : IsEquilibriumPoint X x_e) : IsEquilibriumPoint Y (f x_e) := by
  rw [isEquilibriumPoint_iff_isMIntegralCurve_const]
  have hcurve : IsMIntegralCurve ((solutionMap X hX x_e).map hf) Y :=
    ((solutionMap X hX x_e).map hf).isMIntegralCurve
  have heq : ((solutionMap X hX x_e).map hf : ℝ → N) = fun _ : ℝ ↦ f x_e :=
    funext (hf.map_solutionMap_eq_const_of_isEquilibriumPoint hX hx)
  rwa [heq] at hcurve

end TrajectoryProof

end EquilibriumPreservation

/-! ### Continuity of pushforward at precompact and bounded trajectories -/

section PushforwardContinuity

private lemma nhds_hasBasis_integralCurveEMetric_openMaps
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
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

section MultiMetricPushforward

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [tM : TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [tN : TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N] [BoundarylessManifold J N] [T2Space N]
  {X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)}
  {Y : ContMDiffSection J E' ∞ (TangentSpace J : N → Type _)}

/-- Multi-metric formulation of pushforward continuity: if `dM` and `dN` induce the manifold
topologies `tM` and `tN`, then `IntegralCurveSpace.map hf` is continuous at every curve `γ` whose
forward orbit closure `forwardOrbitClosure γ` is compact. -/
theorem continuousAt_integralCurveSpaceMap_of_hasPrecompactForwardOrbitWRT
    (dM : MetricSpace M) (dN : MetricSpace N)
    (hdM : dM.toUniformSpace.toTopologicalSpace = tM)
    (hdN : dN.toUniformSpace.toTopologicalSpace = tN)
    {f : M → N} (hf : IsSystemMap I J f X Y)
    {γ : IntegralCurveSpace X} (hγ : HasPrecompactForwardOrbit γ) :
    @ContinuousAt (IntegralCurveSpace X) (IntegralCurveSpace Y)
      (integralCurveEMetric X dM).toUniformSpace.toTopologicalSpace
      (integralCurveEMetric Y dN).toUniformSpace.toTopologicalSpace
      (IntegralCurveSpace.map hf) γ := by
  change Filter.Tendsto (IntegralCurveSpace.map hf)
    (@nhds (IntegralCurveSpace X) (integralCurveEMetric X dM).toUniformSpace.toTopologicalSpace γ)
    (@nhds (IntegralCurveSpace Y)
      (integralCurveEMetric Y dN).toUniformSpace.toTopologicalSpace (γ.map hf))
  rw [(nhds_hasBasis_integralCurveEMetric_openMaps X dM γ).tendsto_iff
    (nhds_hasBasis_integralCurveEMetric_openMaps Y dN (γ.map hf))]
  intro ε hε
  have hf_cont : @Continuous M N dM.toUniformSpace.toTopologicalSpace
      dN.toUniformSpace.toTopologicalSpace f :=
    hdM.symm ▸ hdN.symm ▸ hf.continuous
  obtain ⟨δ, hδpos, hδ⟩ :=
    @exists_continuous_pos_delta M N dM dN f hf_cont (ε / 2) (half_pos hε)
  have hδ_cont : @Continuous M ℝ tM _ (δ : M → ℝ) :=
    hdM ▸ @ContinuousMap.continuous M ℝ dM.toUniformSpace.toTopologicalSpace _ δ
  obtain ⟨x_star, _, hx_min⟩ :=
    hγ.exists_isMinOn (forwardOrbitClosure_nonempty γ)
      (@Continuous.continuousOn M ℝ tM _ (δ : M → ℝ) (forwardOrbitClosure γ) hδ_cont)
  refine ⟨δ x_star, hδpos x_star, fun η hη ↦ ?_⟩
  have hle : @forwardSupEDist N dN.toPseudoEMetricSpace (γ.map hf) (η.map hf) ≤
      ENNReal.ofReal (ε / 2) := by
    rw [@forwardSupEDist_le_iff N dN.toPseudoEMetricSpace]
    intro t ht
    have ht' : @edist M dM.toEDist (γ t) (η t) < ENNReal.ofReal (δ x_star) :=
      (@edist_le_forwardSupEDist_of_nonneg M dM.toPseudoEMetricSpace γ η t ht).trans_lt hη
    have hdist' : @dist M dM.toDist (γ t) (η t) < δ x_star := by
      rw [@edist_dist M dM.toPseudoMetricSpace,
        ENNReal.ofReal_lt_ofReal_iff (hδpos x_star)] at ht'
      exact ht'
    have hmem_cl : γ t ∈ forwardOrbitClosure γ :=
      (@subset_closure M tM (forwardOrbit γ)) ⟨t, ht, rfl⟩
    have hdist_lt : @dist N dN.toDist (f (γ t)) (f (η t)) < ε / 2 :=
      hδ (γ t) (η t) (hdist'.trans_le (hx_min hmem_cl))
    change @edist N dN.toEDist (f (γ t)) (f (η t)) ≤ ENNReal.ofReal (ε / 2)
    rw [@edist_dist N dN.toPseudoMetricSpace]
    exact ENNReal.ofReal_le_ofReal hdist_lt.le
  exact hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self hε))

/-- Multi-metric bounded-orbit corollary: assuming `(M, dM)` is complete,
`IntegralCurveSpace.map hf` is continuous at every curve `γ` whose forward orbit is
`dM`-totally bounded. -/
theorem continuousAt_integralCurveSpaceMap_of_isBoundedCurveWRT
    (dM : MetricSpace M) (dN : MetricSpace N)
    (hdM : dM.toUniformSpace.toTopologicalSpace = tM)
    (hdN : dN.toUniformSpace.toTopologicalSpace = tN)
    (hc : @CompleteSpace M dM.toUniformSpace)
    {f : M → N} (hf : IsSystemMap I J f X Y)
    {γ : IntegralCurveSpace X} (hγ : IsBoundedCurveWRT dM γ) :
    @ContinuousAt (IntegralCurveSpace X) (IntegralCurveSpace Y)
      (integralCurveEMetric X dM).toUniformSpace.toTopologicalSpace
      (integralCurveEMetric Y dN).toUniformSpace.toTopologicalSpace
      (IntegralCurveSpace.map hf) γ :=
  continuousAt_integralCurveSpaceMap_of_hasPrecompactForwardOrbitWRT dM dN hdM hdN hf
    (hγ.hasPrecompactForwardOrbit hdM hc)

end MultiMetricPushforward

section MetricManifoldPushforward

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [mM : MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [mN : MetricSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N] [BoundarylessManifold J N]
  {X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)}
  {Y : ContMDiffSection J E' ∞ (TangentSpace J : N → Type _)}

/-- For a map of dynamical systems `hf : IsSystemMap I J f X Y` between metric manifolds, the
pushforward `IntegralCurveSpace.map hf : 𝓜_X → 𝓜_Y` is continuous at every trajectory `γ` with
compact forward orbit closure. -/
theorem continuousAt_integralCurveSpaceMap_of_hasPrecompactForwardOrbit
    {f : M → N} (hf : IsSystemMap I J f X Y)
    {γ : IntegralCurveSpace X} (hγ : HasPrecompactForwardOrbit γ) :
    ContinuousAt (IntegralCurveSpace.map hf) γ :=
  continuousAt_integralCurveSpaceMap_of_hasPrecompactForwardOrbitWRT mM mN rfl rfl hf hγ

/-- For a map of dynamical systems `hf : IsSystemMap I J f X Y` from a complete metric manifold `M`,
the pushforward `IntegralCurveSpace.map hf : 𝓜_X → 𝓜_Y` is continuous at every forward-bounded
trajectory `γ`. -/
theorem continuousAt_integralCurveSpaceMap_of_isBoundedCurve [CompleteSpace M]
    {f : M → N} (hf : IsSystemMap I J f X Y)
    {γ : IntegralCurveSpace X} (hγ : IsBoundedCurve γ) :
    ContinuousAt (IntegralCurveSpace.map hf) γ :=
  continuousAt_integralCurveSpaceMap_of_hasPrecompactForwardOrbit hf
    ((isBoundedCurve_iff_hasPrecompactForwardOrbit γ).mp hγ)

end MetricManifoldPushforward

end PushforwardContinuity

/-! ### Open map continuity transfer diagram -/

section OpenMapContinuityTransfer

/-- Continuity transfer along a commutative square `g ∘ f = h ∘ k` when `f` maps neighborhoods
of `x₀` to neighborhoods of `f x₀` (openness at `x₀`), `k` is continuous at `x₀`, and `h` is
continuous at `k x₀`. -/
theorem continuousAt_comp_of_nhds_image_mem
    {M N P Q : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [TopologicalSpace P] [TopologicalSpace Q]
    {f : M → N} {g : N → Q} {h : P → Q} {k : M → P} {x₀ : M}
    (hf : ∀ U ∈ 𝓝 x₀, f '' U ∈ 𝓝 (f x₀)) (hsq : g ∘ f = h ∘ k)
    (hk : ContinuousAt k x₀) (hh : ContinuousAt h (k x₀)) :
    ContinuousAt g (f x₀) := by
  rw [ContinuousAt, tendsto_nhds]
  intro U hUopen hgfx₀
  have hhkx₀ : h (k x₀) ∈ U := by
    change (h ∘ k) x₀ ∈ U
    rw [← hsq]
    exact hgfx₀
  have hmem_nhds : (h ∘ k) ⁻¹' U ∈ 𝓝 x₀ :=
    (hh.comp hk).preimage_mem_nhds (hUopen.mem_nhds hhkx₀)
  refine Filter.mem_of_superset (hf ((h ∘ k) ⁻¹' U) hmem_nhds) ?_
  rintro _ ⟨x, hx, rfl⟩
  have hmem_hk : (h ∘ k) x ∈ U := hx
  rw [← hsq] at hmem_hk
  exact hmem_hk

/-- Continuity transfer along a commutative square `g ∘ f = h ∘ k`: if `f` is an open map,
`k` is continuous at `x₀`, and `h` is continuous at `k x₀`, then `g` is continuous at `f x₀`. -/
theorem continuousAt_comp_of_isOpenMap
    {M N P Q : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [TopologicalSpace P] [TopologicalSpace Q]
    {f : M → N} {g : N → Q} {h : P → Q} {k : M → P}
    (hf : IsOpenMap f) (hsq : g ∘ f = h ∘ k) {x₀ : M}
    (hk : ContinuousAt k x₀) (hh : ContinuousAt h (k x₀)) :
    ContinuousAt g (f x₀) :=
  continuousAt_comp_of_nhds_image_mem
    (fun U hU ↦ by
      obtain ⟨V, hVU, hVopen, hx₀V⟩ := mem_nhds_iff.mp hU
      exact Filter.mem_of_superset ((hf V hVopen).mem_nhds ⟨x₀, hx₀V, rfl⟩)
        (image_mono hVU))
    hsq hk hh

end OpenMapContinuityTransfer

/-! ### Main theorems: open maps preserve stability -/

section OpenMapsPreserveStability

section MetricManifoldStability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [mM : MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [mN : MetricSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N] [BoundarylessManifold J N]
  {X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)}
  {Y : ContMDiffSection J E' ∞ (TangentSpace J : N → Type _)}

/-- Main theorem (precompact-orbit form): if `f : (M, X) → (N, Y)` is an open map of complete
dynamical systems and `x₀ : M` is stable with precompact forward orbit closure, then `f x₀` is
stable in `(N, Y)`. -/
theorem isStablePoint_map_of_hasPrecompactForwardOrbitPoint
    (hX : TauCeti.IsCompleteVectorField X) (hY : TauCeti.IsCompleteVectorField Y)
    {f : M → N} (hf : IsSystemMap I J f X Y) (hf_open : IsOpenMap f)
    {x₀ : M} (hstab : IsStablePoint X hX x₀)
    (hbdd : HasPrecompactForwardOrbitPoint X hX x₀) :
    IsStablePoint Y hY (f x₀) := by
  have hsq : solutionMap Y hY ∘ f = IntegralCurveSpace.map hf ∘ solutionMap X hX :=
    funext fun x ↦ (hf.map_solutionMap hX hY x).symm
  exact continuousAt_comp_of_isOpenMap hf_open hsq hstab
    (continuousAt_integralCurveSpaceMap_of_hasPrecompactForwardOrbit hf hbdd)

/-- Main theorem (local-openness form): if `f : (M, X) → (N, Y)` is a map of complete dynamical
systems that is open at `x₀` (`∀ U ∈ 𝓝 x₀, f '' U ∈ 𝓝 (f x₀)`), and `x₀` is stable with
precompact forward orbit closure, then `f x₀` is stable in `(N, Y)`. -/
theorem isStablePoint_map_of_openAt
    (hX : TauCeti.IsCompleteVectorField X) (hY : TauCeti.IsCompleteVectorField Y)
    {f : M → N} (hf : IsSystemMap I J f X Y) {x₀ : M}
    (hf_openAt : ∀ U ∈ 𝓝 x₀, f '' U ∈ 𝓝 (f x₀))
    (hstab : IsStablePoint X hX x₀)
    (hbdd : HasPrecompactForwardOrbitPoint X hX x₀) :
    IsStablePoint Y hY (f x₀) := by
  have hsq : solutionMap Y hY ∘ f = IntegralCurveSpace.map hf ∘ solutionMap X hX :=
    funext fun x ↦ (hf.map_solutionMap hX hY x).symm
  exact continuousAt_comp_of_nhds_image_mem hf_openAt hsq hstab
    (continuousAt_integralCurveSpaceMap_of_hasPrecompactForwardOrbit hf hbdd)

/-- Main theorem (local-openness, complete-metric bounded-orbit form): if `(M, dM)` is complete,
`f : (M, X) → (N, Y)` is a map of complete dynamical systems that is open at `x₀`, and `x₀` is
stable and bounded, then `f x₀` is stable in `(N, Y)`. -/
theorem isStablePoint_map_of_openAt_of_isBoundedPoint [CompleteSpace M]
    (hX : TauCeti.IsCompleteVectorField X) (hY : TauCeti.IsCompleteVectorField Y)
    {f : M → N} (hf : IsSystemMap I J f X Y) {x₀ : M}
    (hf_openAt : ∀ U ∈ 𝓝 x₀, f '' U ∈ 𝓝 (f x₀))
    (hstab : IsStablePoint X hX x₀)
    (hbdd : IsBoundedPoint X hX x₀) :
    IsStablePoint Y hY (f x₀) :=
  isStablePoint_map_of_openAt hX hY hf hf_openAt hstab
    ((isBoundedPoint_iff_hasPrecompactForwardOrbitPoint X hX x₀).mp hbdd)

/-- Main theorem (complete-metric bounded-orbit form): if `(M, dM)` is complete,
`f : (M, X) → (N, Y)` is an open map of complete dynamical systems, and `x₀ : M` is stable and
bounded, then `f x₀` is stable in `(N, Y)`. -/
theorem isStablePoint_map_of_isBoundedPoint [CompleteSpace M]
    (hX : TauCeti.IsCompleteVectorField X) (hY : TauCeti.IsCompleteVectorField Y)
    {f : M → N} (hf : IsSystemMap I J f X Y) (hf_open : IsOpenMap f)
    {x₀ : M} (hstab : IsStablePoint X hX x₀)
    (hbdd : IsBoundedPoint X hX x₀) :
    IsStablePoint Y hY (f x₀) :=
  isStablePoint_map_of_hasPrecompactForwardOrbitPoint hX hY hf hf_open hstab
    ((isBoundedPoint_iff_hasPrecompactForwardOrbitPoint X hX x₀).mp hbdd)

/-- An open map of complete dynamical systems preserves Lyapunov stability of equilibrium points
unconditionally, since an equilibrium trajectory is constant and hence has compact forward orbit. -/
theorem isLyapunovStable_map
    (hX : TauCeti.IsCompleteVectorField X) (hY : TauCeti.IsCompleteVectorField Y)
    {f : M → N} (hf : IsSystemMap I J f X Y) (hf_open : IsOpenMap f)
    {x_e : M} (hlyap : IsLyapunovStable X hX x_e) :
    IsLyapunovStable Y hY (f x_e) := by
  refine ⟨hf.isEquilibriumPoint hlyap.1, ?_⟩
  have hpre : HasPrecompactForwardOrbitPoint X hX x_e := by
    rw [hasPrecompactForwardOrbitPoint_def, hasPrecompactForwardOrbit_def, forwardOrbitClosure_def]
    have horb : forwardOrbit (solutionMap X hX x_e) = {x_e} := by
      ext y
      simp only [mem_forwardOrbit, mem_singleton_iff,
        (isEquilibriumPoint_iff_forall_solutionMap_eq X hX x_e).mp hlyap.1]
      exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨0, le_rfl, hy.symm⟩⟩
    rw [horb, closure_singleton]
    exact isCompact_singleton
  exact isStablePoint_map_of_hasPrecompactForwardOrbitPoint hX hY hf hf_open hlyap.2 hpre

/-- Global stability transfer: if `(M, dM)` is complete, `f : (M, X) → (N, Y)` is a surjective
open map of complete dynamical systems, and every point of `(M, X)` is stable and bounded, then
`(N, Y)` is a stable system. -/
theorem isStableSystem_map_of_surjective_of_forall_isBoundedPoint [CompleteSpace M]
    (hX : TauCeti.IsCompleteVectorField X) (hY : TauCeti.IsCompleteVectorField Y)
    {f : M → N} (hf : IsSystemMap I J f X Y) (hf_open : IsOpenMap f)
    (hf_surj : Function.Surjective f) (hstab : IsStableSystem X hX)
    (hbdd : ∀ x : M, IsBoundedPoint X hX x) :
    IsStableSystem Y hY := by
  intro y
  obtain ⟨x, rfl⟩ := hf_surj y
  exact isStablePoint_map_of_isBoundedPoint hX hY hf hf_open (hstab x) (hbdd x)

end MetricManifoldStability

section MultiMetricManifoldStability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [tM : TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [tN : TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N] [BoundarylessManifold J N] [T2Space N]
  {X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)}
  {Y : ContMDiffSection J E' ∞ (TangentSpace J : N → Type _)}

/-- Multi-metric formulation of the main theorem for precompact forward orbits: stability with
respect to `dM` pushes forward along an open system map `f` to stability with respect to `dN`. -/
theorem isStablePointWRT_map_of_hasPrecompactForwardOrbitPoint
    (dM : MetricSpace M) (dN : MetricSpace N)
    (hdM : dM.toUniformSpace.toTopologicalSpace = tM)
    (hdN : dN.toUniformSpace.toTopologicalSpace = tN)
    (hX : TauCeti.IsCompleteVectorField X) (hY : TauCeti.IsCompleteVectorField Y)
    {f : M → N} (hf : IsSystemMap I J f X Y) (hf_open : @IsOpenMap M N tM tN f)
    {x₀ : M} (hstab : IsStablePointWRT dM X hX x₀)
    (hbdd : HasPrecompactForwardOrbitPoint X hX x₀) :
    IsStablePointWRT dN Y hY (f x₀) := by
  have hsq : solutionMap Y hY ∘ f = IntegralCurveSpace.map hf ∘ solutionMap X hX :=
    funext fun x ↦ (hf.map_solutionMap hX hY x).symm
  exact @continuousAt_comp_of_isOpenMap M N (IntegralCurveSpace X) (IntegralCurveSpace Y)
    tM tN (integralCurveEMetric X dM).toUniformSpace.toTopologicalSpace
    (integralCurveEMetric Y dN).toUniformSpace.toTopologicalSpace
    f (solutionMap Y hY) (IntegralCurveSpace.map hf) (solutionMap X hX)
    hf_open hsq x₀ hstab
    (continuousAt_integralCurveSpaceMap_of_hasPrecompactForwardOrbitWRT dM dN hdM hdN hf hbdd)

/-- Multi-metric formulation of the main theorem for `dM`-totally bounded forward orbits when
`(M, dM)` is complete. -/
theorem isStablePointWRT_map_of_isBoundedPointWRT
    (dM : MetricSpace M) (dN : MetricSpace N)
    (hdM : dM.toUniformSpace.toTopologicalSpace = tM)
    (hdN : dN.toUniformSpace.toTopologicalSpace = tN)
    (hc : @CompleteSpace M dM.toUniformSpace)
    (hX : TauCeti.IsCompleteVectorField X) (hY : TauCeti.IsCompleteVectorField Y)
    {f : M → N} (hf : IsSystemMap I J f X Y) (hf_open : @IsOpenMap M N tM tN f)
    {x₀ : M} (hstab : IsStablePointWRT dM X hX x₀)
    (hbdd : IsBoundedPointWRT dM X hX x₀) :
    IsStablePointWRT dN Y hY (f x₀) :=
  isStablePointWRT_map_of_hasPrecompactForwardOrbitPoint dM dN hdM hdN hX hY hf hf_open hstab
    (hbdd.hasPrecompactForwardOrbit hdM hc)

end MultiMetricManifoldStability

section CategoricalStability

universe u

/-- Categorical `DySys` formulation of the main theorem (precompact-orbit form): an open morphism
`f : S ⟶ T` in `CompleteDynamicalSystem` sends a stable point `x₀ : S` with precompact forward
orbit closure to a stable point `f x₀ : T`. -/
theorem CompleteDynamicalSystem.Hom.isStablePoint_of_hasPrecompactForwardOrbitPoint
    {S T : CompleteDynamicalSystem.{u}} (f : S ⟶ T)
    (dS : MetricSpace S.Carrier) (dT : MetricSpace T.Carrier)
    (hdS : dS.toUniformSpace.toTopologicalSpace = S.topologicalSpace)
    (hdT : dT.toUniformSpace.toTopologicalSpace = T.topologicalSpace)
    (hf_open : IsOpenMap (f : S.Carrier → T.Carrier)) {x₀ : S.Carrier}
    (hstab : IsStablePointWRT dS S.vectorField S.complete x₀)
    (hbdd : HasPrecompactForwardOrbitPoint S.vectorField S.complete x₀) :
    IsStablePointWRT dT T.vectorField T.complete (f x₀) :=
  isStablePointWRT_map_of_hasPrecompactForwardOrbitPoint dS dT hdS hdT S.complete T.complete
    f.isSystemMap hf_open hstab hbdd

/-- Categorical `DySys` formulation of the main theorem (complete-metric bounded-orbit form): an
open morphism `f : S ⟶ T` in `CompleteDynamicalSystem` sends a stable bounded point `x₀ : S` to a
stable point `f x₀ : T`. -/
theorem CompleteDynamicalSystem.Hom.isStablePoint_of_isBoundedPoint
    {S T : CompleteDynamicalSystem.{u}} (f : S ⟶ T)
    (dS : MetricSpace S.Carrier) (dT : MetricSpace T.Carrier)
    (hdS : dS.toUniformSpace.toTopologicalSpace = S.topologicalSpace)
    (hdT : dT.toUniformSpace.toTopologicalSpace = T.topologicalSpace)
    (hc : @CompleteSpace S.Carrier dS.toUniformSpace)
    (hf_open : IsOpenMap (f : S.Carrier → T.Carrier)) {x₀ : S.Carrier}
    (hstab : IsStablePointWRT dS S.vectorField S.complete x₀)
    (hbdd : IsBoundedPointWRT dS S.vectorField S.complete x₀) :
    IsStablePointWRT dT T.vectorField T.complete (f x₀) :=
  isStablePointWRT_map_of_isBoundedPointWRT dS dT hdS hdT hc S.complete T.complete
    f.isSystemMap hf_open hstab hbdd

end CategoricalStability

end OpenMapsPreserveStability

/-! ### Non-degenerate intended-domain witness: `x ↦ x^3 : (ℝ, -x) → (ℝ, -3y)` -/

section CubicLinearWitness

/-- The contracting linear vector field `y ↦ -3 * y` on `ℝ`, governing `y' = -3y`. -/
@[expose] def cubicLinearDecayVectorField :
    ContMDiffSection 𝓘(ℝ, ℝ) ℝ ∞ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type) where
  toFun y := -3 * y
  contMDiff_toFun := by
    exact contMDiff_vectorSpace_iff_contDiff.mpr (contDiff_const.mul contDiff_id)

@[simp, grind =]
theorem cubicLinearDecayVectorField_apply (y : ℝ) : cubicLinearDecayVectorField y = -3 * y := rfl

private lemma isMIntegralCurve_cubicLinearDecay (y₀ : ℝ) :
    IsMIntegralCurve (fun s : ℝ ↦ y₀ * Real.exp (-3 * s)) cubicLinearDecayVectorField := by
  intro s
  have hd : HasDerivAt (fun u : ℝ ↦ y₀ * Real.exp (-3 * u)) (-3 * (y₀ * Real.exp (-3 * s))) s := by
    exact (((hasDerivAt_id s).const_mul (-3 : ℝ)).exp.const_mul y₀).congr_deriv
      (by simp only [id_eq]; ring)
  exact hd.hasFDerivAt.hasMFDerivAt

/-- The vector field `y ↦ -3 * y` on `ℝ` is complete, with global solutions `t ↦ y₀ * exp (-3t)`. -/
theorem isCompleteVectorField_cubicLinearDecayVectorField :
    TauCeti.IsCompleteVectorField cubicLinearDecayVectorField :=
  TauCeti.isCompleteVectorField_of_forall_exists_isMIntegralCurve fun y₀ ↦
    ⟨fun t ↦ y₀ * Real.exp (-3 * t), by simp, isMIntegralCurve_cubicLinearDecay y₀⟩

/-- Explicit solution formula for `y' = -3y` on `ℝ`:
`solutionMap ... y₀ t = y₀ * Real.exp (-3 * t)`. -/
@[simp, grind =]
theorem solutionMap_cubicLinearDecayVectorField_apply (y₀ t : ℝ) :
    solutionMap cubicLinearDecayVectorField isCompleteVectorField_cubicLinearDecayVectorField
      y₀ t = y₀ * Real.exp (-3 * t) := by
  rw [solutionMap_apply, ← (isMIntegralCurve_cubicLinearDecay y₀).maximalIntegralCurve_eq
    (cubicLinearDecayVectorField.contMDiff.of_le (by simp)) t]
  simp only [mul_zero, Real.exp_zero, mul_one]

/-- The cubic map `x ↦ x ^ 3` is a smooth map of dynamical systems `(ℝ, -x) → (ℝ, -3y)`. -/
theorem isSystemMap_cube_decayLinear_cubicLinearDecay :
    IsSystemMap 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x : ℝ ↦ x ^ 3)
      decayLinearVectorField cubicLinearDecayVectorField := by
  refine ⟨contMDiff_iff_contDiff.mpr (contDiff_id.pow 3), fun x ↦ ?_⟩
  have hd : HasDerivAt (fun u : ℝ ↦ u ^ 3) (3 * x ^ 2) x := by
    simpa only [Nat.cast_ofNat, Nat.add_one_sub_one] using hasDerivAt_pow 3 x
  rw [hd.hasFDerivAt.hasMFDerivAt.mfderiv]
  change (ContinuousLinearMap.toSpanSingleton ℝ (3 * x ^ 2)) (-x) = -3 * x ^ 3
  rw [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  ring

private lemma surjective_cube : Function.Surjective (fun x : ℝ ↦ x ^ 3) := by
  intro y
  set r : ℝ := |y| + 1
  have hr : 1 ≤ r := by linarith [abs_nonneg y]
  have hlow : (-r) ^ 3 ≤ y := by
    have : -r ≤ y := by linarith [neg_abs_le y]
    nlinarith [sq_nonneg r]
  have hhigh : y ≤ r ^ 3 := by
    have : y ≤ r := by linarith [le_abs_self y]
    nlinarith [sq_nonneg r]
  exact intermediate_value_univ (-r) r (continuous_pow 3) ⟨hlow, hhigh⟩

/-- The cubic map `x ↦ x ^ 3` on `ℝ` is a homeomorphism and hence an open map. -/
theorem isOpenMap_cube : IsOpenMap (fun x : ℝ ↦ x ^ 3) := by
  have hmono : StrictMono (fun x : ℝ ↦ x ^ 3) := Odd.strictMono_pow (by decide : Odd 3)
  exact (hmono.orderIsoOfSurjective (fun x : ℝ ↦ x ^ 3) surjective_cube).toHomeomorph.isOpenMap

/-- Applying `isStablePoint_map_of_isBoundedPoint` to the smooth open system map
`x ↦ x ^ 3 : (ℝ, -x) → (ℝ, -3y)` at `x₀ = 1` certifies stability of `1 ^ 3 = 1` in `(ℝ, -3y)`. -/
theorem isStablePoint_cubicLinearDecayVectorField_one :
    IsStablePoint cubicLinearDecayVectorField
      isCompleteVectorField_cubicLinearDecayVectorField 1 := by
  have h1 : ((fun x : ℝ ↦ x ^ 3) 1) = (1 : ℝ) := one_pow 3
  rw [← h1]
  exact isStablePoint_map_of_isBoundedPoint
    isCompleteVectorField_decayLinearVectorField
    isCompleteVectorField_cubicLinearDecayVectorField
    isSystemMap_cube_decayLinear_cubicLinearDecay
    isOpenMap_cube
    (isStableSystem_decayLinearVectorField 1)
    isBoundedPoint_decayLinearVectorField_one

/-- Applying `isLyapunovStable_map` to `x ↦ x ^ 3 : (ℝ, -x) → (ℝ, -3y)` at the equilibrium
`x_e = 0` certifies Lyapunov stability of `0 ^ 3 = 0` in `(ℝ, -3y)`. -/
theorem isLyapunovStable_cubicLinearDecayVectorField_zero :
    IsLyapunovStable cubicLinearDecayVectorField
      isCompleteVectorField_cubicLinearDecayVectorField 0 := by
  have h0 : ((fun x : ℝ ↦ x ^ 3) 0) = (0 : ℝ) := by norm_num
  rw [← h0]
  exact isLyapunovStable_map
    isCompleteVectorField_decayLinearVectorField
    isCompleteVectorField_cubicLinearDecayVectorField
    isSystemMap_cube_decayLinear_cubicLinearDecay
    isOpenMap_cube
    isLyapunovStable_decayLinearVectorField_zero

/-- Every initial state `x₀ : ℝ` is bounded for `(ℝ, -x)`, with forward orbit contained in
`[-|x₀|, |x₀|]`. -/
theorem isBoundedPoint_decayLinearVectorField (x₀ : ℝ) :
    IsBoundedPoint decayLinearVectorField isCompleteVectorField_decayLinearVectorField x₀ := by
  rw [isBoundedPoint_iff_hasPrecompactForwardOrbitPoint, hasPrecompactForwardOrbitPoint_def,
    hasPrecompactForwardOrbit_iff_isBounded]
  refine (Metric.isBounded_Icc (-|x₀|) |x₀|).subset ?_
  rintro x ⟨t, ht, rfl⟩
  rw [solutionMap_decayLinearVectorField_apply]
  have habs : |x₀ * Real.exp (-t)| ≤ |x₀| := by
    rw [abs_mul, abs_of_pos (Real.exp_pos (-t))]
    exact mul_le_of_le_one_right (abs_nonneg x₀)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mem_Ici.mp ht)))
  exact abs_le.mp habs

/-- Applying `isStableSystem_map_of_surjective_of_forall_isBoundedPoint` to the surjective open
system map `x ↦ x ^ 3 : (ℝ, -x) → (ℝ, -3y)` certifies global system stability of `(ℝ, -3y)`. -/
theorem isStableSystem_cubicLinearDecayVectorField :
    IsStableSystem cubicLinearDecayVectorField
      isCompleteVectorField_cubicLinearDecayVectorField :=
  isStableSystem_map_of_surjective_of_forall_isBoundedPoint
    isCompleteVectorField_decayLinearVectorField
    isCompleteVectorField_cubicLinearDecayVectorField
    isSystemMap_cube_decayLinear_cubicLinearDecay
    isOpenMap_cube
    surjective_cube
    isStableSystem_decayLinearVectorField
    isBoundedPoint_decayLinearVectorField

/-- The bundled complete dynamical system `(ℝ, -x)` in `CompleteDynamicalSystem`. -/
@[expose] noncomputable def decayLinearCompleteSystem : CompleteDynamicalSystem.{0} where
  ModelSpace := ℝ
  ChartSpace := ℝ
  model := 𝓘(ℝ, ℝ)
  Carrier := ℝ
  vectorField := decayLinearVectorField
  complete := isCompleteVectorField_decayLinearVectorField

/-- The bundled complete dynamical system `(ℝ, -3y)` in `CompleteDynamicalSystem`. -/
@[expose] noncomputable def cubicLinearDecayCompleteSystem : CompleteDynamicalSystem.{0} where
  ModelSpace := ℝ
  ChartSpace := ℝ
  model := 𝓘(ℝ, ℝ)
  Carrier := ℝ
  vectorField := cubicLinearDecayVectorField
  complete := isCompleteVectorField_cubicLinearDecayVectorField

/-- The cubic morphism `x ↦ x ^ 3` from `(ℝ, -x)` to `(ℝ, -3y)` in `CompleteDynamicalSystem`. -/
@[expose] noncomputable def cubeCompleteSystemHom :
    decayLinearCompleteSystem ⟶ cubicLinearDecayCompleteSystem where
  toFun := fun x : ℝ ↦ x ^ 3
  isSystemMap_toFun := isSystemMap_cube_decayLinear_cubicLinearDecay

/-- Applying `CompleteDynamicalSystem.Hom.isStablePoint_of_isBoundedPoint` to
`cubeCompleteSystemHom` at `x₀ = 1` certifies stability of `cubeCompleteSystemHom 1` in
`cubicLinearDecayCompleteSystem`. -/
theorem isStablePointWRT_cubeCompleteSystemHom_one :
    IsStablePointWRT
      (inferInstanceAs (MetricSpace ℝ) : MetricSpace cubicLinearDecayCompleteSystem.Carrier)
      cubicLinearDecayCompleteSystem.vectorField
      cubicLinearDecayCompleteSystem.complete
      (cubeCompleteSystemHom (1 : ℝ)) :=
  cubeCompleteSystemHom.isStablePoint_of_isBoundedPoint
    (inferInstance : MetricSpace ℝ) (inferInstance : MetricSpace ℝ) rfl rfl
    (inferInstance : CompleteSpace ℝ) isOpenMap_cube
    (isStableSystem_decayLinearVectorField 1)
    isBoundedPoint_decayLinearVectorField_one

end CubicLinearWitness

end Papers.arxiv_2304_07834
