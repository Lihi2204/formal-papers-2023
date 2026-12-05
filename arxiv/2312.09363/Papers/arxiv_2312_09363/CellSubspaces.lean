module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Manuilov, "A continuous field of Roe
   algebras", arXiv:2312.09363 (2025-03-05 revision), https://arxiv.org/abs/2312.09363. Original
   paper copyright (c) 2023-2025 V. Manuilov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Papers.arxiv_2312_09363.CellPartition
public import Papers.arxiv_2312_09363.PartitionOfUnity

import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Cell-Subordinate Subspaces, Strong Projection Limits, and Dimension Divergence

This module formalizes Section 5 (Part 2, lines 474–502) and Section 6 (Lemma 6.1,
lines 507–523) of V. Manuilov, *A continuous field of Roe algebras*, `arXiv:2312.09363`
(2025-03-05 revision): subordinate partition-of-unity indices `v ≺ U`, finite-dimensional cell
subspaces `H_u^n ⊆ L²(V_u, μ)` and their orthogonal projections `Q_u^{D_n}`, strong operator
convergence `Q_u^{D_n} → 1` on `L²(V_u, μ)` as `R(D_n) → 0`, exact cardinality formula and uniform
upper bounds `m(n) < ∞` for cell-subspace dimensions `m_u^n`, uniform small-ball measure decay, and
divergence `m^n → ∞`.

## Main declarations

* `IsSubordinatePou`, `finite_isSubordinatePou`,
  `cellSubspace`, `finiteDimensional_cellSubspace`,
  `cellSubspaceProj`: subordination `tsupport (φ v) ⊆ U`, finiteness on bounded sets,
  cell-subordinate subspace `H_U^{D'}`, finite-dimensionality, and orthogonal projection `Q_U^{D'}`.
* `tendsto_cellSubspaceProj_strong_of_isOpen`,
  `tendsto_cellSubspaceProj_strong_parametric`,
  `tendsto_cellSubspaceProj_strong`: strong convergence `Q_u^{D_n} → 1` on `L²(V_u)`
  as `R(D_n) → 0` and along controlled Delone sequences converging to `X`.
* `cellSubspaceDim`, `cellSubspaceDim_eq_ncard`,
  `bddAbove_cellSubspaceDim`, `cellSubspaceMaxDim`,
  `cellSubspaceMinDim`: cell-subspace dimensions `m_u^n`, exact cardinality formula,
  uniform upper bounds, and guarded extrema `m(n)` and `m^n`.
* `HasUniformSmallBallDecay`, `hasUniformSmallBallDecay_real_volume`,
  `hasUniformSmallBallDecay_of_compactSpace`,
  `tendsto_cellSubspaceMinDim_atTop`,
  `tendsto_cellSubspaceMinDim_atTop_of_compactSpace`: uniform small-ball measure
  decay, unconditional instances on `(ℝ, volume)` and compact spaces with atomless measures, and
  Lemma 6.1 (`m(n) < ∞` and `m^n → ∞`).

## Source correspondence

* `\label{S5}` cell-projection strong convergence (lines 474–502) —
  `IsSubordinatePou`, `cellSubspace`,
  `cellSubspaceProj`, `tendsto_cellSubspaceProj_strong`.
* `\label{dim}` (lines 507–523) — `cellSubspaceDim`,
  `cellSubspaceMaxDim`, `cellSubspaceMinDim`,
  `bddAbove_cellSubspaceDim`, `HasUniformSmallBallDecay`,
  `tendsto_cellSubspaceMinDim_atTop`,
  `tendsto_cellSubspaceMinDim_atTop_of_compactSpace`.

## Formalization Notes

* Uniform small-ball measure vanishing in `\label{dim}` (lines 518–522): line 518 deduces
  `lim_{n → ∞} sup_{v ∈ D_n} μ(B_{2R(D_n)}(v)) = 0` from `lim_{n → ∞} R(D_n) = 0` and `(V1)`. On
  non-compact spaces, `HasBoundedGeometryMeasure` bounds `μ(B_R(x))` uniformly for
  each fixed `R > 0` without forcing `sup_{x ∈ X} μ(B_r(x)) → 0` as `r → 0⁺`. Making this uniform
  small-ball condition explicit as `HasUniformSmallBallDecay` yields `\label{dim}` in
  general, while `hasUniformSmallBallDecay_of_compactSpace` and
  `hasUniformSmallBallDecay_real_volume` discharge it automatically on compact spaces
  carrying atomless finite-on-compacts measures and on `(ℝ, volume)`.
-/

@[expose] public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ComplexOrder ENNReal InnerProductSpace NNReal Topology

open Metric
namespace Papers.arxiv_2312_09363

/-! ### Cell-Subordinate Subspaces and Strong Limit `Q_u^{D_n} → 1` on `L²(V_u)` -/

section CellSubspaceAndStrongLimit

/-- Subordination predicate `v ≺ U`: the topological support `tsupport (φ v)` of the
partition-of-unity member `φ v` is contained in `U`. -/
def IsSubordinatePou {X : Type*} [MetricSpace X] {D' : Set X} (φ : D' → X → ℝ)
    (U : Set X) (v : D') : Prop :=
  tsupport (φ v) ⊆ U

lemma isSubordinatePou_def {X : Type*} [MetricSpace X] {D' : Set X} (φ : D' → X → ℝ)
    (U : Set X) (v : D') :
    IsSubordinatePou φ U v = (tsupport (φ v) ⊆ U) := rfl

@[simp, grind =]
lemma isSubordinatePou_iff {X : Type*} [MetricSpace X] {D' : Set X} {φ : D' → X → ℝ}
    {U : Set X} {v : D'} :
    IsSubordinatePou φ U v ↔ tsupport (φ v) ⊆ U := Iff.rfl

/-- For every Delone partition of unity `φ` with `0 < r'`, every `v` subordinate to `U` satisfies
`Metric.ball v.1 (r' / 6) ⊆ U` and in particular `v.1 ∈ U`. -/
theorem IsSubordinatePou.ball_subset_and_mem {X : Type*} [MetricSpace X] {r' R' : ℝ}
    {D' : Set X} {φ : D' → X → ℝ} (hr' : 0 < r') (hφ : IsDelonePartitionOfUnity r' R' D' φ)
    {U : Set X} {v : D'} (hv : IsSubordinatePou φ U v) :
    Metric.ball v.1 (r' / 6) ⊆ U ∧ v.1 ∈ U := by
  have hball_sub : Metric.ball v.1 (r' / 6) ⊆ tsupport (φ v) := fun x hx ↦
    subset_tsupport (φ v) (by rw [Function.mem_support, hφ.eq_one_on_ball v hx]; exact one_ne_zero)
  exact ⟨hball_sub.trans hv, hball_sub.trans hv (Metric.mem_ball_self (by positivity))⟩

/-- Over a proper metric space, for any `r'`-discrete set `D'` (`0 < r'`), any `(r', R')`-Delone
partition of unity `φ`, and any metrically bounded set `U ⊆ X`, `{v : D' | IsSubordinatePou φ U v}`
is finite. -/
theorem finite_isSubordinatePou {X : Type*} [MetricSpace X] [ProperSpace X] {r' R' : ℝ}
    {D' : Set X} {φ : D' → X → ℝ} (hr' : 0 < r') (hdisc : IsRDiscrete r' D')
    (hφ : IsDelonePartitionOfUnity r' R' D' φ) {U : Set X} (hU : Bornology.IsBounded U) :
    {v : D' | IsSubordinatePou φ U v}.Finite := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨x₀, _⟩
  · have hemp : {v : D' | IsSubordinatePou φ ∅ v} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun v hv ↦ (hv.ball_subset_and_mem hr' hφ).2
    rw [hemp]; exact Set.finite_empty
  · obtain ⟨B, hB⟩ := hU.subset_closedBall x₀
    exact ((hdisc.finite_inter_isCompact hr' (isCompact_closedBall x₀ B)).preimage
      Subtype.val_injective.injOn).subset fun v hv ↦ ⟨v.2, hB (hv.ball_subset_and_mem hr' hφ).2⟩

/-- Cell-subordinate subspace `H_U^{D'} ⊆ L²(U, μ)` spanned by restrictions of `delonePouL2 hμ hφ v`
over all `v : D'` with `tsupport (φ v) ⊆ U`. -/
noncomputable def cellSubspace {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r' R' : ℝ} {D' : Set X} {φ : D' → X → ℝ} (hφ : IsDelonePartitionOfUnity r' R' D' φ)
    (U : Set X) : Submodule ℂ (Lp ℂ 2 (μ.restrict U)) :=
  Submodule.span ℂ {g : Lp ℂ 2 (μ.restrict U) |
    ∃ v : D', IsSubordinatePou φ U v ∧ g = CellL2.restrictCLM ℂ μ U (delonePouL2 hμ hφ v)}

lemma cellSubspace_def {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r' R' : ℝ} {D' : Set X} {φ : D' → X → ℝ} (hφ : IsDelonePartitionOfUnity r' R' D' φ)
    (U : Set X) :
    cellSubspace hμ hφ U =
      Submodule.span ℂ {g : Lp ℂ 2 (μ.restrict U) |
        ∃ v : D', IsSubordinatePou φ U v ∧
          g = CellL2.restrictCLM ℂ μ U (delonePouL2 hμ hφ v)} := rfl

/-- Over a proper metric space, `cellSubspace hμ hφ U` is finite-dimensional whenever `D'` is an
`(r', R')`-Delone set and `U` is bounded. -/
theorem finiteDimensional_cellSubspace {X : Type*} [MetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r' R' : ℝ} {D' : Set X} (hD' : IsDeloneWith r' R' D')
    {φ : D' → X → ℝ} (hφ : IsDelonePartitionOfUnity r' R' D' φ)
    {U : Set X} (hU : Bornology.IsBounded U) :
    FiniteDimensional ℂ (cellSubspace hμ hφ U) := by
  refine FiniteDimensional.span_of_finite ℂ <|
    ((finite_isSubordinatePou hD'.1 hD'.2.2.1 hφ hU).image
      fun v ↦ CellL2.restrictCLM ℂ μ U (delonePouL2 hμ hφ v)).subset ?_
  rintro _ ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩

/-- Every finite-dimensional cell subspace `cellSubspace hμ hφ U` admits an orthogonal projection on
`L²(U, μ)`. -/
theorem hasOrthogonalProjection_cellSubspace {X : Type*} [MetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r' R' : ℝ} {D' : Set X} (hD' : IsDeloneWith r' R' D')
    {φ : D' → X → ℝ} (hφ : IsDelonePartitionOfUnity r' R' D' φ)
    {U : Set X} (hU : Bornology.IsBounded U) :
    (cellSubspace hμ hφ U).HasOrthogonalProjection := by
  have := finiteDimensional_cellSubspace hμ hD' hφ hU; infer_instance

/-- Orthogonal projection `Q_U^{D'} : L²(U, μ) →L[ℂ] L²(U, μ)` onto `cellSubspace hμ hφ U`. -/
noncomputable def cellSubspaceProj {X : Type*} [MetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r' R' : ℝ} {D' : Set X} (hD' : IsDeloneWith r' R' D')
    {φ : D' → X → ℝ} (hφ : IsDelonePartitionOfUnity r' R' D' φ)
    (U : Set X) (hU : Bornology.IsBounded U) :
    Lp ℂ 2 (μ.restrict U) →L[ℂ] Lp ℂ 2 (μ.restrict U) :=
  have := hasOrthogonalProjection_cellSubspace hμ hD' hφ hU
  (cellSubspace hμ hφ U).starProjection

/-- Best-approximation property of `cellSubspaceProj`: `‖f - Q_U^{D'} f‖ ≤ ‖f - g‖`
for every `g ∈ cellSubspace hμ hφ U`. -/
theorem norm_sub_cellSubspaceProj_le {X : Type*} [MetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r' R' : ℝ} {D' : Set X} (hD' : IsDeloneWith r' R' D')
    {φ : D' → X → ℝ} (hφ : IsDelonePartitionOfUnity r' R' D' φ)
    {U : Set X} (hU : Bornology.IsBounded U)
    (f : Lp ℂ 2 (μ.restrict U)) {g : Lp ℂ 2 (μ.restrict U)} (hg : g ∈ cellSubspace hμ hφ U) :
    ‖f - cellSubspaceProj hμ hD' hφ U hU f‖ ≤ ‖f - g‖ := by
  have := hasOrthogonalProjection_cellSubspace hμ hD' hφ hU
  let K := cellSubspace hμ hφ U
  have h2 : Kᗮ.starProjection (f - g) = f - K.starProjection f := by
    rw [map_sub, Submodule.starProjection_orthogonal_val g,
      K.starProjection_eq_self_iff.mpr hg, sub_self, sub_zero, K.starProjection_orthogonal_val]
  change ‖f - K.starProjection f‖ ≤ ‖f - g‖; rw [← h2]
  exact Kᗮ.norm_starProjection_apply_le (f - g)

private lemma coeFn_finset_sum_restrict_delonePouL2 {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r' R' : ℝ} {D' : Set X} {φ : D' → X → ℝ} (hφ : IsDelonePartitionOfUnity r' R' D' φ)
    (U : Set X) (c : D' → ℂ) (s : Finset D') :
    ((∑ v ∈ s, c v • CellL2.restrictCLM ℂ μ U (delonePouL2 hμ hφ v) :
      Lp ℂ 2 (μ.restrict U)) : X → ℂ) =ᵐ[μ.restrict U]
        fun x ↦ ∑ v ∈ s, c v * (φ v x : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Lp.coeFn_zero ℂ 2 (μ.restrict U)
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (c a • CellL2.restrictCLM ℂ μ U (delonePouL2 hμ hφ a))
          (∑ v ∈ t, c v • CellL2.restrictCLM ℂ μ U (delonePouL2 hμ hφ v)),
        Lp.coeFn_smul (c a) (CellL2.restrictCLM ℂ μ U (delonePouL2 hμ hφ a)),
        CellL2.coeFn_restrictCLM ℂ μ (U := U) (delonePouL2 hμ hφ a),
        ae_restrict_of_ae (coeFn_delonePouL2 hμ hφ a), ih] with x hadd hsm hres hph ht
      rw [Finset.sum_insert ha, hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, hres, hph, ht]

private lemma norm_indicator_toLp_le {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {h : X → ℂ} {K : Set X} {ε : ℝ} (hK : MeasurableSet K) (hνK : ν K ≠ ⊤)
    (hh : MemLp (K.indicator h) 2 ν) (hε : 0 ≤ ε) (hbd : ∀ x ∈ K, ‖h x‖ ≤ ε) :
    ‖hh.toLp (K.indicator h)‖ ≤ (ν K).toReal ^ (1 / (2 : ℝ)) * ε := by
  have hind : MemLp (K.indicator (fun _ : X ↦ ε)) 2 ν :=
    memLp_indicator_const 2 hK.nullMeasurableSet ε (Or.inr hνK)
  have hle_eLp : eLpNorm (K.indicator h) 2 ν ≤ eLpNorm (K.indicator (fun _ : X ↦ ε)) 2 ν :=
    eLpNorm_mono_real hh.aestronglyMeasurable fun x ↦ by
      by_cases hx : x ∈ K
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]; exact hbd x hx
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, norm_zero]
  rw [Lp.norm_toLp]
  calc (eLpNorm (K.indicator h) 2 ν).toReal
    _ ≤ (eLpNorm (K.indicator (fun _ : X ↦ ε)) 2 ν).toReal := ENNReal.toReal_mono hind.ne hle_eLp
    _ ≤ (ENNReal.ofReal ε * ν K ^ (1 / (2 : ℝ))).toReal := by
        have hind_le := eLpNorm_indicator_const_le (s := K) (μ := ν) ε 2 hK.nullMeasurableSet
        rw [ENNReal.toReal_ofNat, ← ofReal_norm, Real.norm_of_nonneg hε] at hind_le
        exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by positivity) hνK)) hind_le
    _ = (ν K).toReal ^ (1 / (2 : ℝ)) * ε := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hε, ← ENNReal.toReal_rpow, mul_comm]

/-- Parametric strong convergence of `cellSubspaceProj` on any bounded open set `U`:
when `R n → 0`, `cellSubspaceProj hμ (hD n) (hφ n) U hU_bdd f` converges to `f` in
`L²(U, μ)` for every `f : Lp ℂ 2 (μ.restrict U)`. -/
theorem tendsto_cellSubspaceProj_strong_of_isOpen {X : Type*} [MetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {U : Set X} (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    {r R : ℕ → ℝ} {D : ℕ → Set X} {φ : ∀ n, D n → X → ℝ}
    (hD : ∀ n, IsDeloneWith (r n) (R n) (D n))
    (hφ : ∀ n, IsDelonePartitionOfUnity (r n) (R n) (D n) (φ n))
    (hR : Tendsto R atTop (𝓝 0)) (f : Lp ℂ 2 (μ.restrict U)) :
    Tendsto (fun n ↦ cellSubspaceProj hμ (hD n) (hφ n) U hU_bdd f) atTop (𝓝 f) := by
  have : IsLocallyFiniteMeasure μ := hμ.isLocallyFiniteMeasure
  have hμU_fin : μ U ≠ ⊤ := by
    rcases U.eq_empty_or_nonempty with rfl | ⟨x₀, _⟩
    · simp
    · obtain ⟨B, hB⟩ := hU_bdd.subset_closedBall x₀
      exact ((measure_mono hB).trans_lt (hμ.measure_closedBall_lt_top x₀ B)).ne
  have : IsLocallyFiniteMeasure (μ.restrict U) := inferInstance
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨f₀, hf₀_comp, hf₀_eLp, hf₀_cont, hf₀_mem⟩ :=
    (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le ENNReal.ofNat_ne_top
      (ENNReal.ofReal_pos.mpr hε2).ne'
  let f₀_Lp : Lp ℂ 2 (μ.restrict U) := hf₀_mem.toLp f₀
  have h_f_f₀ : ‖f - f₀_Lp‖ ≤ ε / 2 := by
    have hdiff : f - f₀_Lp = ((Lp.memLp f).sub hf₀_mem).toLp ((f : X → ℂ) - f₀) := Lp.ext <| by
      filter_upwards [Lp.coeFn_sub f f₀_Lp, hf₀_mem.coeFn_toLp,
        ((Lp.memLp f).sub hf₀_mem).coeFn_toLp] with x hsub h1 h2
      rw [hsub, Pi.sub_apply, h1, h2, Pi.sub_apply]
    rw [hdiff, Lp.norm_toLp]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hf₀_eLp).trans_eq
      (ENNReal.toReal_ofReal hε2.le)
  set A : ℝ := (μ U).toReal ^ (1 / (2 : ℝ)) + 1
  have hA_pos : 0 < A := by positivity
  set η : ℝ := ε / (4 * A)
  have hη_pos : 0 < η := div_pos hε (by positivity)
  obtain ⟨δ_uc, hδ_uc_pos, hδ_uc⟩ :=
    Metric.uniformContinuous_iff.mp (hf₀_comp.uniformContinuous_of_continuous hf₀_cont) η hη_pos
  obtain ⟨M, hM_bd⟩ := hf₀_comp.exists_bound_of_continuous hf₀_cont
  set M' : ℝ := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le one_pos (le_max_right M 1)
  have h_f₀_le : ∀ x : X, ‖f₀ x‖ ≤ M' := fun x ↦ (hM_bd x).trans (le_max_left M 1)
  set ε_vol : ℝ := (ε / (8 * M')) ^ 2
  obtain ⟨δ_er, hδ_er_pos, hμ_er⟩ :=
    exists_measure_sdiff_innerErosion_lt hU_open hμU_fin (by positivity : 0 < ε_vol)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp <|
    (show Tendsto (fun n ↦ 4 * R n) atTop (𝓝 0) by simpa using hR.const_mul 4).eventually
      (gt_mem_nhds (lt_min hδ_uc_pos hδ_er_pos))
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have h2R_uc : 2 * R n < δ_uc := by linarith [(hD n).2.1, (hN₀ n hn).trans_le (min_le_left _ _)]
  have h4R_er : 4 * R n < δ_er := (hN₀ n hn).trans_le (min_le_right _ _)
  let S_sub : Finset (D n) :=
    (finite_isSubordinatePou (hD n).1 (hD n).2.2.1 (hφ n) hU_bdd).toFinset
  let gn_Lp : Lp ℂ 2 (μ.restrict U) :=
    ∑ v ∈ S_sub, f₀ v.1 • CellL2.restrictCLM ℂ μ U (delonePouL2 hμ (hφ n) v)
  have hgn_mem_sub : gn_Lp ∈ cellSubspace hμ (hφ n) U :=
    Submodule.sum_mem _ fun v hv ↦ Submodule.smul_mem _ _ <| Submodule.subset_span
      ⟨v, (finite_isSubordinatePou (hD n).1 (hD n).2.2.1 (hφ n) hU_bdd).mem_toFinset.mp hv, rfl⟩
  let gn_fn : X → ℂ := fun x ↦ ∑ v ∈ S_sub, f₀ v.1 * (φ n v x : ℂ)
  have hgn_bd : ∀ x : X, ‖gn_fn x‖ ≤ M' := fun x ↦ by
    have hsum_le_one : ∑ v ∈ S_sub, φ n v x ≤ 1 := by
      rw [← (hφ n).tsum_eq_one x]
      exact ((hφ n).summable_eval x).sum_le_tsum S_sub fun v _ ↦ (hφ n).nonneg v x
    refine (norm_sum_le S_sub _).trans <| (Finset.sum_le_sum fun v _ ↦ ?_).trans <|
      (Finset.mul_sum S_sub _ M').symm.trans_le
        ((mul_le_mul_of_nonneg_left hsum_le_one hM'_pos.le).trans_eq (mul_one M'))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ((hφ n).nonneg v x)]
    exact mul_le_mul_of_nonneg_right (h_f₀_le v.1) ((hφ n).nonneg v x)
  have hgn_memLp : MemLp gn_fn 2 (μ.restrict U) := by
    have : IsFiniteMeasure (μ.restrict U) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hμU_fin.lt_top⟩
    have hgn_cont : Continuous gn_fn := by
      have : ∀ v : D n, Continuous (fun x : X ↦ (φ n v x : ℂ)) :=
        fun v ↦ Complex.continuous_ofReal.comp ((hφ n).continuous v)
      fun_prop
    exact MemLp.of_bound hgn_cont.aestronglyMeasurable M' (Eventually.of_forall hgn_bd)
  let E_in : Set X := innerErosion δ_er U
  have hEin_meas : MeasurableSet E_in := (isOpen_innerErosion δ_er U).measurableSet
  have hbd_in : ∀ x ∈ E_in, ‖(f₀ - gn_fn) x‖ ≤ η := fun x hx_in ↦ by
    have hall_in : ∀ v : D n, φ n v x ≠ 0 → v ∈ S_sub := fun v hne_φ ↦ by
      have hxv : dist x v.1 < 2 * R n := Metric.mem_ball.mp ((hφ n).support_subset v hne_φ)
      have htsupp_U : tsupport (φ n v) ⊆ U := fun z hz ↦ by
        have hzv : dist z v.1 < 2 * R n := Metric.mem_ball.mp ((hφ n).tsupport_subset v hz)
        exact ball_subset_of_mem_innerErosion hδ_er_pos.le hx_in <| Metric.mem_ball.mpr <|
          (dist_triangle z v.1 x).trans_lt (by rw [dist_comm v.1 x]; linarith)
      exact (finite_isSubordinatePou (hD n).1 (hD n).2.2.1 (hφ n) hU_bdd).mem_toFinset.mpr htsupp_U
    have hsum1 : ∑ v ∈ S_sub, φ n v x = 1 := by
      rw [← (hφ n).tsum_eq_one x]
      exact (tsum_eq_sum fun v hv ↦ by by_contra hne; exact hv (hall_in v hne)).symm
    have hrew : (f₀ - gn_fn) x = ∑ v ∈ S_sub, (f₀ x - f₀ v.1) * (φ n v x : ℂ) := by
      change f₀ x - ∑ v ∈ S_sub, f₀ v.1 * (φ n v x : ℂ) = _
      have hf₀_sum : f₀ x = ∑ v ∈ S_sub, f₀ x * (φ n v x : ℂ) := by
        rw [← Finset.mul_sum]
        have hcast : (∑ v ∈ S_sub, (φ n v x : ℂ)) = ((∑ v ∈ S_sub, φ n v x : ℝ) : ℂ) := by
          push_cast; rfl
        rw [hcast, hsum1, Complex.ofReal_one, mul_one]
      conv_lhs => rw [hf₀_sum]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun v _ ↦ (sub_mul (f₀ x) (f₀ v.1) (φ n v x : ℂ)).symm
    rw [hrew]
    calc ‖∑ v ∈ S_sub, (f₀ x - f₀ v.1) * (φ n v x : ℂ)‖
      _ ≤ ∑ v ∈ S_sub, ‖(f₀ x - f₀ v.1) * (φ n v x : ℂ)‖ := norm_sum_le S_sub _
      _ ≤ ∑ v ∈ S_sub, η * φ n v x := Finset.sum_le_sum fun v _ ↦ by
          by_cases h0 : φ n v x = 0
          · simp [h0]
          · have hdf : ‖f₀ x - f₀ v.1‖ ≤ η := by
              rw [← dist_eq_norm]
              exact (hδ_uc ((Metric.mem_ball.mp ((hφ n).support_subset v h0)).trans h2R_uc)).le
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ((hφ n).nonneg v x)]
            exact mul_le_mul_of_nonneg_right hdf ((hφ n).nonneg v x)
      _ = η := by rw [← Finset.mul_sum, hsum1, mul_one]
  let hfg_mem : MemLp (f₀ - gn_fn) 2 (μ.restrict U) := hf₀_mem.sub hgn_memLp
  let d_in : Lp ℂ 2 (μ.restrict U) :=
    (hfg_mem.indicator hEin_meas.nullMeasurableSet).toLp (E_in.indicator (f₀ - gn_fn))
  let d_out : Lp ℂ 2 (μ.restrict U) :=
    (hfg_mem.indicator hEin_meas.compl.nullMeasurableSet).toLp (E_inᶜ.indicator (f₀ - gn_fn))
  have hsplit_fg : f₀_Lp - gn_Lp = d_in + d_out := Lp.ext <| by
    filter_upwards [Lp.coeFn_sub f₀_Lp gn_Lp, hf₀_mem.coeFn_toLp,
      coeFn_finset_sum_restrict_delonePouL2 hμ (hφ n) U (fun v ↦ f₀ v.1) S_sub,
      Lp.coeFn_add d_in d_out, (hfg_mem.indicator hEin_meas.nullMeasurableSet).coeFn_toLp,
      (hfg_mem.indicator hEin_meas.compl.nullMeasurableSet).coeFn_toLp]
      with x hs hf₀x hgnx hadd hin hout
    rw [hs, Pi.sub_apply, hf₀x, hgnx, hadd, Pi.add_apply, hin, hout]
    by_cases hx : x ∈ E_in <;> simp [hx, gn_fn]
  have hnorm_in : ‖d_in‖ < ε / 4 := by
    have hμ_le : (μ.restrict U E_in).toReal ≤ (μ U).toReal := by
      rw [Measure.restrict_apply hEin_meas]
      exact ENNReal.toReal_mono hμU_fin (measure_mono inter_subset_right)
    have hμEin_fin : μ.restrict U E_in ≠ ⊤ := by
      rw [Measure.restrict_apply hEin_meas]
      exact ((measure_mono inter_subset_right).trans_lt hμU_fin.lt_top).ne
    refine (norm_indicator_toLp_le hEin_meas hμEin_fin
      (hfg_mem.indicator hEin_meas.nullMeasurableSet) hη_pos.le hbd_in).trans_lt ?_
    exact (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow ENNReal.toReal_nonneg hμ_le (by positivity)) hη_pos.le).trans_lt <|
      (mul_lt_mul_of_pos_right (lt_add_one ((μ U).toReal ^ (1 / (2 : ℝ)))) hη_pos).trans_eq
        (by dsimp only [η, A]; field_simp [hA_pos.ne'])
  have hnorm_out : ‖d_out‖ ≤ ε / 4 := by
    have hμ_compl_eq : μ.restrict U E_inᶜ = μ (U \ E_in) := by
      rw [Measure.restrict_apply hEin_meas.compl, Set.inter_comm, Set.sdiff_eq]
    have htoReal_le : (μ.restrict U E_inᶜ).toReal ≤ ε_vol := by
      rw [hμ_compl_eq, ← ENNReal.toReal_ofReal (by positivity : 0 ≤ ε_vol)]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hμ_er.le
    have hrpow_out : (μ.restrict U E_inᶜ).toReal ^ (1 / (2 : ℝ)) ≤ ε / (8 * M') :=
      (Real.rpow_le_rpow ENNReal.toReal_nonneg htoReal_le (by positivity)).trans_eq <| by
        rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_sq (by positivity)
    refine (norm_indicator_toLp_le hEin_meas.compl
      (hμ_compl_eq ▸ (hμ_er.trans ENNReal.ofReal_lt_top).ne)
      (hfg_mem.indicator hEin_meas.compl.nullMeasurableSet) (by positivity)
      fun x _ ↦ (norm_sub_le _ _).trans
        ((add_le_add (h_f₀_le x) (hgn_bd x)).trans_eq (two_mul M').symm)).trans <|
      (mul_le_mul_of_nonneg_right hrpow_out (by positivity)).trans_eq
        (by field_simp [hM'_pos.ne']; ring)
  have hnorm_f₀_gn : ‖f₀_Lp - gn_Lp‖ < ε / 2 := by
    rw [hsplit_fg]
    exact (norm_add_le _ _).trans_lt
      ((add_lt_add_of_lt_of_le hnorm_in hnorm_out).trans_eq (by ring))
  rw [dist_eq_norm, norm_sub_rev]
  have hmin := norm_sub_cellSubspaceProj_le hμ (hD n) (hφ n) hU_bdd f hgn_mem_sub
  have htri : ‖f - gn_Lp‖ ≤ ‖f - f₀_Lp‖ + ‖f₀_Lp - gn_Lp‖ := by
    have heq : f - gn_Lp = (f - f₀_Lp) + (f₀_Lp - gn_Lp) := by abel
    rw [heq]; exact norm_add_le _ _
  linarith

/-- Strong cell-projection convergence for `IsManuilovPartition`: for every cell `V u` (`u : D₁`)
and every sequence of `(r n, R n)`-Delone partitions of unity with `R n → 0`,
`cellSubspaceProj` converges strongly to the identity on `L²(V u, μ)`. -/
theorem tendsto_cellSubspaceProj_strong_parametric {X : Type*} [MetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {D₁ : Set X} {V : D₁ → Set X} (hV : IsManuilovPartition μ D₁ V)
    {r R : ℕ → ℝ} {D : ℕ → Set X} {φ : ∀ n, D n → X → ℝ}
    (hD : ∀ n, IsDeloneWith (r n) (R n) (D n))
    (hφ : ∀ n, IsDelonePartitionOfUnity (r n) (R n) (D n) (φ n))
    (hR : Tendsto R atTop (𝓝 0)) (u : D₁) (f : Lp ℂ 2 (μ.restrict (V u))) :
    Tendsto (fun n ↦ cellSubspaceProj hμ (hD n) (hφ n) (V u)
      (Metric.isBounded_ball.subset (hV.subset_ball u)) f) atTop (𝓝 f) :=
  tendsto_cellSubspaceProj_strong_of_isOpen hμ (hV.isOpen u)
    (Metric.isBounded_ball.subset (hV.subset_ball u)) hD hφ hR f

/-- Strong cell-projection convergence along controlled Delone sequences: along any sequence
`D n` in `controlledDeloneSpace X x₀ F` converging to `X`, any sequence of
`(r n, deloneCovRad (D n))`-Delone partitions of unity `φ n`, and any Manuilov partition `V` for
`D₁`, `cellSubspaceProj` converges strongly to the identity on `L²(V u, μ)` for every `u : D₁`. -/
theorem tendsto_cellSubspaceProj_strong {X : Type*} [MetricSpace X] [ProperSpace X]
    [PerfectSpace X] [MeasurableSpace X] [BorelSpace X] (x₀ : X) {F : ℝ → ℝ}
    (hF : IsControlFun F) {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {D : ℕ → ChabautyMetricCloseds X x₀}
    (hD_mem : ∀ n, D n ∈ controlledDeloneSpace X x₀ F)
    (hlim : Tendsto D atTop (𝓝 ChabautyMetricCloseds.univ))
    {r : ℕ → ℝ} {φ : ∀ n, ↑(D n : Set X) → X → ℝ}
    (hD : ∀ n, IsDeloneWith (r n) (deloneCovRad (D n : Set X)) (D n : Set X))
    (hφ : ∀ n, IsDelonePartitionOfUnity (r n) (deloneCovRad (D n : Set X))
      (D n : Set X) (φ n))
    {D₁ : Set X} {V : D₁ → Set X} (hV : IsManuilovPartition μ D₁ V)
    (u : D₁) (f : Lp ℂ 2 (μ.restrict (V u))) :
    Tendsto (fun n ↦ cellSubspaceProj hμ (hD n) (hφ n) (V u)
      (Metric.isBounded_ball.subset (hV.subset_ball u)) f) atTop (𝓝 f) :=
  tendsto_cellSubspaceProj_strong_parametric hμ hV hD hφ
    (tendsto_deloneCovRad_zero_of_tendsto_univ x₀ hF hD_mem hlim) u f

end CellSubspaceAndStrongLimit

/-! ### Cell-Subspace Dimensions `m_u^n`, Upper Bounds, and Divergence `m^n → ∞` -/

section CellSubspaceDimensions

private lemma exists_pos_ball_subset_of_edist_div {X : Type*} [MetricSpace X] {D₁ : Set X}
    (hD₁ : IsDeloneSet D₁) {V : D₁ → Set X} {k : ℝ} (hk : 0 < k)
    (hV_edist : ∀ u : D₁, {y : X | edist y u.1 < deloneSep D₁ / ENNReal.ofReal k} ⊆ V u) :
    ∃ r₀ > 0, ∀ u : D₁, Metric.ball u.1 r₀ ⊆ V u := by
  let r_sep : ℝ := (min (1 : ℝ≥0∞) (deloneSep D₁)).toReal
  have htop : min (1 : ℝ≥0∞) (deloneSep D₁) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _)
  have hr_pos : 0 < r_sep :=
    ENNReal.toReal_pos (lt_min (zero_lt_one' ℝ≥0∞) hD₁.deloneSep_pos).ne' htop
  refine ⟨r_sep / k, div_pos hr_pos hk, fun u y hy ↦ hV_edist u ?_⟩
  rw [mem_ofPred_eq, edist_dist]
  have hlt : ENNReal.ofReal (dist y u.1) < ENNReal.ofReal (r_sep / k) :=
    (ENNReal.ofReal_lt_ofReal_iff (div_pos hr_pos hk)).mpr (Metric.mem_ball.mp hy)
  rw [ENNReal.ofReal_div_of_pos hk, ENNReal.ofReal_toReal htop] at hlt
  exact hlt.trans_le (ENNReal.div_le_div_right (min_le_right _ _) (ENNReal.ofReal k))

/-- Dimension `m_U^{D'} = finrank ℂ (cellSubspace hμ hφ U)` of the cell-subordinate subspace on
`U`. -/
noncomputable def cellSubspaceDim {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r' R' : ℝ} {D' : Set X} {φ : D' → X → ℝ} (hφ : IsDelonePartitionOfUnity r' R' D' φ)
    (U : Set X) : ℕ :=
  Module.finrank ℂ (cellSubspace hμ hφ U)

lemma cellSubspaceDim_def {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r' R' : ℝ} {D' : Set X} {φ : D' → X → ℝ} (hφ : IsDelonePartitionOfUnity r' R' D' φ)
    (U : Set X) :
    cellSubspaceDim hμ hφ U = Module.finrank ℂ (cellSubspace hμ hφ U) := rfl

/-- Over a proper metric space, for any `(r', R')`-Delone partition of unity `φ` and bounded set
`U ⊆ X`, `cellSubspaceDim hμ hφ U` equals `{v : D' | IsSubordinatePou φ U v}.ncard`. -/
theorem cellSubspaceDim_eq_ncard {X : Type*} [MetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r' R' : ℝ} {D' : Set X} (hD' : IsDeloneWith r' R' D')
    {φ : D' → X → ℝ} (hφ : IsDelonePartitionOfUnity r' R' D' φ)
    {U : Set X} (hU : Bornology.IsBounded U) :
    cellSubspaceDim hμ hφ U = {v : D' | IsSubordinatePou φ U v}.ncard := by
  classical
  let S_fin := finite_isSubordinatePou hD'.1 hD'.2.2.1 hφ hU
  let S := S_fin.toFinset
  let b : S → Lp ℂ 2 (μ.restrict U) := fun v ↦ CellL2.restrictCLM ℂ μ U (delonePouL2 hμ hφ v.1)
  have hspan_eq : cellSubspace hμ hφ U = Submodule.span ℂ (Set.range b) := by
    rw [cellSubspace_def]; congr 1; ext g; constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨⟨v, S_fin.mem_toFinset.mpr hv⟩, rfl⟩
    · rintro ⟨⟨v, hv⟩, rfl⟩; exact ⟨v, S_fin.mem_toFinset.mp hv, rfl⟩
  have hli : LinearIndependent ℂ b := linearIndependent_iff'.mpr fun t c hsum v₀ hv₀ ↦ by
    have hball_U : Metric.ball v₀.1.1 (r' / 6) ⊆ U :=
      ((S_fin.mem_toFinset.mp v₀.2).ball_subset_and_mem hD'.1 hφ).1
    have hae_t : ((∑ w ∈ t, c w • b w : Lp ℂ 2 (μ.restrict U)) : X → ℂ) =ᵐ[μ.restrict U]
        fun x ↦ ∑ w ∈ t, c w * (φ w.1 x : ℂ) := by
      have heq_sum : (∑ w ∈ t, c w • b w) =
          ∑ u ∈ t.map ⟨Subtype.val, Subtype.val_injective⟩,
            (if h : u ∈ S then c ⟨u, h⟩ else 0) •
              CellL2.restrictCLM ℂ μ U (delonePouL2 hμ hφ u) := by
        rw [Finset.sum_map]; refine Finset.sum_congr rfl fun w _ ↦ ?_; simp [b, w.2]
      rw [heq_sum]
      filter_upwards [coeFn_finset_sum_restrict_delonePouL2 hμ hφ U
        (fun u ↦ if h : u ∈ S then c ⟨u, h⟩ else 0)
        (t.map ⟨Subtype.val, Subtype.val_injective⟩)] with x hx
      rw [hx, Finset.sum_map]; refine Finset.sum_congr rfl fun w _ ↦ ?_; simp [w.2]
    have hae_zero : (fun x : X ↦ ∑ w ∈ t, c w * (φ w.1 x : ℂ)) =ᵐ[μ.restrict U] 0 :=
      hae_t.symm.trans (hsum ▸ Lp.coeFn_zero ℂ 2 (μ.restrict U))
    have hball_pos : 0 < (μ.restrict U) (Metric.ball v₀.1.1 (r' / 6)) := by
      rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet, Set.inter_eq_left.mpr hball_U]
      exact hμ.measure_ball_pos v₀.1.1 (by linarith [hD'.1])
    have hex_pt : (Metric.ball v₀.1.1 (r' / 6) ∩
        {x : X | (∑ w ∈ t, c w * (φ w.1 x : ℂ)) = 0}).Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hsub_ne : Metric.ball v₀.1.1 (r' / 6) ⊆
          {x : X | (∑ w ∈ t, c w * (φ w.1 x : ℂ)) ≠ 0} := fun x hx h0 ↦
        Set.notMem_empty x (hemp ▸ ⟨hx, h0⟩)
      exact hball_pos.ne' (measure_mono_null hsub_ne (ae_iff.mp hae_zero))
    obtain ⟨x₀, hx₀_ball, hx₀_zero⟩ := hex_pt
    have heval : (∑ w ∈ t, c w * (φ w.1 x₀ : ℂ)) = c v₀ := by
      rw [Finset.sum_eq_single v₀]
      · rw [hφ.eq_one_on_ball v₀.1 hx₀_ball, Complex.ofReal_one, mul_one]
      · intro w _ hwv₀
        rw [hφ.eq_zero_on_ball_of_ne (Subtype.coe_ne_coe.mpr hwv₀) hx₀_ball,
          Complex.ofReal_zero, mul_zero]
      · exact fun hnot ↦ (hnot hv₀).elim
    exact heval.symm.trans hx₀_zero
  rw [cellSubspaceDim_def, hspan_eq, finrank_span_eq_card hli, Fintype.card_coe,
    Set.ncard_eq_toFinset_card _ S_fin]

/-- Uniform upper bound on cell-subspace dimensions: if every cell `V u`
(`u : D₁`) lies inside `Metric.ball u.1 C`, then `{cellSubspaceDim hμ hφ (V u) | u : D₁}` is
bounded above in `ℕ`. -/
theorem exists_cellSubspaceDim_le_of_subset_ball {X : Type*} [MetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r' R' : ℝ} {D' : Set X} (hD' : IsDeloneWith r' R' D')
    {φ : D' → X → ℝ} (hφ : IsDelonePartitionOfUnity r' R' D' φ)
    {D₁ : Set X} {V : D₁ → Set X} {C : ℝ} (hV : ∀ u : D₁, V u ⊆ Metric.ball u.1 C) :
    ∃ M : ℕ, ∀ u : D₁, cellSubspaceDim hμ hφ (V u) ≤ M := by
  obtain ⟨M, hM⟩ := hμ.exists_inter_ball_ncard_le hD'.1 hD'.2.2.1 (max C 1)
    (lt_of_lt_of_le one_pos (le_max_right C 1))
  refine ⟨M, fun u ↦ ?_⟩
  rw [cellSubspaceDim_eq_ncard hμ hD' hφ (Metric.isBounded_ball.subset (hV u)),
    ← Set.ncard_image_of_injective _ Subtype.val_injective]
  refine (Set.ncard_le_ncard ?_ (hM u.1).1).trans (hM u.1).2
  rintro _ ⟨v, hv, rfl⟩
  exact ⟨v.2, Metric.ball_subset_ball (le_max_left C 1) (hV u (hv.ball_subset_and_mem hD'.1 hφ).2)⟩

/-- `BddAbove` form of the uniform upper bound on cell-subspace dimensions for any cell family `V`
uniformly bounded in radius. -/
theorem bddAbove_cellSubspaceDim {X : Type*} [MetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r' R' : ℝ} {D' : Set X} (hD' : IsDeloneWith r' R' D')
    {φ : D' → X → ℝ} (hφ : IsDelonePartitionOfUnity r' R' D' φ)
    {D₁ : Set X} {V : D₁ → Set X} {C : ℝ} (hV : ∀ u : D₁, V u ⊆ Metric.ball u.1 C) :
    BddAbove (Set.range fun u : D₁ ↦ cellSubspaceDim hμ hφ (V u)) := by
  obtain ⟨M, hM⟩ := exists_cellSubspaceDim_le_of_subset_ball hμ hD' hφ hV
  exact ⟨M, Set.forall_mem_range.mpr hM⟩

/-- Guarded supremum `m(n) = sSup (Set.range fun u : D₁ ↦ cellSubspaceDim hμ hφ (V u))` of
cell-subspace dimensions across `u : D₁`. -/
noncomputable def cellSubspaceMaxDim {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r' R' : ℝ} {D' : Set X} {φ : D' → X → ℝ} (hφ : IsDelonePartitionOfUnity r' R' D' φ)
    {D₁ : Set X} (V : D₁ → Set X) : ℕ :=
  sSup (Set.range fun u : D₁ ↦ cellSubspaceDim hμ hφ (V u))

/-- Guarded infimum `m^n = sInf (Set.range fun u : D₁ ↦ cellSubspaceDim hμ hφ (V u))` of
cell-subspace dimensions across `u : D₁`. -/
noncomputable def cellSubspaceMinDim {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r' R' : ℝ} {D' : Set X} {φ : D' → X → ℝ} (hφ : IsDelonePartitionOfUnity r' R' D' φ)
    {D₁ : Set X} (V : D₁ → Set X) : ℕ :=
  sInf (Set.range fun u : D₁ ↦ cellSubspaceDim hμ hφ (V u))

/-- Upper bound `cellSubspaceDim hμ hφ (V u) ≤ cellSubspaceMaxDim hμ hφ V` under radius boundedness.
-/
theorem le_cellSubspaceMaxDim {X : Type*} [MetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r' R' : ℝ} {D' : Set X} (hD' : IsDeloneWith r' R' D')
    {φ : D' → X → ℝ} (hφ : IsDelonePartitionOfUnity r' R' D' φ)
    {D₁ : Set X} {V : D₁ → Set X} {C : ℝ} (hV : ∀ u : D₁, V u ⊆ Metric.ball u.1 C) (u : D₁) :
    cellSubspaceDim hμ hφ (V u) ≤ cellSubspaceMaxDim hμ hφ V :=
  le_csSup (bddAbove_cellSubspaceDim hμ hD' hφ hV) ⟨u, rfl⟩

/-- Lower bound `cellSubspaceMinDim hμ hφ V ≤ cellSubspaceDim hμ hφ (V u)` for every `u : D₁`. -/
theorem cellSubspaceMinDim_le {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r' R' : ℝ} {D' : Set X} {φ : D' → X → ℝ} (hφ : IsDelonePartitionOfUnity r' R' D' φ)
    {D₁ : Set X} (V : D₁ → Set X) (u : D₁) :
    cellSubspaceMinDim hμ hφ V ≤ cellSubspaceDim hμ hφ (V u) := Nat.sInf_le ⟨u, rfl⟩

/-- On a nonempty index set `D₁`, `N ≤ cellSubspaceMinDim hμ hφ V` holds if and only if
`N ≤ cellSubspaceDim hμ hφ (V u)` for every `u : D₁`. -/
theorem le_cellSubspaceMinDim_iff {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r' R' : ℝ} {D' : Set X} {φ : D' → X → ℝ} (hφ : IsDelonePartitionOfUnity r' R' D' φ)
    {D₁ : Set X} [Nonempty D₁] (V : D₁ → Set X) {N : ℕ} :
    N ≤ cellSubspaceMinDim hμ hφ V ↔ ∀ u : D₁, N ≤ cellSubspaceDim hμ hφ (V u) := by
  refine ⟨fun h u ↦ h.trans (cellSubspaceMinDim_le hμ hφ V u), fun h ↦ ?_⟩
  obtain ⟨u₀⟩ := ‹Nonempty D₁›
  exact le_csInf ⟨cellSubspaceDim hμ hφ (V u₀), u₀, rfl⟩ (Set.forall_mem_range.mpr h)

/-- Uniform small-ball measure decay: as `δ → 0⁺`, `sup_{x ∈ X} μ (Metric.ball x δ) → 0`. -/
def HasUniformSmallBallDecay {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) : Prop := ∀ ε > 0, ∃ δ > 0, ∀ x : X, μ (Metric.ball x δ) ≤ ENNReal.ofReal ε

lemma hasUniformSmallBallDecay_def {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) : HasUniformSmallBallDecay μ =
      (∀ ε > 0, ∃ δ > 0, ∀ x : X, μ (Metric.ball x δ) ≤ ENNReal.ofReal ε) := rfl

@[simp, grind =]
lemma hasUniformSmallBallDecay_iff {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} : HasUniformSmallBallDecay μ ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x : X, μ (Metric.ball x δ) ≤ ENNReal.ofReal ε := Iff.rfl

/-- Lebesgue measure on `ℝ` satisfies `HasUniformSmallBallDecay`. -/
theorem hasUniformSmallBallDecay_real_volume : HasUniformSmallBallDecay (volume : Measure ℝ) :=
  fun ε hε ↦ ⟨ε / 2, half_pos hε, fun x ↦ by
    rw [Real.ball_eq_Ioo, Real.volume_Ioo]; exact ENNReal.ofReal_le_ofReal (by linarith)⟩

/-- Every atomless Borel measure finite on compacts over a compact metric space satisfies
`HasUniformSmallBallDecay`. -/
theorem hasUniformSmallBallDecay_of_compactSpace {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    [NullSingletonClass μ] : HasUniformSmallBallDecay μ := by
  have : IsFiniteMeasure μ := ⟨isCompact_univ.measure_lt_top⟩
  intro ε hε; by_contra hnot; push Not at hnot
  choose x hx using fun k : ℕ ↦ hnot (1 / ((k : ℝ) + 1)) (by positivity)
  obtain ⟨z, -, φ, hφ, hz_lim⟩ := isCompact_univ.tendsto_subseq (fun k ↦ Set.mem_univ (x k))
  let E : ℕ → Set X := fun m ↦ Metric.closedBall z (2 / ((m : ℝ) + 1))
  have hE_meas : ∀ m, NullMeasurableSet (E m) μ :=
    fun _ ↦ Metric.isClosed_closedBall.measurableSet.nullMeasurableSet
  have hE_anti : Antitone E := fun m n hmn ↦ Metric.closedBall_subset_closedBall <|
    div_le_div_of_nonneg_left zero_le_two (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hmn 1)
  have hE_inter : (⋂ m : ℕ, E m) = {z} := by
    ext y; simp only [Set.mem_iInter, Set.mem_singleton_iff]
    refine ⟨fun hy ↦ dist_le_zero.mp (le_of_forall_pos_le_add fun η hη ↦ ?_), fun h m ↦ ?_⟩
    · rw [zero_add]; obtain ⟨M, hM⟩ := exists_nat_gt (2 / η)
      have hlt : 2 / ((M : ℝ) + 1) < η := (div_lt_iff₀ (by positivity)).mpr <|
        ((div_lt_iff₀ hη).mp (hM.trans (lt_add_one (M : ℝ)))).trans_eq (mul_comm _ _)
      exact (Metric.mem_closedBall.mp (hy M)).trans hlt.le
    · subst h; exact Metric.mem_closedBall_self (by positivity)
  have h_tendsto : Tendsto (μ ∘ E) atTop (𝓝 0) := by
    simpa [hE_inter, measure_singleton z] using
      tendsto_measure_iInter_atTop hE_meas hE_anti ⟨0, measure_ne_top μ _⟩
  obtain ⟨M, hM_lt⟩ := (h_tendsto.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))).exists
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hz_lim (1 / ((M : ℝ) + 1)) (by positivity)
  let k := max M K₁
  have hk_M : M ≤ φ k := (le_max_left M K₁).trans (hφ.id_le k)
  have hsub : Metric.ball (x (φ k)) (1 / ((φ k : ℝ) + 1)) ⊆ E M := fun y hy ↦ by
    rw [Metric.mem_closedBall]
    have h1 : dist y (x (φ k)) < 1 / ((φ k : ℝ) + 1) := Metric.mem_ball.mp hy
    have h2 : dist (x (φ k)) z < 1 / ((M : ℝ) + 1) := hK₁ k (le_max_right M K₁)
    have h3 : 1 / ((φ k : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk_M 1)
    have htri := dist_triangle y (x (φ k)) z
    linarith [show 1 / ((M : ℝ) + 1) + 1 / ((M : ℝ) + 1) = 2 / ((M : ℝ) + 1) by ring]
  exact ((hx (φ k)).trans_le (measure_mono hsub)).not_gt hM_lt

/-- Core uniform lower-bound divergence of cell-subspace dimensions: if every cell `V u` contains
`Metric.ball u.1 r₀` (`0 < r₀`) and `μ` satisfies `HasBoundedGeometryMeasure` and
`HasUniformSmallBallDecay`, then along any `(r n, R n)`-Delone partitions of unity with `R n → 0`,
for every `N : ℕ`, eventually `∀ u : D₁, N ≤ cellSubspaceDim hμ (hφ n) (V u)`. -/
theorem eventually_le_cellSubspaceDim_of_ball_subset {X : Type*} [MetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    (hdecay : HasUniformSmallBallDecay μ)
    {D₁ : Set X} {V : D₁ → Set X} {r₀ C : ℝ} (hr₀ : 0 < r₀)
    (hV_in : ∀ u : D₁, Metric.ball u.1 r₀ ⊆ V u) (hV_out : ∀ u : D₁, V u ⊆ Metric.ball u.1 C)
    {r R : ℕ → ℝ} {D : ℕ → Set X} {φ : ∀ n, D n → X → ℝ}
    (hD : ∀ n, IsDeloneWith (r n) (R n) (D n))
    (hφ : ∀ n, IsDelonePartitionOfUnity (r n) (R n) (D n) (φ n))
    (hR : Tendsto R atTop (𝓝 0)) (N : ℕ) :
    ∀ᶠ n in atTop, ∀ u : D₁, N ≤ cellSubspaceDim hμ (hφ n) (V u) := by
  obtain ⟨c, hc_pos, _, _, hc_bd⟩ := hμ (r₀ / 2) (half_pos hr₀)
  set ε : ℝ := c / ((N : ℝ) + 1)
  obtain ⟨δ, hδ_pos, hδ_bd⟩ := hdecay ε (div_pos hc_pos (by positivity))
  have h_ev : ∀ᶠ n in atTop, 4 * R n < r₀ / 2 ∧ 2 * R n ≤ δ :=
    ((show Tendsto (fun n ↦ 4 * R n) atTop (𝓝 0) by simpa using hR.const_mul 4).eventually
      (gt_mem_nhds (half_pos hr₀))).and
      ((show Tendsto (fun n ↦ 2 * R n) atTop (𝓝 0) by simpa using hR.const_mul 2).eventually
        (ge_mem_nhds hδ_pos))
  filter_upwards [h_ev] with n ⟨h4R_lt, h2R_δ⟩ u
  classical
  let S_fin := finite_isSubordinatePou (hD n).1 (hD n).2.2.1 (hφ n)
    (Metric.isBounded_ball.subset (hV_out u))
  let S := S_fin.toFinset
  have hcov : Metric.ball u.1 (r₀ / 2) ⊆ ⋃ v ∈ S, Metric.ball v.1 (2 * R n) := fun x hx ↦ by
    have hne_sum : ∑' v : D n, φ n v x ≠ 0 := by rw [(hφ n).tsum_eq_one x]; exact one_ne_zero
    obtain ⟨v, hv_ne⟩ : ∃ v : D n, φ n v x ≠ 0 := by
      by_contra hall; push Not at hall; exact hne_sum (by simp [hall])
    have hxv : dist x v.1 < 2 * R n := Metric.mem_ball.mp ((hφ n).support_subset v hv_ne)
    have hv_sub : IsSubordinatePou (φ n) (V u) v := fun z hz ↦ hV_in u <| Metric.mem_ball.mpr <| by
      have htri := dist_triangle4 z v.1 x u.1; rw [dist_comm v.1 x] at htri
      linarith [Metric.mem_ball.mp ((hφ n).tsupport_subset v hz), Metric.mem_ball.mp hx]
    exact Set.mem_iUnion₂.mpr ⟨v, S_fin.mem_toFinset.mpr hv_sub, Metric.mem_ball.mpr hxv⟩
  have hmeas_le : ENNReal.ofReal c ≤ (S.card : ℝ≥0∞) * ENNReal.ofReal ε := calc
    ENNReal.ofReal c ≤ μ (Metric.ball u.1 (r₀ / 2)) := (hc_bd u.1).1
    _ ≤ ∑ v ∈ S, μ (Metric.ball v.1 (2 * R n)) :=
        (measure_mono hcov).trans (measure_biUnion_finset_le S _)
    _ ≤ ∑ _v ∈ S, ENNReal.ofReal ε := Finset.sum_le_sum fun v _ ↦
        (measure_mono (Metric.ball_subset_ball h2R_δ)).trans (hδ_bd v.1)
    _ = (S.card : ℝ≥0∞) * ENNReal.ofReal ε := by rw [Finset.sum_const, nsmul_eq_mul]
  have hreal : c ≤ (S.card : ℝ) * ε := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hmeas_le
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg _)
      (div_pos hc_pos (by positivity)).le)).mp hmeas_le
  have hN_lt : (N : ℝ) < (S.card : ℝ) := by
    have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hmul := mul_le_mul_of_nonneg_right hreal hpos.le
    dsimp only [ε] at hmul; rw [mul_assoc, div_mul_cancel₀ c hpos.ne'] at hmul; nlinarith
  rw [cellSubspaceDim_eq_ncard hμ (hD n) (hφ n) (Metric.isBounded_ball.subset (hV_out u)),
    Set.ncard_eq_toFinset_card _ S_fin]
  exact Nat.le_of_lt (by exact_mod_cast hN_lt)

/-- Divergence of minimal cell-subspace dimension for `IsManuilovPartition`: under
`HasBoundedGeometryMeasure μ` and `HasUniformSmallBallDecay μ`, `cellSubspaceMinDim` tends to `∞`
as `R n → 0`. -/
theorem tendsto_cellSubspaceMinDim_atTop_parametric {X : Type*} [MetricSpace X] [ProperSpace X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    (hμ : HasBoundedGeometryMeasure μ) (hdecay : HasUniformSmallBallDecay μ)
    {D₁ : Set X} (hD₁ : IsDeloneSet D₁) {V : D₁ → Set X} (hV : IsManuilovPartition μ D₁ V)
    {r R : ℕ → ℝ} {D : ℕ → Set X} {φ : ∀ n, D n → X → ℝ}
    (hD : ∀ n, IsDeloneWith (r n) (R n) (D n))
    (hφ : ∀ n, IsDelonePartitionOfUnity (r n) (R n) (D n) (φ n))
    (hR : Tendsto R atTop (𝓝 0)) :
    Tendsto (fun n ↦ cellSubspaceMinDim hμ (hφ n) V) atTop atTop := by
  have : Nonempty D₁ := hD₁.nonempty.to_subtype
  obtain ⟨r₀, hr₀, hball⟩ := exists_pos_ball_subset_of_edist_div hD₁ two_pos fun u ↦ by
    simpa [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) from by norm_num] using hV.edist_ball_subset u
  refine tendsto_atTop_atTop.mpr fun N ↦ eventually_atTop.mp ?_
  filter_upwards [eventually_le_cellSubspaceDim_of_ball_subset hμ hdecay hr₀ hball
    hV.subset_ball hD hφ hR N] with n hn
  exact (le_cellSubspaceMinDim_iff hμ (hφ n) V).mpr hn

/-- Divergence of minimal cell-subspace dimension for `IsNullBoundaryPartition`. -/
theorem tendsto_cellSubspaceMinDim_atTop_nullBoundary {X : Type*} [MetricSpace X] [ProperSpace X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    (hμ : HasBoundedGeometryMeasure μ) (hdecay : HasUniformSmallBallDecay μ)
    {D₁ : Set X} (hD₁ : IsDeloneSet D₁) {V : D₁ → Set X}
    (hV : IsNullBoundaryPartition μ D₁ V)
    {r R : ℕ → ℝ} {D : ℕ → Set X} {φ : ∀ n, D n → X → ℝ}
    (hD : ∀ n, IsDeloneWith (r n) (R n) (D n))
    (hφ : ∀ n, IsDelonePartitionOfUnity (r n) (R n) (D n) (φ n))
    (hR : Tendsto R atTop (𝓝 0)) :
    Tendsto (fun n ↦ cellSubspaceMinDim hμ (hφ n) V) atTop atTop := by
  have : Nonempty D₁ := hD₁.nonempty.to_subtype
  obtain ⟨r₀, hr₀, hball⟩ := exists_pos_ball_subset_of_edist_div hD₁ (by norm_num : (0 : ℝ) < 4)
    fun u ↦ by
      simpa [show ENNReal.ofReal 4 = (4 : ℝ≥0∞) from by norm_num] using hV.edist_ball_subset u
  refine tendsto_atTop_atTop.mpr fun N ↦ eventually_atTop.mp ?_
  filter_upwards [eventually_le_cellSubspaceDim_of_ball_subset hμ hdecay hr₀ hball
    hV.subset_ball hD hφ hR N] with n hn
  exact (le_cellSubspaceMinDim_iff hμ (hφ n) V).mpr hn

/-- Uniform upper bound and minimal-dimension divergence along controlled Delone sequences: along
any sequence `D n ∈ controlledDeloneSpace X x₀ F` converging to `X` and any
`(r n, deloneCovRad (D n))`-Delone partitions of unity `φ n` under `HasUniformSmallBallDecay μ`,
the cell-subspace dimensions are bounded above for each `n` and their infimum `m^n` tends to `∞`.
-/
theorem tendsto_cellSubspaceMinDim_atTop {X : Type*} [MetricSpace X] [ProperSpace X]
    [PerfectSpace X] [MeasurableSpace X] [BorelSpace X] (x₀ : X) {F : ℝ → ℝ}
    (hF : IsControlFun F) {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    (hdecay : HasUniformSmallBallDecay μ) {D : ℕ → ChabautyMetricCloseds X x₀}
    (hD_mem : ∀ n, D n ∈ controlledDeloneSpace X x₀ F)
    (hlim : Tendsto D atTop (𝓝 ChabautyMetricCloseds.univ))
    {r : ℕ → ℝ} {φ : ∀ n, ↑(D n : Set X) → X → ℝ}
    (hD : ∀ n, IsDeloneWith (r n) (deloneCovRad (D n : Set X)) (D n : Set X))
    (hφ : ∀ n, IsDelonePartitionOfUnity (r n) (deloneCovRad (D n : Set X))
      (D n : Set X) (φ n))
    {D₁ : Set X} (hD₁ : IsDeloneSet D₁) {V : D₁ → Set X} (hV : IsManuilovPartition μ D₁ V) :
    (∀ n, BddAbove (Set.range fun u : D₁ ↦ cellSubspaceDim hμ (hφ n) (V u))) ∧
    Tendsto (fun n ↦ cellSubspaceMinDim hμ (hφ n) V) atTop atTop := by
  have : Nonempty X := ⟨x₀⟩
  exact ⟨fun n ↦ bddAbove_cellSubspaceDim hμ (hD n) (hφ n) hV.subset_ball,
    tendsto_cellSubspaceMinDim_atTop_parametric hμ hdecay hD₁ hV hD hφ
      (tendsto_deloneCovRad_zero_of_tendsto_univ x₀ hF hD_mem hlim)⟩

/-- Unconditional compact-space cell-subspace dimension bounds: on any compact metric space without
isolated points carrying an atomless bounded-geometry Borel measure, `m(n) < ∞` for each `n` and
`m^n → ∞` without extra small-ball assumptions. -/
theorem tendsto_cellSubspaceMinDim_atTop_of_compactSpace {X : Type*} [MetricSpace X]
    [CompactSpace X] [PerfectSpace X] [MeasurableSpace X] [BorelSpace X] (x₀ : X) {F : ℝ → ℝ}
    (hF : IsControlFun F) {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    [NullSingletonClass μ] {D : ℕ → ChabautyMetricCloseds X x₀}
    (hD_mem : ∀ n, D n ∈ controlledDeloneSpace X x₀ F)
    (hlim : Tendsto D atTop (𝓝 ChabautyMetricCloseds.univ))
    {r : ℕ → ℝ} {φ : ∀ n, ↑(D n : Set X) → X → ℝ}
    (hD : ∀ n, IsDeloneWith (r n) (deloneCovRad (D n : Set X)) (D n : Set X))
    (hφ : ∀ n, IsDelonePartitionOfUnity (r n) (deloneCovRad (D n : Set X))
      (D n : Set X) (φ n))
    {D₁ : Set X} (hD₁ : IsDeloneSet D₁) {V : D₁ → Set X} (hV : IsManuilovPartition μ D₁ V) :
    (∀ n, BddAbove (Set.range fun u : D₁ ↦ cellSubspaceDim hμ (hφ n) (V u))) ∧
    Tendsto (fun n ↦ cellSubspaceMinDim hμ (hφ n) V) atTop atTop := by
  have : IsFiniteMeasureOnCompacts μ := hμ.isFiniteMeasureOnCompacts
  exact tendsto_cellSubspaceMinDim_atTop x₀ hF hμ (hasUniformSmallBallDecay_of_compactSpace μ)
    hD_mem hlim hD hφ hD₁ hV

end CellSubspaceDimensions

end Papers.arxiv_2312_09363
