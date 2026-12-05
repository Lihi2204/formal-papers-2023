module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryohei Chihara, "Proximal algorithm and
   calibrated cycles", arXiv:2312.11304, https://arxiv.org/abs/2312.11304v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.CalibrationCone
public import Papers.arxiv_2312_11304.PositiveCurrents

import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Topology.VectorBundle.OrthonormalFrame.Basic

/-!
# Calibrated Currents, Proposition 2.8, and Calibrated Cycles

Formalizes the calibration and calibrated-currents half of §2.3 of Ryohei Chihara, *Proximal
algorithm and calibrated cycles* (`arXiv:2312.11304v1`, `main.tex:148–160`) under standard Lean
axioms on compact oriented Riemannian manifolds
`(M, g, o)` of dimension `m = k + l`:

1. **Calibration cone structure and calibrated `L²` forms**: `calibrationConeStructure`,
   `calibratedHodgeL2Cone`, `mem_calibratedHodgeL2Cone_iff`, and `isClosed_calibratedHodgeL2Cone`.
2. **Calibrated currents and compatibility**: `calibratedCurrents`, `mem_calibratedCurrents_iff`,
   `currentOfHodgeL2_mem_calibratedCurrents_iff`, and
   `norm_toStrongDual_le_of_mem_calibratedCurrents`.
3. **Proposition 2.8 and calibrated cycles**: `proposition_calcomp`,
   `IsCalibratedCycle`, `isCalibratedCycle_def`, `isClosed_isCalibratedCycle`,
   `IsL2CalibratedCycle`, `isL2CalibratedCycle_def`,
   `isL2CalibratedCycle_iff_isCycle_and_mem_calibratedHodgeL2Cone`, and
   `isL2Cycle_of_isL2CalibratedCycle`.

## Formalization Notes
None.
-/

public section

noncomputable section

namespace Papers.arxiv_2312_11304

open Bundle DifferentialForm ExteriorCalculus Filter MeasureTheory Module Set TopologicalSpace
open scoped ContDiff ENNReal Manifold RealInnerProductSpace Topology

/-! ### Section 1: Comass Norm Continuity, Unit Extension, and Radon Localization -/

section CalibrationHelpers

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] {m k : ℕ}

private lemma continuous_continuousForm_opNorm (o : TauCeti.Manifold.Orientation I M (Fin m))
    (ψ : ContinuousForm I M k) : Continuous (fun x : M ↦ ‖ψ x‖) := by
  have hm : Module.finrank ℝ E = m := by simpa using o.card_eq.symm
  let c : Module.Basis (Fin m) ℝ E := (Module.finBasis ℝ E).reindex (finCongr hm)
  let b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)) :=
    EuclideanSpace.basisFun (Fin m) ℝ
  let Fk := E [⋀^Fin k]→L[ℝ] ℝ
  let Vk := fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ
  let W := EuclideanSpace ℝ (Fin m) [⋀^Fin k]→L[ℝ] ℝ
  let ev : W →ₗ[ℝ] ((Fin k → Fin m) → ℝ) :=
    { toFun := fun α u ↦ α (b ∘ u), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hev_inj : Function.Injective ev := (injective_iff_map_eq_zero _).mpr fun α hα ↦ by
    ext w
    have hrepr : w = fun i : Fin k ↦ ∑ j : Fin m, (b.repr (w i) j) • b j :=
      funext fun i ↦ (b.sum_repr (w i)).symm
    change α.toMultilinearMap w = 0
    conv_lhs => rw [hrepr]
    rw [MultilinearMap.map_sum]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    rw [MultilinearMap.map_smul_univ]
    have hu0 : α.toMultilinearMap (fun i ↦ b (u i)) = 0 := congrFun hα u
    change (∏ i : Fin k, b.repr (w i) (u i)) • α.toMultilinearMap (fun i ↦ b (u i)) = 0
    rw [hu0, smul_zero]
  let eqv : W ≃ₗ[ℝ] LinearMap.range ev := LinearEquiv.ofInjective ev hev_inj
  rw [continuous_iff_continuousAt]; intro x₀
  let e := trivializationAt E (TangentSpace I) x₀; let eA := trivializationAt Fk Vk x₀
  have he_sub : e.baseSet ⊆ eA.baseSet := fun y hy ↦ by
    rw [FiberBundle.trivializationAt_continuousAlternatingMap_baseSet]
    exact ⟨hy, by simp [Bundle.Trivial.eq_trivialization]⟩
  have hcoordA : ContinuousOn (fun x : M ↦ (eA ⟨x, ψ x⟩).2) e.baseSet :=
    continuous_snd.comp_continuousOn (eA.continuousOn.comp
      ψ.isSmoothForm_zero.contMDiff.continuous.continuousOn fun x hx ↦ eA.mem_source.2 (he_sub hx))
  have hvec (j : Fin m) : ContinuousOn
      (fun x : M ↦ (e ⟨x, e.orthonormalFrameAt c b x (b j)⟩).2) e.baseSet :=
    continuous_snd.comp_continuousOn (e.continuousOn.comp
      (e.continuousOn_totalSpaceMk_orthonormalFrameAt c b (b j)) fun _ hx ↦ e.mem_source.2 hx)
  let dF := Module.finrank ℝ Fk; let bF : Module.Basis (Fin dF) ℝ Fk := Module.finBasis ℝ Fk
  have heval : Continuous (fun q : Fk × (Fin k → E) ↦ q.1 q.2) := by
    refine (show Continuous (fun q : Fk × (Fin k → E) ↦
        ∑ r : Fin dF, (bF.coord r).toContinuousLinearMap q.1 * (bF r) q.2) from by
        fun_prop).congr fun q ↦ ?_
    conv_rhs => rw [← bF.sum_repr q.1]
    rw [ContinuousAlternatingMap.sum_apply]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul]; rfl
  let ψf : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ := fun x ↦ ψ x
  have hev_cont (u : Fin k → Fin m) : ContinuousOn
      (fun x : M ↦ (ψf x).compContinuousLinearMap
        (e.orthonormalFrameAt c b x :
          EuclideanSpace ℝ (Fin m) →L[ℝ] TangentSpace I x) (b ∘ u)) e.baseSet := by
    refine (heval.comp_continuousOn
      (hcoordA.prodMk (continuousOn_pi.2 fun i ↦ hvec (u i)))).congr fun x hx ↦ ?_
    have hA_eq : (eA ⟨x, ψ x⟩).2 = (ψf x).compContinuousLinearMap (e.symmL ℝ x) := by
      simpa only [Fk, Vk, eA, e, ψf] using
        FiberBundle.trivializationAt_continuousAlternatingMap_apply_snd x₀ (ψ x)
    dsimp only [Function.comp_apply]
    rw [hA_eq, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1; funext i
    dsimp only [Function.comp_apply]
    rw [← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hx, e.symmL_continuousLinearMapAt hx]
    rfl
  have hcomp_cont : ContinuousOn (fun x : M ↦ (ψf x).compContinuousLinearMap
      (e.orthonormalFrameAt c b x :
        EuclideanSpace ℝ (Fin m) →L[ℝ] TangentSpace I x)) e.baseSet := by
    have hrng : ContinuousOn (fun x : M ↦ (⟨ev ((ψf x).compContinuousLinearMap
        (e.orthonormalFrameAt c b x :
          EuclideanSpace ℝ (Fin m) →L[ℝ] TangentSpace I x)),
        LinearMap.mem_range_self ev _⟩ : LinearMap.range ev)) e.baseSet := by
      rw [Topology.IsInducing.subtypeVal.continuousOn_iff]; exact continuousOn_pi.2 hev_cont
    exact (eqv.symm.toLinearMap.continuous_of_finiteDimensional.comp_continuousOn hrng).congr
      fun _ _ ↦ (eqv.symm_apply_apply _).symm
  exact ((continuous_norm.comp_continuousOn hcomp_cont).congr fun x _ ↦
    (ContinuousAlternatingMap.opNorm_comp_linearIsometryEquiv (ψf x)
      (e.orthonormalFrameAt c b x)).symm).continuousAt
      (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x₀))

private lemma exists_unitComass_continuousForm_extend [CompactSpace M] [T2Space M]
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (x₀ : M)
    (α₀ : TangentSpace I x₀ [⋀^Fin k]→L[ℝ] ℝ) (hα₀ : ‖α₀‖ ≤ 1) :
    ∃ ρ : ContinuousForm I M k, (∀ x : M, ‖ρ x‖ ≤ 1) ∧ ρ x₀ = α₀ := by
  obtain ⟨ψ, hψ⟩ := exists_continuousForm_extend_point x₀ α₀
  let s : C(M, ℝ) := ⟨fun x ↦ (max 1 ‖ψ x‖)⁻¹,
    (continuous_const.max (continuous_continuousForm_opNorm o ψ)).inv₀
      fun x ↦ (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'⟩
  refine ⟨ContinuousForm.funSMul s ψ, fun x ↦ ?_, ?_⟩
  · rw [ContinuousForm.funSMul_apply]
    dsimp only [s, ContinuousMap.coe_mk]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_trans zero_le_one (le_max_left _ _)))]
    have hmax_pos : 0 < max 1 ‖ψ x‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    rw [← div_eq_inv_mul, div_le_one hmax_pos]
    exact le_max_right 1 ‖ψ x‖
  · rw [ContinuousForm.funSMul_apply]
    change (max 1 ‖ψ x₀‖)⁻¹ • ψ x₀ = α₀
    rw [hψ, max_eq_left hα₀, inv_one, one_smul]

end CalibrationHelpers

section AeNonpos

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private lemma ae_nonpos_of_forall_continuous_zero_one_integral_le [CompactSpace M] [T2Space M]
    {g : M → ℝ} (hg : let _ : MeasurableSpace M := borel M; Integrable g (manifoldMeasure I M))
    (hint : ∀ f : C(M, ℝ), (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) →
      @MeasureTheory.integral M ℝ _ _ (borel M) (manifoldMeasure I M)
        (fun x ↦ f x * g x) ≤ 0) :
    ∀ᵐ x ∂(manifoldMeasure I M), g x ≤ 0 := by
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  have _ : IsFiniteMeasure (manifoldMeasure I M) := isFiniteMeasure_manifoldMeasure
  let μ := manifoldMeasure I M
  have _ : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let _ : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  let g' : M → ℝ := hg.aestronglyMeasurable.mk g
  have hgg' : g =ᵐ[μ] g' := hg.aestronglyMeasurable.ae_eq_mk
  have hg'_meas : Measurable g' := hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg'_int : Integrable g' μ := hg.congr hgg'
  by_contra hnot
  have hpos_set : 0 < μ {x : M | 0 < g' x} := by
    by_contra h0
    have hae0 : ∀ᵐ x ∂μ, g' x ≤ 0 := by
      rw [ae_iff]; simpa only [not_le] using nonpos_iff_eq_zero.mp (not_lt.mp h0)
    exact hnot (by filter_upwards [hgg', hae0] with y hy1 hy2; exact hy1 ▸ hy2)
  have hunion : {x : M | 0 < g' x} = ⋃ n : ℕ, {x : M | ((n : ℝ) + 1)⁻¹ ≤ g' x} := by
    ext x; simp only [Set.mem_ofPred_eq, mem_iUnion]
    exact ⟨fun hx ↦ (exists_nat_one_div_lt hx).imp fun n hn ↦ by
        simpa only [one_div] using hn.le,
      fun ⟨n, hn⟩ ↦ lt_of_lt_of_le (by positivity) hn⟩
  rw [hunion] at hpos_set
  obtain ⟨N, hN_pos⟩ : ∃ N : ℕ, 0 < μ {x : M | ((N : ℝ) + 1)⁻¹ ≤ g' x} := by
    by_contra! h0
    exact hpos_set.ne' (measure_iUnion_null fun n ↦ nonpos_iff_eq_zero.mp (h0 n))
  let A : Set M := {x : M | ((N : ℝ) + 1)⁻¹ ≤ g' x}
  obtain ⟨K, hKA, hK_closed, hK_diff⟩ :=
    (measurableSet_le measurable_const hg'_meas).exists_isClosed_sdiff_lt (measure_ne_top μ A)
      hN_pos.ne'
  have hK_pos : 0 < μ K := by
    by_contra! h0
    have hsub : A ⊆ (A \ K) ∪ K := fun x hx ↦ by
      by_cases hxK : x ∈ K <;> [exact Or.inr hxK; exact Or.inl ⟨hx, hxK⟩]
    have hle : μ A ≤ μ (A \ K) + μ K :=
      (measure_mono (μ := μ) hsub).trans (measure_union_le (μ := μ) (A \ K) K)
    rw [nonpos_iff_eq_zero.mp h0, add_zero] at hle
    exact not_lt_of_ge hle hK_diff
  have hK_ne : K.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty.mp hempty, measure_empty] at hK_pos
    exact lt_irrefl 0 hK_pos
  let f : ℕ → C(M, ℝ) := fun n ↦
    ⟨fun x ↦ max 0 (1 - ((n : ℝ) + 1) * Metric.infDist x K), by fun_prop⟩
  have hf_icc (n : ℕ) (x : M) : f n x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (by
      have hnn : 0 ≤ ((n : ℝ) + 1) * Metric.infDist x K := mul_nonneg (by positivity)
        Metric.infDist_nonneg
      linarith)⟩
  have htend_int : Tendsto (fun n : ℕ ↦ ∫ x, (f n) x * g' x ∂μ) atTop
      (𝓝 (∫ x, K.indicator g' x ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun x ↦ ‖g' x‖)
      (fun n ↦ (f n).continuous.aestronglyMeasurable.mul hg'_meas.aestronglyMeasurable)
      hg'_int.norm (fun n ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_icc n x).1, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (abs_nonneg _) (hf_icc n x).2)
      (Eventually.of_forall fun x ↦ by
        by_cases hx : x ∈ K
        · rw [K.indicator_of_mem hx]
          have hdist : Metric.infDist x K = 0 := (hK_closed.mem_iff_infDist_zero hK_ne).mp hx
          have heq : (fun n : ℕ ↦ (f n) x * g' x) = fun _ ↦ g' x := funext fun n ↦ by
            dsimp only [f, ContinuousMap.coe_mk]
            rw [hdist, mul_zero, sub_zero, max_eq_right zero_le_one, one_mul]
          rw [heq]; exact tendsto_const_nhds
        · rw [K.indicator_of_notMem hx]
          have hdist_pos : 0 < Metric.infDist x K := lt_of_le_of_ne Metric.infDist_nonneg
            fun h0 ↦ hx ((hK_closed.mem_iff_infDist_zero hK_ne).mpr h0.symm)
          obtain ⟨M₀, hM₀⟩ := exists_nat_gt (Metric.infDist x K)⁻¹
          refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨M₀, fun n hn ↦ ?_⟩)
          have hmul : 1 ≤ ((n : ℝ) + 1) * Metric.infDist x K :=
            ((inv_lt_iff_one_lt_mul₀ hdist_pos).mp (hM₀.trans_le (le_trans (Nat.cast_le.mpr hn)
              (le_add_of_nonneg_right zero_le_one)))).le
          dsimp only [f, ContinuousMap.coe_mk]; rw [max_eq_left (by linarith), zero_mul])
  have hlim_pos : 0 < ∫ x, K.indicator g' x ∂μ := by
    rw [integral_indicator hK_closed.measurableSet]
    have hmono := setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ K))
      hg'_int.integrableOn hK_closed.measurableSet fun x hx ↦ hKA hx
    simp only [setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def] at hmono
    exact (mul_pos (inv_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg N) zero_lt_one))
      (ENNReal.toReal_pos hK_pos.ne' (measure_ne_top μ K))).trans_le hmono
  obtain ⟨n, hn⟩ := (htend_int.eventually (lt_mem_nhds hlim_pos)).exists
  have hle0 := hint (f n) (hf_icc n)
  have hcongr : ∫ x, (f n) x * g x ∂μ = ∫ x, (f n) x * g' x ∂μ :=
    integral_congr_ae (hgg'.mono fun x hx ↦ congrArg ((f n) x * ·) hx)
  rw [hcongr] at hle0
  exact not_lt_of_ge hle0 hn

end AeNonpos

/-! ### Section 2: Calibration Cone Structure, Calibrated Currents, and Proposition 2.8 -/

section Calibrations

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [CompactSpace M] {m k l : ℕ}

/-- The fiberwise calibration cone structure `Λ_φ(x) = {v | φ(x) ∧ v = ‖v‖_mass vol_x}` of a
calibration `φ`. -/
def calibrationConeStructure (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (φ : Calibration I M k) : ConeStructure I M l where
  fiber x :=
    let _ := o.fact_finrank_tangentSpace x
    (o.orientationAt x).calibrationPointedCone
      (hkl.trans (o.fact_finrank_tangentSpace x).out.symm)
      (ContinuousForm.ofSmoothForm φ.toSmoothForm x) (φ.opNorm_le_one x)
  isClosed_totalSpace := by
    have heq :
        {p : Bundle.TotalSpace (E [⋀^Fin l]→L[ℝ] ℝ)
            (fun x : M ↦ TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ) |
          p.2 ∈
            (let _ := o.fact_finrank_tangentSpace p.1
            (o.orientationAt p.1).calibrationPointedCone
              (hkl.trans (o.fact_finrank_tangentSpace p.1).out.symm)
              (ContinuousForm.ofSmoothForm φ.toSmoothForm p.1) (φ.opNorm_le_one p.1))} =
          {p : Bundle.TotalSpace (E [⋀^Fin l]→L[ℝ] ℝ)
              (fun x : M ↦ TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ) |
            (let _ := o.fact_finrank_tangentSpace p.1
            topFormCoeff (o.orientationAt p.1)
              (hkl.trans (o.fact_finrank_tangentSpace p.1).out.symm)
              (((ContinuousForm.ofSmoothForm φ.toSmoothForm) p.1).wedge p.2)) = p.2.massNorm} := by
      ext p
      let _ := o.fact_finrank_tangentSpace p.1
      simp only [Set.mem_ofPred_eq, Orientation.mem_calibrationPointedCone]
    rw [heq]
    exact isClosed_eq
      (continuous_totalSpace_topFormCoeff_wedge o hkl (ContinuousForm.ofSmoothForm φ.toSmoothForm))
      (continuous_totalSpace_massNorm o)
  isCompact_support := isClosed_closure.isCompact
  isCompactConvexCone_fiber x := by
    let _ := o.fact_finrank_tangentSpace x
    rw [isCompactConvexCone_def]
    exact (o.orientationAt x).exists_strongDual_pos_and_isCompact_calibrationPointedCone
      (hkl.trans (o.fact_finrank_tangentSpace x).out.symm)
      (ContinuousForm.ofSmoothForm φ.toSmoothForm x) (φ.opNorm_le_one x)

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
@[simp]
theorem calibrationConeStructure_fiber (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (φ : Calibration I M k) (x : M) :
    (calibrationConeStructure o hkl φ).fiber x =
      let _ := o.fact_finrank_tangentSpace x
      (o.orientationAt x).calibrationPointedCone
        (hkl.trans (o.fact_finrank_tangentSpace x).out.symm)
        (ContinuousForm.ofSmoothForm φ.toSmoothForm x) (φ.opNorm_le_one x) := by
  simp only [calibrationConeStructure]

/-- Pointed cone of calibrated `L²` forms (`hodgeL2SectionRep o hlk w x ∈ Λ_φ(x)` a.e.). -/
def calibratedHodgeL2Cone [NeZero m] (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (hlk : l + k = m) (φ : Calibration I M k) :
    PointedCone ℝ (TauCeti.HodgeL2 o hlk) :=
  positiveHodgeL2Cone o hlk (calibrationConeStructure o hkl φ)

theorem mem_calibratedHodgeL2Cone_iff [NeZero m] (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (hlk : l + k = m) (φ : Calibration I M k)
    (w : TauCeti.HodgeL2 o hlk) :
    w ∈ calibratedHodgeL2Cone o hkl hlk φ ↔
      ∀ᵐ x ∂(manifoldMeasure I M),
        let _ := o.fact_finrank_tangentSpace x
        topFormCoeff (o.orientationAt x) (hkl.trans (o.fact_finrank_tangentSpace x).out.symm)
          ((ContinuousForm.ofSmoothForm φ.toSmoothForm x).wedge
            (hodgeL2SectionRep o hlk w x)) =
          (hodgeL2SectionRep o hlk w x).massNorm := by
  simp only [calibratedHodgeL2Cone, mem_positiveHodgeL2Cone_iff, calibrationConeStructure,
    Orientation.mem_calibrationPointedCone]

/-- `calibratedHodgeL2Cone` is closed in the `L²` Hilbert norm topology. -/
theorem isClosed_calibratedHodgeL2Cone [NeZero m] (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (hlk : l + k = m) (φ : Calibration I M k) :
    IsClosed (calibratedHodgeL2Cone o hkl hlk φ : Set (TauCeti.HodgeL2 o hlk)) :=
  isClosed_positiveHodgeL2Cone o hlk (calibrationConeStructure o hkl φ)

/-- The pointed cone of *calibrated currents*
`C_φ := positiveCurrents (calibrationConeStructure φ)`. -/
def calibratedCurrents [NeZero m] (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (hlk : l + k = m) (φ : Calibration I M k) :
    PointedCone ℝ (CurrentSpace I M k) :=
  positiveCurrents o hkl hlk (calibrationConeStructure o hkl φ)

theorem mem_calibratedCurrents_iff [NeZero m] (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (hlk : l + k = m) (φ : Calibration I M k) (T : CurrentSpace I M k) :
    T ∈ calibratedCurrents o hkl hlk φ ↔
      T ∈ positiveCurrents o hkl hlk (calibrationConeStructure o hkl φ) :=
  Iff.rfl

/-- **Crucial compatibility characterization**: an `L²` form `w` induces a calibrated current if
and only if `w ∈ calibratedHodgeL2Cone o hkl hlk φ`. -/
theorem currentOfHodgeL2_mem_calibratedCurrents_iff [T2Space M] [NeZero m]
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (hlk : l + k = m)
    (φ : Calibration I M k) (w : TauCeti.HodgeL2 o hlk) :
    currentOfHodgeL2 o hkl hlk w ∈ calibratedCurrents o hkl hlk φ ↔
      w ∈ calibratedHodgeL2Cone o hkl hlk φ := by
  refine ⟨?_, fun hw ↦ currentOfHodgeL2_mem_positiveCurrents_of_mem o hkl hlk _ hw⟩
  rw [mem_calibratedCurrents_iff, mem_positiveCurrents_iff]
  rintro ⟨u, hu, ht⟩
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  let μ := manifoldMeasure I M
  let φ₀ : ContinuousForm I M k := ContinuousForm.ofSmoothForm φ.toSmoothForm
  have hdom_global : ∀ ρ : ContinuousForm I M k, (∀ x : M, ‖ρ x‖ ≤ 1) →
      currentOfHodgeL2 o hkl hlk w ρ ≤ currentOfHodgeL2 o hkl hlk w φ₀ := fun ρ hρ1 ↦ by
    have hseq_le (i : ℕ) :
        currentOfHodgeL2 o hkl hlk (u i) ρ ≤ currentOfHodgeL2 o hkl hlk (u i) φ₀ := by
      rw [currentOfHodgeL2_apply, currentOfHodgeL2_apply,
        continuousFormHodgePairing_eq_integral_hodgeL2SectionRep,
        continuousFormHodgePairing_eq_integral_hodgeL2SectionRep]
      have hui := (mem_calibratedHodgeL2Cone_iff o hkl hlk φ (u i)).mp (hu i)
      have hmass_eq : ∫ x, (hodgeL2SectionRep o hlk (u i) x).massNorm ∂μ =
          ∫ x,
            let _ := o.fact_finrank_tangentSpace x
            topFormCoeff (o.orientationAt x) (hkl.trans (o.fact_finrank_tangentSpace x).out.symm)
              ((φ₀ x).wedge (hodgeL2SectionRep o hlk (u i) x)) ∂μ :=
        integral_congr_ae (hui.mono fun x hx ↦ hx.symm)
      rw [← hmass_eq]
      refine integral_mono (integrable_topFormCoeff_wedge_hodgeL2SectionRep o hkl hlk ρ (u i))
        (integrable_massNorm_hodgeL2SectionRep o hlk (u i)) fun x ↦ ?_
      let _ := o.fact_finrank_tangentSpace x
      exact (le_abs_self _).trans
        ((Orientation.abs_topFormCoeff_wedge_le_comass_mul_massNorm (o.orientationAt x)
          (hkl.trans (o.fact_finrank_tangentSpace x).out.symm) (ρ x)
          (hodgeL2SectionRep o hlk (u i) x)).trans
          (mul_le_of_le_one_left (ContinuousAlternatingMap.massNorm_nonneg _) (hρ1 x)))
    exact le_of_tendsto_of_tendsto ((WeakDual.eval_continuous ρ).continuousAt.tendsto.comp ht)
      ((WeakDual.eval_continuous φ₀).continuousAt.tendsto.comp ht) (Eventually.of_forall hseq_le)
  let S₀ : Set (ContinuousForm I M k) := {ρ : ContinuousForm I M k | ∀ x : M, ‖ρ x‖ ≤ 1}
  have _ : Nonempty S₀ := ⟨⟨0, fun x ↦ by simp⟩⟩
  have _ : SecondCountableTopology (ContinuousForm I M k) :=
    UniformSpace.secondCountable_of_separable _
  let ρseq : ℕ → S₀ := TopologicalSpace.denseSeq S₀
  have hae_n (n : ℕ) : ∀ᵐ x ∂μ,
      let _ := o.fact_finrank_tangentSpace x
      topFormCoeff (o.orientationAt x) (hkl.trans (o.fact_finrank_tangentSpace x).out.symm)
        (((ρseq n).1 x).wedge (hodgeL2SectionRep o hlk w x)) ≤
      topFormCoeff (o.orientationAt x) (hkl.trans (o.fact_finrank_tangentSpace x).out.symm)
        ((φ₀ x).wedge (hodgeL2SectionRep o hlk w x)) := by
    let ρn : ContinuousForm I M k := (ρseq n).1
    let g : M → ℝ := fun x ↦
      let _ := o.fact_finrank_tangentSpace x
      topFormCoeff (o.orientationAt x) (hkl.trans (o.fact_finrank_tangentSpace x).out.symm)
        ((ρn x).wedge (hodgeL2SectionRep o hlk w x)) -
      topFormCoeff (o.orientationAt x) (hkl.trans (o.fact_finrank_tangentSpace x).out.symm)
        ((φ₀ x).wedge (hodgeL2SectionRep o hlk w x))
    have hg_int : Integrable g μ :=
      (integrable_topFormCoeff_wedge_hodgeL2SectionRep o hkl hlk ρn w).sub
        (integrable_topFormCoeff_wedge_hodgeL2SectionRep o hkl hlk φ₀ w)
    have htest (f : C(M, ℝ)) (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) : ∫ x, f x * g x ∂μ ≤ 0 := by
      let η : ContinuousForm I M k :=
        ContinuousForm.funSMul ((1 : C(M, ℝ)) - f) φ₀ + ContinuousForm.funSMul f ρn
      have hη_bound (x : M) : ‖η x‖ ≤ 1 := by
        have hηx : η x = (1 - f x) • φ₀ x + f x • ρn x := by
          simp only [η, ContinuousForm.add_apply, ContinuousForm.funSMul_apply]; rfl
        rw [hηx]
        calc ‖(1 - f x) • φ₀ x + f x • ρn x‖
            ≤ ‖(1 - f x) • φ₀ x‖ + ‖f x • ρn x‖ := norm_add_le _ _
          _ = (1 - f x) * ‖φ₀ x‖ + f x * ‖ρn x‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (hf x).2),
                Real.norm_of_nonneg (hf x).1]
          _ ≤ (1 - f x) * 1 + f x * 1 := by
              gcongr; exacts [sub_nonneg.mpr (hf x).2, φ.opNorm_le_one x, (hf x).1, (ρseq n).2 x]
          _ = 1 := by ring
      have hle := hdom_global η hη_bound
      rw [currentOfHodgeL2_apply, currentOfHodgeL2_apply,
        continuousFormHodgePairing_eq_integral_hodgeL2SectionRep,
        continuousFormHodgePairing_eq_integral_hodgeL2SectionRep] at hle
      have hdiff_eq : (fun x ↦ f x * g x) = fun x ↦
          (let _ := o.fact_finrank_tangentSpace x
           topFormCoeff (o.orientationAt x) (hkl.trans (o.fact_finrank_tangentSpace x).out.symm)
             ((η x).wedge (hodgeL2SectionRep o hlk w x))) -
          (let _ := o.fact_finrank_tangentSpace x
           topFormCoeff (o.orientationAt x) (hkl.trans (o.fact_finrank_tangentSpace x).out.symm)
             ((φ₀ x).wedge (hodgeL2SectionRep o hlk w x))) := funext fun x ↦ by
        let _ := o.fact_finrank_tangentSpace x
        have hηx : η x = (1 - f x) • φ₀ x + f x • ρn x := by
          simp only [η, ContinuousForm.add_apply, ContinuousForm.funSMul_apply]; rfl
        rw [hηx, ContinuousAlternatingMap.wedge_add_left,
          ContinuousAlternatingMap.wedge_smul_left, ContinuousAlternatingMap.wedge_smul_left,
          topFormCoeff_add, topFormCoeff_smul, topFormCoeff_smul]
        dsimp only [g]; ring
      rw [hdiff_eq, integral_sub (integrable_topFormCoeff_wedge_hodgeL2SectionRep o hkl hlk η w)
        (integrable_topFormCoeff_wedge_hodgeL2SectionRep o hkl hlk φ₀ w)]
      linarith
    exact (ae_nonpos_of_forall_continuous_zero_one_integral_le hg_int htest).mono
      fun _ hx ↦ sub_nonpos.mp hx
  rw [mem_calibratedHodgeL2Cone_iff]
  filter_upwards [ae_all_iff.mpr hae_n] with x hx
  let _ := o.fact_finrank_tangentSpace x
  refine le_antisymm
    (Orientation.topFormCoeff_wedge_le_massNorm_of_opNorm_le_one (o.orientationAt x)
      (hkl.trans (o.fact_finrank_tangentSpace x).out.symm) (φ.opNorm_le_one x)
      (hodgeL2SectionRep o hlk w x)) ?_
  let V := TangentSpace I x
  let R : ℝ := topFormCoeff (o.orientationAt x)
    (hkl.trans (o.fact_finrank_tangentSpace x).out.symm)
    ((φ₀ x).wedge (hodgeL2SectionRep o hlk w x))
  have hα_bound : ∀ α : V [⋀^Fin k]→L[ℝ] ℝ, ‖α‖ ≤ 1 →
      topFormCoeff (o.orientationAt x) (hkl.trans (o.fact_finrank_tangentSpace x).out.symm)
        (α.wedge (hodgeL2SectionRep o hlk w x)) ≤ R := by
    intro α hα
    obtain ⟨ρ, hρS, hρx⟩ := exists_unitComass_continuousForm_extend o x α hα
    by_contra! hgt
    set δ : ℝ := topFormCoeff (o.orientationAt x)
      (hkl.trans (o.fact_finrank_tangentSpace x).out.symm)
      (α.wedge (hodgeL2SectionRep o hlk w x)) - R
    have hδ_pos : 0 < δ := sub_pos.mpr hgt
    let ε : ℝ := δ / ((hodgeL2SectionRep o hlk w x).massNorm + 1)
    have hε_pos : 0 < ε := div_pos hδ_pos (add_pos_of_nonneg_of_pos
      (ContinuousAlternatingMap.massNorm_nonneg _) zero_lt_one)
    obtain ⟨n, hn⟩ := Metric.mem_closure_range_iff.mp
      ((TopologicalSpace.denseRange_denseSeq S₀) ⟨ρ, hρS⟩) ε hε_pos
    have hdist : ‖ρ - (ρseq n).1‖ < ε := by
      simpa only [Subtype.dist_eq, dist_eq_norm, norm_sub_rev] using hn
    have herr : topFormCoeff (o.orientationAt x)
          (hkl.trans (o.fact_finrank_tangentSpace x).out.symm)
          ((ρ x - (ρseq n).1 x).wedge (hodgeL2SectionRep o hlk w x)) ≤
        ‖ρ - (ρseq n).1‖ * (hodgeL2SectionRep o hlk w x).massNorm :=
      (le_abs_self _).trans
        ((Orientation.abs_topFormCoeff_wedge_le_comass_mul_massNorm (o.orientationAt x)
          (hkl.trans (o.fact_finrank_tangentSpace x).out.symm) _ _).trans
          (mul_le_mul_of_nonneg_right
            (by simpa only [ContinuousForm.sub_apply] using
              ContinuousForm.opNorm_apply_le_norm (ρ - (ρseq n).1) x)
            (ContinuousAlternatingMap.massNorm_nonneg _)))
    have hsplit : topFormCoeff (o.orientationAt x)
          (hkl.trans (o.fact_finrank_tangentSpace x).out.symm)
          ((ρ x).wedge (hodgeL2SectionRep o hlk w x)) =
        topFormCoeff (o.orientationAt x) (hkl.trans (o.fact_finrank_tangentSpace x).out.symm)
          (((ρseq n).1 x).wedge (hodgeL2SectionRep o hlk w x)) +
        topFormCoeff (o.orientationAt x) (hkl.trans (o.fact_finrank_tangentSpace x).out.symm)
          ((ρ x - (ρseq n).1 x).wedge (hodgeL2SectionRep o hlk w x)) := by
      rw [← topFormCoeff_add, ← ContinuousAlternatingMap.wedge_add_left, add_sub_cancel]
    have hmul_lt : ‖ρ - (ρseq n).1‖ * (hodgeL2SectionRep o hlk w x).massNorm < δ :=
      (mul_le_mul_of_nonneg_right hdist.le (ContinuousAlternatingMap.massNorm_nonneg _)).trans_lt
        ((mul_lt_mul_of_pos_left (lt_add_one _) hε_pos).trans_eq
          (div_mul_cancel₀ _ (add_pos_of_nonneg_of_pos
            (ContinuousAlternatingMap.massNorm_nonneg _) zero_lt_one).ne'))
    have hle_lt : topFormCoeff (o.orientationAt x)
        (hkl.trans (o.fact_finrank_tangentSpace x).out.symm)
        (α.wedge (hodgeL2SectionRep o hlk w x)) < R + δ := by
      rw [← hρx, hsplit]; linarith [hx n, herr, hmul_lt]
    dsimp only [δ] at hle_lt; linarith
  have hR_nn : 0 ≤ R := by
    have h0 := hα_bound 0 (by simp)
    rwa [← zero_smul ℝ (0 : V [⋀^Fin k]→L[ℝ] ℝ), ContinuousAlternatingMap.wedge_smul_left,
      zero_smul, topFormCoeff_zero] at h0
  let ξ := (TauCeti.alternatingFormEquiv V l).symm (hodgeL2SectionRep o hlk w x)
  rw [ContinuousAlternatingMap.massNorm_def, exteriorPower.massNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hR_nn fun β ↦ ?_
  rw [Real.norm_eq_abs]
  by_cases hβ0 : β = 0
  · subst hβ0; simp
  · have hβ_pos : 0 < ‖β‖ := norm_pos_iff.mpr hβ0
    let β₁ : V [⋀^Fin l]→L[ℝ] ℝ := ‖β‖⁻¹ • β
    have hβ₁_norm : ‖β₁‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hβ_pos.le), inv_mul_cancel₀ hβ_pos.ne']
    let α₁ : V [⋀^Fin k]→L[ℝ] ℝ :=
      invFormHodgeStar (o.orientationAt x) (hkl.trans (o.fact_finrank_tangentSpace x).out.symm) β₁
    have hα₁_norm : ‖α₁‖ ≤ 1 := by
      dsimp only [α₁]
      rw [invFormHodgeStar_eq_smul_formHodgeStar, norm_smul, Real.norm_eq_abs, abs_pow, abs_neg,
        abs_one, one_pow, one_mul, Orientation.norm_formHodgeStar, hβ₁_norm]
    have hp : exteriorPower.formDualEquiv ℝ V l ξ β₁ = topFormCoeff (o.orientationAt x)
        (hkl.trans (o.fact_finrank_tangentSpace x).out.symm)
        (α₁.wedge (hodgeL2SectionRep o hlk w x)) := by
      dsimp only [α₁]; rw [topFormCoeff_invFormHodgeStar_wedge_eq_inner]
      conv_lhs => rw [← (TauCeti.alternatingFormEquiv V l).apply_symm_apply β₁]
      rw [exteriorPower.formDualEquiv_alternatingFormEquiv,
        ← TauCeti.alternatingFormInner_alternatingFormEquiv,
        LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
        TauCeti.alternatingFormInner_comm]
    have hpair_pos : exteriorPower.formDualEquiv ℝ V l ξ β₁ ≤ R := hp ▸ hα_bound α₁ hα₁_norm
    have hpair_neg : -(exteriorPower.formDualEquiv ℝ V l ξ β₁) ≤ R := by
      have hneg_eq : -(exteriorPower.formDualEquiv ℝ V l ξ β₁) =
          topFormCoeff (o.orientationAt x) (hkl.trans (o.fact_finrank_tangentSpace x).out.symm)
            ((-α₁).wedge (hodgeL2SectionRep o hlk w x)) := by
        rw [hp, ← neg_one_smul ℝ α₁, ContinuousAlternatingMap.wedge_smul_left,
          topFormCoeff_smul, neg_one_mul]
      rw [hneg_eq]
      exact hα_bound (-α₁) (by simpa only [norm_neg] using hα₁_norm)
    have hscale : |exteriorPower.formDualEquiv ℝ V l ξ β| =
        ‖β‖ * |exteriorPower.formDualEquiv ℝ V l ξ β₁| := by
      have hβ_eq : β = ‖β‖ • β₁ := by
        dsimp only [β₁]; rw [smul_smul, mul_inv_cancel₀ hβ_pos.ne', one_smul]
      conv_lhs => rw [hβ_eq, map_smul, smul_eq_mul, abs_mul, abs_of_nonneg hβ_pos.le]
    rw [hscale, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, hpair_pos⟩) (norm_nonneg β)

/-- Norm bound `‖WeakDual.toStrongDual T‖ ≤ T φ` for any calibrated current `T ∈ C_φ`. -/
theorem norm_toStrongDual_le_of_mem_calibratedCurrents [T2Space M] [NeZero m]
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (hlk : l + k = m)
    (φ : Calibration I M k) {T : CurrentSpace I M k}
    (hT : T ∈ calibratedCurrents o hkl hlk φ) :
    ‖WeakDual.toStrongDual T‖ ≤ T (ContinuousForm.ofSmoothForm φ.toSmoothForm) := by
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  let φ₀ : ContinuousForm I M k := ContinuousForm.ofSmoothForm φ.toSmoothForm
  obtain ⟨u, hu, ht⟩ := (mem_positiveCurrents_iff o hkl hlk _ _).mp hT
  have hmass (i : ℕ) : currentOfHodgeL2 o hkl hlk (u i) φ₀ = l1MassNorm o hlk (u i) := by
    rw [currentOfHodgeL2_apply, continuousFormHodgePairing_eq_integral_hodgeL2SectionRep,
      l1MassNorm_def]
    exact integral_congr_ae (((mem_calibratedHodgeL2Cone_iff o hkl hlk φ (u i)).mp (hu i)).mono
      fun x hx ↦ hx)
  have hu_bound (i : ℕ) (ρ : ContinuousForm I M k) :
      |currentOfHodgeL2 o hkl hlk (u i) ρ| ≤ (currentOfHodgeL2 o hkl hlk (u i) φ₀) * ‖ρ‖ := by
    rw [currentOfHodgeL2_apply, hmass i, mul_comm]
    exact abs_continuousFormHodgePairing_le_l1MassNorm o hkl hlk ρ (u i)
  have hφ_lim : Tendsto (fun i ↦ currentOfHodgeL2 o hkl hlk (u i) φ₀) atTop (𝓝 (T φ₀)) :=
    (WeakDual.eval_continuous φ₀).continuousAt.tendsto.comp ht
  have hφ_nn : 0 ≤ T φ₀ := ge_of_tendsto hφ_lim (Eventually.of_forall fun i ↦ by
    rw [hmass i]; exact l1MassNorm_nonneg o hlk (u i))
  refine ContinuousLinearMap.opNorm_le_bound _ hφ_nn fun ρ ↦ ?_
  change |T ρ| ≤ T φ₀ * ‖ρ‖
  exact le_of_tendsto_of_tendsto
    (continuous_abs.continuousAt.tendsto.comp
      ((WeakDual.eval_continuous ρ).continuousAt.tendsto.comp ht))
    (hφ_lim.mul tendsto_const_nhds) (Eventually.of_forall fun i ↦ hu_bound i ρ)

/-- **Proposition 2.8**: the calibrated currents `C_φ` form a weak-*
closed compact convex cone, with `φ` itself acting as an explicit transversal form whose unit slice
`{T | T(φ) = 1} ∩ C_φ` is weak-* compact. -/
theorem proposition_calcomp [T2Space M] [NeZero m]
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (hlk : l + k = m)
    (φ : Calibration I M k) :
    let φ₀ := ContinuousForm.ofSmoothForm φ.toSmoothForm
    IsClosed (calibratedCurrents o hkl hlk φ : Set (CurrentSpace I M k)) ∧
      (∀ T ∈ calibratedCurrents o hkl hlk φ, T ≠ 0 → 0 < T φ₀) ∧
      IsCompact ({T : CurrentSpace I M k | T φ₀ = 1} ∩
        (calibratedCurrents o hkl hlk φ : Set (CurrentSpace I M k))) ∧
      IsCompactConvexCone
        (calibratedCurrents o hkl hlk φ : ConvexCone ℝ (CurrentSpace I M k)) := by
  intro φ₀
  have hclosed : IsClosed (calibratedCurrents o hkl hlk φ : Set (CurrentSpace I M k)) :=
    isClosed_positiveCurrents o hkl hlk (calibrationConeStructure o hkl φ)
  have hpos : ∀ T ∈ calibratedCurrents o hkl hlk φ, T ≠ 0 → 0 < T φ₀ := fun T hT hne ↦
    (norm_pos_iff.mpr fun h0 ↦
      hne (WeakDual.toStrongDual.injective (h0.trans (map_zero _).symm))).trans_le
      (norm_toStrongDual_le_of_mem_calibratedCurrents o hkl hlk φ hT)
  have hslice_comp : IsCompact ({T : CurrentSpace I M k | T φ₀ = 1} ∩
      (calibratedCurrents o hkl hlk φ : Set (CurrentSpace I M k))) := by
    refine (WeakDual.isCompact_closedBall (0 : StrongCurrentSpace I M k) 1).of_isClosed_subset
      ((isClosed_singleton.preimage (WeakDual.eval_continuous φ₀)).inter hclosed) ?_
    rintro T ⟨hT1, hTC⟩
    rw [Set.mem_preimage, mem_closedBall_zero_iff]
    have hns := norm_toStrongDual_le_of_mem_calibratedCurrents o hkl hlk φ hTC
    have hTeq : T φ₀ = 1 := by simpa only [Set.mem_ofPred_eq] using hT1
    rwa [hTeq] at hns
  refine ⟨hclosed, hpos, hslice_comp, (isCompactConvexCone_def _).mpr ⟨currentEvalCLM φ₀,
    fun T hT hne ↦ by rw [currentEvalCLM_apply]; exact hpos T hT hne, ?_⟩⟩
  have heq : {T : CurrentSpace I M k | currentEvalCLM φ₀ T = 1} ∩
        ((calibratedCurrents o hkl hlk φ : ConvexCone ℝ (CurrentSpace I M k)) :
          Set (CurrentSpace I M k)) =
      {T : CurrentSpace I M k | T φ₀ = 1} ∩
        (calibratedCurrents o hkl hlk φ : Set (CurrentSpace I M k)) := by
    ext T
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, currentEvalCLM_apply]
    rfl
  rw [heq]
  exact hslice_comp

/-- A current `T : CurrentSpace I M k` is a *calibrated cycle* if `IsCycle T` and
`T ∈ calibratedCurrents o hkl hlk φ`. -/
def IsCalibratedCycle [NeZero m] (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (hlk : l + k = m) (φ : Calibration I M k)
    (T : CurrentSpace I M k) : Prop :=
  IsCycle T ∧ T ∈ calibratedCurrents o hkl hlk φ

theorem isCalibratedCycle_def [NeZero m] (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (hlk : l + k = m) (φ : Calibration I M k)
    (T : CurrentSpace I M k) :
    IsCalibratedCycle o hkl hlk φ T ↔
      IsCycle T ∧ T ∈ calibratedCurrents o hkl hlk φ :=
  Iff.rfl

theorem isClosed_isCalibratedCycle [T2Space M] [NeZero m]
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (hlk : l + k = m)
    (φ : Calibration I M k) :
    IsClosed {T : CurrentSpace I M k | IsCalibratedCycle o hkl hlk φ T} :=
  isClosed_isCycle.inter (isClosed_positiveCurrents o hkl hlk (calibrationConeStructure o hkl φ))

/-- An `L²` form `w : TauCeti.HodgeL2 o hlk` is an *$L^2$ calibrated cycle* if
`IsCycle (currentOfHodgeL2 o hkl hlk w)` and
`currentOfHodgeL2 o hkl hlk w ∈ calibratedCurrents o hkl hlk φ`. -/
def IsL2CalibratedCycle [NeZero m] (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (hlk : l + k = m) (φ : Calibration I M k)
    (w : TauCeti.HodgeL2 o hlk) : Prop :=
  IsCycle (currentOfHodgeL2 o hkl hlk w) ∧
    currentOfHodgeL2 o hkl hlk w ∈ calibratedCurrents o hkl hlk φ

theorem isL2CalibratedCycle_def [NeZero m] (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (hlk : l + k = m) (φ : Calibration I M k)
    (w : TauCeti.HodgeL2 o hlk) :
    IsL2CalibratedCycle o hkl hlk φ w ↔
      IsCycle (currentOfHodgeL2 o hkl hlk w) ∧
        currentOfHodgeL2 o hkl hlk w ∈ calibratedCurrents o hkl hlk φ :=
  Iff.rfl

theorem isL2CalibratedCycle_iff_isCycle_and_mem_calibratedHodgeL2Cone [T2Space M] [NeZero m]
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (hlk : l + k = m)
    (φ : Calibration I M k) (w : TauCeti.HodgeL2 o hlk) :
    IsL2CalibratedCycle o hkl hlk φ w ↔
      IsCycle (currentOfHodgeL2 o hkl hlk w) ∧ w ∈ calibratedHodgeL2Cone o hkl hlk φ := by
  rw [isL2CalibratedCycle_def, currentOfHodgeL2_mem_calibratedCurrents_iff]

theorem isL2Cycle_of_isL2CalibratedCycle [NeZero m]
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (hlk : l + k = m)
    (φ : Calibration I M k) {w : TauCeti.HodgeL2 o hlk}
    (hw : IsL2CalibratedCycle o hkl hlk φ w) :
    IsL2Cycle o hkl hlk (currentOfHodgeL2 o hkl hlk w) := by
  rw [isL2Cycle_def]
  exact ⟨hw.1, w, rfl⟩

end Calibrations

end Papers.arxiv_2312_11304

end
