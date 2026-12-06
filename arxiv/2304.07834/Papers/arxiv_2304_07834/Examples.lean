module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Schmidt, "Open Maps Preserve
   Stability", arXiv:2304.07834, https://arxiv.org/abs/2304.07834v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_07834.OpenMaps
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Geometry.Manifold.MFDeriv.Opens

/-!
# Examples of Stability Transfer and Completeness Counterexamples

Formalization of Examples 4.1 and 4.2 of James Schmidt, "Open Maps Preserve Stability"
(`arXiv:2304.07834`), together with counterexamples isolating completeness and precompactness across
Sections 3 and 4, in Lean with standard axioms.

## Source correspondence

* Example 4.1 (`OpenMaps.tex:263-269`): `cubicNonlinearVectorField`,
  `cubicNonlinearDynamicalSystem`, `isMIntegralCurveOn_cubicNonlinearVectorField`,
  `Ici_subset_maximalIntegralCurveInterval_cubicNonlinearVectorField`,
  `maximalIntegralCurve_cubicNonlinearVectorField_eq_of_nonneg`,
  `not_isCompleteVectorField_cubicNonlinearVectorField`, `sqrtExpOpen`, `decayRestrictedSqrtExp`,
  `Ici_subset_maximalIntegralCurveInterval_decayRestrictedSqrtExp`,
  `maximalIntegralCurve_decayRestrictedSqrtExp_eq_of_nonneg`,
  `not_isCompleteVectorField_decayRestrictedSqrtExp`, `exampleOneMap`,
  `log_one_div_sq_add_one_pos_iff`, `isSystemMap_exampleOneMap`, `isOpenMap_exampleOneMap`,
  `exampleOneMap_decay_eq_cubicNonlinearCurve`, `exampleOneMap_maximalIntegralCurve_eq`,
  `stability_maximalIntegralCurve_cubicNonlinear_one`, `stability_cubicNonlinear_one_via_openMap`,
  `stability_cubicNonlinear_one`.
* Example 4.2 (`OpenMaps.tex:273-279`): `posRealOpen`, `decayRestrictedPosReal`, `negLogMap`,
  `isCompleteVectorField_decayRestrictedPosReal`, `solutionMap_decayRestrictedPosReal_apply`,
  `isSystemMap_negLogMap`, `isOpenMap_negLogMap`, `isStableSystem_decayRestrictedPosReal`,
  `not_hasPrecompactForwardOrbitPoint_decayRestrictedPosReal`,
  `continuousAt_integralCurveSpaceMap_negLogMap`,
  `isStableSystem_unitTimeVectorField_via_negLogMap`.
* Completeness counterexamples:
  `reciprocalMap`, `invMetricPosReal`, `invMetricPosReal_toTopologicalSpace_eq`,
  `isBoundedPointWRT_standard_decayRestrictedPosReal_one`,
  `not_hasPrecompactForwardOrbitPoint_decayRestrictedPosReal_one`,
  `not_exists_standard_ball_subset_invMetric_ball_one`, `isSystemMap_reciprocalMap`,
  `isOpenMap_reciprocalMap`, `not_continuousAt_integralCurveSpace_map_reciprocalMap`,
  `not_isStablePoint_expandingLinearVectorField_one`.
-/

public section

open Bundle Filter Function Set TopologicalSpace
open scoped ContDiff Manifold Topology ENNReal NNReal

namespace Papers.arxiv_2304_07834

/-! ### Open submanifold vector-field restriction -/

section OpenSubmanifoldHelpers

private lemma contMDiffAt_restrictRealVectorField (U : Opens ℝ)
    (X : ContMDiffSection 𝓘(ℝ, ℝ) ℝ ∞ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type)) (x₀ : U) :
    ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun x : U ↦ TotalSpace.mk' ℝ x
        ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) x).symm (X x))) x₀ := by
  have hcomp := X.contMDiff.contMDiffAt.comp x₀
    (contMDiff_subtype_val (I := 𝓘(ℝ, ℝ)) (U := U)).contMDiffAt
  rw [Bundle.contMDiffAt_totalSpace_iff] at hcomp ⊢
  refine ⟨contMDiffAt_id, hcomp.2.congr_of_eventuallyEq ?_⟩
  let eU := trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ) : U → Type) x₀
  let eM := trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type) (x₀ : ℝ)
  filter_upwards [
    eU.open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ) : U → Type) x₀),
    continuousAt_subtype_val.eventually (eM.open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type) (x₀ : ℝ))),
    TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
      (I := 𝓘(ℝ, ℝ)) x₀] with y hyU hyM hsymm
  set v : TangentSpace 𝓘(ℝ, ℝ) y :=
    (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) y).symm (X y)
  have happ := hsymm (eU.continuousLinearMapAt ℝ y v)
  change TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) y
      (eU.symmL ℝ y (eU.continuousLinearMapAt ℝ y v)) =
    eM.symmL ℝ (y : ℝ) (eU.continuousLinearMapAt ℝ y v) at happ
  rw [eU.symmL_continuousLinearMapAt hyU v, ContinuousLinearEquiv.apply_symm_apply] at happ
  have h2 := congrArg (eM.continuousLinearMapAt ℝ (y : ℝ)) happ
  rw [eM.continuousLinearMapAt_symmL hyM, eM.continuousLinearMapAt_apply_of_mem (R := ℝ) hyM,
    eU.continuousLinearMapAt_apply_of_mem (R := ℝ) hyU] at h2; exact h2.symm

private lemma isMIntegralCurveOn_of_restrict {U : Opens ℝ}
    {X : ContMDiffSection 𝓘(ℝ, ℝ) ℝ ∞ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type)}
    {XU : ContMDiffSection 𝓘(ℝ, ℝ) ℝ ∞ (TangentSpace 𝓘(ℝ, ℝ) : U → Type)}
    (hXU : ∀ x : U,
      TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) x (XU x) = X x)
    {γ : ℝ → U} {s : Set ℝ}
    (hγ : ∀ t ∈ s, HasDerivAt (fun u : ℝ ↦ (γ u : ℝ)) (X (γ t)) t) :
    IsMIntegralCurveOn γ XU s := by
  intro t ht
  have hval : HasDerivAt ((Subtype.val : U → ℝ) ∘ γ) (X (γ t)) t := hγ t ht
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) γ t :=
    TauCeti.Manifold.mdifferentiableAt_subtype_val_comp_iff.mp
      hval.hasFDerivAt.differentiableAt.mdifferentiableAt
  let oneT : TangentSpace 𝓘(ℝ, ℝ) t := (1 : ℝ)
  have heq : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) γ t oneT = XU (γ t) := by
    have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ((Subtype.val : U → ℝ) ∘ γ) t oneT = X (γ t) := by
      rw [hval.hasFDerivAt.hasMFDerivAt.mfderiv]; exact one_smul ℝ (X (γ t))
    rw [TauCeti.Manifold.mfderiv_subtype_val_comp_apply] at h1
    apply (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) (γ t)).injective
    rw [hXU, TauCeti.Manifold.tangentSpaceOpenEquiv_apply]; exact h1
  have hmfd := hmd.hasMFDerivAt.hasMFDerivWithinAt (s := s)
  have hclm : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) γ t =
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (XU (γ t)) :=
    ContinuousLinearMap.ext fun v ↦ by
      let vR : ℝ := v
      calc mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) γ t v
          = vR • mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) γ t oneT := by
            rw [show v = vR • oneT from (mul_one vR).symm,
              (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) γ t).map_smul]
        _ = vR • XU (γ t) := by rw [heq]
        _ = ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (XU (γ t)) v := rfl
  rwa [hclm] at hmfd

private lemma isSystemMap_of_restrict {U : Opens ℝ}
    {X Y : ContMDiffSection 𝓘(ℝ, ℝ) ℝ ∞ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type)}
    {XU : ContMDiffSection 𝓘(ℝ, ℝ) ℝ ∞ (TangentSpace 𝓘(ℝ, ℝ) : U → Type)}
    (hXU : ∀ x : U,
      TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) x (XU x) = X x)
    {f : U → ℝ} {g : ℝ → ℝ} (hf : f = g ∘ Subtype.val)
    (hg_smooth : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ g U)
    (hg_deriv : ∀ x : U, ∃ g' : ℝ, HasDerivAt g g' (x : ℝ) ∧
      let vx : ℝ := X (x : ℝ); g' * vx = Y (g (x : ℝ))) :
    IsSystemMap 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f XU Y := by
  subst hf
  refine ⟨fun x ↦
      contMDiffAt_subtype_iff.mpr ((hg_smooth x.1 x.2).contMDiffAt (U.isOpen.mem_nhds x.2)),
    fun x ↦ ?_⟩
  obtain ⟨g', hg', hrel⟩ := hg_deriv x
  rw [TauCeti.Manifold.mfderiv_comp_subtype_val_apply, hg'.hasFDerivAt.hasMFDerivAt.mfderiv]
  let v : ℝ := XU x; let vx : ℝ := X (x : ℝ)
  have hv : v = vx :=
    (TauCeti.Manifold.tangentSpaceOpenEquiv_apply (I := 𝓘(ℝ, ℝ)) x (XU x)).symm.trans (hXU x)
  change v * g' = Y (g (x : ℝ)); rw [hv, mul_comm]; exact hrel

end OpenSubmanifoldHelpers

/-! ### Example 4.1: Open-map stability transfer into `(ℝ, -y^3)` -/

section ExampleOne

/-- The nonlinear cubic decay vector field `y ↦ -y ^ 3` on `ℝ`, governing `y' = -y^3`. -/
@[expose] noncomputable def cubicNonlinearVectorField :
    ContMDiffSection 𝓘(ℝ, ℝ) ℝ ∞ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type) where
  toFun y := -y ^ 3
  contMDiff_toFun := by exact contMDiff_vectorSpace_iff_contDiff.mpr ((contDiff_id.pow 3).neg)

@[simp, grind =]
theorem cubicNonlinearVectorField_apply (y : ℝ) : cubicNonlinearVectorField y = -y ^ 3 := rfl

/-- The incomplete continuous-time dynamical system `(ℝ, -y ^ 3)` in `DynamicalSystem`. -/
@[expose] noncomputable def cubicNonlinearDynamicalSystem : DynamicalSystem.{0} where
  ModelSpace := ℝ
  ChartSpace := ℝ
  model := 𝓘(ℝ, ℝ)
  Carrier := ℝ
  vectorField := cubicNonlinearVectorField

/-- For every `y₀ : ℝ`, `t ↦ y₀ / √(1 + 2 y₀² t)` is an integral curve of
`cubicNonlinearVectorField` on `{t : ℝ | 0 < 1 + 2 * y₀ ^ 2 * t}` (in particular for `t ≥ 0`). -/
theorem isMIntegralCurveOn_cubicNonlinearVectorField (y₀ : ℝ) :
    IsMIntegralCurveOn (fun t : ℝ ↦ y₀ / Real.sqrt (1 + 2 * y₀ ^ 2 * t))
      cubicNonlinearVectorField {t : ℝ | 0 < 1 + 2 * y₀ ^ 2 * t} := by
  intro t ht
  have hu_pos : 0 < 1 + 2 * y₀ ^ 2 * t := ht
  have hsqrt_pos : 0 < Real.sqrt (1 + 2 * y₀ ^ 2 * t) := Real.sqrt_pos.mpr hu_pos
  have hu_deriv : HasDerivAt (fun s : ℝ ↦ 1 + 2 * y₀ ^ 2 * s) (2 * y₀ ^ 2) t := by
    simpa only [id_eq, mul_one, zero_add] using
      ((hasDerivAt_id t).const_mul (2 * y₀ ^ 2)).const_add 1
  have hdiv_deriv : HasDerivAt (fun s : ℝ ↦ y₀ / Real.sqrt (1 + 2 * y₀ ^ 2 * s))
      (-(y₀ / Real.sqrt (1 + 2 * y₀ ^ 2 * t)) ^ 3) t := by
    refine ((hasDerivAt_const t y₀).div (hu_deriv.sqrt hu_pos.ne') hsqrt_pos.ne').congr_deriv ?_
    have hsq : Real.sqrt (1 + 2 * y₀ ^ 2 * t) ^ 2 = 1 + 2 * y₀ ^ 2 * t := Real.sq_sqrt hu_pos.le
    field_simp [hsqrt_pos.ne', hu_pos.ne']
    nlinarith [hsq]
  exact hdiv_deriv.hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt

private lemma Ioo_subset_cubicNonlinear_pos (y₀ t : ℝ) :
    Ioo (-1 / (2 * y₀ ^ 2 + 1)) (t + 1) ⊆ {s : ℝ | 0 < 1 + 2 * y₀ ^ 2 * s} := by
  intro s hs
  have hpos : 0 < 2 * y₀ ^ 2 + 1 := by positivity
  simp only [mem_Ioo] at hs
  simp only [mem_ofPred_eq]
  rcases le_or_gt 0 s with hs0 | hs0
  · positivity
  · have hmul : -1 < s * (2 * y₀ ^ 2 + 1) :=
      (div_lt_iff₀ hpos).mp (show (-1 : ℝ) / (2 * y₀ ^ 2 + 1) < s from hs.1)
    have hle : 2 * y₀ ^ 2 * (-s) ≤ (2 * y₀ ^ 2 + 1) * (-s) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith

/-- For every `y₀ : ℝ`, every nonnegative time `t ≥ 0` lies in the maximal integral curve
interval of `cubicNonlinearVectorField` starting at `y₀`. -/
theorem Ici_subset_maximalIntegralCurveInterval_cubicNonlinearVectorField (y₀ : ℝ) :
    Ici (0 : ℝ) ⊆ maximalIntegralCurveInterval cubicNonlinearVectorField y₀ := by
  intro t ht
  have ht0 : 0 ≤ t := mem_Ici.mp ht
  have hpos : 0 < 2 * y₀ ^ 2 + 1 := by positivity
  have hneg : -1 / (2 * y₀ ^ 2 + 1) < 0 := by rw [neg_div, neg_lt_zero]; positivity
  have h0 : (0 : ℝ) ∈ Ioo (-1 / (2 * y₀ ^ 2 + 1)) (t + 1) := ⟨hneg, by linarith⟩
  have ht_mem : t ∈ Ioo (-1 / (2 * y₀ ^ 2 + 1)) (t + 1) := ⟨hneg.trans_le ht0, by linarith⟩
  exact ((isMIntegralCurveOn_cubicNonlinearVectorField y₀).mono
    (Ioo_subset_cubicNonlinear_pos y₀ t)).subset_maximalIntegralCurveInterval h0
    (by simp) ht_mem

/-- For every `y₀ : ℝ` and every nonnegative time `t ≥ 0`, the maximal integral curve of
`cubicNonlinearVectorField` starting at `y₀` equals `y₀ / √(1 + 2 y₀² t)`. -/
theorem maximalIntegralCurve_cubicNonlinearVectorField_eq_of_nonneg (y₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    maximalIntegralCurve cubicNonlinearVectorField y₀ t =
      y₀ / Real.sqrt (1 + 2 * y₀ ^ 2 * t) := by
  have hv :
      CMDiff 1 (fun y : ℝ ↦ (⟨y, cubicNonlinearVectorField y⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
    cubicNonlinearVectorField.contMDiff.of_le (by simp)
  have hpos : 0 < 2 * y₀ ^ 2 + 1 := by positivity
  have hneg : -1 / (2 * y₀ ^ 2 + 1) < 0 := by rw [neg_div, neg_lt_zero]; positivity
  have h0 : (0 : ℝ) ∈ Ioo (-1 / (2 * y₀ ^ 2 + 1)) (t + 1) := ⟨hneg, by linarith⟩
  have ht_mem : t ∈ Ioo (-1 / (2 * y₀ ^ 2 + 1)) (t + 1) := ⟨hneg.trans_le ht, by linarith⟩
  exact ((isMIntegralCurveOn_cubicNonlinearVectorField y₀).mono
    (Ioo_subset_cubicNonlinear_pos y₀ t)).eqOn_maximalIntegralCurve hv h0 (by simp) ht_mem

/-- At `y₀ = 1`, `t ↦ 1 / √(1 + 2t)` is an integral curve of `cubicNonlinearVectorField` on
`(-1/2, ∞)`. -/
theorem isMIntegralCurveOn_cubicNonlinearVectorField_Ioi_neg_half :
    IsMIntegralCurveOn (fun t : ℝ ↦ 1 / Real.sqrt (1 + 2 * t))
      cubicNonlinearVectorField (Ioi (-1 / 2 : ℝ)) := by
  have heq : Ioi (-1 / 2 : ℝ) = {t : ℝ | 0 < 1 + 2 * (1 : ℝ) ^ 2 * t} := by
    ext t; simp only [mem_Ioi, mem_ofPred_eq, one_pow, mul_one]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [heq]; simpa only [one_pow, mul_one] using isMIntegralCurveOn_cubicNonlinearVectorField 1

/-- The vector field `y ↦ -y ^ 3` on `ℝ` is not complete: the solution starting at `y₀ = 1` blows
up as `t → (-1/2)⁺`. -/
theorem not_isCompleteVectorField_cubicNonlinearVectorField :
    ¬ TauCeti.IsCompleteVectorField cubicNonlinearVectorField := by
  intro hc
  let γ := solutionMap cubicNonlinearVectorField hc 1
  have hγ_eq : EqOn γ (fun t : ℝ ↦ 1 / Real.sqrt (1 + 2 * t)) (Ioi (-1 / 2 : ℝ)) := by
    have hv :
        CMDiff 1 (fun y : ℝ ↦ (⟨y, cubicNonlinearVectorField y⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
      cubicNonlinearVectorField.contMDiff.of_le (by simp)
    have hφ0 : (fun t : ℝ ↦ 1 / Real.sqrt (1 + 2 * t)) 0 = (1 : ℝ) := by simp
    intro t ht
    have hsub : Ioo (-1 / 2 : ℝ) (|t| + 1) ⊆ Ioi (-1 / 2 : ℝ) := fun _ hs ↦ hs.1
    have h0 : (0 : ℝ) ∈ Ioo (-1 / 2 : ℝ) (|t| + 1) := ⟨by norm_num, by linarith [abs_nonneg t]⟩
    have ht_mem : t ∈ Ioo (-1 / 2 : ℝ) (|t| + 1) := ⟨ht, by linarith [le_abs_self t]⟩
    have h1 := ((γ.isMIntegralCurve.isMIntegralCurveOn _).mono hsub).eqOn_maximalIntegralCurve
      hv h0 (solutionMap_zero cubicNonlinearVectorField hc 1) ht_mem
    have h2 := (isMIntegralCurveOn_cubicNonlinearVectorField_Ioi_neg_half.mono hsub)
      |>.eqOn_maximalIntegralCurve hv h0 hφ0 ht_mem
    rw [← h1, h2]
  obtain ⟨δ, hδ, hcont⟩ :=
    Metric.continuousAt_iff.mp (γ.continuous.continuousAt (x := (-1 / 2 : ℝ))) 1 zero_lt_one
  obtain ⟨n, hn⟩ := exists_nat_gt (max (1 / δ) (|γ (-1 / 2)| + 2))
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have htn_off : 0 < 1 / (2 * ((n : ℝ) + 1) ^ 2) := by positivity
  let t_n : ℝ := -1 / 2 + 1 / (2 * ((n : ℝ) + 1) ^ 2)
  have ht_mem : t_n ∈ Ioi (-1 / 2 : ℝ) := by simp only [mem_Ioi, t_n]; linarith
  have ht_dist : dist t_n (-1 / 2 : ℝ) < δ := by
    rw [Real.dist_eq, show t_n - (-1 / 2 : ℝ) = 1 / (2 * ((n : ℝ) + 1) ^ 2) by ring,
      abs_of_pos htn_off]
    have hn1 : 1 / δ < (n : ℝ) + 1 := (le_max_left _ _).trans_lt (hn.trans (by linarith))
    have h1 : 1 < δ * ((n : ℝ) + 1) := by
      linarith [(div_lt_iff₀ hδ).mp hn1, mul_comm ((n : ℝ) + 1) δ]
    exact (one_div_le_one_div_of_le hn_pos (by nlinarith)).trans_lt ((div_lt_iff₀ hn_pos).mpr h1)
  have hγ_tn : γ t_n = (n : ℝ) + 1 := by
    rw [hγ_eq ht_mem]; dsimp only
    rw [show 1 + 2 * t_n = (1 / ((n : ℝ) + 1)) ^ 2 by dsimp [t_n]; field_simp [hn_pos.ne']; ring,
      Real.sqrt_sq (by positivity), one_div_one_div]
  have hbound : dist (γ t_n) (γ (-1 / 2)) < 1 := hcont ht_dist
  rw [hγ_tn, Real.dist_eq] at hbound
  have hn2 : |γ (-1 / 2)| + 2 < (n : ℝ) + 1 := (le_max_right _ _).trans_lt (hn.trans (by linarith))
  linarith [le_abs_self ((n : ℝ) + 1 - γ (-1 / 2)), le_abs_self (γ (-1 / 2))]

/-- For `x > 0`, `log(1 / x^2) + 1 > 0` holds if and only if `x < √e = exp(1/2)`, showing that
`(0, √e)` is the maximal positive real domain of `f(x) = 1 / √(log(1/x^2) + 1)`. -/
theorem log_one_div_sq_add_one_pos_iff {x : ℝ} (hx : 0 < x) :
    0 < Real.log (1 / x ^ 2) + 1 ↔ x < Real.exp (1 / 2) := by
  have hlog : Real.log (1 / x ^ 2) = -(2 * Real.log x) := by
    rw [one_div, Real.log_inv, Real.log_pow]; norm_num
  rw [hlog, ← Real.log_lt_iff_lt_exp hx]; constructor <;> intro h <;> linarith

/-- The open interval `(0, √e) = (0, exp(1/2)) ⊆ ℝ` viewed as an open submanifold `Opens ℝ`. -/
@[expose] noncomputable def sqrtExpOpen : Opens ℝ := ⟨Ioo 0 (Real.exp (1 / 2)), isOpen_Ioo⟩

/-- The point `1` lies in `(0, √e)`. -/
theorem one_mem_sqrtExpOpen : (1 : ℝ) ∈ sqrtExpOpen :=
  ⟨zero_lt_one, by
    simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr (by norm_num : (0 : ℝ) < 1 / 2)⟩

/-- The linear decay vector field `x ↦ -x` restricted to `(0, √e)`. -/
noncomputable def decayRestrictedSqrtExp :
    ContMDiffSection 𝓘(ℝ, ℝ) ℝ ∞ (TangentSpace 𝓘(ℝ, ℝ) : sqrtExpOpen → Type) where
  toFun x := (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) x).symm
    (decayLinearVectorField x)
  contMDiff_toFun := contMDiffAt_restrictRealVectorField sqrtExpOpen decayLinearVectorField

@[simp, grind =]
theorem decayRestrictedSqrtExp_apply (x : sqrtExpOpen) : decayRestrictedSqrtExp x = -(x : ℝ) := by
  change (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) x).symm
    (decayLinearVectorField x) = -(x : ℝ)
  rw [TauCeti.Manifold.tangentSpaceOpenEquiv_symm_apply, decayLinearVectorField_apply]

/-- The smooth map `f : (0, √e) → ℝ` of Example 4.1 given by
`f(x) = 1 / √(log(1/x^2) + 1)`. -/
@[expose] noncomputable def exampleOneMap (x : sqrtExpOpen) : ℝ :=
  1 / Real.sqrt (Real.log (1 / (x : ℝ) ^ 2) + 1)

@[simp, grind =]
theorem exampleOneMap_apply (x : sqrtExpOpen) :
    exampleOneMap x = 1 / Real.sqrt (Real.log (1 / (x : ℝ) ^ 2) + 1) := rfl

theorem exampleOneMap_one : exampleOneMap ⟨1, one_mem_sqrtExpOpen⟩ = 1 := by simp [exampleOneMap]

/-- `exampleOneMap` is a smooth map of dynamical systems from `((0, √e), -x)` to
`(ℝ, -y^3)`. -/
theorem isSystemMap_exampleOneMap :
    IsSystemMap 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) exampleOneMap decayRestrictedSqrtExp
      cubicNonlinearVectorField := by
  let g : ℝ → ℝ := fun u ↦ 1 / Real.sqrt (Real.log (1 / u ^ 2) + 1)
  have hg_smooth : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ g sqrtExpOpen := by
    intro u hu
    have hL_pos : 0 < Real.log (1 / u ^ 2) + 1 := (log_one_div_sq_add_one_pos_iff hu.1).mpr hu.2
    have hinv_sq : ContDiffAt ℝ ∞ (fun v : ℝ ↦ 1 / v ^ 2) u :=
      contDiffAt_const.div ((contDiff_id.pow 2).contDiffAt) (pow_ne_zero 2 hu.1.ne')
    have hlog : ContDiffAt ℝ ∞ (fun v : ℝ ↦ Real.log (1 / v ^ 2) + 1) u :=
      (hinv_sq.log (one_div_pos.mpr (sq_pos_of_pos hu.1)).ne').add contDiffAt_const
    exact (contDiffAt_const.div (hlog.sqrt hL_pos.ne')
      (Real.sqrt_pos.mpr hL_pos).ne').contMDiffAt.contMDiffWithinAt
  refine isSystemMap_of_restrict
    (fun x ↦ ContinuousLinearEquiv.apply_symm_apply _ _) (f := exampleOneMap) (g := g)
    rfl hg_smooth fun x ↦ ?_
  have hx_pos : 0 < (x : ℝ) := x.2.1
  have hL_pos : 0 < Real.log (1 / (x : ℝ) ^ 2) + 1 :=
    (log_one_div_sq_add_one_pos_iff hx_pos).mpr x.2.2
  set S : ℝ := Real.sqrt (Real.log (1 / (x : ℝ) ^ 2) + 1)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr hL_pos
  have hL_deriv : HasDerivAt (fun v : ℝ ↦ Real.log (1 / v ^ 2) + 1) (-2 / (x : ℝ)) (x : ℝ) := by
    have hev : (fun v : ℝ ↦ Real.log (1 / v ^ 2) + 1) =ᶠ[𝓝 (x : ℝ)]
        (fun v : ℝ ↦ -2 * Real.log v + 1) := by
      filter_upwards [Ioi_mem_nhds hx_pos] with v hv
      rw [one_div, Real.log_inv, Real.log_pow]; norm_num
    have h1 : HasDerivAt (fun v : ℝ ↦ -2 * Real.log v) (-2 / (x : ℝ)) (x : ℝ) := by
      simpa only [div_eq_mul_inv] using (Real.hasDerivAt_log hx_pos.ne').const_mul (-2)
    have h2 : HasDerivAt (fun v : ℝ ↦ -2 * Real.log v + 1) (-2 / (x : ℝ)) (x : ℝ) := by
      simpa only [zero_add] using h1.add_const 1
    exact h2.congr_of_eventuallyEq hev
  refine ⟨-((-2 / (x : ℝ)) / (2 * S)) / S ^ 2,
    ((hasDerivAt_const (x : ℝ) (1 : ℝ)).div (hL_deriv.sqrt hL_pos.ne') hS_pos.ne').congr_deriv
      (by dsimp only [S]; ring), ?_⟩
  simp only [decayLinearVectorField_apply, cubicNonlinearVectorField_apply, g]
  have hx_ne : (x : ℝ) ≠ 0 := hx_pos.ne'; have hS_ne : S ≠ 0 := hS_pos.ne'
  have hcalc : -((-2 / (x : ℝ)) / (2 * S)) / S ^ 2 * -(x : ℝ) = -(1 / S) ^ 3 := by
    field_simp [hx_ne, hS_ne]
  exact hcalc

/-- Homeomorphism `(0, √e) ≃ₜ (0, ∞)` realized by `exampleOneMap` with explicit inverse
`y ↦ exp((1 - y⁻²) / 2)`. -/
private noncomputable def exampleOneHomeomorph : sqrtExpOpen ≃ₜ Ioi (0 : ℝ) where
  toFun x := ⟨exampleOneMap x,
    one_div_pos.mpr (Real.sqrt_pos.mpr ((log_one_div_sq_add_one_pos_iff x.2.1).mpr x.2.2))⟩
  invFun y := ⟨Real.exp ((1 - (y : ℝ)⁻¹ ^ 2) / 2), Real.exp_pos _, Real.exp_lt_exp.mpr (by
    have : 0 < (y : ℝ)⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr y.2); linarith)⟩
  left_inv x := by
    apply Subtype.ext
    have hL : 0 < Real.log ((x : ℝ) ^ 2)⁻¹ + 1 := by
      simpa only [one_div] using (log_one_div_sq_add_one_pos_iff x.2.1).mpr x.2.2
    simp only [exampleOneMap_apply, one_div, inv_inv]
    rw [Real.sq_sqrt hL.le, Real.log_inv, Real.log_pow,
      show (1 - (-((2 : ℕ) * Real.log (x : ℝ)) + 1)) / 2 = Real.log (x : ℝ) by push_cast; ring,
      Real.exp_log x.2.1]
  right_inv y := by
    apply Subtype.ext
    simp only [exampleOneMap_apply, one_div, ← Real.exp_nat_mul, Nat.cast_ofNat, Real.log_inv,
      Real.log_exp, show -(2 * ((1 - (y : ℝ)⁻¹ ^ 2) / 2)) + 1 = ((y : ℝ)⁻¹) ^ 2 by ring,
      Real.sqrt_sq (inv_nonneg.mpr y.2.le), inv_inv]
  continuous_toFun := Continuous.subtype_mk isSystemMap_exampleOneMap.continuous _
  continuous_invFun := Continuous.subtype_mk (Real.continuous_exp.comp
    ((continuous_const.sub ((continuous_subtype_val.inv₀ fun y ↦ y.2.ne').pow 2)).div_const 2)) _

/-- `exampleOneMap` is an open map from `(0, √e)` into `ℝ`. -/
theorem isOpenMap_exampleOneMap : IsOpenMap exampleOneMap :=
  isOpen_Ioi.isOpenMap_subtype_val.comp exampleOneHomeomorph.isOpenMap

/-- Along the forward flow `t ↦ x₀ * exp(-t)` of `(0, √e)` for `t ≥ 0`, `exampleOneMap` pushes
trajectories onto `t ↦ f(x₀) / √(1 + 2 f(x₀)^2 t)`. -/
theorem exampleOneMap_decay_eq_cubicNonlinearCurve (x₀ : sqrtExpOpen) {t : ℝ} (ht : 0 ≤ t) :
    exampleOneMap ⟨(x₀ : ℝ) * Real.exp (-t),
      ⟨mul_pos x₀.2.1 (Real.exp_pos (-t)),
        (mul_le_of_le_one_right x₀.2.1.le (Real.exp_le_one_iff.mpr (by linarith))).trans_lt
          x₀.2.2⟩⟩ =
      exampleOneMap x₀ / Real.sqrt (1 + 2 * (exampleOneMap x₀) ^ 2 * t) := by
  have hL_pos : 0 < Real.log (1 / (x₀ : ℝ) ^ 2) + 1 :=
    (log_one_div_sq_add_one_pos_iff x₀.2.1).mpr x₀.2.2
  set L : ℝ := Real.log (1 / (x₀ : ℝ) ^ 2) + 1
  have hlog_t : Real.log (1 / ((x₀ : ℝ) * Real.exp (-t)) ^ 2) + 1 = L + 2 * t := by
    have h1 : 1 / ((x₀ : ℝ) * Real.exp (-t)) ^ 2 = (1 / (x₀ : ℝ) ^ 2) * Real.exp (2 * t) := by
      rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat, mul_neg, Real.exp_neg, one_div, one_div,
        mul_inv, inv_inv, mul_comm]
    rw [h1, Real.log_mul (one_div_pos.mpr (sq_pos_of_pos x₀.2.1)).ne' (Real.exp_pos _).ne',
      Real.log_exp]; dsimp [L]; ring
  simp only [exampleOneMap_apply]
  rw [hlog_t, one_div_pow, Real.sq_sqrt hL_pos.le,
    show 1 + 2 * (1 / L) * t = (L + 2 * t) / L by field_simp [hL_pos.ne'],
    Real.sqrt_div (by linarith), div_div_div_cancel_right₀ (Real.sqrt_pos.mpr hL_pos).ne']

private lemma decayRestrictedSqrtExp_exp_lt {x₀ : sqrtExpOpen} {s : ℝ}
    (hs : (Real.log (x₀ : ℝ) - 1 / 2) / 2 < s) :
    (x₀ : ℝ) * Real.exp (-s) < Real.exp (1 / 2) := by
  have hlog : Real.log (x₀ : ℝ) < 1 / 2 := (Real.log_lt_iff_lt_exp x₀.2.1).mpr x₀.2.2
  have hexp : (x₀ : ℝ) * Real.exp (-s) = Real.exp (Real.log (x₀ : ℝ) - s) := by
    rw [Real.exp_sub, Real.exp_log x₀.2.1, mul_comm, div_eq_mul_inv, Real.exp_neg, mul_comm]
  rw [hexp]
  exact Real.exp_lt_exp.mpr (by linarith)

private noncomputable def decaySqrtExpCurve (x₀ : sqrtExpOpen) (s : ℝ) : sqrtExpOpen :=
  if hs : (x₀ : ℝ) * Real.exp (-s) < Real.exp (1 / 2) then
    ⟨(x₀ : ℝ) * Real.exp (-s), mul_pos x₀.2.1 (Real.exp_pos (-s)), hs⟩
  else x₀

private lemma decaySqrtExpCurve_zero (x₀ : sqrtExpOpen) : decaySqrtExpCurve x₀ 0 = x₀ := by
  have hlt : (x₀ : ℝ) * Real.exp (-0) < Real.exp (1 / 2) := by
    simpa only [neg_zero, Real.exp_zero, mul_one] using x₀.2.2
  simp only [decaySqrtExpCurve, hlt, ↓reduceDIte]
  exact Subtype.ext (by simp)

private lemma isMIntegralCurveOn_decaySqrtExpCurve (x₀ : sqrtExpOpen) (t : ℝ) :
    IsMIntegralCurveOn (decaySqrtExpCurve x₀) decayRestrictedSqrtExp
      (Ioo ((Real.log (x₀ : ℝ) - 1 / 2) / 2) (t + 1)) := by
  refine isMIntegralCurveOn_of_restrict
    (fun x ↦ ContinuousLinearEquiv.apply_symm_apply _ _) fun s hs ↦ ?_
  have hev : (fun u : ℝ ↦ (decaySqrtExpCurve x₀ u : ℝ)) =ᶠ[𝓝 s]
      (fun u : ℝ ↦ (x₀ : ℝ) * Real.exp (-u)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu
    simp only [decaySqrtExpCurve, decayRestrictedSqrtExp_exp_lt hu.1, ↓reduceDIte]
  have hs_eq : (decaySqrtExpCurve x₀ s : ℝ) = (x₀ : ℝ) * Real.exp (-s) := by
    simp only [decaySqrtExpCurve, decayRestrictedSqrtExp_exp_lt hs.1, ↓reduceDIte]
  have hd : HasDerivAt (fun u : ℝ ↦ (x₀ : ℝ) * Real.exp (-u))
      (decayLinearVectorField (decaySqrtExpCurve x₀ s)) s := by
    rw [decayLinearVectorField_apply, hs_eq]
    simpa only [mul_neg] using (((hasDerivAt_neg s).exp.const_mul (x₀ : ℝ)).congr_deriv (by ring))
  exact hd.congr_of_eventuallyEq hev

/-- For every `x₀ : sqrtExpOpen`, every nonnegative time `t ≥ 0` lies in the maximal integral curve
interval of `decayRestrictedSqrtExp` starting at `x₀`. -/
theorem Ici_subset_maximalIntegralCurveInterval_decayRestrictedSqrtExp (x₀ : sqrtExpOpen) :
    Ici (0 : ℝ) ⊆ maximalIntegralCurveInterval
      (I := 𝓘(ℝ, ℝ)) (M := sqrtExpOpen) decayRestrictedSqrtExp x₀ := by
  intro t ht
  have ht0 : 0 ≤ t := mem_Ici.mp ht
  have ha : (Real.log (x₀ : ℝ) - 1 / 2) / 2 < 0 := by
    have := (Real.log_lt_iff_lt_exp x₀.2.1).mpr x₀.2.2; linarith
  have h0 : (0 : ℝ) ∈ Ioo ((Real.log (x₀ : ℝ) - 1 / 2) / 2) (t + 1) := ⟨ha, by linarith⟩
  have ht_mem : t ∈ Ioo ((Real.log (x₀ : ℝ) - 1 / 2) / 2) (t + 1) :=
    ⟨ha.trans_le ht0, by linarith⟩
  exact (isMIntegralCurveOn_decaySqrtExpCurve x₀ t).subset_maximalIntegralCurveInterval
    h0 (decaySqrtExpCurve_zero x₀) ht_mem

/-- For every `x₀ : sqrtExpOpen` and every nonnegative time `t ≥ 0`, the maximal integral curve of
`decayRestrictedSqrtExp` starting at `x₀` satisfies `(γ t : ℝ) = x₀ * exp(-t)`. -/
theorem maximalIntegralCurve_decayRestrictedSqrtExp_eq_of_nonneg (x₀ : sqrtExpOpen) {t : ℝ}
    (ht : 0 ≤ t) :
    (maximalIntegralCurve (I := 𝓘(ℝ, ℝ)) (M := sqrtExpOpen)
      decayRestrictedSqrtExp x₀ t : ℝ) = (x₀ : ℝ) * Real.exp (-t) := by
  have hv : CMDiff 1 (fun y : sqrtExpOpen ↦
      (⟨y, decayRestrictedSqrtExp y⟩ : TangentBundle 𝓘(ℝ, ℝ) sqrtExpOpen)) :=
    decayRestrictedSqrtExp.contMDiff.of_le (by simp)
  have ha : (Real.log (x₀ : ℝ) - 1 / 2) / 2 < 0 := by
    have := (Real.log_lt_iff_lt_exp x₀.2.1).mpr x₀.2.2; linarith
  have h0 : (0 : ℝ) ∈ Ioo ((Real.log (x₀ : ℝ) - 1 / 2) / 2) (t + 1) := ⟨ha, by linarith⟩
  have ht_mem : t ∈ Ioo ((Real.log (x₀ : ℝ) - 1 / 2) / 2) (t + 1) := ⟨ha.trans_le ht, by linarith⟩
  have heq := (isMIntegralCurveOn_decaySqrtExpCurve x₀ t).eqOn_maximalIntegralCurve
    hv h0 (decaySqrtExpCurve_zero x₀) ht_mem
  have hval := congrArg (Subtype.val : sqrtExpOpen → ℝ) heq
  simpa only [decaySqrtExpCurve, decayRestrictedSqrtExp_exp_lt ht_mem.1, ↓reduceDIte] using hval

/-- The restricted linear decay vector field `x ↦ -x` on `(0, √e)` is NOT globally complete:
the solution starting at `x₀ = 1` exits `(0, √e)` at `t = -1 / 2` where `exp(-t) = √e`. -/
theorem not_isCompleteVectorField_decayRestrictedSqrtExp :
    ¬ TauCeti.IsCompleteVectorField decayRestrictedSqrtExp := by
  intro hc
  let x₁ : sqrtExpOpen := ⟨1, one_mem_sqrtExpOpen⟩
  let γ := solutionMap decayRestrictedSqrtExp hc x₁
  let c : ℝ → sqrtExpOpen := fun u ↦
    if hu : Real.exp (-u) < Real.exp (1 / 2) then
      ⟨Real.exp (-u), Real.exp_pos (-u), hu⟩
    else x₁
  have hv : CMDiff 1 (fun y : sqrtExpOpen ↦
      (⟨y, decayRestrictedSqrtExp y⟩ : TangentBundle 𝓘(ℝ, ℝ) sqrtExpOpen)) :=
    decayRestrictedSqrtExp.contMDiff.of_le (by simp)
  have hc_val : ∀ {u : ℝ}, (-1 / 2 : ℝ) < u → (c u : ℝ) = Real.exp (-u) := by
    intro u hu
    have hlt : Real.exp (-u) < Real.exp (1 / 2) := Real.exp_lt_exp.mpr (by linarith)
    simp only [c, hlt, ↓reduceDIte]
  have hcurve : IsMIntegralCurveOn c decayRestrictedSqrtExp (Ioo (-1 / 2 : ℝ) 1) := by
    refine isMIntegralCurveOn_of_restrict
      (fun x ↦ ContinuousLinearEquiv.apply_symm_apply _ _) fun s hs ↦ ?_
    have hev : (fun u : ℝ ↦ (c u : ℝ)) =ᶠ[𝓝 s] (fun u : ℝ ↦ Real.exp (-u)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu
      exact hc_val hu.1
    have hd : HasDerivAt (fun u : ℝ ↦ Real.exp (-u))
        (decayLinearVectorField (c s : ℝ)) s := by
      rw [decayLinearVectorField_apply, hc_val hs.1]
      simpa using (hasDerivAt_neg s).exp.congr_deriv (by ring)
    exact hd.congr_of_eventuallyEq hev
  have h0_mem : (0 : ℝ) ∈ Ioo (-1 / 2 : ℝ) 1 := ⟨by norm_num, zero_lt_one⟩
  have hc0 : c 0 = x₁ := Subtype.ext (by
    rw [hc_val (by norm_num : (-1 / 2 : ℝ) < 0)]; simp [x₁])
  have hγ_eq : ∀ s ∈ Ioo (-1 / 2 : ℝ) 1, (γ s : ℝ) = Real.exp (-s) := by
    intro s hs
    have h1 : γ s = maximalIntegralCurve (I := 𝓘(ℝ, ℝ)) (M := sqrtExpOpen)
        decayRestrictedSqrtExp x₁ s :=
      solutionMap_apply decayRestrictedSqrtExp hc x₁ s
    have h2 := hcurve.eqOn_maximalIntegralCurve hv h0_mem hc0 hs
    have hval := congrArg (Subtype.val : sqrtExpOpen → ℝ) (h1.trans h2)
    rw [hc_val hs.1] at hval
    exact hval
  have htend1 : Tendsto (fun s : ℝ ↦ (γ s : ℝ)) (𝓝[>] (-1 / 2 : ℝ))
      (𝓝 (γ (-1 / 2 : ℝ) : ℝ)) :=
    (continuous_subtype_val.comp γ.continuous).continuousWithinAt
  have htend2 : Tendsto (fun s : ℝ ↦ Real.exp (-s)) (𝓝[>] (-1 / 2 : ℝ))
      (𝓝 (Real.exp (1 / 2 : ℝ))) := by
    have hcont : Tendsto (fun s : ℝ ↦ Real.exp (-s)) (𝓝[>] (-1 / 2 : ℝ))
        (𝓝 (Real.exp (-(-1 / 2 : ℝ)))) :=
      (Real.continuous_exp.comp continuous_neg).continuousWithinAt
    rw [show (-(-1 / 2 : ℝ)) = 1 / 2 by ring] at hcont
    exact hcont
  have htend_eq : Tendsto (fun s : ℝ ↦ (γ s : ℝ)) (𝓝[>] (-1 / 2 : ℝ))
      (𝓝 (Real.exp (1 / 2 : ℝ))) := by
    refine htend2.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (-1 / 2 : ℝ) < 1)] with s hs
    exact (hγ_eq s hs).symm
  have hlim : (γ (-1 / 2 : ℝ) : ℝ) = Real.exp (1 / 2 : ℝ) := tendsto_nhds_unique htend1 htend_eq
  exact (γ (-1 / 2 : ℝ)).2.2.ne hlim

/-- For every `x₀ : sqrtExpOpen` and every nonnegative time `t ≥ 0`, `exampleOneMap` intertwines
the maximal integral curves of `decayRestrictedSqrtExp` and `cubicNonlinearVectorField`. -/
theorem exampleOneMap_maximalIntegralCurve_eq (x₀ : sqrtExpOpen) {t : ℝ} (ht : 0 ≤ t) :
    exampleOneMap (maximalIntegralCurve (I := 𝓘(ℝ, ℝ)) (M := sqrtExpOpen)
      decayRestrictedSqrtExp x₀ t) =
      maximalIntegralCurve cubicNonlinearVectorField (exampleOneMap x₀) t := by
  have hv_sqrt : CMDiff 1 (fun y : sqrtExpOpen ↦
      (⟨y, decayRestrictedSqrtExp y⟩ : TangentBundle 𝓘(ℝ, ℝ) sqrtExpOpen)) :=
    decayRestrictedSqrtExp.contMDiff.of_le (by simp)
  have hv_cubic : CMDiff 1 (fun y : ℝ ↦
      (⟨y, cubicNonlinearVectorField y⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
    cubicNonlinearVectorField.contMDiff.of_le (by simp)
  have ha : (Real.log (x₀ : ℝ) - 1 / 2) / 2 < 0 := by
    have := (Real.log_lt_iff_lt_exp x₀.2.1).mpr x₀.2.2; linarith
  have h0 : (0 : ℝ) ∈ Ioo ((Real.log (x₀ : ℝ) - 1 / 2) / 2) (t + 1) := ⟨ha, by linarith⟩
  have ht_mem : t ∈ Ioo ((Real.log (x₀ : ℝ) - 1 / 2) / 2) (t + 1) := ⟨ha.trans_le ht, by linarith⟩
  have hsub : Ioo ((Real.log (x₀ : ℝ) - 1 / 2) / 2) (t + 1) ⊆
      maximalIntegralCurveInterval (I := 𝓘(ℝ, ℝ)) (M := sqrtExpOpen)
        decayRestrictedSqrtExp x₀ :=
    (isMIntegralCurveOn_decaySqrtExpCurve x₀ t).subset_maximalIntegralCurveInterval
      h0 (decaySqrtExpCurve_zero x₀)
  have hcurve_sqrt :
      IsMIntegralCurveOn (maximalIntegralCurve (I := 𝓘(ℝ, ℝ)) (M := sqrtExpOpen)
        decayRestrictedSqrtExp x₀) decayRestrictedSqrtExp
        (Ioo ((Real.log (x₀ : ℝ) - 1 / 2) / 2) (t + 1)) :=
    (isMIntegralCurveOn_maximalIntegralCurve hv_sqrt).mono hsub
  have hcurve_cubic :
      IsMIntegralCurveOn (exampleOneMap ∘
        maximalIntegralCurve (I := 𝓘(ℝ, ℝ)) (M := sqrtExpOpen) decayRestrictedSqrtExp x₀)
        cubicNonlinearVectorField (Ioo ((Real.log (x₀ : ℝ) - 1 / 2) / 2) (t + 1)) :=
    isSystemMap_exampleOneMap.map_isMIntegralCurveOn hcurve_sqrt
  have h0_eq : (exampleOneMap ∘
      maximalIntegralCurve (I := 𝓘(ℝ, ℝ)) (M := sqrtExpOpen) decayRestrictedSqrtExp x₀) 0 =
      exampleOneMap x₀ := by
    simp only [Function.comp_apply, maximalIntegralCurve_zero]
  exact (hcurve_cubic.eqOn_maximalIntegralCurve hv_cubic h0 h0_eq ht_mem).symm

private noncomputable def exampleOneMidUpper : ℝ := (1 + Real.exp (1 / 2)) / 2

private lemma one_lt_exampleOneMidUpper : (1 : ℝ) < exampleOneMidUpper := by
  have := one_mem_sqrtExpOpen.2; dsimp [exampleOneMidUpper]; linarith

private lemma exampleOneMidUpper_lt_sqrtExp : exampleOneMidUpper < Real.exp (1 / 2) := by
  have := one_mem_sqrtExpOpen.2; dsimp [exampleOneMidUpper]; linarith

/-- Continuous extension of `exampleOneMap` to `[0, (1 + √e)/2]` sending `0 ↦ 0` and
`x > 0 ↦ exampleOneMap x`, supplying a compact domain on which uniform continuity holds. -/
private noncomputable def exampleOneExtIcc (x : Icc (0 : ℝ) exampleOneMidUpper) : ℝ :=
  if hx : 0 < (x : ℝ) then
    exampleOneMap ⟨x, hx, x.2.2.trans_lt exampleOneMidUpper_lt_sqrtExp⟩
  else 0

private lemma continuous_exampleOneExtIcc : Continuous exampleOneExtIcc := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : 0 < (x : ℝ)
  · have hL_pos : 0 < Real.log (1 / (x : ℝ) ^ 2) + 1 :=
      (log_one_div_sq_add_one_pos_iff hx).mpr (x.2.2.trans_lt exampleOneMidUpper_lt_sqrtExp)
    have hinv : ContinuousAt (fun y : Icc (0 : ℝ) exampleOneMidUpper ↦ 1 / (y : ℝ) ^ 2) x :=
      continuousAt_const.div (continuousAt_subtype_val.pow 2) (pow_ne_zero 2 hx.ne')
    have hlog : ContinuousAt
        (fun y : Icc (0 : ℝ) exampleOneMidUpper ↦ Real.log (1 / (y : ℝ) ^ 2) + 1) x :=
      ((Real.continuousAt_log (one_div_pos.mpr (sq_pos_of_pos hx)).ne').comp (x := x) hinv).add
        continuousAt_const
    have htot : ContinuousAt
        (fun y : Icc (0 : ℝ) exampleOneMidUpper ↦
          1 / Real.sqrt (Real.log (1 / (y : ℝ) ^ 2) + 1)) x :=
      continuousAt_const.div (Real.continuous_sqrt.continuousAt.comp (x := x) hlog)
        (Real.sqrt_pos.mpr hL_pos).ne'
    refine htot.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const continuous_subtype_val).mem_nhds hx] with y hy
    simp [exampleOneExtIcc, hy]
  · have hx0 : (x : ℝ) = 0 := le_antisymm (not_lt.mp hx) x.2.1
    rw [Metric.continuousAt_iff]
    refine fun ε hε ↦ ⟨Real.exp (-(1 / (2 * ε ^ 2))), Real.exp_pos _, fun y hy ↦ ?_⟩
    rw [show exampleOneExtIcc x = 0 by simp [exampleOneExtIcc, hx0], dist_zero_right,
      Real.norm_eq_abs]
    by_cases hy0 : 0 < (y : ℝ)
    · have hy_lt : (y : ℝ) < Real.exp (-(1 / (2 * ε ^ 2))) := by
        rwa [Subtype.dist_eq, hx0, Real.dist_eq, sub_zero, abs_of_pos hy0] at hy
      have hlog_gt : 1 / ε ^ 2 < Real.log (1 / (y : ℝ) ^ 2) + 1 := by
        have hlogy := (Real.log_lt_iff_lt_exp hy0).mpr hy_lt
        have hlog1 : Real.log (1 / (y : ℝ) ^ 2) = -(2 * Real.log (y : ℝ)) := by
          rw [one_div, Real.log_inv, Real.log_pow]; norm_num
        have : 1 / ε ^ 2 = 2 * (1 / (2 * ε ^ 2)) := by field_simp [hε.ne']
        rw [hlog1]; linarith
      have hsqrt_gt : 1 / ε < Real.sqrt (Real.log (1 / (y : ℝ) ^ 2) + 1) := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / ε)]
        exact Real.sqrt_lt_sqrt (by positivity) ((one_div_pow ε 2).symm ▸ hlog_gt)
      simp only [exampleOneExtIcc, hy0, ↓reduceDIte, exampleOneMap_apply,
        abs_of_pos (one_div_pos.mpr ((by positivity : (0 : ℝ) < 1 / ε).trans hsqrt_gt))]
      exact (one_div_lt_one_div_of_lt (by positivity) hsqrt_gt).trans_eq (one_div_one_div ε)
    · simp [exampleOneExtIcc, hy0, hε]

/-- Forward-time stability of `exampleOneMap ⟨1, one_mem_sqrtExpOpen⟩ = 1` for the maximal
integral curves of `(ℝ, -y^3)`, proved via open-map transfer (`isOpenMap_exampleOneMap`,
`exampleOneMap_maximalIntegralCurve_eq`) and uniform continuity of `exampleOneExtIcc`. -/
theorem stability_maximalIntegralCurve_cubicNonlinear_one :
    ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ y₀ : ℝ, dist 1 y₀ < δ →
      ∀ t ≥ (0 : ℝ),
        dist (maximalIntegralCurve cubicNonlinearVectorField 1 t)
          (maximalIntegralCurve cubicNonlinearVectorField y₀ t) < ε := by
  intro ε hε
  obtain ⟨η, hη, hη_bound⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous continuous_exampleOneExtIcc) ε hε
  let η' : ℝ := min η (exampleOneMidUpper - 1)
  have hη' : 0 < η' := lt_min hη (sub_pos.mpr one_lt_exampleOneMidUpper)
  let U : Set sqrtExpOpen :=
    {x : sqrtExpOpen | dist (⟨1, one_mem_sqrtExpOpen⟩ : sqrtExpOpen) x < η'}
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp
    (isOpenMap_exampleOneMap U (isOpen_lt (continuous_const.dist continuous_id) continuous_const))
    1 ⟨⟨1, one_mem_sqrtExpOpen⟩, by simp [U, hη'], exampleOneMap_one⟩
  refine ⟨δ, hδ, fun y₀ hy₀ t ht ↦ ?_⟩
  obtain ⟨x₀, hx₀U, rfl⟩ := hball (by rwa [Metric.mem_ball, dist_comm])
  have hx₀_dist : dist (1 : ℝ) (x₀ : ℝ) < η' := hx₀U
  have hx₀_le_mid : (x₀ : ℝ) ≤ exampleOneMidUpper := by
    have : |(1 : ℝ) - (x₀ : ℝ)| < exampleOneMidUpper - 1 := hx₀_dist.trans_le (min_le_right _ _)
    linarith [neg_abs_le ((1 : ℝ) - (x₀ : ℝ))]
  have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  let γ₁ := maximalIntegralCurve (I := 𝓘(ℝ, ℝ)) (M := sqrtExpOpen)
    decayRestrictedSqrtExp ⟨1, one_mem_sqrtExpOpen⟩ t
  let γ₀ := maximalIntegralCurve (I := 𝓘(ℝ, ℝ)) (M := sqrtExpOpen)
    decayRestrictedSqrtExp x₀ t
  have hγ₁_val : (γ₁ : ℝ) = (1 : ℝ) * Real.exp (-t) :=
    maximalIntegralCurve_decayRestrictedSqrtExp_eq_of_nonneg ⟨1, one_mem_sqrtExpOpen⟩ ht
  have hγ₀_val : (γ₀ : ℝ) = (x₀ : ℝ) * Real.exp (-t) :=
    maximalIntegralCurve_decayRestrictedSqrtExp_eq_of_nonneg x₀ ht
  let p₁ : Icc (0 : ℝ) exampleOneMidUpper := ⟨(γ₁ : ℝ), ⟨γ₁.2.1.le, by
    rw [hγ₁_val]; exact (mul_le_of_le_one_right zero_le_one hexp_le).trans
      one_lt_exampleOneMidUpper.le⟩⟩
  let p₂ : Icc (0 : ℝ) exampleOneMidUpper := ⟨(γ₀ : ℝ), ⟨γ₀.2.1.le, by
    rw [hγ₀_val]; exact (mul_le_of_le_one_right x₀.2.1.le hexp_le).trans hx₀_le_mid⟩⟩
  have hp_dist : dist p₁ p₂ < η := by
    rw [Subtype.dist_eq, Real.dist_eq,
      show (p₁ : ℝ) - (p₂ : ℝ) = (1 - (x₀ : ℝ)) * Real.exp (-t) by
        dsimp [p₁, p₂]; rw [hγ₁_val, hγ₀_val]; ring,
      abs_mul, abs_of_pos (Real.exp_pos (-t))]
    exact (mul_le_of_le_one_right (abs_nonneg _) hexp_le).trans_lt
      (hx₀_dist.trans_le (min_le_left _ _))
  have hp₁_eq : exampleOneExtIcc p₁ = maximalIntegralCurve cubicNonlinearVectorField 1 t := by
    have hp₁_pos : 0 < (p₁ : ℝ) := γ₁.2.1
    simp only [exampleOneExtIcc, hp₁_pos, ↓reduceDIte]
    have hsub₁ : (⟨(p₁ : ℝ), hp₁_pos, p₁.2.2.trans_lt exampleOneMidUpper_lt_sqrtExp⟩ :
        sqrtExpOpen) = γ₁ := Subtype.ext rfl
    rw [hsub₁, ← exampleOneMap_one]
    exact exampleOneMap_maximalIntegralCurve_eq ⟨1, one_mem_sqrtExpOpen⟩ ht
  have hp₂_eq : exampleOneExtIcc p₂ =
      maximalIntegralCurve cubicNonlinearVectorField (exampleOneMap x₀) t := by
    have hp₂_pos : 0 < (p₂ : ℝ) := γ₀.2.1
    simp only [exampleOneExtIcc, hp₂_pos, ↓reduceDIte]
    have hsub₂ : (⟨(p₂ : ℝ), hp₂_pos, p₂.2.2.trans_lt exampleOneMidUpper_lt_sqrtExp⟩ :
        sqrtExpOpen) = γ₀ := Subtype.ext rfl
    rw [hsub₂]
    exact exampleOneMap_maximalIntegralCurve_eq x₀ ht
  rw [← hp₁_eq, ← hp₂_eq]; exact hη_bound hp_dist

/-- Forward-time stability of `exampleOneMap ⟨1, one_mem_sqrtExpOpen⟩ = 1` in `(ℝ, -y^3)` proved
via open-map transfer (`stability_maximalIntegralCurve_cubicNonlinear_one`). -/
theorem stability_cubicNonlinear_one_via_openMap :
    ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ y₀ : ℝ, dist 1 y₀ < δ →
      ∀ t ≥ (0 : ℝ),
        dist (1 / Real.sqrt (1 + 2 * t)) (y₀ / Real.sqrt (1 + 2 * y₀ ^ 2 * t)) < ε := by
  intro ε hε
  obtain ⟨δ, hδ, hstab⟩ := stability_maximalIntegralCurve_cubicNonlinear_one ε hε
  refine ⟨δ, hδ, fun y₀ hy₀ t ht ↦ ?_⟩
  have h1 := maximalIntegralCurve_cubicNonlinearVectorField_eq_of_nonneg (1 : ℝ) ht
  have h2 := maximalIntegralCurve_cubicNonlinearVectorField_eq_of_nonneg y₀ ht
  simp only [one_pow, mul_one] at h1
  rw [← h1, ← h2]
  exact hstab y₀ hy₀ t ht

/-- Forward-time stability of `y₀ = 1` in `(ℝ, -y^3)` proved directly from the explicit solution
formula `t ↦ y₀ / √(1 + 2 y₀² t)`. -/
theorem stability_cubicNonlinear_one :
    ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ y₀ : ℝ, dist 1 y₀ < δ →
      ∀ t ≥ (0 : ℝ),
        dist (1 / Real.sqrt (1 + 2 * t)) (y₀ / Real.sqrt (1 + 2 * y₀ ^ 2 * t)) < ε := by
  intro ε hε
  refine ⟨min (1 / 2) (ε / 6), lt_min (by norm_num) (by positivity), fun y₀ hy₀ t ht ↦ ?_⟩
  have hy_half : |1 - y₀| < 1 / 2 := hy₀.trans_le (min_le_left _ _)
  have hy_eps : |1 - y₀| < ε / 6 := hy₀.trans_le (min_le_right _ _)
  have hy_pos : (0 : ℝ) < y₀ := by linarith [le_abs_self (1 - y₀)]
  have hy_lt : y₀ < 3 / 2 := by linarith [neg_abs_le (1 - y₀)]
  set A : ℝ := Real.sqrt (1 + 2 * t); set B : ℝ := Real.sqrt (1 + 2 * y₀ ^ 2 * t)
  have hA_ge : 1 ≤ A := Real.sqrt_one ▸ Real.sqrt_le_sqrt (by linarith)
  have hB_ge : 1 ≤ B := Real.sqrt_one ▸ Real.sqrt_le_sqrt (by nlinarith)
  have hA_pos : 0 < A := zero_lt_one.trans_le hA_ge
  have hB_pos : 0 < B := zero_lt_one.trans_le hB_ge
  have hsum_pos : 0 < A + B := by linarith
  have hBA : |B - A| ≤ 5 * |1 - y₀| * t / (A + B) := by
    have hBA_eq : B - A = (2 * (y₀ + 1) * (y₀ - 1) * t) / (A + B) := by
      have hdiff_sq : B ^ 2 - A ^ 2 = 2 * (y₀ + 1) * (y₀ - 1) * t := by
        rw [Real.sq_sqrt (by nlinarith), Real.sq_sqrt (by linarith)]; ring
      rw [← hdiff_sq]; field_simp [hsum_pos.ne']; ring
    rw [hBA_eq, abs_div, abs_of_pos hsum_pos, abs_mul, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (by linarith : 0 < y₀ + 1),
      abs_of_nonneg ht, abs_sub_comm]
    refine div_le_div_of_nonneg_right ?_ hsum_pos.le
    have := mul_nonneg (abs_nonneg (1 - y₀)) ht; have : 2 * (y₀ + 1) ≤ 5 := by linarith
    nlinarith
  have h2t_le : 2 * t ≤ A * B * (A + B) := by
    have := Real.sq_sqrt (by linarith : 0 ≤ 1 + 2 * t)
    have := Real.sq_sqrt (by nlinarith : 0 ≤ 1 + 2 * y₀ ^ 2 * t)
    have := le_mul_of_one_le_right hA_pos.le hB_ge; have := le_mul_of_one_le_left hB_pos.le hA_ge
    nlinarith
  have hterm1 : |(1 - y₀) / A| < ε / 6 := by
    rw [abs_div, abs_of_pos hA_pos]; exact (div_le_self (abs_nonneg _) hA_ge).trans_lt hy_eps
  have hterm2 : |y₀ * ((B - A) / (A * B))| ≤ (15 / 4) * |1 - y₀| := by
    rw [abs_mul, abs_of_pos hy_pos, abs_div, abs_of_pos (mul_pos hA_pos hB_pos)]
    have hfrac : |B - A| / (A * B) ≤ (5 / 2) * |1 - y₀| := by
      rw [div_le_iff₀ (mul_pos hA_pos hB_pos)]
      calc |B - A| ≤ 5 * |1 - y₀| * t / (A + B) := hBA
        _ = ((5 / 2) * |1 - y₀| * (2 * t)) / (A + B) := by ring
        _ ≤ ((5 / 2) * |1 - y₀| * (A * B * (A + B))) / (A + B) := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left h2t_le (mul_nonneg (by positivity) (abs_nonneg _)))
            hsum_pos.le
        _ = (5 / 2) * |1 - y₀| * (A * B) := by
          rw [← mul_assoc]; exact mul_div_cancel_right₀ _ hsum_pos.ne'
    exact (mul_le_mul hy_lt.le hfrac (div_nonneg (abs_nonneg _) (mul_pos hA_pos hB_pos).le)
      (by norm_num)).trans_eq (by ring)
  rw [Real.dist_eq, show 1 / A - y₀ / B = (1 - y₀) / A + y₀ * ((B - A) / (A * B)) by
    field_simp [hA_pos.ne', hB_pos.ne']; ring]
  exact (abs_add_le _ _).trans_lt ((add_lt_add_of_lt_of_le hterm1
    (hterm2.trans (mul_le_mul_of_nonneg_left hy_eps.le (by norm_num)))).trans_le (by linarith))

end ExampleOne

/-! ### Example 4.2: Stability transfer along `x ↦ -log x` without precompactness -/

section ExampleTwo

/-- The positive real half-line `ℝ^{>0} = (0, ∞)` viewed as an open submanifold `Opens ℝ`. -/
@[expose] def posRealOpen : Opens ℝ := ⟨Ioi 0, isOpen_Ioi⟩

/-- The linear decay vector field `x ↦ -x` restricted to `ℝ^{>0}`. -/
noncomputable def decayRestrictedPosReal :
    ContMDiffSection 𝓘(ℝ, ℝ) ℝ ∞ (TangentSpace 𝓘(ℝ, ℝ) : posRealOpen → Type) where
  toFun x := (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) x).symm
    (decayLinearVectorField x)
  contMDiff_toFun := contMDiffAt_restrictRealVectorField posRealOpen decayLinearVectorField

@[simp, grind =]
theorem decayRestrictedPosReal_apply (x : posRealOpen) : decayRestrictedPosReal x = -(x : ℝ) := by
  change (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) x).symm
    (decayLinearVectorField x) = -(x : ℝ)
  rw [TauCeti.Manifold.tangentSpaceOpenEquiv_symm_apply, decayLinearVectorField_apply]

/-- The map `g : ℝ^{>0} → ℝ` of Example 4.2 given by `g(x) = -log x`. -/
@[expose] noncomputable def negLogMap (x : posRealOpen) : ℝ := -Real.log (x : ℝ)

@[simp, grind =]
theorem negLogMap_apply (x : posRealOpen) : negLogMap x = -Real.log (x : ℝ) := rfl

private lemma isMIntegralCurve_decayRestrictedPosReal (x₀ : posRealOpen) :
    IsMIntegralCurve (fun t : ℝ ↦
        (⟨(x₀ : ℝ) * Real.exp (-t), mul_pos x₀.2 (Real.exp_pos (-t))⟩ : posRealOpen))
      decayRestrictedPosReal :=
  isMIntegralCurve_iff_isMIntegralCurveOn.mpr <| isMIntegralCurveOn_of_restrict
    (fun x ↦ ContinuousLinearEquiv.apply_symm_apply _ _) fun t _ ↦ by
      simpa only [decayLinearVectorField_apply, mul_neg] using
        (((hasDerivAt_neg t).exp.const_mul (x₀ : ℝ)).congr_deriv (by ring))

/-- The restricted vector field `x ↦ -x` on `ℝ^{>0}` is complete, with global solutions
`t ↦ ⟨x₀ * exp(-t), ...⟩`. -/
theorem isCompleteVectorField_decayRestrictedPosReal :
    TauCeti.IsCompleteVectorField decayRestrictedPosReal :=
  TauCeti.isCompleteVectorField_of_forall_exists_isMIntegralCurve fun x₀ ↦
    ⟨fun t ↦ ⟨(x₀ : ℝ) * Real.exp (-t), mul_pos x₀.2 (Real.exp_pos (-t))⟩,
      Subtype.ext (by simp), isMIntegralCurve_decayRestrictedPosReal x₀⟩

/-- Explicit solution formula for `(ℝ^{>0}, -x)`: `solutionMap ... x₀ t = ⟨x₀ * exp(-t), ...⟩`. -/
@[simp, grind =]
theorem solutionMap_decayRestrictedPosReal_apply (x₀ : posRealOpen) (t : ℝ) :
    solutionMap decayRestrictedPosReal isCompleteVectorField_decayRestrictedPosReal x₀ t =
      ⟨(x₀ : ℝ) * Real.exp (-t), mul_pos x₀.2 (Real.exp_pos (-t))⟩ := by
  rw [solutionMap_apply, ← (isMIntegralCurve_decayRestrictedPosReal x₀).maximalIntegralCurve_eq
    (decayRestrictedPosReal.contMDiff.of_le (by simp)) t]
  ext; simp

/-- `negLogMap` is a smooth map of dynamical systems from `(ℝ^{>0}, -x)` to `(ℝ, d/dt)`. -/
theorem isSystemMap_negLogMap :
    IsSystemMap 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) negLogMap decayRestrictedPosReal unitTimeVectorField := by
  refine isSystemMap_of_restrict (fun x ↦ ContinuousLinearEquiv.apply_symm_apply _ _) rfl
    (fun u hu ↦ (((contDiff_id.contDiffAt.log hu.ne').neg).contMDiffAt).contMDiffWithinAt)
    fun x ↦ ⟨-(x : ℝ)⁻¹, (Real.hasDerivAt_log x.2.ne').neg, ?_⟩
  simp only [decayLinearVectorField_apply, unitTimeVectorField_apply]; field_simp [x.2.ne']

/-- Homeomorphism `ℝ^{>0} ≃ₜ ℝ` realized by `negLogMap` with inverse `y ↦ exp(-y)`. -/
private noncomputable def negLogHomeomorph : posRealOpen ≃ₜ ℝ where
  toFun := negLogMap
  invFun y := ⟨Real.exp (-y), Real.exp_pos (-y)⟩
  left_inv x := Subtype.ext (by simp [negLogMap, Real.exp_log x.2])
  right_inv y := by simp [negLogMap, Real.log_exp]
  continuous_toFun := isSystemMap_negLogMap.continuous
  continuous_invFun := Continuous.subtype_mk (Real.continuous_exp.comp continuous_neg) _

/-- `negLogMap` is an open map (in fact a homeomorphism) from `ℝ^{>0}` onto `ℝ`. -/
theorem isOpenMap_negLogMap : IsOpenMap negLogMap := negLogHomeomorph.isOpenMap

/-- Every point of `(ℝ^{>0}, -x)` is stable. -/
theorem isStableSystem_decayRestrictedPosReal :
    IsStableSystem decayRestrictedPosReal isCompleteVectorField_decayRestrictedPosReal := by
  intro x₀; rw [isStablePoint_iff_forall_nonneg_dist]
  refine fun ε hε ↦ ⟨ε, hε, fun x hx t ht ↦ ?_⟩
  rw [Subtype.dist_eq, solutionMap_decayRestrictedPosReal_apply,
    solutionMap_decayRestrictedPosReal_apply, Real.dist_eq, ← sub_mul, abs_mul,
    abs_of_pos (Real.exp_pos (-t))]
  exact (mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr (by linarith))).trans_lt hx

/-- No point of `(ℝ^{>0}, -x)` has a precompact forward orbit in `ℝ^{>0}`, because `(0, x₀]`
accumulates at `0 ∉ ℝ^{>0}`. -/
theorem not_hasPrecompactForwardOrbitPoint_decayRestrictedPosReal (x₀ : posRealOpen) :
    ¬ HasPrecompactForwardOrbitPoint decayRestrictedPosReal
        isCompleteVectorField_decayRestrictedPosReal x₀ := by
  intro hcomp
  have hzero_mem : (0 : ℝ) ∈ (Subtype.val : posRealOpen → ℝ) '' forwardOrbitClosure
      (solutionMap decayRestrictedPosReal isCompleteVectorField_decayRestrictedPosReal x₀) := by
    rw [← (hcomp.image continuous_subtype_val).isClosed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_gt ((x₀ : ℝ) / ε)
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    refine ⟨(x₀ : ℝ) / ((n : ℝ) + 1), ⟨⟨(x₀ : ℝ) / ((n : ℝ) + 1), div_pos x₀.2 hn_pos⟩,
      subset_closure ⟨Real.log ((n : ℝ) + 1), Real.log_nonneg (by linarith), Subtype.ext ?_⟩, rfl⟩,
      ?_⟩
    · simp only [solutionMap_decayRestrictedPosReal_apply, Real.exp_neg, Real.exp_log hn_pos,
        div_eq_mul_inv]
    · rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (div_pos x₀.2 hn_pos), div_lt_iff₀ hn_pos]
      have := (div_lt_iff₀ hε).mp (hn.trans (by linarith : (n : ℝ) < (n : ℝ) + 1)); linarith
  obtain ⟨y, _, hy0⟩ := hzero_mem; exact y.2.ne' hy0

/-- The pushforward `IntegralCurveSpace.map isSystemMap_negLogMap` is continuous everywhere on
`IntegralCurveSpace decayRestrictedPosReal`, even though forward orbits in `ℝ^{>0}` are not
precompact, because `negLogMap (γ t) = negLogMap (γ 0) + t` makes `edist` depend only on `t = 0`.
-/
theorem continuousAt_integralCurveSpaceMap_negLogMap
    (γ : IntegralCurveSpace decayRestrictedPosReal) :
    ContinuousAt (IntegralCurveSpace.map isSystemMap_negLogMap) γ := by
  rw [ContinuousAt, (nhds_hasBasis_integralCurveOpenBall γ).tendsto_iff
    (nhds_hasBasis_integralCurveOpenBall (γ.map isSystemMap_negLogMap))]
  intro ε hε
  obtain ⟨δ, hδ, hneg⟩ :=
    Metric.continuousAt_iff.mp (isSystemMap_negLogMap.continuous.continuousAt (x := γ 0)) ε hε
  refine ⟨δ, hδ, fun η hη ↦ ?_⟩
  rw [mem_integralCurveOpenBall] at hη ⊢
  have h0_ed : edist (γ 0) (η 0) < ENNReal.ofReal δ :=
    (edist_eval_zero_le γ η).trans_lt hη
  rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hδ, dist_comm] at h0_ed
  have hdist0 : dist (negLogMap (γ 0)) (negLogMap (η 0)) < ε := by
    rw [dist_comm]
    exact hneg h0_ed
  have hle : edist (γ.map isSystemMap_negLogMap) (η.map isSystemMap_negLogMap) ≤
      ENNReal.ofReal (dist (negLogMap (γ 0)) (negLogMap (η 0))) := by
    rw [edist_integralCurveSpace_le_iff]
    intro t _
    have hγt : γ t =
        solutionMap decayRestrictedPosReal
          isCompleteVectorField_decayRestrictedPosReal (γ 0) t :=
      DFunLike.congr_fun
        (solutionMap_eval_zero decayRestrictedPosReal
          isCompleteVectorField_decayRestrictedPosReal γ).symm t
    have hηt : η t =
        solutionMap decayRestrictedPosReal
          isCompleteVectorField_decayRestrictedPosReal (η 0) t :=
      DFunLike.congr_fun
        (solutionMap_eval_zero decayRestrictedPosReal
          isCompleteVectorField_decayRestrictedPosReal η).symm t
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    simp only [IntegralCurveSpace.map_apply, hγt, hηt, solutionMap_decayRestrictedPosReal_apply,
      negLogMap_apply, Real.dist_eq]
    rw [Real.log_mul (γ 0).2.ne' (Real.exp_pos (-t)).ne',
      Real.log_mul (η 0).2.ne' (Real.exp_pos (-t)).ne', Real.log_exp]
    ring_nf
  exact hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr hdist0)

/-- Transfer of stability from `(ℝ^{>0}, -x)` along the open homeomorphism `negLogMap` recovers
stability of every point of `(ℝ, d/dt)` via `continuousAt_comp_of_isOpenMap`. -/
theorem isStableSystem_unitTimeVectorField_via_negLogMap :
    IsStableSystem unitTimeVectorField isCompleteVectorField_unitTimeVectorField := by
  intro y₀
  let x₀ : posRealOpen := ⟨Real.exp (-y₀), Real.exp_pos (-y₀)⟩
  have hx₀_map : negLogMap x₀ = y₀ := by simp [negLogMap, x₀, Real.log_exp]
  have hsq : solutionMap unitTimeVectorField isCompleteVectorField_unitTimeVectorField ∘ negLogMap =
      IntegralCurveSpace.map isSystemMap_negLogMap ∘
        solutionMap decayRestrictedPosReal isCompleteVectorField_decayRestrictedPosReal :=
    funext fun x ↦ (isSystemMap_negLogMap.map_solutionMap
      isCompleteVectorField_decayRestrictedPosReal
      isCompleteVectorField_unitTimeVectorField x).symm
  rw [isStablePoint_def, ← hx₀_map]
  exact continuousAt_comp_of_isOpenMap isOpenMap_negLogMap hsq
    (isStableSystem_decayRestrictedPosReal x₀)
    (continuousAt_integralCurveSpaceMap_negLogMap _)

end ExampleTwo

/-! ### Completeness counterexamples -/

section CompletenessCounterexamples

/-- The reciprocal map `h(x) = x⁻¹` from `ℝ^{>0}` into `ℝ`. -/
@[expose] noncomputable def reciprocalMap (x : posRealOpen) : ℝ := (x : ℝ)⁻¹

@[simp, grind =]
theorem reciprocalMap_apply (x : posRealOpen) : reciprocalMap x = (x : ℝ)⁻¹ := rfl

/-- The incomplete compatible metric `d'(x, y) = |x⁻¹ - y⁻¹|` on `ℝ^{>0}`, pulled back from `ℝ`
along `reciprocalMap`. -/
@[expose, instance_reducible]
noncomputable def invMetricPosReal : MetricSpace posRealOpen :=
  MetricSpace.induced reciprocalMap (fun _ _ h ↦ Subtype.ext (inv_injective h)) inferInstance

private noncomputable def invSelfPosReal : posRealOpen ≃ₜ posRealOpen where
  toFun x := ⟨(x : ℝ)⁻¹, inv_pos.mpr x.2⟩
  invFun x := ⟨(x : ℝ)⁻¹, inv_pos.mpr x.2⟩
  left_inv x := Subtype.ext (inv_inv (x : ℝ))
  right_inv x := Subtype.ext (inv_inv (x : ℝ))
  continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.inv₀ fun x ↦ x.2.ne') _
  continuous_invFun := Continuous.subtype_mk (continuous_subtype_val.inv₀ fun x ↦ x.2.ne') _

/-- The metric `invMetricPosReal` (`d'(x, y) = |x⁻¹ - y⁻¹|`) induces the standard subspace
topology on `ℝ^{>0}`. -/
theorem invMetricPosReal_toTopologicalSpace_eq :
    invMetricPosReal.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace posRealOpen) :=
  (Topology.IsInducing.subtypeVal.comp invSelfPosReal.isInducing).eq_induced.symm

/-- With respect to the standard Euclidean subspace metric on `ℝ^{>0}`, the point `x₁ = 1` is
totally bounded for `(ℝ^{>0}, -x)` (its forward orbit `(0, 1]` is totally bounded in `ℝ^{>0}`). -/
theorem isBoundedPointWRT_standard_decayRestrictedPosReal_one :
    IsBoundedPointWRT inferInstance decayRestrictedPosReal
      isCompleteVectorField_decayRestrictedPosReal ⟨1, zero_lt_one⟩ := by
  classical
  rw [isBoundedPointWRT_def, isBoundedCurveWRT_def]
  have hsub : forwardOrbit (solutionMap decayRestrictedPosReal
      isCompleteVectorField_decayRestrictedPosReal ⟨1, zero_lt_one⟩) ⊆
      (Subtype.val : posRealOpen → ℝ) ⁻¹' Icc (0 : ℝ) 1 := by
    rintro y ⟨t, ht, rfl⟩; rw [mem_preimage, solutionMap_decayRestrictedPosReal_apply]
    exact ⟨by dsimp; positivity, by
      dsimp; rw [one_mul]; exact Real.exp_le_one_iff.mpr (by linarith [mem_Ici.mp ht])⟩
  refine TotallyBounded.subset hsub (Metric.totallyBounded_iff.mpr fun ε hε ↦ ?_)
  obtain ⟨s, hs_fin, hs_cov⟩ := Metric.totallyBounded_iff.mp
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)).totallyBounded (ε / 2) (half_pos hε)
  let pick : ℝ → posRealOpen := fun y ↦
    if h : ∃ z : posRealOpen, dist (z : ℝ) y < ε / 2 then Classical.choose h else ⟨1, zero_lt_one⟩
  refine ⟨pick '' s, hs_fin.image pick, fun z hz ↦ ?_⟩
  obtain ⟨y, hys, hzy⟩ := mem_iUnion₂.mp (hs_cov hz)
  have hex : ∃ w : posRealOpen, dist (w : ℝ) y < ε / 2 := ⟨z, Metric.mem_ball.mp hzy⟩
  have hpick : dist ((pick y : posRealOpen) : ℝ) y < ε / 2 := by
    simp only [pick, hex, ↓reduceDIte]; exact Classical.choose_spec hex
  refine mem_iUnion₂.mpr ⟨pick y, mem_image_of_mem pick hys, Metric.mem_ball.mpr ?_⟩
  rw [Subtype.dist_eq]; exact (dist_triangle_right (z : ℝ) ((pick y : posRealOpen) : ℝ) y).trans_lt
    ((add_lt_add (Metric.mem_ball.mp hzy) hpick).trans_eq (add_halves ε))

/-- Counterexample to Remark 3.6: `x₁ = 1` is totally bounded in
`(ℝ^{>0}, |· - ·|)`, yet its forward orbit closure in `ℝ^{>0}` is NOT compact. -/
theorem not_hasPrecompactForwardOrbitPoint_decayRestrictedPosReal_one :
    ¬ HasPrecompactForwardOrbitPoint decayRestrictedPosReal
        isCompleteVectorField_decayRestrictedPosReal ⟨1, zero_lt_one⟩ :=
  not_hasPrecompactForwardOrbitPoint_decayRestrictedPosReal ⟨1, zero_lt_one⟩

/-- Counterexample to Proposition 3.1 without completeness:
although `d_M(x, y) = |x - y|` and `d_M'(x, y) = |x⁻¹ - y⁻¹|` induce the same topology on
`ℝ^{>0}` and `x₁ = 1` is `d_M`-totally bounded, no `d_M`-open ball around `φ_{X, x₁}` is contained
in the `d_M'`-open ball of radius `1`. -/
theorem not_exists_standard_ball_subset_invMetric_ball_one :
    ¬ ∃ ε > (0 : ℝ),
      {η : IntegralCurveSpace decayRestrictedPosReal |
        @edist _ (integralCurveEMetric decayRestrictedPosReal inferInstance).toEDist
          (solutionMap decayRestrictedPosReal isCompleteVectorField_decayRestrictedPosReal
            ⟨1, zero_lt_one⟩) η < ENNReal.ofReal ε} ⊆
      {η : IntegralCurveSpace decayRestrictedPosReal |
        @edist _ (integralCurveEMetric decayRestrictedPosReal invMetricPosReal).toEDist
          (solutionMap decayRestrictedPosReal isCompleteVectorField_decayRestrictedPosReal
            ⟨1, zero_lt_one⟩) η < ENNReal.ofReal 1} := by
  rintro ⟨ε, hε, hsub⟩
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
  let x_δ : posRealOpen := ⟨1 + δ, show 0 < 1 + δ by linarith⟩
  let γ₁ := solutionMap decayRestrictedPosReal isCompleteVectorField_decayRestrictedPosReal
    ⟨1, zero_lt_one⟩
  let η := solutionMap decayRestrictedPosReal isCompleteVectorField_decayRestrictedPosReal x_δ
  have hη_std :
      @edist _ (integralCurveEMetric decayRestrictedPosReal inferInstance).toEDist γ₁ η <
        ENNReal.ofReal ε := by
    have hle :
        @edist _ (integralCurveEMetric decayRestrictedPosReal inferInstance).toEDist γ₁ η ≤
          ENNReal.ofReal δ := by
      rw [edist_integralCurveSpace_le_iff]; refine fun t ht ↦ ?_
      rw [edist_dist, Subtype.dist_eq, solutionMap_decayRestrictedPosReal_apply,
        solutionMap_decayRestrictedPosReal_apply, Real.dist_eq,
        show (1 : ℝ) * Real.exp (-t) - (1 + δ) * Real.exp (-t) = -(δ * Real.exp (-t)) by ring,
        abs_neg, abs_of_pos (mul_pos hδ (Real.exp_pos (-t)))]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_of_le_one_right hδ.le (Real.exp_le_one_iff.mpr (by linarith)))
    exact hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr
      ((min_le_left _ _).trans_lt (half_lt_self hε)))
  have hc : 0 < 1 - (1 + δ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ (lt_add_of_pos_right 1 hδ))
  let T : ℝ := 2 / (1 - (1 + δ)⁻¹)
  have ht_bound :
      @edist posRealOpen invMetricPosReal.toEDist (γ₁ T) (η T) < ENNReal.ofReal 1 :=
    (@edist_le_forwardSupEDist_of_nonneg posRealOpen invMetricPosReal.toPseudoEMetricSpace
      γ₁ η T (by positivity)).trans_lt (hsub hη_std)
  rw [@edist_dist posRealOpen invMetricPosReal.toPseudoMetricSpace,
    ENNReal.ofReal_lt_ofReal_iff zero_lt_one] at ht_bound
  change |(γ₁ T : ℝ)⁻¹ - (η T : ℝ)⁻¹| < 1 at ht_bound
  rw [solutionMap_decayRestrictedPosReal_apply, solutionMap_decayRestrictedPosReal_apply]
    at ht_bound
  dsimp only [x_δ] at ht_bound
  rw [one_mul, mul_inv, Real.exp_neg, inv_inv,
    show Real.exp T - (1 + δ)⁻¹ * Real.exp T = (1 - (1 + δ)⁻¹) * Real.exp T by ring,
    abs_of_pos (mul_pos hc (Real.exp_pos T))] at ht_bound
  have hexp : 2 / (1 - (1 + δ)⁻¹) < Real.exp T := by have := Real.add_one_le_exp T; linarith
  have := (div_lt_iff₀ hc).mp hexp; linarith [mul_comm (Real.exp T) (1 - (1 + δ)⁻¹)]

/-- The reciprocal map `h(x) = x⁻¹` is a smooth map of dynamical systems from `(ℝ^{>0}, -x)` to
`(ℝ, y)`. -/
theorem isSystemMap_reciprocalMap :
    IsSystemMap 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) reciprocalMap decayRestrictedPosReal
      expandingLinearVectorField := by
  refine isSystemMap_of_restrict (fun x ↦ ContinuousLinearEquiv.apply_symm_apply _ _) rfl
    (fun u hu ↦ ((contDiff_id.contDiffAt.inv hu.ne').contMDiffAt).contMDiffWithinAt)
    fun x ↦ ⟨-((x : ℝ) ^ 2)⁻¹,
      by simpa only [one_div] using (hasDerivAt_inv x.2.ne').congr_deriv (by ring), ?_⟩
  simp only [decayLinearVectorField_apply, expandingLinearVectorField_apply]; field_simp [x.2.ne']

/-- `reciprocalMap : ℝ^{>0} → ℝ` is an open map (homeomorphism onto `(0, ∞)`). -/
theorem isOpenMap_reciprocalMap : IsOpenMap reciprocalMap :=
  isOpen_Ioi.isOpenMap_subtype_val.comp invSelfPosReal.isOpenMap

/-- The point `x₁ = 1` is stable for `(ℝ^{>0}, -x)`. -/
theorem isStablePoint_decayRestrictedPosReal_one :
    IsStablePoint decayRestrictedPosReal isCompleteVectorField_decayRestrictedPosReal
      ⟨1, zero_lt_one⟩ :=
  isStableSystem_decayRestrictedPosReal ⟨1, zero_lt_one⟩

/-- The point `x₁ = 1` is bounded (`IsBoundedPoint`) in `(ℝ^{>0}, -x)`. -/
theorem isBoundedPoint_decayRestrictedPosReal_one :
    IsBoundedPoint decayRestrictedPosReal isCompleteVectorField_decayRestrictedPosReal
      ⟨1, zero_lt_one⟩ :=
  isBoundedPointWRT_standard_decayRestrictedPosReal_one

/-- `reciprocalMap ⟨1, zero_lt_one⟩ = 1` is NOT stable in `(ℝ, y)`. -/
theorem not_isStablePoint_expandingLinearVectorField_one :
    ¬ IsStablePoint expandingLinearVectorField isCompleteVectorField_expandingLinearVectorField
        1 := by
  rw [isStablePoint_iff_forall_nonneg_dist]; push Not
  refine ⟨1, zero_lt_one, fun δ hδ ↦ ⟨1 + δ / 2, ?_, max 0 (2 / (δ / 2)), le_max_left _ _, ?_⟩⟩
  · rw [Real.dist_eq, show (1 : ℝ) - (1 + δ / 2) = -(δ / 2) by ring, abs_neg,
      abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  · let T := max 0 (2 / (δ / 2))
    rw [solutionMap_expandingLinearVectorField_apply, solutionMap_expandingLinearVectorField_apply,
      Real.dist_eq, show (1 : ℝ) * Real.exp T - (1 + δ / 2) * Real.exp T =
        -((δ / 2) * Real.exp T) by ring,
      abs_neg, abs_of_pos (mul_pos (half_pos hδ) (Real.exp_pos _))]
    have hexp : 2 / (δ / 2) < Real.exp T := by
      have := Real.add_one_le_exp T; have : 2 / (δ / 2) ≤ T := le_max_right _ _; linarith
    have := (div_lt_iff₀ (half_pos hδ)).mp hexp; linarith [mul_comm (Real.exp T) (δ / 2)]

/-- `reciprocalMap ⟨1, zero_lt_one⟩` is NOT stable in `(ℝ, y)`. -/
theorem not_isStablePoint_expandingLinearVectorField_reciprocalMap_one :
    ¬ IsStablePoint expandingLinearVectorField isCompleteVectorField_expandingLinearVectorField
        (reciprocalMap ⟨1, zero_lt_one⟩) := by
  simpa only [reciprocalMap_apply, inv_one] using not_isStablePoint_expandingLinearVectorField_one

/-- Counterexample to Lemma 4.1 without
precompactness/completeness: `x₁ = 1` is totally bounded in `(ℝ^{>0}, |· - ·|)` and
`reciprocalMap` is a smooth open map of dynamical systems, yet `IntegralCurveSpace.map` is
discontinuous at `φ_{X, x₁}`. -/
theorem not_continuousAt_integralCurveSpace_map_reciprocalMap :
    ¬ ContinuousAt (IntegralCurveSpace.map isSystemMap_reciprocalMap)
        (solutionMap decayRestrictedPosReal isCompleteVectorField_decayRestrictedPosReal
          ⟨1, zero_lt_one⟩) := by
  intro hcont
  apply not_isStablePoint_expandingLinearVectorField_reciprocalMap_one
  rw [isStablePoint_def, ContinuousAt, tendsto_nhds]
  intro U hU hmemU
  have hcomp_cont := hcont.comp isStablePoint_decayRestrictedPosReal_one
  have heq_fn : IntegralCurveSpace.map isSystemMap_reciprocalMap ∘
      solutionMap decayRestrictedPosReal isCompleteVectorField_decayRestrictedPosReal =
      solutionMap expandingLinearVectorField isCompleteVectorField_expandingLinearVectorField ∘
        reciprocalMap :=
    funext fun x ↦ isSystemMap_reciprocalMap.map_solutionMap
      isCompleteVectorField_decayRestrictedPosReal
      isCompleteVectorField_expandingLinearVectorField x
  rw [heq_fn] at hcomp_cont
  obtain ⟨V, hVU, hV_open, hx₁V⟩ := mem_nhds_iff.mp
    (hcomp_cont.preimage_mem_nhds (hU.mem_nhds hmemU))
  exact Filter.mem_of_superset ((isOpenMap_reciprocalMap V hV_open).mem_nhds
    ⟨⟨1, zero_lt_one⟩, hx₁V, rfl⟩) (by rintro y ⟨x, hxV, rfl⟩; exact hVU hxV)

end CompletenessCounterexamples

end Papers.arxiv_2304_07834
