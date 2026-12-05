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

public import Papers.arxiv_2312_11304.CalibratedCycles
public import TauCeti.Geometry.Manifold.Orientation.Sphere
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

/-!
# Exact Calibration and Zero-Limit Witness on `S²`

Formalizes an unconditional witness for the zero-limit branch of Remark 4.3 (`main.tex:263–264`)
from Ryohei Chihara, *Proximal algorithm and calibrated cycles* (`arXiv:2312.11304v1`) under
standard Lean axioms:

* `sphereTwoOrientation`: canonical outward-normal orientation on the round unit `2`-sphere `S²`.
* `sphereExactCalibration`: exact smooth `1`-form calibration `d(x₀)` on `S²`.
* `sphereExactCalibration_nondegenerate`: non-vanishing form and non-trivial fiberwise calibration
  cone at `(0, 1, 0) ∈ S²`.
* `eq_zero_of_isCalibratedCycle_sphereExactCalibration` and
  `eq_zero_of_isL2CalibratedCycle_sphereExactCalibration`: absence of non-zero calibrated cycles.
* `tendsto_toWeakSpace_calibratedProximalStepSeq_sphereExactCalibration`: universal weak
  convergence to `0` and existence of constrained proximal sequences from any initial `L²` form.

## Source correspondence
Corresponds to `main.tex` (`arXiv:2312.11304v1`, Section 4,
Remark 4.3, `main.tex:263–264`).

## Formalization Notes
None.
-/

public section

noncomputable section

namespace Papers.arxiv_2312_11304

open Bundle DifferentialForm ExteriorCalculus Filter MeasureTheory Module Set TopologicalSpace
open scoped ContDiff ENNReal Manifold NNReal RealInnerProductSpace Topology

/-! ### Unconditional Exact Calibration and Zero-Limit Witness on `S²` -/

section SphereWitness

private lemma fact_finrank_euclideanThree :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

attribute [local instance] fact_finrank_euclideanThree

/-- Canonical outward-normal orientation on the round unit `2`-sphere `S² ⊂ ℝ³`. -/
def sphereTwoOrientation :
    TauCeti.Manifold.Orientation (𝓡 2)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (Fin 2) :=
  ((stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 3))).toBasis.reindex
    (finCongr finrank_euclideanSpace_fin)).orientation.sphereOrientation

private noncomputable def sphereHeightFun :
    C^∞⟮(𝓡 2), Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun x ↦ (x : EuclideanSpace ℝ (Fin 3)) 0,
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.contMDiff.comp
      (contMDiff_coe_sphere (n := 2) (E := EuclideanSpace ℝ (Fin 3)))⟩

private noncomputable def sphereHeightDiffForm :
    TauCeti.SmoothForm (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℝ 1 :=
  TauCeti.mextDerivₗ (𝓡 2) 0 (TauCeti.SmoothForm.ofFunction sphereHeightFun)

private lemma sphereHeightDiffForm_apply
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (v : TangentSpace (𝓡 2) x) :
    sphereHeightDiffForm.1 x ![v] =
      (mvfderiv (𝓡 2)
        ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
        x v) 0 := by
  rw [sphereHeightDiffForm, TauCeti.mextDerivₗ_zero_apply,
    TauCeti.SmoothForm.ofFunction_apply_zero]
  have hfun : (sphereHeightFun : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ) =
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) ∘
        Subtype.val := rfl
  let p0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 3)
  have hp0 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ) p0 (x : _) :=
    p0.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
  have hcoe : MDifferentiableAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) x :=
    (contMDiff_coe_sphere (m := ∞) (n := 2)
      (E := EuclideanSpace ℝ (Fin 3))).mdifferentiable (by simp) x
  rw [hfun, mvfderiv_apply_eq_mfderiv_apply, mfderiv_comp x hp0 hcoe,
    ContinuousLinearMap.comp_apply, p0.hasFDerivAt.hasMFDerivAt.mfderiv,
    mvfderiv_apply_eq_mfderiv_apply]
  rfl

/-- Exact `1`-form calibration `d(x₀)` on the round unit `2`-sphere `S²`. -/
def sphereExactCalibration :
    Calibration (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 1 where
  toSmoothForm := sphereHeightDiffForm
  opNorm_le_one x := by
    rw [ContinuousForm.ofSmoothForm_apply]
    refine ContinuousAlternatingMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    have hv : v = ![v 0] := by ext i; rw [Subsingleton.elim i 0]; rfl
    rw [hv, sphereHeightDiffForm_apply, Real.norm_eq_abs, Fin.prod_univ_one,
      Matrix.cons_val_zero, one_mul]
    have hle : |(mvfderiv (𝓡 2)
        ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
        x (v 0)) (0 : Fin 3)| ≤
        ‖mvfderiv (𝓡 2)
          ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
          x (v 0)‖ := by
      simpa only [Real.norm_eq_abs] using
        PiLp.norm_apply_le
          (mvfderiv (𝓡 2)
            ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
            x (v 0))
          (0 : Fin 3)
    exact hle.trans_eq (TauCeti.norm_tangentSpace_sphere x (v 0)).symm
  closed :=
    LinearMap.congr_fun (TauCeti.mextDerivₗ_comp_mextDerivₗ
      (I := 𝓡 2) (M := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (F := ℝ) 0)
      (TauCeti.SmoothForm.ofFunction sphereHeightFun)

private lemma oneForm_massNorm_eq_fiberEuclidNorm {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (α : V [⋀^Fin 1]→L[ℝ] ℝ) :
    α.massNorm = fiberEuclidNorm V α ∧ ‖α‖ = fiberEuclidNorm V α := by
  let ℓ : StrongDual ℝ V :=
    { toFun := fun v ↦ α ![v]
      map_add' := fun u v ↦ α.map_vecCons_add ![] u v
      map_smul' := fun c v ↦ α.map_vecCons_smul ![] c v
      cont := by
        have h : (fun v : V ↦ α ![v]) = fun v : V ↦ α (fun _ : Fin 1 ↦ v) := by
          ext v; congr 1; funext i; rw [Subsingleton.elim i 0]; rfl
        rw [h]
        exact α.cont.comp (continuous_pi fun _ ↦ continuous_id) }
  let w : V := (InnerProductSpace.toDual ℝ V).symm ℓ
  have hrep : (TauCeti.alternatingFormEquiv V 1).symm α = exteriorPower.ιMulti ℝ 1 ![w] := by
    apply (TauCeti.alternatingFormEquiv V 1).injective
    rw [LinearEquiv.apply_symm_apply]
    ext v
    have hv : v = ![v 0] := by ext i; rw [Subsingleton.elim i 0]; rfl
    rw [hv, TauCeti.alternatingFormEquiv_ιMulti_apply]
    have hdet : (Matrix.of fun i j : Fin 1 ↦ ⟪![w] j, ![v 0] i⟫).det = ⟪w, v 0⟫ := by
      rw [Matrix.det_unique]; rfl
    rw [hdet, InnerProductSpace.toDual_symm_apply]
    rfl
  have hnorm_ι : ‖exteriorPower.ιMulti ℝ 1 ![w]‖ = ‖w‖ := by
    refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
    rw [← real_inner_self_eq_norm_sq, exteriorPower.inner_ιMulti_ιMulti, Matrix.det_unique]
    simp
  have hmass : α.massNorm = fiberEuclidNorm V α := by
    rw [ContinuousAlternatingMap.massNorm_def, hrep, exteriorPower.massNorm_ιMulti,
      fiberEuclidNorm_eq_norm_symm, hrep]
  have hop : ‖α‖ = fiberEuclidNorm V α := by
    have hle1 : ‖α‖ ≤ fiberEuclidNorm V α := opNorm_le_fiberEuclidNorm α
    have hle2 : fiberEuclidNorm V α ≤ ‖α‖ := by
      rw [fiberEuclidNorm_eq_norm_symm, hrep, hnorm_ι]
      rw [← (LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℝ V) w),
        (InnerProductSpace.toDual ℝ V).apply_symm_apply]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
      change |α ![v]| ≤ ‖α‖ * ‖v‖
      simpa only [Real.norm_eq_abs, Fin.prod_univ_one, Matrix.cons_val_zero] using α.le_opNorm ![v]
    exact le_antisymm hle1 hle2
  exact ⟨hmass, hop⟩

/-- Non-degeneracy of `sphereExactCalibration`: its `1`-form is non-zero and its fiberwise
calibration cone is non-trivial at the equatorial point `(0, 1, 0) ∈ S²`. -/
theorem sphereExactCalibration_nondegenerate :
    sphereExactCalibration.toSmoothForm ≠ 0 ∧
      ∃ x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ‖(ContinuousForm.ofSmoothForm sphereExactCalibration.toSmoothForm) x₀‖ = 1 ∧
        (calibrationConeStructure sphereTwoOrientation (by rfl : 1 + 1 = 2)
          sphereExactCalibration).fiber x₀ ≠ ⊥ := by
  let E := EuclideanSpace ℝ (Fin 3)
  have hx₀_norm : ‖EuclideanSpace.single (1 : Fin 3) (1 : ℝ)‖ = 1 := by simp
  let x₀ : Metric.sphere (0 : E) 1 :=
    ⟨EuclideanSpace.single 1 1, mem_sphere_zero_iff_norm.mpr hx₀_norm⟩
  have hu₀_orth : EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∈ (ℝ ∙ (x₀ : E))ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    change inner ℝ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) = 0
    rw [EuclideanSpace.inner_single_left]
    simp
  let u₀ : (ℝ ∙ (x₀ : E))ᗮ := ⟨EuclideanSpace.single (0 : Fin 3) (1 : ℝ), hu₀_orth⟩
  let v₀ : TangentSpace (𝓡 2) x₀ := (TauCeti.sphereTangentEquiv x₀).symm u₀
  have hv₀_norm : ‖v₀‖ = 1 := by
    dsimp only [v₀]
    rw [(TauCeti.sphereTangentEquiv x₀).symm.norm_map]
    change ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 1
    simp
  have heval : sphereExactCalibration.toSmoothForm.1 x₀ ![v₀] = 1 := by
    change sphereHeightDiffForm.1 x₀ ![v₀] = 1
    rw [sphereHeightDiffForm_apply, mvfderiv_apply_eq_mfderiv_apply,
      ← TauCeti.coe_sphereTangentEquiv_apply]
    dsimp only [v₀]
    rw [LinearIsometryEquiv.apply_symm_apply]
    change (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 = 1
    simp
  have hnorm1 : ‖(ContinuousForm.ofSmoothForm sphereExactCalibration.toSmoothForm) x₀‖ = 1 := by
    refine le_antisymm (sphereExactCalibration.opNorm_le_one x₀) ?_
    have hle := ((ContinuousForm.ofSmoothForm sphereExactCalibration.toSmoothForm) x₀).le_opNorm
      ![v₀]
    rw [ContinuousForm.ofSmoothForm_apply, heval, norm_one, Fin.prod_univ_one,
      Matrix.cons_val_zero, hv₀_norm, mul_one] at hle
    rw [ContinuousForm.ofSmoothForm_apply]
    exact hle
  have hne0 : sphereExactCalibration.toSmoothForm ≠ 0 := fun h0 ↦ by
    have hval := congrArg (fun α : TauCeti.SmoothForm (𝓡 2) _ ℝ 1 ↦ α.1 x₀ ![v₀]) h0
    rw [heval, Submodule.coe_zero, Pi.zero_apply] at hval
    simp at hval
  refine ⟨hne0, x₀, hnorm1, ?_⟩
  let _ := sphereTwoOrientation.fact_finrank_tangentSpace x₀
  let α₀ : TangentSpace (𝓡 2) x₀ [⋀^Fin 1]→L[ℝ] ℝ :=
    (ContinuousForm.ofSmoothForm sphereExactCalibration.toSmoothForm) x₀
  let β₀ : TangentSpace (𝓡 2) x₀ [⋀^Fin 1]→L[ℝ] ℝ :=
    (sphereTwoOrientation.orientationAt x₀).formHodgeStar
      (by rw [(sphereTwoOrientation.fact_finrank_tangentSpace x₀).out] :
        1 + 1 = Module.finrank ℝ (TangentSpace (𝓡 2) x₀)) α₀
  have hnormα : ‖α₀‖ = 1 := hnorm1
  have hβ₀_mem : β₀ ∈ (calibrationConeStructure sphereTwoOrientation (by rfl : 1 + 1 = 2)
      sphereExactCalibration).fiber x₀ := by
    rw [calibrationConeStructure_fiber, Orientation.mem_calibrationPointedCone,
      topFormCoeff_wedge_formHodgeStar, ← fiberEuclidNorm_sq,
      (oneForm_massNorm_eq_fiberEuclidNorm α₀).2.symm]
    have hmass_β : β₀.massNorm = α₀.massNorm := by
      dsimp only [β₀]; exact (sphereTwoOrientation.orientationAt x₀).massNorm_formHodgeStar _ α₀
    rw [hnormα, one_pow, hmass_β, (oneForm_massNorm_eq_fiberEuclidNorm α₀).1,
      ← (oneForm_massNorm_eq_fiberEuclidNorm α₀).2, hnormα]
  have hβ₀_ne : β₀ ≠ 0 := by
    intro h0
    have hstar_norm : ‖β₀‖ = ‖α₀‖ :=
      (sphereTwoOrientation.orientationAt x₀).norm_formHodgeStar _ α₀
    simp only [h0, norm_zero, hnormα] at hstar_norm
    exact zero_ne_one hstar_norm
  intro hbot
  rw [hbot] at hβ₀_mem
  exact hβ₀_ne hβ₀_mem

/-- On `S²` with `sphereExactCalibration`, there are no non-zero calibrated cycles
(`IsCalibratedCycle`). -/
theorem eq_zero_of_isCalibratedCycle_sphereExactCalibration
    (T : CurrentSpace (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 1)
    (hT : IsCalibratedCycle sphereTwoOrientation (by rfl : 1 + 1 = 2) (by rfl : 1 + 1 = 2)
      sphereExactCalibration T) :
    T = 0 :=
  eq_zero_of_isCalibratedCycle_of_eq_mextDeriv sphereTwoOrientation rfl rfl sphereExactCalibration
    (r := 0) rfl (TauCeti.SmoothForm.ofFunction sphereHeightFun) rfl hT

/-- On `S²` with `sphereExactCalibration`, there are no non-zero `L²` calibrated cycles. -/
theorem eq_zero_of_isL2CalibratedCycle_sphereExactCalibration
    (w : TauCeti.HodgeL2 sphereTwoOrientation (by rfl : 1 + 1 = 2))
    (hw : IsL2CalibratedCycle sphereTwoOrientation (by rfl : 1 + 1 = 2) (by rfl : 1 + 1 = 2)
      sphereExactCalibration w) :
    w = 0 :=
  eq_zero_of_isL2CalibratedCycle_of_eq_mextDeriv sphereTwoOrientation rfl rfl sphereExactCalibration
    (r := 0) rfl (TauCeti.SmoothForm.ofFunction sphereHeightFun) rfl hw

/-- **Unconditional zero-limit witness (Remark 4.3)**: on `(S², sphereExactCalibration)`, every
constrained proximal sequence converges weakly to `0`, and such a sequence exists from any initial
`L²` form `w₀`. -/
theorem tendsto_toWeakSpace_calibratedProximalStepSeq_sphereExactCalibration
    {h : ℝ≥0} (hh : 0 < h) :
    (∀ {seq : ℕ → TauCeti.HodgeL2 sphereTwoOrientation (by rfl : 1 + 1 = 2)},
      VariationalAnalysis.IsProximalStepSeq
        (fun u ↦ totalVariationEnergy sphereTwoOrientation (by rfl : 0 + 1 + 1 = 2)
            (by rfl : 1 + 1 = 2) u +
          TauCeti.erealIndicator
            (l2CalibratedCone sphereTwoOrientation (by rfl : 1 + 1 = 2) (by rfl : 1 + 1 = 2)
              sphereExactCalibration : Set _) u) h seq →
      Filter.Tendsto (fun j ↦ toWeakSpace ℝ _ (seq j)) Filter.atTop
        (𝓝 (toWeakSpace ℝ _ (0 : TauCeti.HodgeL2 sphereTwoOrientation (by rfl : 1 + 1 = 2))))) ∧
    (∀ w₀ : TauCeti.HodgeL2 sphereTwoOrientation (by rfl : 1 + 1 = 2),
      ∃ seq : ℕ → TauCeti.HodgeL2 sphereTwoOrientation (by rfl : 1 + 1 = 2),
        seq 0 = w₀ ∧
        VariationalAnalysis.IsProximalStepSeq
          (fun u ↦ totalVariationEnergy sphereTwoOrientation (by rfl : 0 + 1 + 1 = 2)
              (by rfl : 1 + 1 = 2) u +
            TauCeti.erealIndicator
              (l2CalibratedCone sphereTwoOrientation (by rfl : 1 + 1 = 2) (by rfl : 1 + 1 = 2)
                sphereExactCalibration : Set _) u) h seq) := by
  refine ⟨fun hseq ↦
    tendsto_toWeakSpace_calibrated_proximalStepSeq_zero_of_no_l2CalibratedCycle
      sphereTwoOrientation (by rfl : 0 + 1 + 1 = 2) rfl rfl sphereExactCalibration hh
      eq_zero_of_isL2CalibratedCycle_sphereExactCalibration hseq,
    fun w₀ ↦ ⟨fun k ↦ (TauCeti.proximalMap
        (fun u ↦ totalVariationEnergy sphereTwoOrientation (by rfl : 0 + 1 + 1 = 2)
            (by rfl : 1 + 1 = 2) u +
          TauCeti.erealIndicator
            (l2CalibratedCone sphereTwoOrientation (by rfl : 1 + 1 = 2) (by rfl : 1 + 1 = 2)
              sphereExactCalibration : Set _) u) h)^[k] w₀,
      rfl,
      VariationalAnalysis.isProximalStepSeq_iterate_proximalMap
        (VariationalAnalysis.isProper_add_erealIndicator
          (totalVariationEnergy_ne_bot sphereTwoOrientation (by rfl : 0 + 1 + 1 = 2) rfl)
          (l2CalibratedCone sphereTwoOrientation rfl rfl sphereExactCalibration).zero_mem
          (totalVariationEnergy_ne_top_zero sphereTwoOrientation (by rfl : 0 + 1 + 1 = 2) rfl))
        (VariationalAnalysis.convex_epigraph_add_erealIndicator
          (totalVariationEnergy_ne_bot sphereTwoOrientation (by rfl : 0 + 1 + 1 = 2) rfl)
          (convex_epigraph_totalVariationEnergy sphereTwoOrientation (by rfl : 0 + 1 + 1 = 2) rfl)
          (l2CalibratedCone sphereTwoOrientation rfl rfl sphereExactCalibration).convex)
        (VariationalAnalysis.lowerSemicontinuous_add_erealIndicator
          (totalVariationEnergy_ne_bot sphereTwoOrientation (by rfl : 0 + 1 + 1 = 2) rfl)
          (lowerSemicontinuous_totalVariationEnergy sphereTwoOrientation
            (by rfl : 0 + 1 + 1 = 2) rfl)
          (isClosed_l2CalibratedCone sphereTwoOrientation rfl rfl sphereExactCalibration))
        hh w₀⟩⟩

end SphereWitness

end Papers.arxiv_2312_11304

end
