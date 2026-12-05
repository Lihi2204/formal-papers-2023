module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Escalante, Victor Alberto
   Zavala-Perez, "Analysis of linearized Weyl gravity via the Hamilton-Jacobi method",
   arXiv:2302.07997 (v1), https://arxiv.org/abs/2302.07997. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_07997/README.md.
-/

public import Papers.arxiv_2302_07997.FirstOrderAction
public import Papers.arxiv_2302_07997.FrobeniusInvolution

/-!
# 3+1 Constant-Time Slicing of 4D Schwartz Fields

This module defines the constant-time spatial embedding `timeSliceMap t : Space3 → Spacetime` and
the continuous linear restriction map `timeSlice t : 𝓢(Spacetime, ℝ) →L[ℝ] 𝓢(Space3, ℝ)` via
`SchwartzMap.compCLMOfAntilipschitz`, proving commutation with spatial partial derivatives
(`partial4 i.succ` vs `partial3 i`), spatial Laplacians, time derivatives (`hasDerivAt_timeSlice`),
and spatial Ricci/Hessian slicing for symmetric tensor fields.

## Main declarations

- `Papers.arxiv_2302_07997.timeSliceCLM`, `timeSliceMap`: isometric embedding
  `x ↦ (t, x₁, x₂, x₃)` of `Space3` into `Spacetime`.
- `Papers.arxiv_2302_07997.timeSlice`: continuous linear restriction `𝓢(Spacetime, ℝ) →L[ℝ]
  𝓢(Space3, ℝ)`.
- `Papers.arxiv_2302_07997.timeSlice_partial4_succ`, `timeSlice_laplacianSpace4`,
  `hasDerivAt_timeSlice`, `timeSlice_eq_zero_iff`: calculus and injectivity bridges.
- `Papers.arxiv_2302_07997.symSlice`, `hSlice`, `timeSlice_spatialRicci`: 3+1 tensor slicing.

## Source correspondence

`main.tex` (`arXiv:2302.07997v1`), Section 2 (lines 55–225):
- Constant-time spatial restriction relating 4D fields on `Spacetime` to 3D canonical phase-space
  fields on `Space3`.

## Formalization Notes

None.
-/

noncomputable section

namespace Papers.arxiv_2302_07997

open SchwartzMap
open scoped LineDeriv SchwartzMap

public section

/-! ### 1. Isometric Embedding `Space3 → Spacetime` and Constant-Time Schwartz Restriction -/

private def timeSliceLin : Space3 →ₗ[ℝ] Spacetime where
  toFun x := WithLp.toLp 2 (Fin.cases (0 : ℝ) (fun i ↦ x i))
  map_add' x y := by
    ext μ
    refine Fin.cases ?_ (fun i ↦ ?_) μ <;> simp
  map_smul' c x := by
    ext μ
    refine Fin.cases ?_ (fun i ↦ ?_) μ <;> simp

/-- Linear spatial inclusion `x ↦ (0, x₁, x₂, x₃)` as a continuous linear map
`Space3 →L[ℝ] Spacetime`. -/
def timeSliceCLM : Space3 →L[ℝ] Spacetime :=
  timeSliceLin.toContinuousLinearMap

lemma timeSliceCLM_def (x : Space3) :
    timeSliceCLM x = WithLp.toLp 2 (Fin.cases (0 : ℝ) (fun i ↦ x i)) := by rfl

@[simp]
theorem timeSliceCLM_apply_zero (x : Space3) : timeSliceCLM x 0 = 0 := by rfl

@[simp]
theorem timeSliceCLM_apply_succ (x : Space3) (i : Fin 3) : timeSliceCLM x i.succ = x i := by rfl

@[simp]
theorem timeSliceCLM_space3Basis (i : Fin 3) :
    timeSliceCLM (space3Basis i) = spacetimeBasis i.succ := by
  ext μ
  refine Fin.cases ?_ (fun j ↦ ?_) μ
  · simp [Ne.symm (Fin.succ_ne_zero i)]
  · simp [Fin.succ_inj]

theorem norm_timeSliceCLM (x : Space3) : ‖timeSliceCLM x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp [timeSliceCLM_apply_zero, timeSliceCLM_apply_succ]

/-- Constant-time spatial slice embedding `x ↦ (t, x₁, x₂, x₃)` into 4D spacetime. -/
def timeSliceMap (t : ℝ) (x : Space3) : Spacetime :=
  t • spacetimeBasis 0 + timeSliceCLM x

lemma timeSliceMap_def (t : ℝ) (x : Space3) :
    timeSliceMap t x = t • spacetimeBasis 0 + timeSliceCLM x := by rfl

@[simp]
theorem timeSliceMap_apply_zero (t : ℝ) (x : Space3) : timeSliceMap t x 0 = t := by
  simp [timeSliceMap_def]

@[simp]
theorem timeSliceMap_apply_succ (t : ℝ) (x : Space3) (i : Fin 3) :
    timeSliceMap t x i.succ = x i := by
  simp [timeSliceMap_def]

theorem timeSliceMap_split (y : Spacetime) :
    timeSliceMap (y 0) (WithLp.toLp 2 fun i : Fin 3 ↦ y i.succ) = y := by
  ext μ
  refine Fin.cases ?_ (fun i ↦ ?_) μ <;> simp

theorem timeSliceMap_hasTemperateGrowth (t : ℝ) :
    Function.HasTemperateGrowth (timeSliceMap t) :=
  (Function.HasTemperateGrowth.const (t • spacetimeBasis 0)).add timeSliceCLM.hasTemperateGrowth

theorem timeSliceMap_isometry (t : ℝ) : Isometry (timeSliceMap t) := by
  rw [isometry_iff_dist_eq]
  intro x y
  rw [dist_eq_norm, dist_eq_norm]
  have hsub : timeSliceMap t x - timeSliceMap t y = timeSliceCLM (x - y) := by
    simp [timeSliceMap_def, map_sub]
  rw [hsub, norm_timeSliceCLM]

theorem timeSliceMap_antilipschitz (t : ℝ) : AntilipschitzWith 1 (timeSliceMap t) :=
  (timeSliceMap_isometry t).antilipschitzWith

/-- Constant-time restriction `f ↦ (x ↦ f(t, x))` on 4D Schwartz functions as a continuous linear
map `𝓢(Spacetime, ℝ) →L[ℝ] 𝓢(Space3, ℝ)`. -/
def timeSlice (t : ℝ) : 𝓢(Spacetime, ℝ) →L[ℝ] 𝓢(Space3, ℝ) :=
  SchwartzMap.compCLMOfAntilipschitz ℝ (timeSliceMap_hasTemperateGrowth t)
    (timeSliceMap_antilipschitz t)

lemma timeSlice_def (t : ℝ) (f : 𝓢(Spacetime, ℝ)) :
    timeSlice t f =
      SchwartzMap.compCLMOfAntilipschitz ℝ (timeSliceMap_hasTemperateGrowth t)
        (timeSliceMap_antilipschitz t) f := by rfl

@[simp]
theorem timeSlice_apply (t : ℝ) (f : 𝓢(Spacetime, ℝ)) (x : Space3) :
    timeSlice t f x = f (timeSliceMap t x) := by
  simp [timeSlice_def]

@[simp] theorem timeSlice_add (t : ℝ) (f g : 𝓢(Spacetime, ℝ)) :
    timeSlice t (f + g) = timeSlice t f + timeSlice t g := map_add _ f g
@[simp] theorem timeSlice_sub (t : ℝ) (f g : 𝓢(Spacetime, ℝ)) :
    timeSlice t (f - g) = timeSlice t f - timeSlice t g := map_sub _ f g
@[simp] theorem timeSlice_neg (t : ℝ) (f : 𝓢(Spacetime, ℝ)) :
    timeSlice t (-f) = -timeSlice t f := map_neg _ f
theorem timeSlice_smul (t c : ℝ) (f : 𝓢(Spacetime, ℝ)) :
    timeSlice t (c • f) = c • timeSlice t f := map_smul _ c f
@[simp] theorem timeSlice_zero (t : ℝ) : timeSlice t 0 = 0 := map_zero _

theorem timeSlice_sum {ι : Type*} (s : Finset ι) (t : ℝ) (f : ι → 𝓢(Spacetime, ℝ)) :
    timeSlice t (∑ i ∈ s, f i) = ∑ i ∈ s, timeSlice t (f i) := map_sum _ f s

/-! ### 2. Spatial/Temporal Derivative Bridges and Slicing Injectivity -/

/-- Restriction at constant `t` commutes with spatial partial derivatives. -/
theorem timeSlice_partial4_succ (t : ℝ) (i : Fin 3) (f : 𝓢(Spacetime, ℝ)) :
    timeSlice t (partial4 i.succ f) = partial3 i (timeSlice t f) := by
  ext x
  rw [timeSlice_apply, partial4_apply, partial3_apply,
    SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hmap : HasFDerivAt (timeSliceMap t) timeSliceCLM x := by
    have hfun : timeSliceMap t = fun y ↦ t • spacetimeBasis 0 + timeSliceCLM y := rfl
    rw [hfun]
    exact timeSliceCLM.hasFDerivAt.const_add (t • spacetimeBasis 0)
  have hcomp : HasFDerivAt (fun y : Space3 ↦ timeSlice t f y)
      ((fderiv ℝ (f : Spacetime → ℝ) (timeSliceMap t x)).comp timeSliceCLM) x := by
    have hf : HasFDerivAt (f : Spacetime → ℝ)
        (fderiv ℝ (f : Spacetime → ℝ) (timeSliceMap t x)) (timeSliceMap t x) :=
      (f.differentiableAt (x := timeSliceMap t x)).hasFDerivAt
    have hc := hf.comp x hmap
    simpa [Function.comp_def, timeSlice_apply] using hc
  rw [hcomp.fderiv]
  simp [ContinuousLinearMap.comp_apply, timeSliceCLM_space3Basis]

/-- Restriction at constant `t` intertwines the 4D spatial Laplacian and 3D Laplacian. -/
theorem timeSlice_laplacianSpace4 (t : ℝ) (f : 𝓢(Spacetime, ℝ)) :
    timeSlice t (laplacianSpace4 f) = laplacian3 (timeSlice t f) := by
  simp only [laplacianSpace4_def, laplacian3_def, timeSlice_sum, timeSlice_partial4_succ]

/-- Time derivative `(d/ds)|_{s=t} f(s, x) = (∂_0 f)(t, x)` along constant-time slices. -/
theorem hasDerivAt_timeSlice (f : 𝓢(Spacetime, ℝ)) (t : ℝ) (x : Space3) :
    HasDerivAt (fun s : ℝ ↦ timeSlice s f x) (timeSlice t (partial4 0 f) x) t := by
  have hf : HasFDerivAt (f : Spacetime → ℝ)
      (fderiv ℝ (f : Spacetime → ℝ) (timeSliceMap t x)) (timeSliceMap t x) :=
    (f.differentiableAt (x := timeSliceMap t x)).hasFDerivAt
  have hmap : HasDerivAt (fun s : ℝ ↦ timeSliceMap s x) (spacetimeBasis 0) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ s • spacetimeBasis 0) ((1 : ℝ) • spacetimeBasis 0) t :=
      (hasDerivAt_id t).smul_const (spacetimeBasis 0)
    rw [one_smul] at hlin
    exact hlin.add_const (timeSliceCLM x)
  have hcomp := hf.comp_hasDerivAt t hmap
  rw [timeSlice_apply, partial4_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  simpa [Function.comp_def, timeSlice_apply] using hcomp

/-- A 4D Schwartz function vanishes identically iff every constant-time spatial slice vanishes. -/
theorem timeSlice_eq_zero_iff (f : 𝓢(Spacetime, ℝ)) :
    (∀ t : ℝ, timeSlice t f = 0) ↔ f = 0 := by
  constructor
  · intro h
    ext y
    have hy := congrFun (congrArg (fun g : 𝓢(Space3, ℝ) ↦ ⇑g) (h (y 0)))
      (WithLp.toLp 2 fun i : Fin 3 ↦ y i.succ)
    simpa [timeSlice_apply, timeSliceMap_split] using hy
  · intro h t
    rw [h, timeSlice_zero]

/-! ### 3. 3+1 Tensor Slicing -/

/-- Slice a symmetric `3 × 3` field of 4D Schwartz functions at time `t : ℝ` into a
`SymTensor3Field`. -/
def symSlice (A : Fin 3 → Fin 3 → 𝓢(Spacetime, ℝ))
    (hsym : ∀ i j : Fin 3, A i j = A j i) (t : ℝ) : SymTensor3Field where
  entry i j := timeSlice t (A i j)
  symm i j := by rw [hsym i j]

@[simp]
theorem symSlice_entry (A : Fin 3 → Fin 3 → 𝓢(Spacetime, ℝ))
    (hsym : ∀ i j : Fin 3, A i j = A j i) (t : ℝ) (i j : Fin 3) :
    (symSlice A hsym t).entry i j = timeSlice t (A i j) := by rfl

/-- Spatial metric slice `h_{ij}(t, ·) : SymTensor3Field` extracted from `MetricPerturbation`. -/
def hSlice (h : MetricPerturbation) (t : ℝ) : SymTensor3Field :=
  symSlice (fun i j ↦ h.entry i.succ j.succ) (fun i j ↦ h.symm i.succ j.succ) t

@[simp]
theorem hSlice_entry (h : MetricPerturbation) (t : ℝ) (i j : Fin 3) :
    (hSlice h t).entry i j = timeSlice t (h.entry i.succ j.succ) := by rfl

theorem hSlice_trace (h : MetricPerturbation) (t : ℝ) :
    (hSlice h t).trace = timeSlice t h.spatialTrace := by
  simp only [SymTensor3Field.trace_apply, hSlice_entry, MetricPerturbation.spatialTrace_def,
    timeSlice_sum]

/-- Slicing commutes with the 3D linearized spatial Ricci tensor:
`symSlice (spatialRicci h) _ t = spatialRicci3 (hSlice h t)`. -/
theorem timeSlice_spatialRicci (h : MetricPerturbation) (t : ℝ) :
    symSlice (spatialRicci h) (spatialRicci_symm h) t = spatialRicci3 (hSlice h t) := by
  ext i j x
  simp only [symSlice_entry, spatialRicci3_entry, divField3_def, hSlice_trace]
  rw [spatialRicci_def]
  simp only [timeSlice_smul, timeSlice_sub, timeSlice_add, timeSlice_sum,
    timeSlice_partial4_succ, timeSlice_laplacianSpace4, hSlice_entry, smul_apply, sub_apply,
    add_apply, sum_apply, smul_eq_mul]
  simp only [partial3_sum, sum_apply]

/-- Slicing commutes with the spatial Hessian of `h_{00}`:
`(∂_i ∂_j h_{00})(t, ·) = hessField3 (timeSlice t (h.entry 0 0))`. -/
theorem timeSlice_hess_h00 (h : MetricPerturbation) (t : ℝ) (i j : Fin 3) :
    timeSlice t (partial4 i.succ (partial4 j.succ (h.entry 0 0))) =
      (hessField3 (timeSlice t (h.entry 0 0))).entry i j := by
  rw [hessField3_entry, timeSlice_partial4_succ, timeSlice_partial4_succ]

end

end Papers.arxiv_2302_07997

end
