module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Escalante, J. Aldair
   Pantoja-Gonzalez, "The Hamilton-Jacobi analysis for higher-order modified gravity",
   arXiv:2301.00787 (v1), https://arxiv.org/abs/2301.00787. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2301_00787/README.md.
-/

public import Papers.arxiv_2301_00787.CharacteristicEquations
public import Papers.arxiv_2301_00787.FirstOrderLagrangian

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import TauCeti.Analysis.InnerProductSpace.PiL2

/-!
# Spacetime 3+1 Slicing and Equivalence with 4D Euler-Lagrange Equations

Constructs the continuous linear Cauchy-slice restriction `timeSlice t : 𝓢(Spacetime4, ℝ) →L[ℝ]
𝓢(Space3, ℝ)` on `{x₀ = t}`, lifts any 4D metric perturbation `h` to the family of phase-space
configurations `slicePhase t μ h`, and proves the exact equivalence between the 4D covariant
Euler-Lagrange equations `eomTensor4D μ h = 0` and the 3+1 Hamilton-Jacobi constraints
(`H₆ = 0`, `H₇ = 0`, `H₈ = 0`) together with the canonical evolution equations for
`(h_{ij}, π^{ij}, K_{ij})`.

## Main declarations

- `timeSlice`, `timeSlice_apply`, `timeSlice_sd4_succ`, `timeSlice_slap4Spatial`,
  `hasDerivAt_timeSlice`, `forall_timeSlice_eq_zero_iff`: Cauchy-slice restriction and calculus.
- `slicePhase`, `isSymmPhase_slicePhase`, `hasDerivAt_slicePhase_h`,
  `hasDerivAt_slicePhase_K`, `hasDerivAt_slicePhase_pi`: induced 3+1 phase-space trajectory.
- `timeSlice_eomTensor4D_zero_zero`, `timeSlice_eomTensor4D_zero_succ`,
  `timeSlice_eomTensor4D_succ_succ`: exact 3+1 decomposition of `eomTensor4D μ h`.
- `hjEquations_of_eomTensor4D`, `eomTensor4D_eq_zero_iff_hj`: full equivalence between
  `eomTensor4D μ h = 0` and the sliced Hamilton-Jacobi equations.

## Source correspondence

`arXiv:2301.00787v1`, Section II, lines 63-66 (`M ≅ ℝ × Σ`), lines 295-336 (eqs. `(50)`-`(52)`
and Hamilton-Jacobi equations of motion equivalent to the 4D theory).
-/

public section

namespace Papers.arxiv_2301_00787

noncomputable section

open scoped BigOperators ContDiff Laplacian LineDeriv Matrix RealInnerProductSpace SchwartzMap

section CauchySlicing

private def sliceZeroCLM : Space3 →L[ℝ] Spacetime4 :=
  (EuclideanSpace.consEquivL ℝ 3).toContinuousLinearMap.comp
    (ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℝ Space3))

/-- Point on the `{x₀ = t}` spatial slice corresponding to `y : Space3`. -/
def slicePoint (t : ℝ) (y : Space3) : Spacetime4 :=
  WithLp.toLp 2 (Fin.cons t (WithLp.ofLp y))

private lemma sliceZeroCLM_apply (y : Space3) :
    sliceZeroCLM y = WithLp.toLp 2 (Fin.cons 0 (WithLp.ofLp y)) := by
  simp [sliceZeroCLM, EuclideanSpace.consEquivL_apply]

private lemma sliceZeroCLM_apply_zero (y : Space3) : sliceZeroCLM y 0 = 0 := by
  simp [sliceZeroCLM_apply]

private lemma sliceZeroCLM_apply_succ (y : Space3) (i : Fin 3) : sliceZeroCLM y i.succ = y i := by
  simp [sliceZeroCLM_apply]

private lemma sliceZeroCLM_single (i : Fin 3) :
    sliceZeroCLM (EuclideanSpace.single i (1 : ℝ)) = EuclideanSpace.single i.succ (1 : ℝ) := by
  ext μ
  refine Fin.cases ?_ (fun j ↦ ?_) μ
  · simp [sliceZeroCLM_apply_zero, (Fin.succ_ne_zero i).symm]
  · simp [sliceZeroCLM_apply_succ, PiLp.single_apply]

private lemma norm_sliceZeroCLM (y : Space3) : ‖sliceZeroCLM y‖ = ‖y‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  rw [Fin.sum_univ_succ, sliceZeroCLM_apply_zero, zero_pow two_ne_zero, zero_add]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [sliceZeroCLM_apply_succ]

private lemma slicePoint_eq_add (t : ℝ) (y : Space3) :
    slicePoint t y = sliceZeroCLM y + EuclideanSpace.consEquivL ℝ 3 (t, 0) := by
  ext μ
  refine Fin.cases ?_ (fun i ↦ ?_) μ
  · simp [slicePoint, sliceZeroCLM_apply_zero, EuclideanSpace.consEquivL_apply_zero]
  · simp [slicePoint, sliceZeroCLM_apply_succ, EuclideanSpace.consEquivL_apply_succ]

/-- The slice embedding `y ↦ (t, y)` has temperate growth. -/
theorem hasTemperateGrowth_slicePoint (t : ℝ) :
    Function.HasTemperateGrowth (slicePoint t) := by
  rw [show slicePoint t = fun y ↦ sliceZeroCLM y + EuclideanSpace.consEquivL ℝ 3 (t, 0) from
    funext (slicePoint_eq_add t)]
  exact sliceZeroCLM.hasTemperateGrowth.add (Function.HasTemperateGrowth.const _)

/-- The slice embedding `y ↦ (t, y)` is `1`-antilipschitz (isometric). -/
theorem antilipschitzWith_slicePoint (t : ℝ) :
    AntilipschitzWith 1 (slicePoint t) := by
  refine Isometry.antilipschitzWith ?_
  rw [isometry_iff_dist_eq]
  intro y₁ y₂
  have hsub : slicePoint t y₁ - slicePoint t y₂ = sliceZeroCLM (y₁ - y₂) := by
    rw [slicePoint_eq_add t y₁, slicePoint_eq_add t y₂, add_sub_add_right_eq_sub,
      ← sliceZeroCLM.map_sub]
  rw [dist_eq_norm, dist_eq_norm, hsub, norm_sliceZeroCLM]

/-- Continuous linear restriction of a 4D Schwartz field to the spatial slice `{x₀ = t}`. -/
def timeSlice (t : ℝ) : 𝓢(Spacetime4, ℝ) →L[ℝ] 𝓢(Space3, ℝ) :=
  SchwartzMap.compCLMOfAntilipschitz ℝ (hasTemperateGrowth_slicePoint t)
    (antilipschitzWith_slicePoint t)

/-- Definitional expansion of `timeSlice`. -/
theorem timeSlice_def (t : ℝ) (f : 𝓢(Spacetime4, ℝ)) :
    timeSlice t f = SchwartzMap.compCLMOfAntilipschitz ℝ (hasTemperateGrowth_slicePoint t)
      (antilipschitzWith_slicePoint t) f := by
  rw [timeSlice]

/-- Pointwise evaluation of `timeSlice t f` at `y : Space3`. -/
@[simp] theorem timeSlice_apply (t : ℝ) (f : 𝓢(Spacetime4, ℝ)) (y : Space3) :
    timeSlice t f y = f (WithLp.toLp 2 (Fin.cons t (WithLp.ofLp y))) := by
  rw [timeSlice_def, SchwartzMap.compCLMOfAntilipschitz_apply]; rfl

/-- Spatial derivatives `sd3 i` intertwine `timeSlice t` with `sd4 i.succ`. -/
theorem timeSlice_sd4_succ (t : ℝ) (i : Fin 3) (f : 𝓢(Spacetime4, ℝ)) :
    timeSlice t (sd4 i.succ f) = sd3 i (timeSlice t f) := by
  ext y
  rw [timeSlice_apply, coe_sd4_apply, coe_sd3_apply]
  change (fderiv ℝ (f : Spacetime4 → ℝ) (slicePoint t y)) (EuclideanSpace.single i.succ (1 : ℝ)) =
    fderiv ℝ (fun z : Space3 ↦ (timeSlice t f : Space3 → ℝ) z) y
      (EuclideanSpace.single i (1 : ℝ))
  have hcomp : (fun z : Space3 ↦ (timeSlice t f : Space3 → ℝ) z) =
      (f : Spacetime4 → ℝ) ∘ slicePoint t := by
    ext z; exact timeSlice_apply t f z
  have hfdiff : DifferentiableAt ℝ (f : Spacetime4 → ℝ) (slicePoint t y) :=
    (schwartz_contDiff4 f (n := 1)).differentiable (by decide) (slicePoint t y)
  have hsdiff : HasFDerivAt (slicePoint t) sliceZeroCLM y := by
    have hfn : slicePoint t = fun z ↦ sliceZeroCLM z + EuclideanSpace.consEquivL ℝ 3 (t, 0) :=
      funext (slicePoint_eq_add t)
    rw [hfn]
    exact sliceZeroCLM.hasFDerivAt.add_const _
  rw [hcomp, fderiv_comp y hfdiff hsdiff.differentiableAt, hsdiff.fderiv,
    ContinuousLinearMap.comp_apply, sliceZeroCLM_single i]

/-- Spatial 3D Laplacian intertwines `timeSlice t` with `slap4Spatial`. -/
theorem timeSlice_slap4Spatial (t : ℝ) (f : 𝓢(Spacetime4, ℝ)) :
    timeSlice t (slap4Spatial f) = slap3 (timeSlice t f) := by
  have h4 : slap4Spatial f = ∑ i : Fin 3, sd4 i.succ (sd4 i.succ f) := by
    ext x; simp [coe_slap4Spatial_apply]
  rw [slap3_eq_sum_sd3, h4, map_sum]
  simp only [timeSlice_sd4_succ]

/-- `timeSlice t` intertwines `spatialRicciScalar4 (spatialBlock h)` with `ricciScalar3`. -/
theorem timeSlice_spatialRicciScalar4 (t : ℝ) (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) :
    timeSlice t (spatialRicciScalar4 (spatialBlock h)) =
      ricciScalar3 (fun i j ↦ timeSlice t (h i.succ j.succ)) := by
  simp only [spatialRicciScalar4_def, ricciScalar3_def, map_sub, map_sum, timeSlice_sd4_succ,
    timeSlice_slap4Spatial, spatialBlock_apply]

/-- `timeSlice t` intertwines `spatialRicci4 (spatialBlock h)` with `ricci3`. -/
theorem timeSlice_spatialRicci4 (t : ℝ) (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) (i j : Fin 3) :
    timeSlice t (spatialRicci4 (spatialBlock h) i j) =
      ricci3 (fun a b ↦ timeSlice t (h a.succ b.succ)) i j := by
  simp only [spatialRicci4_def, ricci3_def, map_smul, map_sub, map_add, map_sum,
    timeSlice_sd4_succ, timeSlice_slap4Spatial, spatialBlock_apply]

/-- Pointwise time-differentiation formula `(d/dt)(timeSlice t f y) = timeSlice t (sd4 0 f) y`. -/
theorem hasDerivAt_timeSlice (f : 𝓢(Spacetime4, ℝ)) (t : ℝ) (y : Space3) :
    HasDerivAt (fun τ : ℝ ↦ timeSlice τ f y) (timeSlice t (sd4 0 f) y) t := by
  have hline : HasDerivAt (fun τ : ℝ ↦ EuclideanSpace.consEquivL ℝ 3 (τ, y))
      (EuclideanSpace.single 0 (1 : ℝ)) t := by
    have harg : HasDerivAt (fun τ : ℝ ↦ (τ, y)) ((1 : ℝ), (0 : Space3)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
    have hcomp : HasDerivAt (fun τ : ℝ ↦ EuclideanSpace.consEquivL ℝ 3 (τ, y))
        (EuclideanSpace.consEquivL ℝ 3 (1, 0)) t :=
      (EuclideanSpace.consEquivL ℝ 3).hasFDerivAt.comp_hasDerivAt t harg
    have he0 : EuclideanSpace.consEquivL ℝ 3 (1, 0) = EuclideanSpace.single 0 (1 : ℝ) := by
      ext μ
      refine Fin.cases ?_ (fun i ↦ ?_) μ
      · simp [EuclideanSpace.consEquivL_apply_zero]
      · simp [EuclideanSpace.consEquivL_apply_succ, Fin.succ_ne_zero i]
    rwa [he0] at hcomp
  have hf : HasFDerivAt (f : Spacetime4 → ℝ)
      (fderiv ℝ (f : Spacetime4 → ℝ) (EuclideanSpace.consEquivL ℝ 3 (t, y)))
      (EuclideanSpace.consEquivL ℝ 3 (t, y)) :=
    ((schwartz_contDiff4 f (n := 1)).differentiable (by decide) _).hasFDerivAt
  have hd : HasDerivAt (fun τ : ℝ ↦ (f : Spacetime4 → ℝ) (EuclideanSpace.consEquivL ℝ 3 (τ, y)))
      ((fderiv ℝ (f : Spacetime4 → ℝ) (EuclideanSpace.consEquivL ℝ 3 (t, y)))
        (EuclideanSpace.single 0 (1 : ℝ))) t := hf.comp_hasDerivAt t hline
  have hfun : (fun τ : ℝ ↦ (f : Spacetime4 → ℝ) (EuclideanSpace.consEquivL ℝ 3 (τ, y))) =
      fun τ ↦ timeSlice τ f y := by
    ext τ; rw [EuclideanSpace.consEquivL_apply, timeSlice_apply]
  have hval : (fderiv ℝ (f : Spacetime4 → ℝ) (EuclideanSpace.consEquivL ℝ 3 (t, y)))
      (EuclideanSpace.single 0 (1 : ℝ)) = timeSlice t (sd4 0 f) y := by
    rw [timeSlice_apply, coe_sd4_apply, EuclideanSpace.consEquivL_apply]; rfl
  rwa [hfun, hval] at hd

/-- A 4D Schwartz field vanishes iff all of its spatial time slices `timeSlice t f` vanish. -/
theorem forall_timeSlice_eq_zero_iff (f : 𝓢(Spacetime4, ℝ)) :
    (∀ t : ℝ, timeSlice t f = 0) ↔ f = 0 := by
  refine ⟨fun h ↦ ?_, fun h t ↦ by rw [h, map_zero]⟩
  ext x
  let t : ℝ := x 0
  let y : Space3 := WithLp.toLp 2 (Fin.tail (WithLp.ofLp x))
  have hx : WithLp.toLp 2 (Fin.cons t (WithLp.ofLp y)) = x := by
    ext μ
    refine Fin.cases ?_ (fun i ↦ ?_) μ
    · simp [t]
    · simp [y, Fin.tail]
  have hy := congr_arg (fun g : 𝓢(Space3, ℝ) ↦ g y) (h t)
  rwa [timeSlice_apply, hx, zero_apply] at hy

end CauchySlicing

section SlicePhaseTrajectory

/-- Canonical 3+1 Hamilton-Jacobi phase-space configuration induced on the time slice `{x₀ = t}`
from a 4D metric perturbation `h` and Chern-Simons parameter `μ`. -/
def slicePhase (t μ : ℝ) (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) : PhasePoint where
  h00 := timeSlice t (h 0 0)
  h0 i := timeSlice t (h 0 i.succ)
  h i j := timeSlice t (h i.succ j.succ)
  K i j := timeSlice t (extrinsicKExpr h i j)
  psi i j := stage2BracketOp (-μ) (fun a b ↦ timeSlice t (extrinsicKExpr h a b)) i j
  pi00 := 0
  pi0 _ := 0
  pi i j := stage2BracketOp (-μ) (fun a b ↦ timeSlice t (extrinsicKExpr h a b)) i j
  P _ _ := 0
  Lambda _ _ := 0

/-- Definitional expansion of `slicePhase`. -/
theorem slicePhase_def (t μ : ℝ) (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) :
    slicePhase t μ h =
      { h00 := timeSlice t (h 0 0)
        h0 := fun i ↦ timeSlice t (h 0 i.succ)
        h := fun i j ↦ timeSlice t (h i.succ j.succ)
        K := fun i j ↦ timeSlice t (extrinsicKExpr h i j)
        psi := fun i j ↦ stage2BracketOp (-μ) (fun a b ↦ timeSlice t (extrinsicKExpr h a b)) i j
        pi00 := 0
        pi0 := 0
        pi := fun i j ↦ stage2BracketOp (-μ) (fun a b ↦ timeSlice t (extrinsicKExpr h a b)) i j
        P := 0
        Lambda := 0 } := by
  rw [slicePhase]; apply PhasePoint.ext <;> rfl

/-- `slicePhase t μ h` is symmetric whenever `h` is symmetric. -/
theorem isSymmPhase_slicePhase (t μ : ℝ) {h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)}
    (hsymm : ∀ α β, h α β = h β α) : IsSymmPhase (slicePhase t μ h) := by
  have hK : ∀ i j, timeSlice t (extrinsicKExpr h i j) = timeSlice t (extrinsicKExpr h j i) :=
    fun i j ↦ by rw [extrinsicKExpr_symm hsymm i j]
  rw [isSymmPhase_iff]
  refine ⟨fun i j ↦ by simp [slicePhase_def, hsymm i.succ j.succ], hK,
    fun i j ↦ stage2BracketOp_symm (-μ) hK i j,
    fun i j ↦ stage2BracketOp_symm (-μ) hK i j, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Primary constraints `H₁, H₂, H₃, H₄, H₅` and secondary constraint `H₈` vanish identically on
`slicePhase t μ h`. -/
theorem slicePhase_constraints_vanish (t μ : ℝ) (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ))
    (φ : 𝓢(Space3, ℝ)) (θ : Fin 3 → 𝓢(Space3, ℝ)) (M : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) :
    ham1 φ (slicePhase t μ h) = 0 ∧ ham2 θ (slicePhase t μ h) = 0 ∧
      ham3 M (slicePhase t μ h) = 0 ∧ ham4 M (slicePhase t μ h) = 0 ∧
      ham5 M (slicePhase t μ h) = 0 ∧ ham8 μ M (slicePhase t μ h) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [ham1_def, ham2_def, ham3_def, ham4_def, ham5_def, ham8_def, slicePhase_def]

/-- Exact time-slice expansion of `∂_0 h_{ij}` in terms of `slicePhase t μ h`. -/
theorem timeSlice_sd4_zero_h_eq (t μ : ℝ) (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ))
    (i j : Fin 3) :
    timeSlice t (sd4 0 (h i.succ j.succ)) =
      (2 : ℝ) • (slicePhase t μ h).K i j + sd3 i ((slicePhase t μ h).h0 j) +
        sd3 j ((slicePhase t μ h).h0 i) := by
  have h4 : sd4 0 (h i.succ j.succ) =
      (2 : ℝ) • extrinsicKExpr h i j + sd4 i.succ (h 0 j.succ) + sd4 j.succ (h 0 i.succ) := by
    ext x; simp only [extrinsicKExpr_apply, add_apply, smul_apply, smul_eq_mul]; ring
  rw [h4, map_add, map_add, map_smul, timeSlice_sd4_succ, timeSlice_sd4_succ]; rfl

/-- Time derivative of `(slicePhase τ μ h).h i j y` matches `2 K_{ij} + ∂_i h_{0j} + ∂_j h_{0i}`
(`eq. (50)`). -/
theorem hasDerivAt_slicePhase_h (t μ : ℝ) (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ))
    (i j : Fin 3) (y : Space3) :
    HasDerivAt (fun τ : ℝ ↦ (slicePhase τ μ h).h i j y)
      (((2 : ℝ) • (slicePhase t μ h).K i j + sd3 i ((slicePhase t μ h).h0 j) +
        sd3 j ((slicePhase t μ h).h0 i)) y) t := by
  rw [← timeSlice_sd4_zero_h_eq t μ h i j]
  exact hasDerivAt_timeSlice (h i.succ j.succ) t y

/-- Time derivative of `(slicePhase τ μ h).K i j y` equals
`timeSlice t (sd4 0 (extrinsicKExpr h i j)) y`. -/
theorem hasDerivAt_slicePhase_K (t μ : ℝ) (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ))
    (i j : Fin 3) (y : Space3) :
    HasDerivAt (fun τ : ℝ ↦ (slicePhase τ μ h).K i j y)
      (timeSlice t (sd4 0 (extrinsicKExpr h i j)) y) t :=
  hasDerivAt_timeSlice (extrinsicKExpr h i j) t y

/-- Time derivative of `(slicePhase τ μ h).pi i j y` equals
`stage2BracketOp (-μ) (fun a b ↦ timeSlice t (sd4 0 (extrinsicKExpr h a b))) i j y`. -/
theorem hasDerivAt_slicePhase_pi (t μ : ℝ) (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ))
    (i j : Fin 3) (y : Space3) :
    HasDerivAt (fun τ : ℝ ↦ (slicePhase τ μ h).pi i j y)
      (stage2BracketOp (-μ) (fun a b ↦ timeSlice t (sd4 0 (extrinsicKExpr h a b))) i j y) t := by
  have hexp (f : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) :
      stage2BracketOp (-μ) f i j y =
        2 * f i j y - 2 * eta3 i j * ∑ k : Fin 3, f k k y -
          (2 / μ) * ∑ k : Fin 3, ∑ m : Fin 3,
            (eps3 i k m * sd3 m (f k j) y + eps3 j k m * sd3 m (f k i) y) := by
    simp only [stage2BracketOp_apply, tensorTracePart_apply, symTensorTrace3_apply,
      tensorCurlSym_apply, sub_eq_add_neg, Finset.mul_sum, Finset.sum_add_distrib]
    ring_nf
  have hpi : (fun τ : ℝ ↦ (slicePhase τ μ h).pi i j y) = fun τ ↦
      2 * timeSlice τ (extrinsicKExpr h i j) y -
        2 * eta3 i j * ∑ k : Fin 3, timeSlice τ (extrinsicKExpr h k k) y -
        (2 / μ) * ∑ k : Fin 3, ∑ m : Fin 3,
          (eps3 i k m * timeSlice τ (sd4 m.succ (extrinsicKExpr h k j)) y +
            eps3 j k m * timeSlice τ (sd4 m.succ (extrinsicKExpr h k i)) y) := by
    ext τ
    change stage2BracketOp (-μ) (fun a b ↦ timeSlice τ (extrinsicKExpr h a b)) i j y = _
    rw [hexp]
    simp_rw [← timeSlice_sd4_succ τ]
  have hderiv_val :
      stage2BracketOp (-μ) (fun a b ↦ timeSlice t (sd4 0 (extrinsicKExpr h a b))) i j y =
        2 * timeSlice t (sd4 0 (extrinsicKExpr h i j)) y -
          2 * eta3 i j * ∑ k : Fin 3, timeSlice t (sd4 0 (extrinsicKExpr h k k)) y -
          (2 / μ) * ∑ k : Fin 3, ∑ m : Fin 3,
            (eps3 i k m * timeSlice t (sd4 0 (sd4 m.succ (extrinsicKExpr h k j))) y +
              eps3 j k m * timeSlice t (sd4 0 (sd4 m.succ (extrinsicKExpr h k i))) y) := by
    rw [hexp]
    simp_rw [← timeSlice_sd4_succ t, sd4_comm _ 0]
  rw [hpi, hderiv_val]
  have hd1 : HasDerivAt (fun τ ↦ 2 * timeSlice τ (extrinsicKExpr h i j) y)
      (2 * timeSlice t (sd4 0 (extrinsicKExpr h i j)) y) t :=
    (hasDerivAt_timeSlice (extrinsicKExpr h i j) t y).const_mul 2
  have hd2 : HasDerivAt
      (fun τ ↦ 2 * eta3 i j * ∑ k : Fin 3, timeSlice τ (extrinsicKExpr h k k) y)
      (2 * eta3 i j * ∑ k : Fin 3, timeSlice t (sd4 0 (extrinsicKExpr h k k)) y) t :=
    (HasDerivAt.fun_sum fun k _ ↦
      hasDerivAt_timeSlice (extrinsicKExpr h k k) t y).const_mul (2 * eta3 i j)
  have hd3 : HasDerivAt
      (fun τ ↦ (2 / μ) * ∑ k : Fin 3, ∑ m : Fin 3,
        (eps3 i k m * timeSlice τ (sd4 m.succ (extrinsicKExpr h k j)) y +
          eps3 j k m * timeSlice τ (sd4 m.succ (extrinsicKExpr h k i)) y))
      ((2 / μ) * ∑ k : Fin 3, ∑ m : Fin 3,
        (eps3 i k m * timeSlice t (sd4 0 (sd4 m.succ (extrinsicKExpr h k j))) y +
          eps3 j k m * timeSlice t (sd4 0 (sd4 m.succ (extrinsicKExpr h k i))) y)) t := by
    refine (HasDerivAt.fun_sum fun k _ ↦ HasDerivAt.fun_sum fun m _ ↦ ?_).const_mul (2 / μ)
    exact ((hasDerivAt_timeSlice (sd4 m.succ (extrinsicKExpr h k j)) t y).const_mul _).add
      ((hasDerivAt_timeSlice (sd4 m.succ (extrinsicKExpr h k i)) t y).const_mul _)
  exact (hd1.sub hd2).sub hd3

end SlicePhaseTrajectory

section EomSlicing4D

private lemma eomTensor4D_zero_zero_eq {h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)}
    (hsymm : ∀ α β, h α β = h β α) (μ : ℝ) :
    eomTensor4D μ h 0 0 = spatialRicciScalar4 (spatialBlock h) := by
  have ht00 : sbox4 (trace4S h) = sd4 0 (sd4 0 (h 0 0)) - slap4Spatial (h 0 0) +
      ∑ k : Fin 3, (-sd4 0 (sd4 0 (h k.succ k.succ)) + slap4Spatial (h k.succ k.succ)) := by
    rw [trace4S_eq_neg_add_spatialTrace4, spatialTrace4_def, map_add, map_neg, map_sum]
    simp_rw [sbox4_eq_neg_sd4_add_slap4Spatial]
    ext x
    simp only [add_apply, sub_apply, neg_apply, sum_apply, Finset.sum_add_distrib]
    ring
  have hdiv2 : (∑ ρ : Fin 4, ∑ σ : Fin 4,
      (etaSign ρ * etaSign σ) • sd4 ρ (sd4 σ (h ρ σ))) =
      sd4 0 (sd4 0 (h 0 0)) - (2 : ℝ) • ∑ k : Fin 3, sd4 0 (sd4 k.succ (h 0 k.succ)) +
        ∑ k : Fin 3, ∑ l : Fin 3, sd4 k.succ (sd4 l.succ (h k.succ l.succ)) := by
    rw [Fin.sum_univ_succ (n := 3)]
    have hr0 : (∑ σ : Fin 4, (etaSign 0 * etaSign σ) • sd4 0 (sd4 σ (h 0 σ))) =
        sd4 0 (sd4 0 (h 0 0)) - ∑ k : Fin 3, sd4 0 (sd4 k.succ (h 0 k.succ)) := by
      rw [Fin.sum_univ_succ (n := 3)]
      simp only [etaSign_zero, etaSign_succ, mul_neg, mul_one, neg_neg, one_smul,
        neg_smul, Finset.sum_neg_distrib, sub_eq_add_neg]
    have hrk (k : Fin 3) :
        (∑ σ : Fin 4, (etaSign k.succ * etaSign σ) • sd4 k.succ (sd4 σ (h k.succ σ))) =
        -sd4 0 (sd4 k.succ (h 0 k.succ)) +
          ∑ l : Fin 3, sd4 k.succ (sd4 l.succ (h k.succ l.succ)) := by
      rw [Fin.sum_univ_succ (n := 3)]
      simp only [etaSign_zero, etaSign_succ, one_mul, mul_neg, one_smul, neg_one_smul,
        hsymm k.succ 0, sd4_comm k.succ 0]
    simp_rw [hr0, hrk]
    ext x
    simp only [add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul, sum_apply,
      Finset.sum_add_distrib, Finset.sum_neg_distrib]
    ring
  have hd00 : sd4 0 (sd4 0 (trace4S h)) =
      -sd4 0 (sd4 0 (h 0 0)) + ∑ k : Fin 3, sd4 0 (sd4 0 (h k.succ k.succ)) := by
    rw [trace4S_eq_neg_add_spatialTrace4, spatialTrace4_def, map_add, map_add, map_neg, map_neg,
      map_sum, map_sum]
  have hs0 : (∑ σ : Fin 4, etaSign σ • (sd4 0 (sd4 σ (h 0 σ)) + sd4 0 (sd4 σ (h 0 σ)))) =
      -(2 : ℝ) • sd4 0 (sd4 0 (h 0 0)) +
        (2 : ℝ) • ∑ k : Fin 3, sd4 0 (sd4 k.succ (h 0 k.succ)) := by
    rw [Fin.sum_univ_succ (n := 3)]
    ext x
    simp only [etaSign_zero, etaSign_succ, add_apply, smul_apply, smul_eq_mul, sum_apply,
      Finset.mul_sum]
    ring_nf
  rw [eomTensor4D_def, eomCottonHalf_eq_neg_cottonHalf, cottonHalf_zero_left, neg_zero, add_zero,
    smul_zero, add_zero, sbox4_eq_neg_sd4_add_slap4Spatial, ht00, hdiv2, hd00, hs0,
    spatialRicciScalar4_def]
  ext x
  simp only [etaMat_apply, ↓reduceIte, etaSign_zero, spatialBlock_apply, add_apply, sub_apply,
    neg_apply, smul_apply, smul_eq_mul, sum_apply, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  ring

/-- The `(0, 0)` component of `eomTensor4D μ h` sliced at `t` equals
`ricciScalar3 (slicePhase t μ h).h`. -/
theorem timeSlice_eomTensor4D_zero_zero (t μ : ℝ) {h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)}
    (hsymm : ∀ α β, h α β = h β α) :
    timeSlice t (eomTensor4D μ h 0 0) = ricciScalar3 (slicePhase t μ h).h := by
  rw [eomTensor4D_zero_zero_eq hsymm μ, timeSlice_spatialRicciScalar4]; rfl

private lemma eomCottonHalf_succ_zero_eq {h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)}
    (hsymm : ∀ α β, h α β = h β α) (a : Fin 3) :
    eomCottonHalf h a.succ 0 =
      -(2 : ℝ) • ∑ j : Fin 3, ∑ k : Fin 3, ∑ m : Fin 3,
        eps3 a k m • sd4 j.succ (sd4 m.succ (extrinsicKExpr h k j)) := by
  rw [eomCottonHalf_eq_neg_cottonHalf, cottonHalf_succ_left]
  have hinner (k : Fin 3) : sbox4 (h k.succ 0) - sd4 0 (div4S h k.succ) =
      slap4Spatial (h 0 k.succ) - ∑ j : Fin 3, sd4 0 (sd4 j.succ (h k.succ j.succ)) := by
    rw [sbox4_eq_neg_sd4_add_slap4Spatial, div4S_succ hsymm k, hsymm k.succ 0, map_add, map_neg,
      map_sum]
    abel
  have hkcurl (j : Fin 3) : ∑ k : Fin 3, ∑ m : Fin 3,
      eps3 a k m • sd4 j.succ (sd4 m.succ ((2 : ℝ) • extrinsicKExpr h k j)) =
      ∑ k : Fin 3, ∑ m : Fin 3,
        eps3 a k m • sd4 m.succ (sd4 0 (sd4 j.succ (h k.succ j.succ)) -
          sd4 j.succ (sd4 j.succ (h 0 k.succ))) := by
    have h1 : (∑ k : Fin 3, ∑ m : Fin 3, eps3 a k m •
        sd4 j.succ (sd4 m.succ (sd4 0 (h k.succ j.succ)))) =
        ∑ k : Fin 3, ∑ m : Fin 3, eps3 a k m •
          sd4 m.succ (sd4 0 (sd4 j.succ (h k.succ j.succ))) :=
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ by
        rw [sd4_comm j.succ m.succ, sd4_comm j.succ 0]
    have h2 : (∑ k : Fin 3, ∑ m : Fin 3, eps3 a k m •
        sd4 j.succ (sd4 m.succ (sd4 k.succ (h 0 j.succ)))) = 0 := by
      ext x
      simp only [sum_apply, smul_apply, smul_eq_mul, zero_apply]
      exact sum_eps3_symm_snd_trd a _ fun k m ↦ by rw [sd4_comm m.succ k.succ]
    have h3 : (∑ k : Fin 3, ∑ m : Fin 3, eps3 a k m •
        sd4 j.succ (sd4 m.succ (sd4 j.succ (h 0 k.succ)))) =
        ∑ k : Fin 3, ∑ m : Fin 3,
          eps3 a k m • sd4 m.succ (sd4 j.succ (sd4 j.succ (h 0 k.succ))) :=
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ by
        rw [sd4_comm j.succ m.succ]
    have h2K (k : Fin 3) : (2 : ℝ) • extrinsicKExpr h k j =
        sd4 0 (h k.succ j.succ) - sd4 k.succ (h 0 j.succ) - sd4 j.succ (h 0 k.succ) := by
      ext x; simp only [extrinsicKExpr_apply, smul_apply, smul_eq_mul, sub_apply]; ring
    simp_rw [h2K, map_sub, smul_sub, Finset.sum_sub_distrib, h1, h2, sub_zero, h3]
  have hlhs : (-∑ j : Fin 3, ∑ k : Fin 3, eps3 a j k •
      sd4 j.succ (sbox4 (h k.succ 0) - sd4 0 (div4S h k.succ))) =
      ∑ k : Fin 3, ∑ m : Fin 3, eps3 a k m •
        sd4 m.succ (slap4Spatial (h 0 k.succ) -
          ∑ j : Fin 3, sd4 0 (sd4 j.succ (h k.succ j.succ))) := by
    rw [← Finset.sum_neg_distrib, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [eps3_swap_snd_trd a m k, neg_smul, neg_neg, hinner k]
  have hrhs : (-(2 : ℝ) • ∑ j : Fin 3, ∑ k : Fin 3, ∑ m : Fin 3,
      eps3 a k m • sd4 j.succ (sd4 m.succ (extrinsicKExpr h k j))) =
      -∑ k : Fin 3, ∑ m : Fin 3, eps3 a k m •
        sd4 m.succ (∑ j : Fin 3, sd4 0 (sd4 j.succ (h k.succ j.succ)) -
          slap4Spatial (h 0 k.succ)) := by
    have hstep (j : Fin 3) : (2 : ℝ) • ∑ k : Fin 3, ∑ m : Fin 3,
        eps3 a k m • sd4 j.succ (sd4 m.succ (extrinsicKExpr h k j)) =
        ∑ k : Fin 3, ∑ m : Fin 3,
          eps3 a k m • sd4 m.succ (sd4 0 (sd4 j.succ (h k.succ j.succ)) -
            sd4 j.succ (sd4 j.succ (h 0 k.succ))) := by
      rw [← hkcurl j, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by
        rw [← smul_comm (eps3 a k m) (2 : ℝ), ← map_smul (sd4 j.succ), ← map_smul (sd4 m.succ)]
    have hslap (k : Fin 3) :
        (∑ j : Fin 3, sd4 j.succ (sd4 j.succ (h 0 k.succ))) = slap4Spatial (h 0 k.succ) := by
      ext x; simp [coe_slap4Spatial_apply]
    rw [neg_smul, Finset.smul_sum]
    simp_rw [hstep]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.smul_sum, ← map_sum]
    congr 1
    simp_rw [Finset.sum_sub_distrib, hslap]
  rw [hlhs, hrhs, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← smul_neg, ← map_neg, neg_sub]

private lemma eomTensor4D_zero_succ_eq {h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)}
    (hsymm : ∀ α β, h α β = h β α) (μ : ℝ) (a : Fin 3) :
    eomTensor4D μ h 0 a.succ =
      ∑ j : Fin 3, sd4 j.succ ((2 : ℝ) • extrinsicKExpr h a j -
        (2 : ℝ) • (eta3 a j • ∑ k : Fin 3, extrinsicKExpr h k k) -
        (2 / μ) • ∑ k : Fin 3, ∑ m : Fin 3, (eps3 a k m • sd4 m.succ (extrinsicKExpr h k j) +
          eps3 j k m • sd4 m.succ (extrinsicKExpr h k a))) := by
  have heh_lhs : -sbox4 (h 0 a.succ) - sd4 0 (sd4 a.succ (trace4S h)) +
      ∑ σ : Fin 4, etaSign σ • (sd4 0 (sd4 σ (h a.succ σ)) + sd4 a.succ (sd4 σ (h 0 σ))) =
      -slap4Spatial (h 0 a.succ) - ∑ k : Fin 3, sd4 0 (sd4 a.succ (h k.succ k.succ)) +
        ∑ j : Fin 3, (sd4 0 (sd4 j.succ (h a.succ j.succ)) +
          sd4 a.succ (sd4 j.succ (h 0 j.succ))) := by
    rw [sbox4_eq_neg_sd4_add_slap4Spatial, trace4S_eq_neg_add_spatialTrace4, spatialTrace4_def,
      Fin.sum_univ_succ (n := 3)]
    simp only [etaSign_zero, etaSign_succ, hsymm a.succ 0, map_add, map_neg, map_sum,
      sd4_comm 0 a.succ, neg_one_smul, one_smul]
    ext x
    simp only [add_apply, sub_apply, neg_apply, sum_apply]
    simp_rw [Finset.sum_add_distrib]
    ring
  have heh_rhs : ∑ j : Fin 3, sd4 j.succ ((2 : ℝ) • extrinsicKExpr h a j -
      (2 : ℝ) • (eta3 a j • ∑ k : Fin 3, extrinsicKExpr h k k)) =
      -slap4Spatial (h 0 a.succ) - ∑ k : Fin 3, sd4 0 (sd4 a.succ (h k.succ k.succ)) +
        ∑ j : Fin 3, (sd4 0 (sd4 j.succ (h a.succ j.succ)) +
          sd4 a.succ (sd4 j.succ (h 0 j.succ))) := by
    have h2K (j : Fin 3) : (2 : ℝ) • extrinsicKExpr h a j =
        sd4 0 (h a.succ j.succ) - sd4 a.succ (h 0 j.succ) - sd4 j.succ (h 0 a.succ) := by
      ext x; simp only [extrinsicKExpr_apply, smul_apply, smul_eq_mul, sub_apply]; ring
    have h2tr : (2 : ℝ) • ∑ k : Fin 3, extrinsicKExpr h k k =
        ∑ k : Fin 3, (sd4 0 (h k.succ k.succ) - (2 : ℝ) • sd4 k.succ (h 0 k.succ)) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ext x; simp only [extrinsicKExpr_apply, smul_apply, smul_eq_mul, sub_apply]; ring
    have htr_div : ∑ j : Fin 3, sd4 j.succ ((2 : ℝ) •
        (eta3 a j • ∑ k : Fin 3, extrinsicKExpr h k k)) =
        ∑ k : Fin 3, sd4 0 (sd4 a.succ (h k.succ k.succ)) -
          (2 : ℝ) • ∑ k : Fin 3, sd4 a.succ (sd4 k.succ (h 0 k.succ)) := by
      have hsel : (∑ j : Fin 3,
          eta3 a j • sd4 j.succ ((2 : ℝ) • ∑ k, extrinsicKExpr h k k)) =
          sd4 a.succ ((2 : ℝ) • ∑ k, extrinsicKExpr h k k) := by
        simp only [eta3_def, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte]
      have hpull : (∑ j : Fin 3, sd4 j.succ ((2 : ℝ) •
          (eta3 a j • ∑ k : Fin 3, extrinsicKExpr h k k))) =
          ∑ j : Fin 3, eta3 a j • sd4 j.succ ((2 : ℝ) • ∑ k, extrinsicKExpr h k k) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [smul_comm (2 : ℝ) (eta3 a j), map_smul]
      rw [hpull, hsel, h2tr, map_sum]
      simp_rw [map_sub]
      rw [Finset.sum_sub_distrib]
      congr 1
      · exact Finset.sum_congr rfl fun k _ ↦ sd4_comm a.succ 0 _
      · simp_rw [map_smul, ← Finset.smul_sum]
    simp_rw [map_sub, Finset.sum_sub_distrib, htr_div, h2K, map_sub, Finset.sum_sub_distrib]
    have h1 : (∑ j : Fin 3, sd4 j.succ (sd4 0 (h a.succ j.succ))) =
        ∑ j : Fin 3, sd4 0 (sd4 j.succ (h a.succ j.succ)) :=
      Finset.sum_congr rfl fun j _ ↦ sd4_comm j.succ 0 _
    have h2 : (∑ j : Fin 3, sd4 j.succ (sd4 a.succ (h 0 j.succ))) =
        ∑ j : Fin 3, sd4 a.succ (sd4 j.succ (h 0 j.succ)) :=
      Finset.sum_congr rfl fun j _ ↦ sd4_comm j.succ a.succ _
    have h3 : (∑ j : Fin 3, sd4 j.succ (sd4 j.succ (h 0 a.succ))) = slap4Spatial (h 0 a.succ) := by
      ext x; simp [coe_slap4Spatial_apply]
    rw [h1, h2, h3]
    ext x
    simp only [add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul, sum_apply,
      Finset.sum_add_distrib]
    ring
  have hcs_vanish : ∑ j : Fin 3, sd4 j.succ (∑ k : Fin 3, ∑ m : Fin 3,
      eps3 j k m • sd4 m.succ (extrinsicKExpr h k a)) = 0 := by
    ext x
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, zero_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [Finset.sum_comm]
    simp_rw [eps3_cyclic _ k _]
    exact sum_eps3_symm_snd_trd k _ fun m j ↦ by rw [sd4_comm j.succ m.succ]
  have hcs_eq : (1 / μ) • (eomCottonHalf h 0 a.succ + eomCottonHalf h a.succ 0) =
      -∑ j : Fin 3, sd4 j.succ ((2 / μ) • ∑ k : Fin 3, ∑ m : Fin 3,
        (eps3 a k m • sd4 m.succ (extrinsicKExpr h k j) +
          eps3 j k m • sd4 m.succ (extrinsicKExpr h k a))) := by
    rw [eomCottonHalf_eq_neg_cottonHalf, cottonHalf_zero_left, neg_zero, zero_add,
      eomCottonHalf_succ_zero_eq hsymm a]
    have hs : (∑ j : Fin 3, sd4 j.succ ((2 / μ) • ∑ k : Fin 3, ∑ m : Fin 3,
          (eps3 a k m • sd4 m.succ (extrinsicKExpr h k j) +
            eps3 j k m • sd4 m.succ (extrinsicKExpr h k a)))) =
        (2 / μ) • (∑ j : Fin 3, ∑ k : Fin 3, ∑ m : Fin 3,
          eps3 a k m • sd4 j.succ (sd4 m.succ (extrinsicKExpr h k j))) +
        (2 / μ) • ∑ j : Fin 3, sd4 j.succ (∑ k : Fin 3, ∑ m : Fin 3,
          eps3 j k m • sd4 m.succ (extrinsicKExpr h k a)) := by
      simp_rw [Finset.sum_add_distrib, smul_add, map_add, Finset.sum_add_distrib, map_smul,
        ← Finset.smul_sum]
      congr 2
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp_rw [map_sum, map_smul]
    rw [hs, hcs_vanish, smul_zero, add_zero, smul_smul,
      show (1 / μ) * (-2 : ℝ) = -(2 / μ) from by ring, neg_smul]
  have heta0 : etaMat 0 a.succ = 0 := by simp [etaMat_apply, (Fin.succ_ne_zero a).symm]
  rw [eomTensor4D_def, heta0, zero_smul, add_zero, zero_smul, sub_zero, heh_lhs, ← heh_rhs,
    hcs_eq]
  ext x
  simp only [add_apply, sub_apply, neg_apply, map_sub, sum_apply, Finset.sum_sub_distrib]
  ring

/-- The `(0, a+1)` component of `eomTensor4D μ h` sliced at `t` equals `∑ j, ∂_j π^{aj}`
on `slicePhase t μ h`. -/
theorem timeSlice_eomTensor4D_zero_succ (t μ : ℝ) {h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)}
    (hsymm : ∀ α β, h α β = h β α) (a : Fin 3) :
    timeSlice t (eomTensor4D μ h 0 a.succ) =
      ∑ j : Fin 3, sd3 j ((slicePhase t μ h).pi a j) := by
  rw [eomTensor4D_zero_succ_eq hsymm μ a, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [timeSlice_sd4_succ, slicePhase_def]; dsimp only
  rw [stage2BracketOp_def, tensorTracePart_def, symTensorTrace3_def, tensorCurlSym_def, div_neg]
  congr 1
  ext x
  simp only [map_sub, map_add, map_smul, map_sum, timeSlice_sd4_succ, sub_apply, add_apply,
    smul_apply, smul_eq_mul, sum_apply, Finset.mul_sum, Finset.sum_add_distrib]
  ring

private lemma eh_eomTensor4D_succ_succ_eq {h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)}
    (hsymm : ∀ α β, h α β = h β α) (a b : Fin 3) :
    -sbox4 (h a.succ b.succ) + etaMat a.succ b.succ • sbox4 (trace4S h) -
        etaMat a.succ b.succ • (∑ ρ : Fin 4, ∑ σ : Fin 4,
          (etaSign ρ * etaSign σ) • sd4 ρ (sd4 σ (h ρ σ))) -
        sd4 a.succ (sd4 b.succ (trace4S h)) +
        ∑ σ : Fin 4, etaSign σ •
          (sd4 a.succ (sd4 σ (h b.succ σ)) + sd4 b.succ (sd4 σ (h a.succ σ))) =
      (2 : ℝ) • sd4 0 (extrinsicKExpr h a b) -
        (2 : ℝ) • eta3 a b • ∑ k : Fin 3, sd4 0 (extrinsicKExpr h k k) +
        (sd4 a.succ (sd4 b.succ (h 0 0)) - eta3 a b • slap4Spatial (h 0 0)) +
        (2 : ℝ) • spatialRicci4 (spatialBlock h) a b -
        eta3 a b • spatialRicciScalar4 (spatialBlock h) := by
  have h2K (u v : Fin 3) : (2 : ℝ) • sd4 0 (extrinsicKExpr h u v) =
      sd4 0 (sd4 0 (h u.succ v.succ)) - sd4 0 (sd4 u.succ (h 0 v.succ)) -
        sd4 0 (sd4 v.succ (h 0 u.succ)) := by
    rw [extrinsicKExpr_def, map_smul, smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 from by norm_num,
      one_smul, map_sub, map_sub]
  have ht2 : sbox4 (trace4S h) = sd4 0 (sd4 0 (h 0 0)) - slap4Spatial (h 0 0) +
      ∑ k : Fin 3, (-sd4 0 (sd4 0 (h k.succ k.succ)) + slap4Spatial (h k.succ k.succ)) := by
    rw [trace4S_eq_neg_add_spatialTrace4, spatialTrace4_def, map_add, map_neg, map_sum]
    simp_rw [sbox4_eq_neg_sd4_add_slap4Spatial]
    ext x
    simp only [add_apply, sub_apply, neg_apply, sum_apply, Finset.sum_add_distrib]
    ring
  have hdiv2 : (∑ ρ : Fin 4, ∑ σ : Fin 4,
      (etaSign ρ * etaSign σ) • sd4 ρ (sd4 σ (h ρ σ))) =
      sd4 0 (sd4 0 (h 0 0)) - (2 : ℝ) • ∑ k : Fin 3, sd4 0 (sd4 k.succ (h 0 k.succ)) +
        ∑ k : Fin 3, ∑ l : Fin 3, sd4 k.succ (sd4 l.succ (h k.succ l.succ)) := by
    rw [Fin.sum_univ_succ (n := 3)]
    have hr0 : (∑ σ : Fin 4, (etaSign 0 * etaSign σ) • sd4 0 (sd4 σ (h 0 σ))) =
        sd4 0 (sd4 0 (h 0 0)) - ∑ k : Fin 3, sd4 0 (sd4 k.succ (h 0 k.succ)) := by
      rw [Fin.sum_univ_succ (n := 3)]
      simp only [etaSign_zero, etaSign_succ, mul_neg, mul_one, neg_neg, one_smul,
        neg_smul, Finset.sum_neg_distrib, sub_eq_add_neg]
    have hrk (k : Fin 3) :
        (∑ σ : Fin 4, (etaSign k.succ * etaSign σ) • sd4 k.succ (sd4 σ (h k.succ σ))) =
        -sd4 0 (sd4 k.succ (h 0 k.succ)) +
          ∑ l : Fin 3, sd4 k.succ (sd4 l.succ (h k.succ l.succ)) := by
      rw [Fin.sum_univ_succ (n := 3)]
      simp only [etaSign_zero, etaSign_succ, one_mul, mul_neg, one_smul, neg_one_smul,
        hsymm k.succ 0, sd4_comm k.succ 0]
    simp_rw [hr0, hrk]
    ext x
    simp only [add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul, sum_apply,
      Finset.sum_add_distrib, Finset.sum_neg_distrib]
    ring
  have hsig : (∑ σ : Fin 4, etaSign σ •
      (sd4 a.succ (sd4 σ (h b.succ σ)) + sd4 b.succ (sd4 σ (h a.succ σ)))) =
      -(sd4 0 (sd4 a.succ (h 0 b.succ)) + sd4 0 (sd4 b.succ (h 0 a.succ))) +
        ∑ k : Fin 3, (sd4 a.succ (sd4 k.succ (h b.succ k.succ)) +
          sd4 b.succ (sd4 k.succ (h a.succ k.succ))) := by
    rw [Fin.sum_univ_succ (n := 3)]
    simp only [etaSign_zero, etaSign_succ, neg_one_smul, one_smul, hsymm b.succ 0,
      hsymm a.succ 0, sd4_comm a.succ 0, sd4_comm b.succ 0]
  have hdab : sd4 a.succ (sd4 b.succ (trace4S h)) =
      -sd4 a.succ (sd4 b.succ (h 0 0)) +
        ∑ k : Fin 3, sd4 a.succ (sd4 b.succ (h k.succ k.succ)) := by
    rw [trace4S_eq_neg_add_spatialTrace4, spatialTrace4_def, map_add, map_add, map_neg, map_neg,
      map_sum, map_sum]
  have heta : etaMat a.succ b.succ = eta3 a b := by
    simp only [etaMat_apply, eta3_def, Fin.succ_inj, etaSign_succ]
  have h2R : (2 : ℝ) • spatialRicci4 (spatialBlock h) a b =
      (∑ k : Fin 3, sd4 a.succ (sd4 k.succ (h b.succ k.succ))) +
        (∑ k : Fin 3, sd4 b.succ (sd4 k.succ (h a.succ k.succ))) -
        (∑ k : Fin 3, sd4 a.succ (sd4 b.succ (h k.succ k.succ))) -
        slap4Spatial (h a.succ b.succ) := by
    simp only [spatialRicci4_def, spatialBlock_apply, smul_smul,
      show (2 : ℝ) * (1 / 2 : ℝ) = 1 from by norm_num, one_smul]
  have h2Ksum : (2 : ℝ) • eta3 a b • ∑ k : Fin 3, sd4 0 (extrinsicKExpr h k k) =
      eta3 a b • ∑ k : Fin 3, (sd4 0 (sd4 0 (h k.succ k.succ)) -
        (2 : ℝ) • sd4 0 (sd4 k.succ (h 0 k.succ))) := by
    rw [smul_comm (2 : ℝ) (eta3 a b), Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [h2K k k]
    ext x; simp only [sub_apply, smul_apply, smul_eq_mul]; ring
  rw [sbox4_eq_neg_sd4_add_slap4Spatial, heta, ht2, hdiv2, hdab, hsig, h2K a b, h2R,
    h2Ksum, spatialRicciScalar4_def]
  simp only [spatialBlock_apply]
  ext x
  simp only [add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul, sum_apply,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.mul_sum]
  ring

private lemma cotton_eomTensor4D_succ_succ_eq {h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)}
    (hsymm : ∀ α β, h α β = h β α) (μ : ℝ) (a b : Fin 3) :
    (1 / μ) • (eomCottonHalf h a.succ b.succ + eomCottonHalf h b.succ a.succ) =
      -(2 / μ) • ∑ k : Fin 3, ∑ m : Fin 3,
          (eps3 a k m • sd4 0 (sd4 m.succ (extrinsicKExpr h k b)) +
            eps3 b k m • sd4 0 (sd4 m.succ (extrinsicKExpr h k a))) +
        (1 / μ) • ∑ k : Fin 3, ∑ l : Fin 3, ∑ m : Fin 3,
          (eps3 a k l • sd4 b.succ (sd4 k.succ (sd4 m.succ (h l.succ m.succ))) +
            eps3 b k l • sd4 a.succ (sd4 k.succ (sd4 m.succ (h l.succ m.succ)))) -
        (1 / μ) • ∑ k : Fin 3, ∑ l : Fin 3,
          (eps3 a k l • sd4 k.succ (slap4Spatial (h l.succ b.succ)) +
            eps3 b k l • sd4 k.succ (slap4Spatial (h l.succ a.succ))) := by
  have hhalf (u v : Fin 3) :
      eomCottonHalf h u.succ v.succ =
        -(2 : ℝ) • (∑ k : Fin 3, ∑ m : Fin 3,
            eps3 u k m • sd4 0 (sd4 m.succ (extrinsicKExpr h k v))) +
          ∑ k : Fin 3, ∑ l : Fin 3, ∑ m : Fin 3,
            eps3 u k l • sd4 v.succ (sd4 k.succ (sd4 m.succ (h l.succ m.succ))) -
          ∑ k : Fin 3, ∑ l : Fin 3, eps3 u k l • sd4 k.succ (slap4Spatial (h l.succ v.succ)) := by
    rw [eomCottonHalf_eq_neg_cottonHalf, cottonHalf_succ_left]
    have hinner (l : Fin 3) :
        sbox4 (h l.succ v.succ) - sd4 v.succ (div4S h l.succ) =
          -(sd4 0 (sd4 0 (h l.succ v.succ)) - sd4 0 (sd4 v.succ (h 0 l.succ))) +
            (slap4Spatial (h l.succ v.succ) -
              ∑ m : Fin 3, sd4 v.succ (sd4 m.succ (h l.succ m.succ))) := by
      rw [sbox4_eq_neg_sd4_add_slap4Spatial, div4S_succ hsymm l, map_add, map_neg, map_sum,
        sd4_comm v.succ 0]
      abel
    have hk_lhs : (-∑ k : Fin 3, ∑ l : Fin 3, eps3 u k l •
        sd4 k.succ (-(sd4 0 (sd4 0 (h l.succ v.succ)) - sd4 0 (sd4 v.succ (h 0 l.succ))))) =
        ∑ k : Fin 3, ∑ l : Fin 3, eps3 u k l •
          sd4 0 (sd4 k.succ (sd4 0 (h l.succ v.succ) - sd4 v.succ (h 0 l.succ))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_neg, smul_neg, neg_neg, map_sub, sd4_comm k.succ 0 (sd4 0 _),
        sd4_comm k.succ 0 (sd4 v.succ _), ← map_sub, ← map_sub]
    have h2K (k : Fin 3) : (2 : ℝ) • extrinsicKExpr h k v =
        (sd4 0 (h k.succ v.succ) - sd4 v.succ (h 0 k.succ)) - sd4 k.succ (h 0 v.succ) := by
      ext x; simp only [extrinsicKExpr_apply, smul_apply, smul_eq_mul, sub_apply]; ring
    have hvan : (∑ k : Fin 3, ∑ m : Fin 3,
        eps3 u k m • sd4 0 (sd4 m.succ (sd4 k.succ (h 0 v.succ)))) = 0 := by
      ext x
      simp only [sum_apply, smul_apply, smul_eq_mul, zero_apply]
      exact sum_eps3_symm_snd_trd u _ fun k m ↦ by rw [sd4_comm m.succ k.succ]
    have hk_rhs : (-(2 : ℝ) • ∑ k : Fin 3, ∑ m : Fin 3,
        eps3 u k m • sd4 0 (sd4 m.succ (extrinsicKExpr h k v))) =
        ∑ k : Fin 3, ∑ l : Fin 3, eps3 u k l •
          sd4 0 (sd4 k.succ (sd4 0 (h l.succ v.succ) - sd4 v.succ (h 0 l.succ))) := by
      have hpull : (-(2 : ℝ) • ∑ k : Fin 3, ∑ m : Fin 3,
          eps3 u k m • sd4 0 (sd4 m.succ (extrinsicKExpr h k v))) =
          -∑ k : Fin 3, ∑ m : Fin 3,
            eps3 u k m • sd4 0 (sd4 m.succ ((2 : ℝ) • extrinsicKExpr h k v)) := by
        rw [neg_smul, Finset.smul_sum]
        congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun m _ ↦ by
          rw [smul_comm (2 : ℝ) (eps3 u k m), ← map_smul (sd4 0), ← map_smul (sd4 m.succ)]
      have hmid : (∑ k : Fin 3, ∑ m : Fin 3,
          eps3 u k m • sd4 0 (sd4 m.succ ((2 : ℝ) • extrinsicKExpr h k v))) =
          ∑ k : Fin 3, ∑ m : Fin 3, eps3 u k m •
            sd4 0 (sd4 m.succ (sd4 0 (h k.succ v.succ) - sd4 v.succ (h 0 k.succ))) := by
        conv_lhs =>
          arg 2; ext k; arg 2; ext m
          rw [h2K, map_sub, map_sub, smul_sub]
        simp_rw [Finset.sum_sub_distrib]
        rw [hvan, sub_zero]
      rw [hpull, hmid]
      conv_lhs =>
        rw [← Finset.sum_neg_distrib]
        arg 2; ext k
        rw [← Finset.sum_neg_distrib]
      conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      rw [eps3_swap_snd_trd u l k, neg_smul, neg_neg]
    simp_rw [hinner, map_add, smul_add, Finset.sum_add_distrib, neg_add]
    rw [hk_lhs, ← hk_rhs]
    simp_rw [map_sub, map_sum, smul_sub, Finset.sum_sub_distrib, neg_sub]
    have hsp : (∑ k : Fin 3, ∑ l : Fin 3, eps3 u k l •
        ∑ m : Fin 3, sd4 k.succ (sd4 v.succ (sd4 m.succ (h l.succ m.succ)))) =
        ∑ k : Fin 3, ∑ l : Fin 3, ∑ m : Fin 3,
          eps3 u k l • sd4 v.succ (sd4 k.succ (sd4 m.succ (h l.succ m.succ))) :=
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun m _ ↦ by rw [sd4_comm k.succ v.succ]
    rw [hsp]; abel
  rw [hhalf a b, hhalf b a]
  ext x
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, sum_apply,
    Finset.sum_add_distrib]
  ring

/-- The `(a+1, b+1)` component of `eomTensor4D μ h` sliced at `t` equals the residual between
`d/dt (π^{ab})` and `piEomRhs μ (slicePhase t μ h) a b`. -/
theorem timeSlice_eomTensor4D_succ_succ (t μ : ℝ) {h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)}
    (hsymm : ∀ α β, h α β = h β α) (a b : Fin 3) :
    timeSlice t (eomTensor4D μ h a.succ b.succ) =
      stage2BracketOp (-μ) (fun u v ↦ timeSlice t (sd4 0 (extrinsicKExpr h u v))) a b -
        piEomRhs μ (slicePhase t μ h) a b := by
  have h4 : eomTensor4D μ h a.succ b.succ =
      ((2 : ℝ) • sd4 0 (extrinsicKExpr h a b) -
        (2 : ℝ) • eta3 a b • ∑ k : Fin 3, sd4 0 (extrinsicKExpr h k k) -
        (2 / μ) • ∑ k : Fin 3, ∑ m : Fin 3,
          (eps3 a k m • sd4 0 (sd4 m.succ (extrinsicKExpr h k b)) +
            eps3 b k m • sd4 0 (sd4 m.succ (extrinsicKExpr h k a)))) -
      ((eta3 a b • slap4Spatial (h 0 0) - sd4 a.succ (sd4 b.succ (h 0 0))) +
        (eta3 a b • spatialRicciScalar4 (spatialBlock h) -
          (2 : ℝ) • spatialRicci4 (spatialBlock h) a b) -
        (1 / μ) • ∑ k : Fin 3, ∑ l : Fin 3, ∑ m : Fin 3,
          (eps3 a k l • sd4 b.succ (sd4 k.succ (sd4 m.succ (h l.succ m.succ))) +
            eps3 b k l • sd4 a.succ (sd4 k.succ (sd4 m.succ (h l.succ m.succ)))) +
        (1 / μ) • ∑ k : Fin 3, ∑ l : Fin 3,
          (eps3 a k l • sd4 k.succ (slap4Spatial (h l.succ b.succ)) +
            eps3 b k l • sd4 k.succ (slap4Spatial (h l.succ a.succ)))) := by
    rw [eomTensor4D_def, eh_eomTensor4D_succ_succ_eq hsymm a b,
      cotton_eomTensor4D_succ_succ_eq hsymm μ a b]
    ext x
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
    ring
  rw [h4, map_sub]
  congr 1
  · rw [stage2BracketOp_def, tensorTracePart_def, symTensorTrace3_def, tensorCurlSym_def, div_neg]
    simp only [map_sub, map_smul, map_sum, map_add, timeSlice_sd4_succ, sd4_comm 0]
    ext x
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, sum_apply, Finset.mul_sum,
      Finset.sum_add_distrib]
    ring
  · rw [piEomRhs_def, slicePhase_def]; dsimp only
    simp only [map_add, map_sub, map_smul, map_sum, timeSlice_sd4_succ, timeSlice_slap4Spatial,
      timeSlice_spatialRicciScalar4, timeSlice_spatialRicci4]

/-- Any symmetric 4D solution `h` of `eomTensor4D μ h = 0` (`μ ≠ 0`) induces a sliced
Hamilton-Jacobi trajectory `slicePhase t μ h` satisfying `H₆ = 0`, `H₇ = 0`, `H₈ = 0`, and the
characteristic evolution equations `(50)`-`(52)` for `(h_{ij}, π^{ij}, K_{ij})`. -/
theorem hjEquations_of_eomTensor4D {μ : ℝ} (hμ : μ ≠ 0) {h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)}
    (hsymm : ∀ α β, h α β = h β α) (heom : ∀ α β : Fin 4, eomTensor4D μ h α β = 0)
    (t : ℝ) :
    IsSymmPhase (slicePhase t μ h) ∧
      ricciScalar3 (slicePhase t μ h).h = 0 ∧
      (∀ a : Fin 3, ∑ j : Fin 3, sd3 j ((slicePhase t μ h).pi a j) = 0) ∧
      (∀ a b : Fin 3, (slicePhase t μ h).pi a b =
        stage2BracketOp (-μ) (slicePhase t μ h).K a b) ∧
      (∀ a b : Fin 3, ∀ y : Space3, HasDerivAt (fun τ ↦ (slicePhase τ μ h).h a b y)
        (((2 : ℝ) • (slicePhase t μ h).K a b + sd3 a ((slicePhase t μ h).h0 b) +
          sd3 b ((slicePhase t μ h).h0 a)) y) t) ∧
      (∀ a b : Fin 3, ∀ y : Space3, HasDerivAt (fun τ ↦ (slicePhase τ μ h).pi a b y)
        (piEomRhs μ (slicePhase t μ h) a b y) t) ∧
      (∀ a b : Fin 3, ∀ y : Space3, HasDerivAt (fun τ ↦ (slicePhase τ μ h).K a b y)
        (kEomRhs (slicePhase t μ h) a b y) t) := by
  have hz := isSymmPhase_slicePhase t μ hsymm
  have h6 : ricciScalar3 (slicePhase t μ h).h = 0 := by
    rw [← timeSlice_eomTensor4D_zero_zero t μ hsymm, heom 0 0, map_zero]
  have h7 (a : Fin 3) : ∑ j : Fin 3, sd3 j ((slicePhase t μ h).pi a j) = 0 := by
    rw [← timeSlice_eomTensor4D_zero_succ t μ hsymm a, heom 0 a.succ, map_zero]
  have hpi_eom (a b : Fin 3) :
      stage2BracketOp (-μ) (fun u v ↦ timeSlice t (sd4 0 (extrinsicKExpr h u v))) a b =
        piEomRhs μ (slicePhase t μ h) a b := by
    have h0 := timeSlice_eomTensor4D_succ_succ t μ hsymm a b
    rw [heom a.succ b.succ, map_zero] at h0
    exact (sub_eq_zero.mp h0.symm)
  have hK_eq : (fun u v ↦ timeSlice t (sd4 0 (extrinsicKExpr h u v))) =
      kEomRhs (slicePhase t μ h) := by
    refine stage2BracketOp_injective (neg_ne_zero.mpr hμ) ?_ ?_ ?_
    · intro u v
      rw [extrinsicKExpr_symm hsymm u v]
    · exact fun u v ↦ kEomRhs_symm hz u v
    · ext a b y
      rw [hpi_eom a b, stage2BracketOp_kEomRhs]
  refine ⟨hz, h6, h7, fun _ _ ↦ rfl, fun a b y ↦ hasDerivAt_slicePhase_h t μ h a b y,
    fun a b y ↦ ?_, fun a b y ↦ ?_⟩
  · have hd := hasDerivAt_slicePhase_pi t μ h a b y
    rwa [hpi_eom a b] at hd
  · have hd := hasDerivAt_slicePhase_K t μ h a b y
    rwa [congrFun (congrFun hK_eq a) b] at hd

/-- Full equivalence between the 4D covariant Euler-Lagrange equations `eomTensor4D μ h = 0` and
the sliced 3+1 Hamilton-Jacobi constraints and evolution equations (`μ ≠ 0`, `h` symmetric). -/
theorem eomTensor4D_eq_zero_iff_hj {μ : ℝ} (hμ : μ ≠ 0) {h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)}
    (hsymm : ∀ α β, h α β = h β α) :
    (∀ α β : Fin 4, eomTensor4D μ h α β = 0) ↔
      ∀ t : ℝ,
        ricciScalar3 (slicePhase t μ h).h = 0 ∧
        (∀ a : Fin 3, ∑ j : Fin 3, sd3 j ((slicePhase t μ h).pi a j) = 0) ∧
        (∀ a b : Fin 3, ∀ y : Space3, HasDerivAt (fun τ ↦ (slicePhase τ μ h).pi a b y)
          (piEomRhs μ (slicePhase t μ h) a b y) t) := by
  refine ⟨fun heom t ↦ ?_, fun hhj α β ↦ ?_⟩
  · obtain ⟨_, h6, h7, _, _, hpi, _⟩ := hjEquations_of_eomTensor4D hμ hsymm heom t
    exact ⟨h6, h7, hpi⟩
  · refine Fin.cases ?_ (fun a ↦ ?_) α <;> refine Fin.cases ?_ (fun b ↦ ?_) β
    · rw [← forall_timeSlice_eq_zero_iff]
      intro t
      rw [timeSlice_eomTensor4D_zero_zero t μ hsymm, (hhj t).1]
    · rw [← forall_timeSlice_eq_zero_iff]
      intro t
      rw [timeSlice_eomTensor4D_zero_succ t μ hsymm b, (hhj t).2.1 b]
    · rw [eomTensor4D_symm μ hsymm a.succ 0, ← forall_timeSlice_eq_zero_iff]
      intro t
      rw [timeSlice_eomTensor4D_zero_succ t μ hsymm a, (hhj t).2.1 a]
    · rw [← forall_timeSlice_eq_zero_iff]
      intro t
      rw [timeSlice_eomTensor4D_succ_succ t μ hsymm a b]
      ext y
      have heq := (hasDerivAt_slicePhase_pi t μ h a b y).unique ((hhj t).2.2 a b y)
      simp [heq]

end EomSlicing4D

end

end Papers.arxiv_2301_00787

end
