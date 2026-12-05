/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2305_18344.CliffordRep
public import Papers.arxiv_2305_18344.Connection
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial
public import TauCeti.Geometry.Manifold.VectorBundle.Scalar

import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Geometry.Manifold.Algebra.ComplexSmoothFunctions
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.VectorBundle.Hom

/-!
# Spin Connection, Parallel Spinors on Eguchi--Hanson, and Nonexistence on LeBrun--Zhang

Spin connection on the trivial complex spinor bundle, component PDEs for parallel spinors, the
2-dimensional complex parallel spinor space on Eguchi--Hanson, and nonexistence of nontrivial
parallel spinors on scalar-flat LeBrun--Zhang metrics.

## Main declarations

* `spinConnectionOneForm`, `spinCovariantDerivative`, `spinConnectionOneForm_eq_cliffordAlgHom`,
  `instContMDiffCovariantDerivativeSpin`, `spinCovariantDerivative_smul_complex`, `_fun`, and
  Hermitian compatibility.
* `spinCovariantDerivative_ehFrame_0`–`3`, `spinorNormSq`, `spinorNorm`, coordinate directional
  derivatives, and component PDEs for parallel spinors.
* `IsParallelSpinor`, `isParallelSpinor_eguchiHanson_iff`, `parallelSpinorSubmodule`,
  `parallelSpinorLinearEquiv`, `finrank_parallelSpinorSubmodule`, and
  `parallelSpinorDiffSubmodule_finrank`: 2-dimensional complex parallel spinor space on
  Eguchi--Hanson.
* `parallelSpinor_eq_zero_of_lebrunZhang` and `parallelSpinorSubmodule_lebrunZhang_eq_bot`:
  nonexistence of nontrivial parallel spinors on LeBrun--Zhang metrics.

## Source correspondence

* Zhuohua Cai and Xiao Zhang, *The Dirac equation on metrics of Eguchi-Hanson type*
  (`main.tex`, `arXiv:2305.18344v1`): Section 1 (line 155);
  Section 3 `\label{spin d}` (lines 229–240), `\label{eqn3.3}`–`\label{eqn3.6}`, and
  Theorem 3.1 (`\label{thm3.1}`, lines 280–388; note that in the prose proof on line 348,
  cancelling `2 / r` from `(\ref{eqn3.4})` gives `f / 2` rather than `f / r`, leaving
  `Theorem 3.1 (\label{thm3.1})` and `(\ref{eqn3.3})`–`(\ref{eqn3.6})` unchanged).
-/

@[expose] public section

namespace Papers.arxiv_2305_18344

open Bundle FiberBundle
open scoped ContDiff Manifold Matrix Topology

noncomputable section

/-! ### 1. Spin Connection 1-Form and Covariant Derivative -/

section SpinCovariantDerivative

variable {r₀ : ℝ} {f : ℝ → ℝ} (hr₀ : 0 ≤ r₀)
  (hf_smooth : ContDiffOn ℝ ∞ f (Set.Ioi r₀)) (hf_pos : ∀ r, r₀ < r → 0 < f r)

/-- Continuous `ℝ`-linear map `Φ ↦ A *ᵥ Φ` on `Fin 4 → ℂ`. -/
def mulVecCLM (A : Matrix (Fin 4) (Fin 4) ℂ) : (Fin 4 → ℂ) →L[ℝ] (Fin 4 → ℂ) :=
  ((Matrix.toLin' A).restrictScalars ℝ).toContinuousLinearMap

@[simp, grind =] theorem mulVecCLM_apply (A : Matrix (Fin 4) (Fin 4) ℂ) (Φ : Fin 4 → ℂ) :
    mulVecCLM A Φ = A *ᵥ Φ := rfl

/-- The spin connection 1-form `ω_spin(Φ)(X) = (1 / 4) ∑_{i,j} ⟪∇_X E_i, E_j⟫ e_i · e_j · Φ`
as a section of `Hom(ℂ⁴, Hom(TM, ℂ⁴))`. -/
def spinConnectionOneForm (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) :
    (Fin 4 → ℂ) →L[ℝ] TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x →L[ℝ] (Fin 4 → ℂ) :=
  (1 / 4 : ℝ) • ∑ i : Fin 4, ∑ j : Fin 4,
    (ContinuousLinearMap.smulRightL ℝ (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) (Fin 4 → ℂ)
      (TauCeti.SmoothForm.degreeOneEquiv (ehConnectionForm hr₀ hf_smooth hf_pos j i) x)).comp
      (mulVecCLM (gammaMat i * gammaMat j))

theorem spinConnectionOneForm_def (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) :
    spinConnectionOneForm hr₀ hf_smooth hf_pos x =
      (1 / 4 : ℝ) • ∑ i : Fin 4, ∑ j : Fin 4,
        (ContinuousLinearMap.smulRightL ℝ (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) (Fin 4 → ℂ)
          (TauCeti.SmoothForm.degreeOneEquiv (ehConnectionForm hr₀ hf_smooth hf_pos j i) x)).comp
          (mulVecCLM (gammaMat i * gammaMat j)) := rfl

/-- Evaluation of `spinConnectionOneForm` on a spinor `Φ` and tangent vector `X`. -/
@[simp, grind =]
theorem spinConnectionOneForm_apply (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos))
    (Φ : Fin 4 → ℂ) (X : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    spinConnectionOneForm hr₀ hf_smooth hf_pos x Φ X =
      (1 / 4 : ℂ) • ∑ i : Fin 4, ∑ j : Fin 4,
        ((ehConnectionForm hr₀ hf_smooth hf_pos j i).1 x ![X] : ℂ) •
          ((gammaMat i * gammaMat j) *ᵥ Φ) := by
  simp only [spinConnectionOneForm_def, smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRightL_apply_apply, TauCeti.SmoothForm.degreeOneEquiv_apply_apply_vec,
    mulVecCLM_apply, ContinuousLinearMap.smulRight_apply, ← Complex.coe_smul]
  norm_num

/-- `spinConnectionOneForm` expressed via `cliffordAlgHom` on `Cl(0, 4)` bivectors. -/
theorem spinConnectionOneForm_eq_cliffordAlgHom
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) (Φ : Fin 4 → ℂ)
    (X : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    spinConnectionOneForm hr₀ hf_smooth hf_pos x Φ X =
      (1 / 4 : ℂ) • ∑ i : Fin 4, ∑ j : Fin 4,
        ((ehConnectionForm hr₀ hf_smooth hf_pos j i).1 x ![X] : ℂ) •
          ((cliffordAlgHom
            (CliffordAlgebra.ι (TauCeti.realCliffordForm 0 4) (Pi.single i 1) *
              CliffordAlgebra.ι (TauCeti.realCliffordForm 0 4) (Pi.single j 1))) *ᵥ Φ) := by
  rw [spinConnectionOneForm_apply]
  refine congrArg ((1 / 4 : ℂ) • ·)
    (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [map_mul, cliffordAlgHom_ι_single, cliffordAlgHom_ι_single]

/-- `spinConnectionOneForm` is `ℂ`-linear in the spinor argument. -/
@[grind =]
theorem spinConnectionOneForm_smul_complex (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos))
    (z : ℂ) (Φ : Fin 4 → ℂ) (X : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    spinConnectionOneForm hr₀ hf_smooth hf_pos x (z • Φ) X =
      z • spinConnectionOneForm hr₀ hf_smooth hf_pos x Φ X := by
  simp only [spinConnectionOneForm_apply, Matrix.mulVec_smul, smul_comm _ z, ← Finset.smul_sum]

/-- Spin covariant derivative on the trivial complex spinor bundle over `ehMetric`. -/
def spinCovariantDerivative :
    CovariantDerivative 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℂ)
      (Bundle.Trivial (TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) (Fin 4 → ℂ)) :=
  (CovariantDerivative.trivial (I := 𝓘(ℝ, Fin 4 → ℝ))
    (M := TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) (Fin 4 → ℂ)).addOneForm
    (spinConnectionOneForm hr₀ hf_smooth hf_pos)

/-- Definitional unfolding of `spinCovariantDerivative`. -/
theorem spinCovariantDerivative_def :
    spinCovariantDerivative hr₀ hf_smooth hf_pos =
      (CovariantDerivative.trivial (I := 𝓘(ℝ, Fin 4 → ℝ))
        (M := TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) (Fin 4 → ℂ)).addOneForm
        (spinConnectionOneForm hr₀ hf_smooth hf_pos) := rfl

/-- Evaluation of `spinCovariantDerivative` on `Φ`, `x`, and tangent vector `X`. -/
@[simp, grind =]
theorem spinCovariantDerivative_apply
    (Φ : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos) → Fin 4 → ℂ)
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos))
    (X : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    spinCovariantDerivative hr₀ hf_smooth hf_pos Φ x X =
      mvfderiv 𝓘(ℝ, Fin 4 → ℝ) Φ x X +
        spinConnectionOneForm hr₀ hf_smooth hf_pos x (Φ x) X := by
  rw [spinCovariantDerivative_def, CovariantDerivative.addOneForm_apply, add_apply,
    CovariantDerivative.trivial_apply]

private theorem contMDiff_spinConnectionOneForm_term (i j : Fin 4)
    {σ : ∀ y : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos),
      Bundle.Trivial (TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) (Fin 4 → ℂ) y}
    (hσ : ContMDiff 𝓘(ℝ, Fin 4 → ℝ) (𝓘(ℝ, Fin 4 → ℝ).prod 𝓘(ℝ, Fin 4 → ℂ)) ∞
      (fun x ↦ TotalSpace.mk' (Fin 4 → ℂ) x (σ x))) :
    ContMDiff 𝓘(ℝ, Fin 4 → ℝ)
      (𝓘(ℝ, Fin 4 → ℝ).prod 𝓘(ℝ, (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℂ))) ∞
      (fun x ↦ TotalSpace.mk' ((Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℂ))
        (E := fun y ↦ TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y →L[ℝ]
          Bundle.Trivial (TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) (Fin 4 → ℂ) y) x
        ((TauCeti.SmoothForm.degreeOneEquiv
          (ehConnectionForm hr₀ hf_smooth hf_pos j i) x).smulRight
            ((gammaMat i * gammaMat j) *ᵥ σ x))) := by
  intro x₀; rw [contMDiffAt_hom_bundle]; refine ⟨contMDiffAt_id, ?_⟩
  have hω := (contMDiffAt_hom_bundle _).1
    ((TauCeti.SmoothForm.degreeOneEquiv (ehConnectionForm hr₀ hf_smooth hf_pos j i)).contMDiff x₀)
  have hσ' : ContMDiffAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℂ) ∞ σ x₀ := by
    simpa only [contMDiffAt_section_iff, Trivial.fiberBundle_trivializationAt',
      Trivial.trivialization_apply] using hσ x₀
  have hσ_mul := ((mulVecCLM (gammaMat i * gammaMat j)).contDiff.contMDiff (σ x₀)).comp x₀ hσ'
  let S := ContinuousLinearMap.smulRightL ℝ (Fin 4 → ℝ) (Fin 4 → ℂ)
  have hS : ContMDiffAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℂ)) ∞
      (fun x ↦ S (ContinuousLinearMap.inCoordinates (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ))
        ℝ (Bundle.Trivial _ ℝ) x₀ x x₀ x
        (TauCeti.SmoothForm.degreeOneEquiv (ehConnectionForm hr₀ hf_smooth hf_pos j i) x))
        ((gammaMat i * gammaMat j) *ᵥ σ x)) x₀ :=
    ((S.contDiff.contMDiff _).comp x₀ hω.2).clm_apply hσ_mul
  refine hS.congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ))
      x₀).open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ x₀)] with x hx
  rw [ContinuousLinearMap.inCoordinates_eq hx (Set.mem_univ _),
    ContinuousLinearMap.inCoordinates_eq hx (Set.mem_univ _)]
  ext v; simp [S, Trivial.fiberBundle_trivializationAt']

/-- `spinConnectionOneForm` is a smooth `C^∞` section of the Hom bundle. -/
theorem contMDiff_spinConnectionOneForm :
    ContMDiff 𝓘(ℝ, Fin 4 → ℝ)
      (𝓘(ℝ, Fin 4 → ℝ).prod 𝓘(ℝ, (Fin 4 → ℂ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℂ))) ∞
      (fun x ↦ TotalSpace.mk' ((Fin 4 → ℂ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℂ))
        (E := fun y ↦ Bundle.Trivial (TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos))
          (Fin 4 → ℂ) y →L[ℝ] (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y →L[ℝ]
            Bundle.Trivial (TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) (Fin 4 → ℂ) y))
        x (spinConnectionOneForm hr₀ hf_smooth hf_pos x)) := by
  rw [TauCeti.Manifold.contMDiff_hom_iff]; intro σ hσ
  have hsum : ContMDiff 𝓘(ℝ, Fin 4 → ℝ)
      (𝓘(ℝ, Fin 4 → ℝ).prod 𝓘(ℝ, (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℂ))) ∞
      (fun x ↦ TotalSpace.mk' ((Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℂ))
        (E := fun y ↦ TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y →L[ℝ]
          Bundle.Trivial (TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) (Fin 4 → ℂ) y) x
        (∑ i : Fin 4, ∑ j : Fin 4, (TauCeti.SmoothForm.degreeOneEquiv
          (ehConnectionForm hr₀ hf_smooth hf_pos j i) x).smulRight
            ((gammaMat i * gammaMat j) *ᵥ σ x))) :=
    ContMDiff.sum_section fun i _ ↦ ContMDiff.sum_section fun j _ ↦
      contMDiff_spinConnectionOneForm_term hr₀ hf_smooth hf_pos i j hσ
  refine (hsum.const_smul_section (a := (1 / 4 : ℝ))).congr fun x ↦
    congrArg (TotalSpace.mk' ((Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℂ)) (E := fun y ↦
      TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y →L[ℝ] Bundle.Trivial _ (Fin 4 → ℂ) y) x) ?_
  ext X; simp only [spinConnectionOneForm_apply, Pi.smul_apply, smul_apply, sum_apply,
    ContinuousLinearMap.smulRight_apply, TauCeti.SmoothForm.degreeOneEquiv_apply_apply_vec,
    ← Complex.coe_smul]; norm_num

/-- The spin covariant derivative `spinCovariantDerivative` is `C^∞` globally. -/
instance instContMDiffCovariantDerivativeSpin :
    CovariantDerivative.ContMDiffCovariantDerivative
      (spinCovariantDerivative hr₀ hf_smooth hf_pos) ∞ where
  contMDiff.contMDiff {σ} hσ := by
    rw [contMDiffOn_univ] at hσ ⊢
    have hσ' : ContMDiff 𝓘(ℝ, Fin 4 → ℝ) (𝓘(ℝ, Fin 4 → ℝ).prod 𝓘(ℝ, Fin 4 → ℂ)) (∞ + 1)
        (fun x ↦ TotalSpace.mk' (Fin 4 → ℂ) x (σ x)) := hσ
    have htriv := contMDiffOn_univ.mp <|
      (CovariantDerivative.ContMDiffCovariantDerivative.contMDiff
        (cov := CovariantDerivative.trivial (I := 𝓘(ℝ, Fin 4 → ℝ))
          (M := TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) (Fin 4 → ℂ))
        (k := ∞)).contMDiff hσ'.contMDiffOn
    have hone := (contMDiff_spinConnectionOneForm hr₀ hf_smooth hf_pos).clm_bundle_apply
      (hσ'.of_le (by simp))
    refine (htriv.add_section hone).congr fun x ↦ ?_
    rw [spinCovariantDerivative_def, CovariantDerivative.addOneForm_apply]; rfl

/-- `spinCovariantDerivative` commutes with constant `ℂ`-scalar multiplication on `Φ`. -/
theorem spinCovariantDerivative_smul_complex
    (z : ℂ) {Φ : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos) → Fin 4 → ℂ}
    {x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)}
    (hΦ : MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℂ) Φ x) :
    spinCovariantDerivative hr₀ hf_smooth hf_pos (z • Φ) x =
      z • spinCovariantDerivative hr₀ hf_smooth hf_pos Φ x := by
  refine ContinuousLinearMap.ext fun X ↦ ?_
  have hsmul : mvfderiv 𝓘(ℝ, Fin 4 → ℝ) (z • Φ) x =
      z • mvfderiv 𝓘(ℝ, Fin 4 → ℝ) Φ x :=
    TauCeti.mvfderiv_const_smul hΦ z
  rw [spinCovariantDerivative_apply, smul_apply, spinCovariantDerivative_apply, Pi.smul_apply,
    hsmul, smul_apply, spinConnectionOneForm_smul_complex, smul_add]

private theorem mvfderiv_bilinear {F₁ F₂ F₃ : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]
    (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃)
    {u : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos) → F₁}
    {v : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos) → F₂}
    {x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)}
    (hu : MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, F₁) u x)
    (hv : MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, F₂) v x)
    (X : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    mvfderiv 𝓘(ℝ, Fin 4 → ℝ) (fun y ↦ B (u y) (v y)) x X =
      B (mvfderiv 𝓘(ℝ, Fin 4 → ℝ) u x X) (v x) +
        B (u x) (mvfderiv 𝓘(ℝ, Fin 4 → ℝ) v x X) := by
  have h1 := B.hasFDerivAt.comp (u x, v x) hasFDerivAt_fst (E := F₁ × F₂)
  have hB : HasFDerivAt (fun p : F₁ × F₂ ↦ B p.1 p.2)
      ((B.flip (v x)).comp (ContinuousLinearMap.fst ℝ F₁ F₂) +
        (B (u x)).comp (ContinuousLinearMap.snd ℝ F₁ F₂)) (u x, v x) :=
    (h1.clm_apply hasFDerivAt_snd).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨a, b⟩ ↦ by simp [add_comm])
  have huv := hu.prodMk_space hv
  have hcomp := TauCeti.mvfderiv_comp_apply_of_differentiableAt
    (φ := fun p : F₁ × F₂ ↦ B p.1 p.2) (g := fun y ↦ (u y, v y)) hB.differentiableAt huv X
  rw [hB.fderiv] at hcomp
  have hfst := (ContinuousLinearMap.fst ℝ F₁ F₂).mvfderiv_comp_apply huv X
  have hsnd := (ContinuousLinearMap.snd ℝ F₁ F₂).mvfderiv_comp_apply huv X
  change mvfderiv 𝓘(ℝ, Fin 4 → ℝ) ((fun p : F₁ × F₂ ↦ B p.1 p.2) ∘ fun y ↦ (u y, v y)) x X = _
  rw [hcomp]; simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  rw [← hfst, ← hsnd]; rfl

private def complexSMulBilin : ℂ →L[ℝ] (Fin 4 → ℂ) →L[ℝ] (Fin 4 → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ LinearMap.toContinuousLinearMap
        { toFun := fun Φ ↦ z • Φ
          map_add' := fun Φ Ψ ↦ smul_add z Φ Ψ
          map_smul' := fun r Φ ↦ by simp only [RingHom.id_apply, smul_comm z (r : ℝ)] }
      map_add' := fun z w ↦ by ext Φ; simp [add_smul]
      map_smul' := fun r z ↦ by ext Φ i; simp [Complex.real_smul, mul_assoc] }

/-- Leibniz rule for `spinCovariantDerivative` under a differentiable `ℂ`-valued scalar. -/
theorem spinCovariantDerivative_smul_complex_fun
    {g : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos) → ℂ}
    {Φ : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos) → Fin 4 → ℂ}
    {x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)}
    (hg : MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, ℂ) g x)
    (hΦ : MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℂ) Φ x)
    (X : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    spinCovariantDerivative hr₀ hf_smooth hf_pos (fun y ↦ g y • Φ y) x X =
      g x • spinCovariantDerivative hr₀ hf_smooth hf_pos Φ x X +
        mvfderiv 𝓘(ℝ, Fin 4 → ℝ) g x X • Φ x := by
  have hm' : mvfderiv 𝓘(ℝ, Fin 4 → ℝ) (fun y ↦ g y • Φ y) x X =
      mvfderiv 𝓘(ℝ, Fin 4 → ℝ) g x X • Φ x + g x • mvfderiv 𝓘(ℝ, Fin 4 → ℝ) Φ x X :=
    mvfderiv_bilinear hr₀ hf_smooth hf_pos complexSMulBilin hg hΦ X
  rw [spinCovariantDerivative_apply, hm', spinConnectionOneForm_smul_complex,
    spinCovariantDerivative_apply, smul_add]; abel

private def spinConnectionMat
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos))
    (X : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) : Matrix (Fin 4) (Fin 4) ℂ :=
  (1 / 4 : ℂ) • ∑ i : Fin 4, ∑ j : Fin 4,
    ((ehConnectionForm hr₀ hf_smooth hf_pos j i).1 x ![X] : ℂ) • (gammaMat i * gammaMat j)

private theorem spinConnectionOneForm_eq_mulVec
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) (Φ : Fin 4 → ℂ)
    (X : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    spinConnectionOneForm hr₀ hf_smooth hf_pos x Φ X =
      spinConnectionMat hr₀ hf_smooth hf_pos x X *ᵥ Φ := by
  rw [spinConnectionOneForm_apply, spinConnectionMat, Matrix.smul_mulVec]
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec]

private theorem spinConnectionMat_conjTranspose
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos))
    (X : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    (spinConnectionMat hr₀ hf_smooth hf_pos x X)ᴴ =
      -spinConnectionMat hr₀ hf_smooth hf_pos x X := by
  rw [spinConnectionMat, Matrix.conjTranspose_smul, show star (1 / 4 : ℂ) = 1 / 4 by simp]
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, Matrix.conjTranspose_mul, gammaMat_conjTranspose, neg_mul_neg]
  rw [← smul_neg, Finset.sum_comm]
  congr 1; rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hskew : (ehConnectionForm hr₀ hf_smooth hf_pos i j).1 x ![X] =
      -((ehConnectionForm hr₀ hf_smooth hf_pos j i).1 x ![X]) := by
    simpa using congrArg (fun η : TauCeti.SmoothForm 𝓘(ℝ, Fin 4 → ℝ) _ ℝ 1 ↦ η.1 x ![X])
      (ehConnectionForm_skew hr₀ hf_smooth hf_pos i j)
  rw [hskew, Complex.ofReal_neg, neg_smul]

/-- The spin connection 1-form is skew-Hermitian for the Hermitian dot product on `ℂ⁴`. -/
theorem spinConnectionOneForm_skewHermitian
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) (u v : Fin 4 → ℂ)
    (X : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    star (spinConnectionOneForm hr₀ hf_smooth hf_pos x u X) ⬝ᵥ v +
      star u ⬝ᵥ spinConnectionOneForm hr₀ hf_smooth hf_pos x v X = 0 := by
  rw [spinConnectionOneForm_eq_mulVec, spinConnectionOneForm_eq_mulVec, Matrix.star_mulVec,
    spinConnectionMat_conjTranspose, Matrix.vecMul_neg, neg_dotProduct, Matrix.dotProduct_mulVec]
  ring

private def hermitianDotBilin : (Fin 4 → ℂ) →L[ℝ] (Fin 4 → ℂ) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ star u ⬝ᵥ v
          map_add' := fun _ _ ↦ dotProduct_add _ _ _
          map_smul' := fun r v ↦ by
            simp only [RingHom.id_apply, ← Complex.coe_smul, dotProduct_smul, smul_eq_mul] }
      map_add' := fun _ _ ↦ by ext v; simp [star_add, add_dotProduct]
      map_smul' := fun r u ↦ by
        ext v; simp [← Complex.coe_smul, star_smul, smul_dotProduct, Complex.conj_ofReal] }

/-- Hermitian metric compatibility of `spinCovariantDerivative`:
`d(star Φ ⬝ᵥ Ψ)(X) = star (∇_X Φ) ⬝ᵥ Ψ + star Φ ⬝ᵥ ∇_X Ψ`. -/
theorem mvfderiv_dotProduct_star_eq_spinCovariantDerivative
    {Φ Ψ : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos) → Fin 4 → ℂ}
    {x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)}
    (hΦ : MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℂ) Φ x)
    (hΨ : MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℂ) Ψ x)
    (X : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    mvfderiv 𝓘(ℝ, Fin 4 → ℝ) (fun y ↦ star (Φ y) ⬝ᵥ Ψ y) x X =
      star (spinCovariantDerivative hr₀ hf_smooth hf_pos Φ x X) ⬝ᵥ Ψ x +
        star (Φ x) ⬝ᵥ spinCovariantDerivative hr₀ hf_smooth hf_pos Ψ x X := by
  have hm := mvfderiv_bilinear hr₀ hf_smooth hf_pos hermitianDotBilin hΦ hΨ X
  have hm' : mvfderiv 𝓘(ℝ, Fin 4 → ℝ) (fun y ↦ star (Φ y) ⬝ᵥ Ψ y) x X =
      star (mvfderiv 𝓘(ℝ, Fin 4 → ℝ) Φ x X) ⬝ᵥ Ψ x +
        star (Φ x) ⬝ᵥ mvfderiv 𝓘(ℝ, Fin 4 → ℝ) Ψ x X := hm
  rw [hm', spinCovariantDerivative_apply, spinCovariantDerivative_apply, star_add, add_dotProduct,
    dotProduct_add]
  have hskew := spinConnectionOneForm_skewHermitian hr₀ hf_smooth hf_pos x (Φ x) (Ψ x) X
  linear_combination -hskew

end SpinCovariantDerivative

/-! ### 2. Spin Connection Frame and Component Equations -/

section FrameAndComponentEquations

variable {r₀ : ℝ} {f : ℝ → ℝ} (hr₀ : 0 ≤ r₀)
  (hf_smooth : ContDiffOn ℝ ∞ f (Set.Ioi r₀)) (hf_pos : ∀ r, r₀ < r → 0 < f r)

/-- Spin covariant derivative along `E₀`: `∇_{E₀} Φ = E₀(Φ)`. -/
theorem spinCovariantDerivative_ehFrame_0
    (Φ : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos) → Fin 4 → ℂ)
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) :
    spinCovariantDerivative hr₀ hf_smooth hf_pos Φ x (ehFrame hr₀ hf_smooth hf_pos 0 x) =
      mvfderiv 𝓘(ℝ, Fin 4 → ℝ) Φ x (ehFrame hr₀ hf_smooth hf_pos 0 x) := by
  rw [spinCovariantDerivative_apply, spinConnectionOneForm_apply]
  suffices h0 : (∑ i : Fin 4, ∑ j : Fin 4, ((ehConnectionForm hr₀ hf_smooth hf_pos j i).1 x
      ![ehFrame hr₀ hf_smooth hf_pos 0 x] : ℂ) • ((gammaMat i * gammaMat j) *ᵥ Φ x)) = 0 by
    rw [h0, smul_zero, add_zero]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [ehConnectionForm_apply]

/-- Spin covariant derivative along `E₁`:
`∇_{E₁} Φ = E₁(Φ) + (f / (2r)) (e₁ · e₂ - e₃ · e₄) · Φ`. -/
theorem spinCovariantDerivative_ehFrame_1
    (Φ : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos) → Fin 4 → ℂ)
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) :
    spinCovariantDerivative hr₀ hf_smooth hf_pos Φ x (ehFrame hr₀ hf_smooth hf_pos 1 x) =
      mvfderiv 𝓘(ℝ, Fin 4 → ℝ) Φ x (ehFrame hr₀ hf_smooth hf_pos 1 x) +
        ((f (ehCoord hr₀ hf_smooth hf_pos x 0) / (2 * ehCoord hr₀ hf_smooth hf_pos x 0) : ℝ) : ℂ) •
          ((gammaMat 0 * gammaMat 1 - gammaMat 2 * gammaMat 3) *ᵥ Φ x) := by
  rw [spinCovariantDerivative_apply, spinConnectionOneForm_apply]; congr 1
  simp only [Fin.sum_univ_four, ehConnectionForm_apply, ehCoframeForm_ehFrame]
  have h10 : gammaMat 1 * gammaMat 0 = -(gammaMat 0 * gammaMat 1) := gammaMat_anticomm (by decide)
  have h32 : gammaMat 3 * gammaMat 2 = -(gammaMat 2 * gammaMat 3) := gammaMat_anticomm (by decide)
  norm_num [h10, h32, Matrix.sub_mulVec, Matrix.neg_mulVec]
  ext k; simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul]; ring

/-- Spin covariant derivative along `E₂`:
`∇_{E₂} Φ = E₂(Φ) + (f / (2r)) (e₁ · e₃ + e₂ · e₄) · Φ`. -/
theorem spinCovariantDerivative_ehFrame_2
    (Φ : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos) → Fin 4 → ℂ)
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) :
    spinCovariantDerivative hr₀ hf_smooth hf_pos Φ x (ehFrame hr₀ hf_smooth hf_pos 2 x) =
      mvfderiv 𝓘(ℝ, Fin 4 → ℝ) Φ x (ehFrame hr₀ hf_smooth hf_pos 2 x) +
        ((f (ehCoord hr₀ hf_smooth hf_pos x 0) / (2 * ehCoord hr₀ hf_smooth hf_pos x 0) : ℝ) : ℂ) •
          ((gammaMat 0 * gammaMat 2 + gammaMat 1 * gammaMat 3) *ᵥ Φ x) := by
  rw [spinCovariantDerivative_apply, spinConnectionOneForm_apply]; congr 1
  simp only [Fin.sum_univ_four, ehConnectionForm_apply, ehCoframeForm_ehFrame]
  have h20 : gammaMat 2 * gammaMat 0 = -(gammaMat 0 * gammaMat 2) := gammaMat_anticomm (by decide)
  have h31 : gammaMat 3 * gammaMat 1 = -(gammaMat 1 * gammaMat 3) := gammaMat_anticomm (by decide)
  norm_num [h20, h31, Matrix.add_mulVec, Matrix.neg_mulVec]
  ext k; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring

/-- Spin covariant derivative along `E₃`:
`∇_{E₃} Φ = E₃(Φ) + (1 / 2) ((f / r + f') e₁ · e₄ + (f / r - 2 / (r f)) e₂ · e₃) · Φ`. -/
theorem spinCovariantDerivative_ehFrame_3
    (Φ : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos) → Fin 4 → ℂ)
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) :
    spinCovariantDerivative hr₀ hf_smooth hf_pos Φ x (ehFrame hr₀ hf_smooth hf_pos 3 x) =
      mvfderiv 𝓘(ℝ, Fin 4 → ℝ) Φ x (ehFrame hr₀ hf_smooth hf_pos 3 x) +
        (1 / 2 : ℂ) •
          (((f (ehCoord hr₀ hf_smooth hf_pos x 0) / ehCoord hr₀ hf_smooth hf_pos x 0 +
              deriv f (ehCoord hr₀ hf_smooth hf_pos x 0) : ℝ) : ℂ) •
                ((gammaMat 0 * gammaMat 3) *ᵥ Φ x) +
            ((f (ehCoord hr₀ hf_smooth hf_pos x 0) / ehCoord hr₀ hf_smooth hf_pos x 0 -
              2 / (ehCoord hr₀ hf_smooth hf_pos x 0 *
                f (ehCoord hr₀ hf_smooth hf_pos x 0)) : ℝ) : ℂ) •
                ((gammaMat 1 * gammaMat 2) *ᵥ Φ x)) := by
  rw [spinCovariantDerivative_apply, spinConnectionOneForm_apply]; congr 1
  simp only [Fin.sum_univ_four, ehConnectionForm_apply, ehCoframeForm_ehFrame]
  have h30 : gammaMat 3 * gammaMat 0 = -(gammaMat 0 * gammaMat 3) := gammaMat_anticomm (by decide)
  have h21 : gammaMat 2 * gammaMat 1 = -(gammaMat 1 * gammaMat 2) := gammaMat_anticomm (by decide)
  norm_num [h30, h21, Matrix.neg_mulVec]
  ext k; simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul]; ring

/-- Squared Hermitian norm `∑ i, ‖Φ i‖ ^ 2` of a 4-spinor. -/
def spinorNormSq (Φ : Fin 4 → ℂ) : ℝ := ∑ i : Fin 4, ‖Φ i‖ ^ 2

theorem spinorNormSq_def (Φ : Fin 4 → ℂ) : spinorNormSq Φ = ∑ i : Fin 4, ‖Φ i‖ ^ 2 := rfl

/-- Hermitian norm `√(∑ i, ‖Φ i‖ ^ 2)` of a 4-spinor. -/
def spinorNorm (Φ : Fin 4 → ℂ) : ℝ := Real.sqrt (spinorNormSq Φ)

theorem spinorNorm_def (Φ : Fin 4 → ℂ) : spinorNorm Φ = Real.sqrt (spinorNormSq Φ) := rfl

@[simp, grind =] theorem spinorNormSq_zero : spinorNormSq 0 = 0 := by simp [spinorNormSq_def]

/-- Nonnegativity of `spinorNormSq`. -/
theorem spinorNormSq_nonneg (Φ : Fin 4 → ℂ) : 0 ≤ spinorNormSq Φ :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp, grind =]
theorem spinorNormSq_eq_zero_iff (Φ : Fin 4 → ℂ) : spinorNormSq Φ = 0 ↔ Φ = 0 := by
  rw [spinorNormSq_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]; simp [funext_iff]

@[simp, grind =]
theorem spinorNormSq_smul (z : ℂ) (Φ : Fin 4 → ℂ) :
    spinorNormSq (z • Φ) = ‖z‖ ^ 2 * spinorNormSq Φ := by
  simp only [spinorNormSq_def, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

/-- Complex coercion of `spinorNormSq Φ` equals `star Φ ⬝ᵥ Φ`. -/
theorem coe_spinorNormSq_eq_dotProduct_star (Φ : Fin 4 → ℂ) :
    (spinorNormSq Φ : ℂ) = star Φ ⬝ᵥ Φ := by
  simp only [spinorNormSq_def, dotProduct, Pi.star_apply, Complex.star_def,
    Complex.conj_mul', Complex.ofReal_sum, Complex.ofReal_pow]

@[simp, grind =] theorem spinorNorm_zero : spinorNorm 0 = 0 := by simp [spinorNorm_def]

/-- Nonnegativity of `spinorNorm`. -/
theorem spinorNorm_nonneg (Φ : Fin 4 → ℂ) : 0 ≤ spinorNorm Φ := Real.sqrt_nonneg _

@[simp, grind =]
theorem spinorNorm_eq_zero_iff (Φ : Fin 4 → ℂ) : spinorNorm Φ = 0 ↔ Φ = 0 := by
  rw [spinorNorm_def, Real.sqrt_eq_zero (spinorNormSq_nonneg Φ), spinorNormSq_eq_zero_iff]

@[simp, grind =]
theorem spinorNorm_sq (Φ : Fin 4 → ℂ) : spinorNorm Φ ^ 2 = spinorNormSq Φ :=
  Real.sq_sqrt (spinorNormSq_nonneg Φ)

@[simp, grind =]
theorem spinorNorm_smul (z : ℂ) (Φ : Fin 4 → ℂ) : spinorNorm (z • Φ) = ‖z‖ * spinorNorm Φ := by
  rw [spinorNorm_def, spinorNormSq_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
    spinorNorm_def]

/-- If `∇ Φ = 0` at `x`, then `d(spinorNormSq ∘ Φ)_x = 0`. -/
theorem mvfderiv_spinorNormSq_eq_zero_of_spinCovariantDerivative_eq_zero
    {Φ : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos) → Fin 4 → ℂ}
    {x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)}
    (hΦ : MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℂ) Φ x)
    (hpar : spinCovariantDerivative hr₀ hf_smooth hf_pos Φ x = 0) :
    mvfderiv 𝓘(ℝ, Fin 4 → ℝ) (fun y ↦ spinorNormSq (Φ y)) x = 0 := by
  have hcomp : (fun y ↦ spinorNormSq (Φ y)) = Complex.reCLM ∘ (fun y ↦ star (Φ y) ⬝ᵥ Φ y) := by
    ext y; rw [Function.comp_apply, ← coe_spinorNormSq_eq_dotProduct_star, Complex.reCLM_apply,
      Complex.ofReal_re]
  have hdot : MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, ℂ) (fun y ↦ star (Φ y) ⬝ᵥ Φ y) x :=
    (hermitianDotBilin.mdifferentiableAt.comp x hΦ).clm_apply hΦ
  ext X
  rw [hcomp, Complex.reCLM.mvfderiv_comp_apply hdot X,
    mvfderiv_dotProduct_star_eq_spinCovariantDerivative hr₀ hf_smooth hf_pos hΦ hΦ X, hpar]
  simp

/-- Lift of spinor field `Φ` to `Fin 4 → ℝ`, extended by `0` outside `coordDomain r₀`. -/
def coordSpinor (Φ : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos) → Fin 4 → ℂ)
    (p : Fin 4 → ℝ) : Fin 4 → ℂ := by
  classical
  exact if hp : p ∈ coordDomain r₀ then
    Φ (TauCeti.WithMetric.toWithMetric (ehMetric hr₀ hf_smooth hf_pos) ⟨p, hp⟩) else 0

theorem coordSpinor_def (Φ : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos) → Fin 4 → ℂ)
    (p : Fin 4 → ℝ) :
    coordSpinor hr₀ hf_smooth hf_pos Φ p =
      have := Classical.propDecidable
      if hp : p ∈ coordDomain r₀ then
        Φ (TauCeti.WithMetric.toWithMetric (ehMetric hr₀ hf_smooth hf_pos) ⟨p, hp⟩) else 0 :=
  rfl

@[simp, grind =]
theorem coordSpinor_ehCoord (Φ : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos) → Fin 4 → ℂ)
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) :
    coordSpinor hr₀ hf_smooth hf_pos Φ (ehCoord hr₀ hf_smooth hf_pos x) = Φ x := by
  classical
  rw [coordSpinor_def]
  split_ifs with hp
  · rfl
  · exact absurd (ehCoord_mem_coordDomain hr₀ hf_smooth hf_pos x) hp

/-- Composition `coordSpinor Φ ∘ ehCoord` recovers `Φ`. -/
theorem coordSpinor_comp_ehCoord
    (Φ : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos) → Fin 4 → ℂ) :
    coordSpinor hr₀ hf_smooth hf_pos Φ ∘ ehCoord hr₀ hf_smooth hf_pos = Φ :=
  funext (coordSpinor_ehCoord hr₀ hf_smooth hf_pos Φ)

/-- If `Φ` is `MDifferentiableAt` at `x`, `coordSpinor Φ` is differentiable at `ehCoord x`. -/
theorem differentiableAt_coordSpinor
    {Φ : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos) → Fin 4 → ℂ}
    {x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)}
    (hΦ : MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℂ) Φ x) :
    DifferentiableAt ℝ (coordSpinor hr₀ hf_smooth hf_pos Φ) (ehCoord hr₀ hf_smooth hf_pos x) := by
  classical
  let p₀ := ehCoord hr₀ hf_smooth hf_pos x
  have hp₀ : p₀ ∈ coordDomain r₀ := ehCoord_mem_coordDomain hr₀ hf_smooth hf_pos x
  let lift : (Fin 4 → ℝ) → coordDomain r₀ := fun p ↦
    if hp : p ∈ coordDomain r₀ then ⟨p, hp⟩ else x.ofWithMetric
  have hval : (Subtype.val ∘ lift) =ᶠ[𝓝 p₀] id := by
    filter_upwards [(coordDomain r₀).isOpen.mem_nhds hp₀] with p hp
    rw [SetLike.mem_coe] at hp; simp only [Function.comp_apply, lift, id_eq]
    split_ifs; rfl
  have hcont_lift : ContMDiffAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) ∞ lift p₀ := by
    rw [← TauCeti.ContMDiffAt.subtypeVal_comp_iff (coordDomain r₀) lift p₀]
    exact contMDiffAt_id.congr_of_eventuallyEq hval
  have htoM := ((TauCeti.WithMetric.contMDiff_toWithMetric
    (g := ehMetric hr₀ hf_smooth hf_pos)).contMDiffAt.comp p₀ hcont_lift).mdifferentiableAt
    (by simp)
  have heq_x : (TauCeti.WithMetric.toWithMetric (ehMetric hr₀ hf_smooth hf_pos) ∘ lift) p₀ = x := by
    simp only [Function.comp_apply, lift]; split_ifs
    exact TauCeti.WithMetric.toWithMetric_ofWithMetric (ehMetric hr₀ hf_smooth hf_pos) x
  have hcomp : MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℂ)
      (Φ ∘ TauCeti.WithMetric.toWithMetric (ehMetric hr₀ hf_smooth hf_pos) ∘ lift) p₀ :=
    MDifferentiableAt.comp p₀ (heq_x ▸ hΦ) htoM
  rw [mdifferentiableAt_iff_differentiableAt] at hcomp
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [(coordDomain r₀).isOpen.mem_nhds hp₀] with p hp
  rw [SetLike.mem_coe] at hp; simp only [coordSpinor_def, Function.comp_apply, lift]
  split_ifs; rfl

/-- Reading `mvfderiv` of `Φ` via `fderiv` of `coordSpinor Φ`. -/
theorem mvfderiv_eq_fderiv_coordSpinor
    {Φ : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos) → Fin 4 → ℂ}
    {x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)}
    (hΦ : MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℂ) Φ x)
    (v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    mvfderiv 𝓘(ℝ, Fin 4 → ℝ) Φ x v =
      fderiv ℝ (coordSpinor hr₀ hf_smooth hf_pos Φ) (ehCoord hr₀ hf_smooth hf_pos x)
        (tangentSpaceCastModel 𝓘(ℝ, Fin 4 → ℝ) x v) := by
  have h := mvfderiv_comp_ehCoord hr₀ hf_smooth hf_pos
    (differentiableAt_coordSpinor hr₀ hf_smooth hf_pos hΦ) v
  rwa [coordSpinor_comp_ehCoord] at h

/-- Directional derivative of `Φ` along `ehFrame ... a x` expressed in coordinates via
`fderiv ℝ (coordSpinor Φ)`. -/
theorem mvfderiv_ehFrame_eq_fderiv
    {Φ : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos) → Fin 4 → ℂ}
    {x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)}
    (hΦ : MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℂ) Φ x) (a : Fin 4) :
    mvfderiv 𝓘(ℝ, Fin 4 → ℝ) Φ x (ehFrame hr₀ hf_smooth hf_pos a x) =
      fderiv ℝ (coordSpinor hr₀ hf_smooth hf_pos Φ) (ehCoord hr₀ hf_smooth hf_pos x)
        (frameVec f a (ehCoord hr₀ hf_smooth hf_pos x)) := by
  rw [mvfderiv_eq_fderiv_coordSpinor hr₀ hf_smooth hf_pos hΦ, ehFrame_apply]

private theorem vec4_eq_single (a b c d : ℝ) :
    ![a, b, c, d] =
      a • Pi.single 0 1 + b • Pi.single 1 1 + c • Pi.single 2 1 + d • Pi.single 3 1 := by
  ext i; fin_cases i <;> simp

/-- Directional derivative along `E₀ = f ∂_r`. -/
theorem mvfderiv_ehFrame_0 {Φ : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos) → Fin 4 → ℂ}
    {x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)}
    (hΦ : MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℂ) Φ x) :
    mvfderiv 𝓘(ℝ, Fin 4 → ℝ) Φ x (ehFrame hr₀ hf_smooth hf_pos 0 x) =
      f (ehCoord hr₀ hf_smooth hf_pos x 0) •
        fderiv ℝ (coordSpinor hr₀ hf_smooth hf_pos Φ) (ehCoord hr₀ hf_smooth hf_pos x)
          (Pi.single 0 1) := by
  rw [mvfderiv_ehFrame_eq_fderiv hr₀ hf_smooth hf_pos hΦ 0, frameVec_zero, vec4_eq_single]; simp

/-- Directional derivative along `E₁ = (2 / r) (sin ψ ∂_θ - (cos ψ / sin θ) ∂_φ +
(cos θ cos ψ / sin θ) ∂_ψ)`. -/
theorem mvfderiv_ehFrame_1 {Φ : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos) → Fin 4 → ℂ}
    {x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)}
    (hΦ : MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℂ) Φ x) :
    mvfderiv 𝓘(ℝ, Fin 4 → ℝ) Φ x (ehFrame hr₀ hf_smooth hf_pos 1 x) =
      let p := ehCoord hr₀ hf_smooth hf_pos x
      let D := fderiv ℝ (coordSpinor hr₀ hf_smooth hf_pos Φ) p
      (2 / p 0 * Real.sin (p 3)) • D (Pi.single 1 1) -
        (2 / p 0 * (Real.cos (p 3) / Real.sin (p 1))) • D (Pi.single 2 1) +
        (2 / p 0 * (Real.cos (p 1) * Real.cos (p 3) / Real.sin (p 1))) • D (Pi.single 3 1) := by
  rw [mvfderiv_ehFrame_eq_fderiv hr₀ hf_smooth hf_pos hΦ 1, frameVec_one, vec4_eq_single]
  simp [sub_eq_add_neg]

/-- Directional derivative along `E₂ = (2 / r) (-cos ψ ∂_θ - (sin ψ / sin θ) ∂_φ +
(cos θ sin ψ / sin θ) ∂_ψ)`. -/
theorem mvfderiv_ehFrame_2 {Φ : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos) → Fin 4 → ℂ}
    {x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)}
    (hΦ : MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℂ) Φ x) :
    mvfderiv 𝓘(ℝ, Fin 4 → ℝ) Φ x (ehFrame hr₀ hf_smooth hf_pos 2 x) =
      let p := ehCoord hr₀ hf_smooth hf_pos x
      let D := fderiv ℝ (coordSpinor hr₀ hf_smooth hf_pos Φ) p
      (-(2 / p 0 * Real.cos (p 3))) • D (Pi.single 1 1) -
        (2 / p 0 * (Real.sin (p 3) / Real.sin (p 1))) • D (Pi.single 2 1) +
        (2 / p 0 * (Real.cos (p 1) * Real.sin (p 3) / Real.sin (p 1))) • D (Pi.single 3 1) := by
  rw [mvfderiv_ehFrame_eq_fderiv hr₀ hf_smooth hf_pos hΦ 2, frameVec_two, vec4_eq_single]
  simp [sub_eq_add_neg]

/-- Directional derivative along `E₃ = (2 / (r f)) ∂_ψ`. -/
theorem mvfderiv_ehFrame_3 {Φ : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos) → Fin 4 → ℂ}
    {x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)}
    (hΦ : MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℂ) Φ x) :
    mvfderiv 𝓘(ℝ, Fin 4 → ℝ) Φ x (ehFrame hr₀ hf_smooth hf_pos 3 x) =
      (2 / (ehCoord hr₀ hf_smooth hf_pos x 0 * f (ehCoord hr₀ hf_smooth hf_pos x 0))) •
        fderiv ℝ (coordSpinor hr₀ hf_smooth hf_pos Φ) (ehCoord hr₀ hf_smooth hf_pos x)
          (Pi.single 3 1) := by
  rw [mvfderiv_ehFrame_eq_fderiv hr₀ hf_smooth hf_pos hΦ 3, frameVec_three, vec4_eq_single]; simp

/-- Component expansion of `∇_{E₀} Φ` along the radial frame vector `E₀`. -/
theorem spinCovariantDerivative_ehFrame_0_components
    (Φ : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos) → Fin 4 → ℂ)
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) :
    spinCovariantDerivative hr₀ hf_smooth hf_pos Φ x (ehFrame hr₀ hf_smooth hf_pos 0 x) =
      mvfderiv 𝓘(ℝ, Fin 4 → ℝ) Φ x (ehFrame hr₀ hf_smooth hf_pos 0 x) :=
  spinCovariantDerivative_ehFrame_0 hr₀ hf_smooth hf_pos Φ x

/-- Component expansion of `∇_{E₁} Φ` along the frame vector `E₁`. -/
theorem spinCovariantDerivative_ehFrame_1_components
    (Φ : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos) → Fin 4 → ℂ)
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) :
    spinCovariantDerivative hr₀ hf_smooth hf_pos Φ x (ehFrame hr₀ hf_smooth hf_pos 1 x) =
      mvfderiv 𝓘(ℝ, Fin 4 → ℝ) Φ x (ehFrame hr₀ hf_smooth hf_pos 1 x) +
        ((f (ehCoord hr₀ hf_smooth hf_pos x 0) / (2 * ehCoord hr₀ hf_smooth hf_pos x 0) : ℝ) : ℂ) •
          ![0, 0, -2 * Complex.I * Φ x 3, -2 * Complex.I * Φ x 2] := by
  rw [spinCovariantDerivative_ehFrame_1, gammaMat_0_mul_1_sub_2_mul_3_mulVec]

/-- Component expansion of `∇_{E₂} Φ` along the frame vector `E₂`. -/
theorem spinCovariantDerivative_ehFrame_2_components
    (Φ : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos) → Fin 4 → ℂ)
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) :
    spinCovariantDerivative hr₀ hf_smooth hf_pos Φ x (ehFrame hr₀ hf_smooth hf_pos 2 x) =
      mvfderiv 𝓘(ℝ, Fin 4 → ℝ) Φ x (ehFrame hr₀ hf_smooth hf_pos 2 x) +
        ((f (ehCoord hr₀ hf_smooth hf_pos x 0) / (2 * ehCoord hr₀ hf_smooth hf_pos x 0) : ℝ) : ℂ) •
          ![0, 0, 2 * Φ x 3, -2 * Φ x 2] := by
  rw [spinCovariantDerivative_ehFrame_2, gammaMat_0_mul_2_add_1_mul_3_mulVec]

/-- Component expansion of `∇_{E₃} Φ` for an arbitrary smooth positive radial profile `f`. -/
theorem spinCovariantDerivative_ehFrame_3_components
    (Φ : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos) → Fin 4 → ℂ)
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) :
    spinCovariantDerivative hr₀ hf_smooth hf_pos Φ x (ehFrame hr₀ hf_smooth hf_pos 3 x) =
      let r := ehCoord hr₀ hf_smooth hf_pos x 0
      let F₁ : ℂ := ((f r / r + deriv f r / 2 - 1 / (r * f r) : ℝ) : ℂ)
      let c₂ : ℂ := ((1 / (r * f r) + deriv f r / 2 : ℝ) : ℂ)
      mvfderiv 𝓘(ℝ, Fin 4 → ℝ) Φ x (ehFrame hr₀ hf_smooth hf_pos 3 x) +
        ![F₁ * Complex.I * Φ x 0, -F₁ * Complex.I * Φ x 1,
          -c₂ * Complex.I * Φ x 2, c₂ * Complex.I * Φ x 3] := by
  rw [spinCovariantDerivative_ehFrame_3]
  set r := ehCoord hr₀ hf_smooth hf_pos x 0
  have hsmul : (1 / 2 : ℂ) •
      (((f r / r + deriv f r : ℝ) : ℂ) • ((gammaMat 0 * gammaMat 3) *ᵥ Φ x) +
        ((f r / r - 2 / (r * f r) : ℝ) : ℂ) • ((gammaMat 1 * gammaMat 2) *ᵥ Φ x)) =
      ((((f r / r + deriv f r) / 2 : ℝ) : ℂ) • (gammaMat 0 * gammaMat 3) +
        (((f r / r - 2 / (r * f r)) / 2 : ℝ) : ℂ) • (gammaMat 1 * gammaMat 2)) *ᵥ Φ x := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, smul_add, smul_smul, smul_smul]
    push_cast; ring_nf
  rw [hsmul, bivector03_12_mulVec]
  congr 1; ext k; fin_cases k <;> (dsimp; push_cast; ring)

private theorem spinCovariantDerivative_ehProfile_ehFrame_3_components {B : ℝ} (hB : 0 < B)
    (Φ : TauCeti.WithMetric (ehMetric (ehThreshold_nonneg B) (contDiffOn_ehProfile hB)
      (fun _ hr ↦ ehProfile_pos hB hr)) → Fin 4 → ℂ)
    (x : TauCeti.WithMetric (ehMetric (ehThreshold_nonneg B) (contDiffOn_ehProfile hB)
      (fun _ hr ↦ ehProfile_pos hB hr))) :
    spinCovariantDerivative (ehThreshold_nonneg B) (contDiffOn_ehProfile hB)
        (fun _ hr ↦ ehProfile_pos hB hr) Φ x
        (ehFrame (ehThreshold_nonneg B) (contDiffOn_ehProfile hB)
          (fun _ hr ↦ ehProfile_pos hB hr) 3 x) =
      let r := ehCoord (ehThreshold_nonneg B) (contDiffOn_ehProfile hB)
        (fun _ hr ↦ ehProfile_pos hB hr) x 0
      mvfderiv 𝓘(ℝ, Fin 4 → ℝ) Φ x (ehFrame (ehThreshold_nonneg B) (contDiffOn_ehProfile hB)
            (fun _ hr ↦ ehProfile_pos hB hr) 3 x) +
        ((1 / (r * ehProfile B r) + deriv (ehProfile B) r / 2 : ℝ) : ℂ) •
          ![0, 0, -Complex.I * Φ x 2, Complex.I * Φ x 3] := by
  set r := ehCoord (ehThreshold_nonneg B) (contDiffOn_ehProfile hB)
    (fun _ hr ↦ ehProfile_pos hB hr) x 0
  have hsd := ehProfile_ode_selfDual hB
    ((mem_coordDomain_iff _ _).1 (ehCoord_mem_coordDomain _ _ _ x)).1
  rw [show (2 : ℝ) / (r * ehProfile B r) = 2 * (1 / (r * ehProfile B r)) by ring] at hsd
  have hF₁ : ehProfile B r / r + deriv (ehProfile B) r / 2 - 1 / (r * ehProfile B r) = 0 := by
    linarith
  rw [spinCovariantDerivative_ehFrame_3_components]; dsimp only
  change _ + ![((ehProfile B r / r + deriv (ehProfile B) r / 2 -
      1 / (r * ehProfile B r) : ℝ) : ℂ) * Complex.I * Φ x 0, _, _, _] = _
  rw [hF₁, Complex.ofReal_zero]; congr 1; ext k; fin_cases k <;> simp [r] <;> ring

/-- Component expansion of `∇_{E₃} Φ` on `eguchiHansonMetric hB`,
where `f / r + f' / 2 = 1 / (r f)`. -/
theorem spinCovariantDerivative_eguchiHanson_ehFrame_3_components {B : ℝ} (hB : 0 < B)
    (Φ : TauCeti.WithMetric (eguchiHansonMetric hB) → Fin 4 → ℂ)
    (x : TauCeti.WithMetric (eguchiHansonMetric hB)) :
    spinCovariantDerivative (ehThreshold_nonneg B) (contDiffOn_ehProfile hB)
        (fun _ hr ↦ ehProfile_pos hB hr) Φ x
        (ehFrame (ehThreshold_nonneg B) (contDiffOn_ehProfile hB)
          (fun _ hr ↦ ehProfile_pos hB hr) 3 x) =
      let r := ehCoord (ehThreshold_nonneg B) (contDiffOn_ehProfile hB)
        (fun _ hr ↦ ehProfile_pos hB hr) x 0
      mvfderiv 𝓘(ℝ, Fin 4 → ℝ) Φ x (ehFrame (ehThreshold_nonneg B) (contDiffOn_ehProfile hB)
            (fun _ hr ↦ ehProfile_pos hB hr) 3 x) +
        ((1 / (r * ehProfile B r) + deriv (ehProfile B) r / 2 : ℝ) : ℂ) •
          ![0, 0, -Complex.I * Φ x 2, Complex.I * Φ x 3] :=
  spinCovariantDerivative_ehProfile_ehFrame_3_components hB Φ x

end FrameAndComponentEquations

/-! ### 3. Parallel Spinors on the Eguchi--Hanson Metric -/

section ParallelSpinors

section GeneralProfile

variable {r₀ : ℝ} {f : ℝ → ℝ} (hr₀ : 0 ≤ r₀)
  (hf_smooth : ContDiffOn ℝ ∞ f (Set.Ioi r₀)) (hf_pos : ∀ r, r₀ < r → 0 < f r)

/-- A spinor field `Φ` is parallel if it is differentiable and `∇ Φ = 0` everywhere. -/
def IsParallelSpinor (Φ : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos) → Fin 4 → ℂ) : Prop :=
  MDifferentiable 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℂ) Φ ∧
    ∀ x, spinCovariantDerivative hr₀ hf_smooth hf_pos Φ x = 0

theorem isParallelSpinor_def
    (Φ : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos) → Fin 4 → ℂ) :
    IsParallelSpinor hr₀ hf_smooth hf_pos Φ ↔
      MDifferentiable 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℂ) Φ ∧
        ∀ x, spinCovariantDerivative hr₀ hf_smooth hf_pos Φ x = 0 := Iff.rfl

@[simp]
theorem isParallelSpinor_zero : IsParallelSpinor hr₀ hf_smooth hf_pos 0 :=
  ⟨mdifferentiable_const, fun x ↦ by
    simp [congrFun (spinCovariantDerivative hr₀ hf_smooth hf_pos).zero x]⟩

/-- Any parallel spinor field is `MDifferentiable`. -/
theorem IsParallelSpinor.mdifferentiable
    {r₀ : ℝ} {f : ℝ → ℝ} {hr₀ : 0 ≤ r₀}
    {hf_smooth : ContDiffOn ℝ ∞ f (Set.Ioi r₀)} {hf_pos : ∀ r, r₀ < r → 0 < f r}
    {Φ : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos) → Fin 4 → ℂ}
    (hΦ : IsParallelSpinor hr₀ hf_smooth hf_pos Φ) :
    MDifferentiable 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℂ) Φ := hΦ.1

/-- The spin covariant derivative vanishes everywhere on a parallel spinor field. -/
theorem IsParallelSpinor.covariantDerivative_eq_zero
    {r₀ : ℝ} {f : ℝ → ℝ} {hr₀ : 0 ≤ r₀}
    {hf_smooth : ContDiffOn ℝ ∞ f (Set.Ioi r₀)} {hf_pos : ∀ r, r₀ < r → 0 < f r}
    {Φ : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos) → Fin 4 → ℂ}
    (hΦ : IsParallelSpinor hr₀ hf_smooth hf_pos Φ)
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) :
    spinCovariantDerivative hr₀ hf_smooth hf_pos Φ x = 0 := hΦ.2 x

private theorem mdifferentiableAt_trivial_section
    {Φ : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos) → Fin 4 → ℂ}
    {x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)}
    (hΦ : MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℂ) Φ x) :
    MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) (𝓘(ℝ, Fin 4 → ℝ).prod 𝓘(ℝ, Fin 4 → ℂ))
      (fun y ↦ TotalSpace.mk' (Fin 4 → ℂ) (E := Bundle.Trivial _ (Fin 4 → ℂ)) y (Φ y)) x := by
  rw [mdifferentiableAt_section]
  simpa only [Trivial.fiberBundle_trivializationAt', Trivial.trivialization_apply] using hΦ

/-- The sum of two parallel spinor fields is parallel. -/
theorem IsParallelSpinor.add {r₀ : ℝ} {f : ℝ → ℝ} {hr₀ : 0 ≤ r₀}
    {hf_smooth : ContDiffOn ℝ ∞ f (Set.Ioi r₀)} {hf_pos : ∀ r, r₀ < r → 0 < f r}
    {Φ Ψ : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos) → Fin 4 → ℂ}
    (hΦ : IsParallelSpinor hr₀ hf_smooth hf_pos Φ)
    (hΨ : IsParallelSpinor hr₀ hf_smooth hf_pos Ψ) :
    IsParallelSpinor hr₀ hf_smooth hf_pos (Φ + Ψ) := by
  refine ⟨hΦ.1.add hΨ.1, fun x ↦ ?_⟩
  have hadd := (spinCovariantDerivative hr₀ hf_smooth hf_pos).isCovariantDerivativeOnUniv.add
    (mdifferentiableAt_trivial_section hr₀ hf_smooth hf_pos (hΦ.1 x))
    (mdifferentiableAt_trivial_section hr₀ hf_smooth hf_pos (hΨ.1 x)) (Set.mem_univ x)
  change spinCovariantDerivative hr₀ hf_smooth hf_pos (Φ + Ψ) x = _ at hadd
  rw [hadd, hΦ.2 x, hΨ.2 x, add_zero]

/-- Any constant complex scalar multiple of a parallel spinor field is parallel. -/
theorem IsParallelSpinor.smul {r₀ : ℝ} {f : ℝ → ℝ} {hr₀ : 0 ≤ r₀}
    {hf_smooth : ContDiffOn ℝ ∞ f (Set.Ioi r₀)} {hf_pos : ∀ r, r₀ < r → 0 < f r} (z : ℂ)
    {Φ : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos) → Fin 4 → ℂ}
    (hΦ : IsParallelSpinor hr₀ hf_smooth hf_pos Φ) :
    IsParallelSpinor hr₀ hf_smooth hf_pos (z • Φ) := by
  refine ⟨fun x ↦ (complexSMulBilin z).mdifferentiableAt.comp x (hΦ.1 x), fun x ↦ ?_⟩
  rw [spinCovariantDerivative_smul_complex hr₀ hf_smooth hf_pos z (hΦ.1 x), hΦ.2 x, smul_zero]

/-- A smooth spinor section is parallel iff its spin covariant derivative vanishes pointwise. -/
@[simp, grind =] theorem isParallelSpinor_section_iff
    (Φ : Cₛ^∞⟮𝓘(ℝ, Fin 4 → ℝ); (Fin 4 → ℂ),
      Bundle.Trivial (TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) (Fin 4 → ℂ)⟯) :
    IsParallelSpinor hr₀ hf_smooth hf_pos Φ ↔
      ∀ x, spinCovariantDerivative hr₀ hf_smooth hf_pos Φ x = 0 := by
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun x ↦ ?_, h⟩⟩
  have hm := Φ.mdifferentiableAt (x := x); rw [mdifferentiableAt_section] at hm
  simpa only [Trivial.fiberBundle_trivializationAt', Trivial.trivialization_apply] using hm

/-- The `ℂ`-submodule of smooth parallel spinor sections for any positive profile `f`. -/
def parallelSpinorSectionSubmodule :
    Submodule ℂ Cₛ^∞⟮𝓘(ℝ, Fin 4 → ℝ); (Fin 4 → ℂ),
      Bundle.Trivial (TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) (Fin 4 → ℂ)⟯ where
  carrier := {Φ | ∀ x, spinCovariantDerivative hr₀ hf_smooth hf_pos Φ x = 0}
  zero_mem' x := by
    change spinCovariantDerivative hr₀ hf_smooth hf_pos
      (0 : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos) → Fin 4 → ℂ) x = 0
    exact (isParallelSpinor_zero hr₀ hf_smooth hf_pos).2 x
  add_mem' {Φ Ψ} hΦ hΨ := (((isParallelSpinor_section_iff _ _ _ Φ).mpr hΦ).add
    ((isParallelSpinor_section_iff _ _ _ Ψ).mpr hΨ)).2
  smul_mem' z {Φ} hΦ := (((isParallelSpinor_section_iff _ _ _ Φ).mpr hΦ).smul z).2

@[simp, grind =] theorem mem_parallelSpinorSectionSubmodule_iff
    (Φ : Cₛ^∞⟮𝓘(ℝ, Fin 4 → ℝ); (Fin 4 → ℂ),
      Bundle.Trivial (TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) (Fin 4 → ℂ)⟯) :
    Φ ∈ parallelSpinorSectionSubmodule hr₀ hf_smooth hf_pos ↔
      ∀ x, spinCovariantDerivative hr₀ hf_smooth hf_pos Φ x = 0 := Iff.rfl

/-- The `ℂ`-submodule of `MDifferentiable` parallel spinors in `M → Fin 4 → ℂ`. -/
def parallelSpinorDiffSubmodule :
    Submodule ℂ (TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos) → Fin 4 → ℂ) where
  carrier := {Φ | IsParallelSpinor hr₀ hf_smooth hf_pos Φ}
  zero_mem' := isParallelSpinor_zero hr₀ hf_smooth hf_pos
  add_mem' hΦ hΨ := hΦ.add hΨ
  smul_mem' z _ hΦ := hΦ.smul z

@[simp, grind =] theorem mem_parallelSpinorDiffSubmodule_iff
    (Φ : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos) → Fin 4 → ℂ) :
    Φ ∈ parallelSpinorDiffSubmodule hr₀ hf_smooth hf_pos ↔
      IsParallelSpinor hr₀ hf_smooth hf_pos Φ := Iff.rfl

private theorem convex_coordDomain (r₀ : ℝ) : Convex ℝ (coordDomain r₀ : Set (Fin 4 → ℝ)) := by
  intro p hp q hq a b ha hb hab
  rw [SetLike.mem_coe, mem_coordDomain_iff] at hp hq ⊢
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hgt : ∀ {x y c : ℝ}, c < x → c < y → c < a * x + b * y := fun {x y c} hx hy ↦ by
    have hc : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
    by_cases ha0 : a = 0
    · subst ha0; simp only [zero_mul, zero_add] at hab ⊢; rw [hab, one_mul]; exact hy
    · nlinarith [mul_lt_mul_of_pos_left hx (lt_of_le_of_ne ha (Ne.symm ha0)),
        mul_le_mul_of_nonneg_left hy.le hb, hc]
  exact ⟨hgt hp.1 hq.1, hgt hp.2.1 hq.2.1,
    by linarith [hgt (neg_lt_neg hp.2.2) (neg_lt_neg hq.2.2)]⟩

/-- `TauCeti.WithMetric (ehMetric ...)` is preconnected since `coordDomain r₀` is convex. -/
instance instPreconnectedSpaceWithMetricEH :
    PreconnectedSpace (TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) := by
  have _ : PreconnectedSpace (coordDomain r₀) :=
    Subtype.preconnectedSpace (convex_coordDomain r₀).isPreconnected
  refine ⟨?_⟩
  have heq : (Set.univ : Set (TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos))) =
      TauCeti.WithMetric.toWithMetric (ehMetric hr₀ hf_smooth hf_pos) '' Set.univ := by
    ext x; simp only [Set.mem_univ, Set.mem_image, true_and, true_iff]
    exact ⟨x.ofWithMetric, TauCeti.WithMetric.toWithMetric_ofWithMetric _ x⟩
  rw [heq]
  exact isPreconnected_univ.image _ TauCeti.WithMetric.continuous_toWithMetric.continuousOn

private theorem fderiv_coordSpinor_single_zero_eq_zero
    {Φ : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos) → Fin 4 → ℂ}
    (hΦ : IsParallelSpinor hr₀ hf_smooth hf_pos Φ) {p : Fin 4 → ℝ} (hp : p ∈ coordDomain r₀) :
    fderiv ℝ (coordSpinor hr₀ hf_smooth hf_pos Φ) p (Pi.single 0 1) = 0 := by
  let x := TauCeti.WithMetric.toWithMetric (ehMetric hr₀ hf_smooth hf_pos) ⟨p, hp⟩
  have h0 : spinCovariantDerivative hr₀ hf_smooth hf_pos Φ x
      (ehFrame hr₀ hf_smooth hf_pos 0 x) = 0 := by rw [hΦ.2 x]; rfl
  rw [spinCovariantDerivative_ehFrame_0, mvfderiv_ehFrame_0 hr₀ hf_smooth hf_pos (hΦ.1 x),
    ehCoord_toWithMetric] at h0
  exact (smul_eq_zero.1 h0).resolve_left (hf_pos (p 0) ((mem_coordDomain_iff r₀ p).1 hp).1).ne'

private theorem coordSpinor_eq_of_radial
    {Φ : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos) → Fin 4 → ℂ}
    (hΦ : IsParallelSpinor hr₀ hf_smooth hf_pos Φ)
    {p q : Fin 4 → ℝ} (hp : p ∈ coordDomain r₀) (hq : q ∈ coordDomain r₀)
    (h1 : p 1 = q 1) (h2 : p 2 = q 2) (h3 : p 3 = q 3) :
    coordSpinor hr₀ hf_smooth hf_pos Φ q = coordSpinor hr₀ hf_smooth hf_pos Φ p := by
  let v : Fin 4 → ℝ := q - p
  have hv_single : v = (q 0 - p 0) • Pi.single 0 1 := by ext i; fin_cases i <;> simp [v, h1, h2, h3]
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, p + t • v ∈ coordDomain r₀ := fun t ht ↦ by
    rw [show p + t • v = (1 - t) • p + t • q by simp only [v, smul_sub, sub_smul, one_smul]; abel]
    exact convex_coordDomain r₀ hp hq (sub_nonneg.2 ht.2) ht.1 (by ring)
  have hdiff : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (coordSpinor hr₀ hf_smooth hf_pos Φ) (p + t • v) := fun t ht ↦ by
    let y := TauCeti.WithMetric.toWithMetric (ehMetric hr₀ hf_smooth hf_pos) ⟨p + t • v, hmem t ht⟩
    have hy := (ehCoord_toWithMetric hr₀ hf_smooth hf_pos ⟨p + t • v, hmem t ht⟩).symm
    have hd := differentiableAt_coordSpinor hr₀ hf_smooth hf_pos (hΦ.1 y); rwa [← hy] at hd
  have hkill : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      fderiv ℝ (coordSpinor hr₀ hf_smooth hf_pos Φ) (p + t • v) v = 0 := fun t ht ↦ by
    nth_rw 2 [hv_single]
    rw [map_smul, fderiv_coordSpinor_single_zero_eq_zero hr₀ hf_smooth hf_pos hΦ (hmem t ht),
      smul_zero]
  simpa [v] using TauCeti.apply_add_eq_of_fderiv_apply_eq_zero hdiff hkill

private theorem fderiv_coordSpinor_eq_of_radial
    {Φ : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos) → Fin 4 → ℂ}
    (hΦ : IsParallelSpinor hr₀ hf_smooth hf_pos Φ)
    {p q : Fin 4 → ℝ} (hp : p ∈ coordDomain r₀) (hq : q ∈ coordDomain r₀)
    (h1 : p 1 = q 1) (h2 : p 2 = q 2) (h3 : p 3 = q 3) :
    fderiv ℝ (coordSpinor hr₀ hf_smooth hf_pos Φ) p =
      fderiv ℝ (coordSpinor hr₀ hf_smooth hf_pos Φ) q := by
  let T : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun y ↦ y + (q 0 - p 0) • Pi.single 0 1
  have hTp : T p = q := by ext i; fin_cases i <;> simp [T, h1, h2, h3]
  have hTderiv : HasFDerivAt T (ContinuousLinearMap.id ℝ (Fin 4 → ℝ)) p := by
    simpa [T] using (hasFDerivAt_id (𝕜 := ℝ) p).add_const ((q 0 - p 0) • Pi.single 0 1)
  have hUopen : IsOpen ((coordDomain r₀ : Set (Fin 4 → ℝ)) ∩
      T ⁻¹' (coordDomain r₀ : Set (Fin 4 → ℝ))) :=
    (coordDomain r₀).isOpen.inter
      ((coordDomain r₀).isOpen.preimage (continuous_id.add continuous_const))
  have hev : (coordSpinor hr₀ hf_smooth hf_pos Φ ∘ T) =ᶠ[𝓝 p]
      coordSpinor hr₀ hf_smooth hf_pos Φ := by
    filter_upwards [hUopen.mem_nhds ⟨hp, by simpa [hTp] using hq⟩] with y hy
    exact coordSpinor_eq_of_radial hr₀ hf_smooth hf_pos hΦ hy.1 hy.2
      (by simp [T]) (by simp [T]) (by simp [T])
  have hqdiff : DifferentiableAt ℝ (coordSpinor hr₀ hf_smooth hf_pos Φ) (T p) := by
    let yq := TauCeti.WithMetric.toWithMetric (ehMetric hr₀ hf_smooth hf_pos) ⟨q, hq⟩
    have hyq := (ehCoord_toWithMetric hr₀ hf_smooth hf_pos ⟨q, hq⟩).symm
    have hd := differentiableAt_coordSpinor hr₀ hf_smooth hf_pos (hΦ.1 yq)
    rw [hTp]; rwa [← hyq] at hd
  simpa [hTp] using ((hqdiff.hasFDerivAt.comp p hTderiv).congr_of_eventuallyEq hev.symm).fderiv

private theorem radial_shift_data
    {Φ : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos) → Fin 4 → ℂ}
    (hΦ : IsParallelSpinor hr₀ hf_smooth hf_pos Φ)
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) {r₁ : ℝ} (hr₁ : r₀ < r₁) :
    ∃ x₁ : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos),
      ehCoord hr₀ hf_smooth hf_pos x₁ =
        ![r₁, ehCoord hr₀ hf_smooth hf_pos x 1, ehCoord hr₀ hf_smooth hf_pos x 2,
          ehCoord hr₀ hf_smooth hf_pos x 3] ∧ Φ x₁ = Φ x ∧
      fderiv ℝ (coordSpinor hr₀ hf_smooth hf_pos Φ) (ehCoord hr₀ hf_smooth hf_pos x₁) =
        fderiv ℝ (coordSpinor hr₀ hf_smooth hf_pos Φ) (ehCoord hr₀ hf_smooth hf_pos x) := by
  let p := ehCoord hr₀ hf_smooth hf_pos x
  have hp := ehCoord_mem_coordDomain hr₀ hf_smooth hf_pos x
  have hp_mem := (mem_coordDomain_iff r₀ p).1 hp
  let p₁ : Fin 4 → ℝ := ![r₁, p 1, p 2, p 3]
  have hp₁ : p₁ ∈ coordDomain r₀ := (mem_coordDomain_iff r₀ p₁).2 ⟨hr₁, hp_mem.2.1, hp_mem.2.2⟩
  let x₁ := TauCeti.WithMetric.toWithMetric (ehMetric hr₀ hf_smooth hf_pos) ⟨p₁, hp₁⟩
  have hx₁ : ehCoord hr₀ hf_smooth hf_pos x₁ = p₁ := ehCoord_toWithMetric _ _ _ _
  refine ⟨x₁, hx₁, ?_, ?_⟩
  · rw [← coordSpinor_ehCoord hr₀ hf_smooth hf_pos Φ x₁,
      ← coordSpinor_ehCoord hr₀ hf_smooth hf_pos Φ x, hx₁]
    exact coordSpinor_eq_of_radial hr₀ hf_smooth hf_pos hΦ hp hp₁ rfl rfl rfl
  · rw [hx₁]; exact fderiv_coordSpinor_eq_of_radial hr₀ hf_smooth hf_pos hΦ hp₁ hp rfl rfl rfl

private theorem frameVec_one_scaled_eq (r₁ r₂ : ℝ) (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0)
    (p₁ p₂ : Fin 4 → ℝ) (hp₁0 : p₁ 0 = r₁) (hp₂0 : p₂ 0 = r₂)
    (h1 : p₁ 1 = p₂ 1) (h3 : p₁ 3 = p₂ 3) :
    (r₁ / 2 : ℝ) • frameVec f 1 p₁ = (r₂ / 2 : ℝ) • frameVec f 1 p₂ := by
  ext i; fin_cases i
  · simp
  · simp [hp₁0, hp₂0, h3]; field_simp [hr₁, hr₂]
  · simp [hp₁0, hp₂0, h1, h3]; field_simp [hr₁, hr₂]
  · simp [hp₁0, hp₂0, h1, h3]; field_simp [hr₁, hr₂]

private theorem isParallelSpinor_components_two_three_eq_zero_of_ne
    {Φ : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos) → Fin 4 → ℂ}
    (hΦ : IsParallelSpinor hr₀ hf_smooth hf_pos Φ)
    (hne : ∃ r₁ ∈ Set.Ioi r₀, ∃ r₂ ∈ Set.Ioi r₀, f r₁ ≠ f r₂)
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) : Φ x 2 = 0 ∧ Φ x 3 = 0 := by
  obtain ⟨r₁, hr₁, r₂, hr₂, hfne⟩ := hne
  have hr₁_pos := hr₀.trans_lt hr₁; have hr₂_pos := hr₀.trans_lt hr₂
  obtain ⟨x₁, hx₁_c, hΦ₁, hd₁⟩ := radial_shift_data hr₀ hf_smooth hf_pos hΦ x hr₁
  obtain ⟨x₂, hx₂_c, hΦ₂, hd₂⟩ := radial_shift_data hr₀ hf_smooth hf_pos hΦ x hr₂
  have hm_eq : (r₁ / 2 : ℝ) • mvfderiv 𝓘(ℝ, Fin 4 → ℝ) Φ x₁ (ehFrame hr₀ hf_smooth hf_pos 1 x₁) =
      (r₂ / 2 : ℝ) • mvfderiv 𝓘(ℝ, Fin 4 → ℝ) Φ x₂ (ehFrame hr₀ hf_smooth hf_pos 1 x₂) := by
    rw [mvfderiv_ehFrame_eq_fderiv hr₀ hf_smooth hf_pos (hΦ.1 x₁),
      mvfderiv_ehFrame_eq_fderiv hr₀ hf_smooth hf_pos (hΦ.1 x₂), hd₁, hd₂, ← map_smul, ← map_smul]
    exact congrArg _ (frameVec_one_scaled_eq r₁ r₂ hr₁_pos.ne' hr₂_pos.ne' _ _
      (by simp [hx₁_c]) (by simp [hx₂_c]) (by simp [hx₁_c, hx₂_c]) (by simp [hx₁_c, hx₂_c]))
  have heq (y : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) (s : ℝ) :
      s • spinCovariantDerivative hr₀ hf_smooth hf_pos Φ y
        (ehFrame hr₀ hf_smooth hf_pos 1 y) = 0 := by rw [hΦ.2 y]; simp
  have heq₁ := heq x₁ (r₁ / 2); have heq₂ := heq x₂ (r₂ / 2)
  rw [spinCovariantDerivative_ehFrame_1_components, hx₁_c, hΦ₁, smul_add] at heq₁
  rw [spinCovariantDerivative_ehFrame_1_components, hx₂_c, hΦ₂, smul_add] at heq₂
  have hsub := congrArg₂ (· - ·) heq₁ heq₂
  rw [sub_zero, ← hm_eq, add_sub_add_left_eq_sub] at hsub
  let c : ℂ := ((r₁ / 2 : ℝ) : ℂ) * ((f r₁ / (2 * r₁) : ℝ) : ℂ) * (-2 * Complex.I) -
    ((r₂ / 2 : ℝ) : ℂ) * ((f r₂ / (2 * r₂) : ℝ) : ℂ) * (-2 * Complex.I)
  have hscalar : c ≠ 0 := by
    rw [show c = (-(Complex.I / 2)) * ((f r₁ - f r₂ : ℝ) : ℂ) by
      dsimp [c]; push_cast; field_simp [hr₁_pos.ne', hr₂_pos.ne']; ring]
    exact mul_ne_zero (neg_ne_zero.2 (div_ne_zero Complex.I_ne_zero two_ne_zero))
      (Complex.ofReal_ne_zero.2 (sub_ne_zero.2 hfne))
  have h2 := congrFun hsub 2; have h3 := congrFun hsub 3
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, Matrix.cons_val_zero,
    Complex.real_smul, smul_eq_mul] at h2 h3
  dsimp at h2 h3
  have hc2 : c * Φ x 2 = 0 := by dsimp [c]; linear_combination h3
  have hc3 : c * Φ x 3 = 0 := by dsimp [c]; linear_combination h2
  exact ⟨(mul_eq_zero.1 hc2).resolve_left hscalar, (mul_eq_zero.1 hc3).resolve_left hscalar⟩

end GeneralProfile

section EguchiHansonParallel

private theorem exists_ehProfile_ne {B : ℝ} (hB : 0 < B) :
    ∃ r₁ ∈ Set.Ioi (ehThreshold B), ∃ r₂ ∈ Set.Ioi (ehThreshold B),
      ehProfile B r₁ ≠ ehProfile B r₂ := by
  let r₀ := ehThreshold B
  have hr₀ := ehThreshold_pos hB
  have hr₁ : r₀ < r₀ + 1 := by linarith
  have hr₂ : r₀ < r₀ + 2 := by linarith
  have hlt : ehProfile B (r₀ + 1) < ehProfile B (r₀ + 2) := by
    rw [ehProfile_def, ehProfile_def, Real.sqrt_lt_sqrt_iff (by
      have := ehProfile_sq hB hr₁; linarith [sq_nonneg (ehProfile B (r₀ + 1))])]
    have hpow : (r₀ + 1) ^ 4 < (r₀ + 2) ^ 4 :=
      pow_lt_pow_left₀ (by linarith) (hr₀.trans hr₁).le (by norm_num)
    linarith [div_lt_div_of_pos_left hB (pow_pos (hr₀.trans hr₁) 4) hpow]
  exact ⟨r₀ + 1, hr₁, r₀ + 2, hr₂, hlt.ne⟩

private theorem angular_derivs_eq_zero {D1 D2 D3 : Fin 4 → ℂ} {r θ ψ : ℝ}
    (hr : 0 < r) (hsin : Real.sin θ ≠ 0) (hD3 : D3 = 0)
    (hE1 : (2 / r * Real.sin ψ) • D1 - (2 / r * (Real.cos ψ / Real.sin θ)) • D2 +
      (2 / r * (Real.cos θ * Real.cos ψ / Real.sin θ)) • D3 = 0)
    (hE2 : (-(2 / r * Real.cos ψ)) • D1 - (2 / r * (Real.sin ψ / Real.sin θ)) • D2 +
      (2 / r * (Real.cos θ * Real.sin ψ / Real.sin θ)) • D3 = 0) :
    D1 = 0 ∧ D2 = 0 := by
  rw [hD3, smul_zero, add_zero] at hE1 hE2
  have h1' : Real.sin ψ • D1 - (Real.cos ψ / Real.sin θ) • D2 = 0 := by
    have hs := congrArg ((r / 2 : ℝ) • ·) hE1
    rwa [smul_zero, smul_sub, smul_smul, smul_smul,
      show r / 2 * (2 / r * Real.sin ψ) = Real.sin ψ by field_simp [hr.ne'],
      show r / 2 * (2 / r * (Real.cos ψ / Real.sin θ)) =
        Real.cos ψ / Real.sin θ by field_simp [hr.ne']] at hs
  have h2' : (-Real.cos ψ) • D1 - (Real.sin ψ / Real.sin θ) • D2 = 0 := by
    have hs := congrArg ((r / 2 : ℝ) • ·) hE2
    rwa [smul_zero, smul_sub, smul_smul, smul_smul,
      show r / 2 * -(2 / r * Real.cos ψ) = -Real.cos ψ by field_simp [hr.ne'],
      show r / 2 * (2 / r * (Real.sin ψ / Real.sin θ)) =
        Real.sin ψ / Real.sin θ by field_simp [hr.ne']] at hs
  have hsc := Real.sin_sq_add_cos_sq ψ
  have hD1 : D1 = 0 := by
    have hcomb := congrArg₂ (· - ·)
      (congrArg (Real.sin ψ • ·) h1') (congrArg (Real.cos ψ • ·) h2')
    rw [smul_zero, smul_zero, sub_zero] at hcomb
    ext k; have hk := congrFun hcomb k
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, Complex.real_smul,
      Complex.ofReal_neg, Complex.ofReal_div] at hk
    have hcalc : D1 k * ((Real.sin ψ ^ 2 + Real.cos ψ ^ 2 : ℝ) : ℂ) = 0 := by
      simp only [Complex.ofReal_add, Complex.ofReal_pow]
      field_simp [Complex.ofReal_ne_zero.2 hsin] at hk ⊢; linear_combination hk
    simpa [hsc] using hcalc
  have hD2 : D2 = 0 := by
    rw [hD1, smul_zero, zero_sub, neg_eq_zero] at h1' h2'
    have hcomb := congrArg₂ (· + ·)
      (congrArg (Real.cos ψ • ·) h1') (congrArg (Real.sin ψ • ·) h2')
    rw [smul_zero, smul_zero, add_zero] at hcomb
    ext k; have hk := congrFun hcomb k
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Complex.real_smul] at hk
    have hcalc : (D2 k / (Real.sin θ : ℂ)) * ((Real.sin ψ ^ 2 + Real.cos ψ ^ 2 : ℝ) : ℂ) = 0 := by
      simp only [Complex.ofReal_add, Complex.ofReal_pow]
      rw [show ((Real.cos ψ / Real.sin θ : ℝ) : ℂ) = (Real.cos ψ : ℂ) / (Real.sin θ : ℂ) by simp,
        show ((Real.sin ψ / Real.sin θ : ℝ) : ℂ) = (Real.sin ψ : ℂ) / (Real.sin θ : ℂ) by simp]
        at hk
      field_simp [Complex.ofReal_ne_zero.2 hsin] at hk ⊢; linear_combination hk
    rw [hsc, Complex.ofReal_one, mul_one] at hcalc
    exact (div_eq_zero_iff.1 hcalc).resolve_right (Complex.ofReal_ne_zero.2 hsin)
  exact ⟨hD1, hD2⟩

private theorem isParallelSpinor_ehProfile_iff {B : ℝ} (hB : 0 < B)
    (Φ : TauCeti.WithMetric (ehMetric (ehThreshold_nonneg B) (contDiffOn_ehProfile hB)
      (fun _ hr ↦ ehProfile_pos hB hr)) → Fin 4 → ℂ) :
    IsParallelSpinor (ehThreshold_nonneg B) (contDiffOn_ehProfile hB)
        (fun _ hr ↦ ehProfile_pos hB hr) Φ ↔
      ∃ c₁ c₂ : ℂ, ∀ x, Φ x = ![c₁, c₂, 0, 0] := by
  constructor
  · intro hΦ
    have h23 : ∀ x, Φ x 2 = 0 ∧ Φ x 3 = 0 := fun x ↦
      isParallelSpinor_components_two_three_eq_zero_of_ne (ehThreshold_nonneg B)
        (contDiffOn_ehProfile hB) (fun _ hr ↦ ehProfile_pos hB hr) hΦ (exists_ehProfile_ne hB) x
    have hfderiv_zero : ∀ x, fderiv ℝ (coordSpinor (ehThreshold_nonneg B) (contDiffOn_ehProfile hB)
        (fun _ hr ↦ ehProfile_pos hB hr) Φ)
        (ehCoord (ehThreshold_nonneg B) (contDiffOn_ehProfile hB)
          (fun _ hr ↦ ehProfile_pos hB hr) x) = 0 := fun x ↦ by
      let p := ehCoord (ehThreshold_nonneg B) (contDiffOn_ehProfile hB)
        (fun _ hr ↦ ehProfile_pos hB hr) x
      have hp := ehCoord_mem_coordDomain (ehThreshold_nonneg B) (contDiffOn_ehProfile hB)
        (fun _ hr ↦ ehProfile_pos hB hr) x
      have hr_pos := coordDomain_r_pos (ehThreshold_nonneg B) hp
      have hsin_ne := coordDomain_sin_theta_ne_zero hp
      have hf_pos' := ehProfile_pos hB ((mem_coordDomain_iff _ p).1 hp).1
      let D := fderiv ℝ (coordSpinor (ehThreshold_nonneg B) (contDiffOn_ehProfile hB)
        (fun _ hr ↦ ehProfile_pos hB hr) Φ) p
      have hD0 := fderiv_coordSpinor_single_zero_eq_zero (ehThreshold_nonneg B)
        (contDiffOn_ehProfile hB) (fun _ hr ↦ ehProfile_pos hB hr) hΦ hp
      have hpar (a : Fin 4) : spinCovariantDerivative (ehThreshold_nonneg B)
          (contDiffOn_ehProfile hB) (fun _ hr ↦ ehProfile_pos hB hr) Φ x
          (ehFrame (ehThreshold_nonneg B) (contDiffOn_ehProfile hB)
            (fun _ hr ↦ ehProfile_pos hB hr) a x) = 0 := by rw [hΦ.2 x]; rfl
      have h0v (c a b : ℂ) (ha : a = 0) (hb : b = 0) : c • ![0, 0, a, b] = 0 := by
        subst ha hb; ext i; fin_cases i <;> simp
      have hD3 : D (Pi.single 3 1) = 0 := by
        have h3 := hpar 3
        rw [spinCovariantDerivative_ehProfile_ehFrame_3_components hB Φ x] at h3
        dsimp only at h3
        rw [h0v _ _ _ (by rw [(h23 x).1, mul_zero]) (by rw [(h23 x).2, mul_zero]), add_zero,
          mvfderiv_ehFrame_3 _ _ _ (hΦ.1 x)] at h3
        exact (smul_eq_zero.1 h3).resolve_left
          (div_ne_zero two_ne_zero (mul_ne_zero hr_pos.ne' hf_pos'.ne'))
      have hE1 : mvfderiv 𝓘(ℝ, Fin 4 → ℝ) Φ x (ehFrame (ehThreshold_nonneg B)
          (contDiffOn_ehProfile hB) (fun _ hr ↦ ehProfile_pos hB hr) 1 x) = 0 := by
        have h1 := hpar 1
        rw [spinCovariantDerivative_ehFrame_1_components,
          h0v _ _ _ (by rw [(h23 x).2, mul_zero]) (by rw [(h23 x).1, mul_zero]), add_zero] at h1
        exact h1
      have hE2 : mvfderiv 𝓘(ℝ, Fin 4 → ℝ) Φ x (ehFrame (ehThreshold_nonneg B)
          (contDiffOn_ehProfile hB) (fun _ hr ↦ ehProfile_pos hB hr) 2 x) = 0 := by
        have h2 := hpar 2
        rw [spinCovariantDerivative_ehFrame_2_components,
          h0v _ _ _ (by rw [(h23 x).2, mul_zero]) (by rw [(h23 x).1, mul_zero]), add_zero] at h2
        exact h2
      rw [mvfderiv_ehFrame_1 _ _ _ (hΦ.1 x)] at hE1; rw [mvfderiv_ehFrame_2 _ _ _ (hΦ.1 x)] at hE2
      obtain ⟨hD1, hD2⟩ := angular_derivs_eq_zero hr_pos hsin_ne hD3 hE1 hE2
      ext v k
      have hv : v = ∑ i : Fin 4, v i • Pi.single i 1 := by
        ext j; fin_cases j <;> simp [Fin.sum_univ_four]
      rw [hv, map_sum]; dsimp only [D, p] at hD3
      simp only [map_smul, Fin.sum_univ_four, hD0, hD1, hD2, hD3, smul_zero, add_zero]; rfl
    have hmfderiv_zero : ∀ x, mfderiv 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℂ) Φ x = 0 := fun x ↦ by
      rw [← TauCeti.mvfderiv_eq_zero_iff]; ext v k
      rw [mvfderiv_eq_fderiv_coordSpinor _ _ _ (hΦ.1 x), hfderiv_zero x]; rfl
    obtain ⟨p₀⟩ := nonempty_coordDomain (ehThreshold B)
    let x₀ := TauCeti.WithMetric.toWithMetric (ehMetric (ehThreshold_nonneg B)
      (contDiffOn_ehProfile hB) (fun _ hr ↦ ehProfile_pos hB hr)) p₀
    refine ⟨Φ x₀ 0, Φ x₀ 1, fun x ↦ ?_⟩
    rw [(hΦ.1).apply_eq_of_mfderiv_eq_zero hmfderiv_zero x x₀]
    ext i; fin_cases i <;> simp [(h23 x₀).1, (h23 x₀).2]
  · rintro ⟨c₁, c₂, hΦ⟩
    have hconst : Φ = fun _ ↦ ![c₁, c₂, 0, 0] := funext hΦ; subst hconst
    refine ⟨mdifferentiable_const, fun x ↦ ContinuousLinearMap.ext fun X ↦ ?_⟩
    rw [eq_sum_ehCoframeForm_smul_ehFrame (ehThreshold_nonneg B) (contDiffOn_ehProfile hB)
      (fun _ hr ↦ ehProfile_pos hB hr) x X, Fin.sum_univ_four]
    have hmv (b : Fin 4) : mvfderiv 𝓘(ℝ, Fin 4 → ℝ) (fun _ : TauCeti.WithMetric (ehMetric
        (ehThreshold_nonneg B) (contDiffOn_ehProfile hB) (fun _ hr ↦ ehProfile_pos hB hr)) ↦
          ![c₁, c₂, (0 : ℂ), 0]) x (ehFrame (ehThreshold_nonneg B) (contDiffOn_ehProfile hB)
            (fun _ hr ↦ ehProfile_pos hB hr) b x) = 0 := by rw [mvfderiv_const]; rfl
    simp only [Fin.isValue, map_add, map_smul, spinCovariantDerivative_ehFrame_0_components,
      spinCovariantDerivative_ehFrame_1_components, spinCovariantDerivative_ehFrame_2_components,
      spinCovariantDerivative_ehProfile_ehFrame_3_components hB, hmv]
    simp

/-- On `eguchiHansonMetric hB`, `Φ` is parallel iff `Φ` is globally constant `![c₁, c₂, 0, 0]`. -/
theorem isParallelSpinor_eguchiHanson_iff {B : ℝ} (hB : 0 < B)
    (Φ : TauCeti.WithMetric (eguchiHansonMetric hB) → Fin 4 → ℂ) :
    IsParallelSpinor (ehThreshold_nonneg B) (contDiffOn_ehProfile hB)
        (fun _ hr ↦ ehProfile_pos hB hr) Φ ↔
      ∃ c₁ c₂ : ℂ, ∀ x, Φ x = ![c₁, c₂, 0, 0] :=
  isParallelSpinor_ehProfile_iff hB Φ

/-- Canonical witness point on `TauCeti.WithMetric (eguchiHansonMetric hB)`. -/
def eguchiHansonWitness {B : ℝ} (hB : 0 < B) : TauCeti.WithMetric (eguchiHansonMetric hB) :=
  TauCeti.WithMetric.toWithMetric (eguchiHansonMetric hB)
    ⟨![ehThreshold B + 1, Real.pi / 2, 0, 0], by simp [Real.pi_pos]⟩

/-- Constant spinor section `x ↦ ![c₁, c₂, 0, 0]` on `eguchiHansonMetric hB`. -/
def constSpinorSection {B : ℝ} (hB : 0 < B) (c₁ c₂ : ℂ) :
    Cₛ^∞⟮𝓘(ℝ, Fin 4 → ℝ); (Fin 4 → ℂ),
      Bundle.Trivial (TauCeti.WithMetric (eguchiHansonMetric hB)) (Fin 4 → ℂ)⟯ where
  toFun := fun _ ↦ ![c₁, c₂, 0, 0]
  contMDiff_toFun := fun x ↦ by
    rw [contMDiffAt_section_iff]
    simpa only [Trivial.fiberBundle_trivializationAt', Trivial.trivialization_apply] using
      contMDiffAt_const

@[simp, grind =] theorem constSpinorSection_apply {B : ℝ} (hB : 0 < B) (c₁ c₂ : ℂ)
    (x : TauCeti.WithMetric (eguchiHansonMetric hB)) :
    constSpinorSection hB c₁ c₂ x = ![c₁, c₂, 0, 0] := rfl

/-- The `ℂ`-submodule of smooth parallel spinor sections on `eguchiHansonMetric hB`. -/
def parallelSpinorSubmodule {B : ℝ} (hB : 0 < B) :
    Submodule ℂ Cₛ^∞⟮𝓘(ℝ, Fin 4 → ℝ); (Fin 4 → ℂ),
      Bundle.Trivial (TauCeti.WithMetric (eguchiHansonMetric hB)) (Fin 4 → ℂ)⟯ where
  carrier := {Φ | ∀ x, spinCovariantDerivative (ehThreshold_nonneg B) (contDiffOn_ehProfile hB)
    (fun _ hr ↦ ehProfile_pos hB hr) Φ x = 0}
  zero_mem' x := by
    change spinCovariantDerivative (ehThreshold_nonneg B) (contDiffOn_ehProfile hB)
      (fun _ hr ↦ ehProfile_pos hB hr) 0 x = 0
    exact (isParallelSpinor_zero _ _ _).2 x
  add_mem' {Φ Ψ} hΦ hΨ := (((isParallelSpinor_section_iff _ _ _ Φ).mpr hΦ).add
    ((isParallelSpinor_section_iff _ _ _ Ψ).mpr hΨ)).2
  smul_mem' z {Φ} hΦ := (((isParallelSpinor_section_iff _ _ _ Φ).mpr hΦ).smul z).2

@[simp, grind =] theorem mem_parallelSpinorSubmodule_iff {B : ℝ} (hB : 0 < B)
    (Φ : Cₛ^∞⟮𝓘(ℝ, Fin 4 → ℝ); (Fin 4 → ℂ),
      Bundle.Trivial (TauCeti.WithMetric (eguchiHansonMetric hB)) (Fin 4 → ℂ)⟯) :
    Φ ∈ parallelSpinorSubmodule hB ↔
      ∀ x, spinCovariantDerivative (ehThreshold_nonneg B) (contDiffOn_ehProfile hB)
        (fun _ hr ↦ ehProfile_pos hB hr) Φ x = 0 := Iff.rfl

/-- Every constant spinor section `![c₁, c₂, 0, 0]` lies in `parallelSpinorSubmodule hB`. -/
theorem constSpinorSection_mem_parallelSpinorSubmodule {B : ℝ} (hB : 0 < B) (c₁ c₂ : ℂ) :
    constSpinorSection hB c₁ c₂ ∈ parallelSpinorSubmodule hB :=
  (mem_parallelSpinorSubmodule_iff hB _).2
    ((isParallelSpinor_eguchiHanson_iff hB (constSpinorSection hB c₁ c₂)).2
      ⟨c₁, c₂, fun _ ↦ rfl⟩).2

/-- `ℂ`-linear equivalence between `parallelSpinorSubmodule hB` and `Fin 2 → ℂ`. -/
def parallelSpinorLinearEquiv {B : ℝ} (hB : 0 < B) :
    parallelSpinorSubmodule hB ≃ₗ[ℂ] (Fin 2 → ℂ) where
  toFun Φ := ![Φ.1 (eguchiHansonWitness hB) 0, Φ.1 (eguchiHansonWitness hB) 1]
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
  invFun c := ⟨constSpinorSection hB (c 0) (c 1),
    constSpinorSection_mem_parallelSpinorSubmodule hB (c 0) (c 1)⟩
  left_inv Φ := by
    obtain ⟨c₁, c₂, hc⟩ := (isParallelSpinor_eguchiHanson_iff hB Φ.1).1
      ((isParallelSpinor_section_iff _ _ _ Φ.1).2 ((mem_parallelSpinorSubmodule_iff hB _).1 Φ.2))
    ext x i; change (![Φ.1 (eguchiHansonWitness hB) 0, Φ.1 (eguchiHansonWitness hB) 1, 0, 0] :
      Fin 4 → ℂ) i = Φ.1 x i
    rw [hc (eguchiHansonWitness hB), hc x]; fin_cases i <;> simp
  right_inv c := by ext i; fin_cases i <;> rfl

@[simp, grind =] theorem parallelSpinorLinearEquiv_apply {B : ℝ} (hB : 0 < B)
    (Φ : parallelSpinorSubmodule hB) (i : Fin 2) :
    parallelSpinorLinearEquiv hB Φ i =
      (![Φ.1 (eguchiHansonWitness hB) 0, Φ.1 (eguchiHansonWitness hB) 1] : Fin 2 → ℂ) i := rfl

@[simp, grind =] theorem parallelSpinorLinearEquiv_symm_apply {B : ℝ} (hB : 0 < B)
    (c : Fin 2 → ℂ) (x : TauCeti.WithMetric (eguchiHansonMetric hB)) :
    ((parallelSpinorLinearEquiv hB).symm c).1 x = ![c 0, c 1, 0, 0] := rfl

/-- The complex dimension of smooth parallel spinors on `eguchiHansonMetric hB` is `2`. -/
theorem finrank_parallelSpinorSubmodule {B : ℝ} (hB : 0 < B) :
    Module.finrank ℂ (parallelSpinorSubmodule hB) = 2 := by
  rw [(parallelSpinorLinearEquiv hB).finrank_eq, Module.finrank_fin_fun]

/-- `ℂ`-linear equivalence between `MDifferentiable` parallel spinors and `Fin 2 → ℂ`. -/
def parallelSpinorDiffLinearEquiv {B : ℝ} (hB : 0 < B) :
    parallelSpinorDiffSubmodule (ehThreshold_nonneg B) (contDiffOn_ehProfile hB)
      (fun _ hr ↦ ehProfile_pos hB hr) ≃ₗ[ℂ] (Fin 2 → ℂ) where
  toFun Φ := ![Φ.1 (eguchiHansonWitness hB) 0, Φ.1 (eguchiHansonWitness hB) 1]
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
  invFun c := ⟨fun _ ↦ ![c 0, c 1, 0, 0], (mem_parallelSpinorDiffSubmodule_iff _ _ _ _).2
    ((isParallelSpinor_eguchiHanson_iff hB _).2 ⟨c 0, c 1, fun _ ↦ rfl⟩)⟩
  left_inv Φ := by
    obtain ⟨c₁, c₂, hc⟩ := (isParallelSpinor_eguchiHanson_iff hB Φ.1).1
      ((mem_parallelSpinorDiffSubmodule_iff _ _ _ _).1 Φ.2)
    ext x i; change (![Φ.1 (eguchiHansonWitness hB) 0, Φ.1 (eguchiHansonWitness hB) 1, 0, 0] :
      Fin 4 → ℂ) i = Φ.1 x i
    rw [hc (eguchiHansonWitness hB), hc x]; fin_cases i <;> simp
  right_inv c := by ext i; fin_cases i <;> rfl

/-- The complex dimension of `MDifferentiable` parallel spinors on Eguchi--Hanson is `2`. -/
theorem parallelSpinorDiffSubmodule_finrank {B : ℝ} (hB : 0 < B) :
    Module.finrank ℂ (parallelSpinorDiffSubmodule (ehThreshold_nonneg B)
      (contDiffOn_ehProfile hB) (fun _ hr ↦ ehProfile_pos hB hr)) = 2 := by
  rw [(parallelSpinorDiffLinearEquiv hB).finrank_eq, Module.finrank_fin_fun]

end EguchiHansonParallel

end ParallelSpinors

/-! ### 4. Nonexistence of Nontrivial Parallel Spinors on LeBrun--Zhang Metrics -/

section LeBrunZhangNonexistence

/-- Radial identity `r * f(r) * F₁(r) = -A / r²` for the LeBrun--Zhang profile. -/
theorem lebrunZhang_spin_coeff_eq {d : ℕ} {B : ℝ} (hd : 2 < d) (hB : 0 < B) {r : ℝ}
    (hr : lebrunZhangThreshold d B < r) :
    r * lebrunZhangProfile d B r *
        (lebrunZhangProfile d B r / r + deriv (lebrunZhangProfile d B) r / 2 -
          1 / (r * lebrunZhangProfile d B r)) =
      -lebrunZhangParamA d B / r ^ 2 := by
  have hd1 : 1 < d := lt_trans one_lt_two hd
  have hr_pos : 0 < r := (lebrunZhangThreshold_pos hd1 hB).trans hr
  have hf_pos : 0 < lebrunZhangProfile d B r := lebrunZhangProfile_pos hd1 hB hr
  rw [deriv_lebrunZhangProfile hd1 hB hr]
  have h1 : r * lebrunZhangProfile d B r * (lebrunZhangProfile d B r / r +
      (2 * lebrunZhangParamA d B * r ^ 2 + 2 * B) / (r ^ 5 * lebrunZhangProfile d B r) / 2 -
      1 / (r * lebrunZhangProfile d B r)) =
      lebrunZhangProfile d B r ^ 2 + (lebrunZhangParamA d B * r ^ 2 + B) / r ^ 4 - 1 := by
    field_simp [hr_pos.ne', hf_pos.ne']
  rw [h1, lebrunZhangProfile_sq hd1 hB hr]; field_simp [hr_pos.ne']; ring

private theorem exists_lebrunZhangProfile_ne {d : ℕ} {B : ℝ} (hd : 2 < d) (hB : 0 < B) :
    ∃ r₁ ∈ Set.Ioi (lebrunZhangThreshold d B), ∃ r₂ ∈ Set.Ioi (lebrunZhangThreshold d B),
      lebrunZhangProfile d B r₁ ≠ lebrunZhangProfile d B r₂ := by
  have hd1 : 1 < d := lt_trans one_lt_two hd
  let r₀ := lebrunZhangThreshold d B
  have hr₀ := lebrunZhangThreshold_pos hd1 hB
  have hr1 : r₀ < r₀ + 1 := by linarith
  have hr2 : r₀ < r₀ + 2 := by linarith
  have hr3 : r₀ < r₀ + 3 := by linarith
  by_cases h12 : lebrunZhangProfile d B (r₀ + 1) = lebrunZhangProfile d B (r₀ + 2)
  · refine ⟨r₀ + 1, hr1, r₀ + 3, hr3, fun h13 ↦ ?_⟩
    have hsq (s : ℝ) (hs : r₀ < s) (hfeq : lebrunZhangProfile d B (r₀ + 1) =
        lebrunZhangProfile d B s) (hneq : r₀ + 1 ≠ s) :
        2 * lebrunZhangParamA d B + B * (1 / (r₀ + 1) ^ 2 + 1 / s ^ 2) = 0 := by
      have hs0 := hr₀.trans hs; have h10 := hr₀.trans hr1
      have hd := congrArg (· ^ 2) hfeq
      rw [lebrunZhangProfile_sq hd1 hB hr1, lebrunZhangProfile_sq hd1 hB hs] at hd
      have hd' : (2 * lebrunZhangParamA d B / s ^ 2 + B / s ^ 4) -
          (2 * lebrunZhangParamA d B / (r₀ + 1) ^ 2 + B / (r₀ + 1) ^ 4) = 0 := by linarith
      have hmul : (s - (r₀ + 1)) * (s + (r₀ + 1)) *
          (2 * lebrunZhangParamA d B * (r₀ + 1) ^ 2 * s ^ 2 + B * (s ^ 2 + (r₀ + 1) ^ 2)) = 0 := by
        have hmul0 := congrArg (· * ((r₀ + 1) ^ 4 * s ^ 4)) hd'
        field_simp [h10.ne', hs0.ne'] at hmul0; linear_combination -hmul0
      rcases mul_eq_zero.1 hmul with hm | hm
      · rcases mul_eq_zero.1 hm with hs1 | hs2
        · exact absurd (sub_eq_zero.1 hs1).symm hneq
        · linarith
      · have hdiv := congrArg (· / ((r₀ + 1) ^ 2 * s ^ 2)) hm
        field_simp [h10.ne', hs0.ne'] at hdiv ⊢; linarith
    have hA2 := hsq (r₀ + 2) hr2 h12 (by linarith); have hA3 := hsq (r₀ + 3) hr3 h13 (by linarith)
    have h23 : B * (1 / (r₀ + 2) ^ 2 - 1 / (r₀ + 3) ^ 2) = 0 := by linarith
    have hlt := one_div_lt_one_div_of_lt (pow_pos (by linarith : 0 < r₀ + 2) 2)
      (sq_lt_sq' (by linarith) (by linarith : r₀ + 2 < r₀ + 3))
    rcases mul_eq_zero.1 h23 with hB0 | h0 <;> linarith
  · exact ⟨r₀ + 1, hr1, r₀ + 2, hr2, h12⟩

private theorem lebrunZhang_e3_radial_eq {d : ℕ} {B : ℝ} (hd : 2 < d) (hB : 0 < B)
    {Φ : TauCeti.WithMetric (ehMetric (lebrunZhangThreshold_nonneg d B)
      (contDiffOn_lebrunZhangProfile (lt_trans one_lt_two hd) hB)
      (fun _ hr ↦ lebrunZhangProfile_pos (lt_trans one_lt_two hd) hB hr)) → Fin 4 → ℂ}
    (hΦ : IsParallelSpinor (lebrunZhangThreshold_nonneg d B)
      (contDiffOn_lebrunZhangProfile (lt_trans one_lt_two hd) hB)
      (fun _ hr ↦ lebrunZhangProfile_pos (lt_trans one_lt_two hd) hB hr) Φ)
    (x : TauCeti.WithMetric (ehMetric (lebrunZhangThreshold_nonneg d B)
      (contDiffOn_lebrunZhangProfile (lt_trans one_lt_two hd) hB)
      (fun _ hr ↦ lebrunZhangProfile_pos (lt_trans one_lt_two hd) hB hr)))
    {r : ℝ} (hr : lebrunZhangThreshold d B < r) :
    let f := lebrunZhangProfile d B
    let F₁ : ℂ := ((f r / r + deriv f r / 2 - 1 / (r * f r) : ℝ) : ℂ)
    let c₂ : ℂ := ((1 / (r * f r) + deriv f r / 2 : ℝ) : ℂ)
    fderiv ℝ (coordSpinor (lebrunZhangThreshold_nonneg d B)
        (contDiffOn_lebrunZhangProfile (lt_trans one_lt_two hd) hB)
        (fun _ hr ↦ lebrunZhangProfile_pos (lt_trans one_lt_two hd) hB hr) Φ)
        (ehCoord (lebrunZhangThreshold_nonneg d B)
          (contDiffOn_lebrunZhangProfile (lt_trans one_lt_two hd) hB)
          (fun _ hr ↦ lebrunZhangProfile_pos (lt_trans one_lt_two hd) hB hr) x) (Pi.single 3 1) +
      ((r * f r / 2 : ℝ) : ℂ) • ![F₁ * Complex.I * Φ x 0, -F₁ * Complex.I * Φ x 1,
        -c₂ * Complex.I * Φ x 2, c₂ * Complex.I * Φ x 3] = 0 := by
  have hd1 : 1 < d := lt_trans one_lt_two hd
  have hr_pos := (lebrunZhangThreshold_pos hd1 hB).trans hr
  have hf_pos := lebrunZhangProfile_pos hd1 hB hr
  obtain ⟨y, hy_c, hΦy, hdy⟩ := radial_shift_data (lebrunZhangThreshold_nonneg d B)
    (contDiffOn_lebrunZhangProfile hd1 hB) (fun _ hr ↦ lebrunZhangProfile_pos hd1 hB hr) hΦ x hr
  have hE3 : (r * lebrunZhangProfile d B r / 2 : ℝ) • spinCovariantDerivative
      (lebrunZhangThreshold_nonneg d B) (contDiffOn_lebrunZhangProfile hd1 hB)
      (fun _ hr ↦ lebrunZhangProfile_pos hd1 hB hr) Φ y
      (ehFrame (lebrunZhangThreshold_nonneg d B) (contDiffOn_lebrunZhangProfile hd1 hB)
        (fun _ hr ↦ lebrunZhangProfile_pos hd1 hB hr) 3 y) = 0 := by rw [hΦ.2 y]; simp
  rw [spinCovariantDerivative_ehFrame_3_components, mvfderiv_ehFrame_3 _ _ _ (hΦ.1 y),
    hdy, hy_c, hΦy, smul_add, smul_smul] at hE3
  have hc : r * lebrunZhangProfile d B r / 2 * (2 / (r * lebrunZhangProfile d B r)) = 1 := by
    field_simp [hr_pos.ne', hf_pos.ne']
  simp only [Matrix.cons_val_zero] at hE3
  rw [hc, one_smul] at hE3; simpa [Complex.real_smul] using hE3

private theorem parallelSpinor_eq_zero_of_eh_lebrunZhang {d : ℕ} {B : ℝ} (hd : 2 < d) (hB : 0 < B)
    {Φ : TauCeti.WithMetric (ehMetric (lebrunZhangThreshold_nonneg d B)
      (contDiffOn_lebrunZhangProfile (lt_trans one_lt_two hd) hB)
      (fun _ hr ↦ lebrunZhangProfile_pos (lt_trans one_lt_two hd) hB hr)) → Fin 4 → ℂ}
    (hΦ : IsParallelSpinor (lebrunZhangThreshold_nonneg d B)
      (contDiffOn_lebrunZhangProfile (lt_trans one_lt_two hd) hB)
      (fun _ hr ↦ lebrunZhangProfile_pos (lt_trans one_lt_two hd) hB hr) Φ) :
    ∀ x, Φ x = 0 := by
  have hd1 : 1 < d := lt_trans one_lt_two hd
  have h23 : ∀ x, Φ x 2 = 0 ∧ Φ x 3 = 0 := fun x ↦
    isParallelSpinor_components_two_three_eq_zero_of_ne (lebrunZhangThreshold_nonneg d B)
      (contDiffOn_lebrunZhangProfile hd1 hB) (fun _ hr ↦ lebrunZhangProfile_pos hd1 hB hr) hΦ
      (exists_lebrunZhangProfile_ne hd hB) x
  let r₀ := lebrunZhangThreshold d B
  have hr₀_pos := lebrunZhangThreshold_pos hd1 hB
  have hr₁ : r₀ < r₀ + 1 := by linarith
  have hr₂ : r₀ < r₀ + 2 := by linarith
  intro x
  have hsub := congrArg₂ (· - ·)
    (lebrunZhang_e3_radial_eq hd hB hΦ x hr₁) (lebrunZhang_e3_radial_eq hd hB hΦ x hr₂)
  rw [sub_zero, add_sub_add_left_eq_sub] at hsub
  have hk (r : ℝ) (hr : r₀ < r) : ((r * lebrunZhangProfile d B r : ℝ) : ℂ) *
      ((lebrunZhangProfile d B r / r + deriv (lebrunZhangProfile d B) r / 2 -
        1 / (r * lebrunZhangProfile d B r) : ℝ) : ℂ) =
      ((-lebrunZhangParamA d B / r ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast lebrunZhang_spin_coeff_eq hd hB hr
  have hk1 := hk (r₀ + 1) hr₁; have hk2 := hk (r₀ + 2) hr₂
  have hcoeff_ne :
      (-lebrunZhangParamA d B / (r₀ + 1) ^ 2 - (-lebrunZhangParamA d B / (r₀ + 2) ^ 2)) ≠ 0 := by
    have hr12 : (r₀ + 1) ^ 2 < (r₀ + 2) ^ 2 := sq_lt_sq' (by linarith) (by linarith)
    linarith [div_lt_div_of_pos_left (neg_pos.2 (lebrunZhangParamA_neg hd hB))
      (pow_pos (hr₀_pos.trans hr₁) 2) hr12]
  have hfac_ne : ((((-lebrunZhangParamA d B / (r₀ + 1) ^ 2 -
      (-lebrunZhangParamA d B / (r₀ + 2) ^ 2)) / 2 : ℝ) : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 (div_ne_zero hcoeff_ne two_ne_zero)) Complex.I_ne_zero
  have hterm (r : ℝ) (hr : r₀ < r) (z : ℂ) :
      ((r * lebrunZhangProfile d B r / 2 : ℝ) : ℂ) *
        (((lebrunZhangProfile d B r / r + deriv (lebrunZhangProfile d B) r / 2 -
          1 / (r * lebrunZhangProfile d B r) : ℝ) : ℂ) * z) =
      ((-lebrunZhangParamA d B / r ^ 2 / 2 : ℝ) : ℂ) * z := by
    rw [← mul_assoc]
    have hre : ((r * lebrunZhangProfile d B r / 2 : ℝ) : ℂ) *
        ((lebrunZhangProfile d B r / r + deriv (lebrunZhangProfile d B) r / 2 -
          1 / (r * lebrunZhangProfile d B r) : ℝ) : ℂ) =
        ((-lebrunZhangParamA d B / r ^ 2 / 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]; congr 1
      rw [div_mul_eq_mul_div, lebrunZhang_spin_coeff_eq hd hB hr]
    rw [hre]
  have h0_comp := congrFun hsub 0; have h1_comp := congrFun hsub 1
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    smul_eq_mul, mul_assoc, neg_mul, mul_neg] at h0_comp h1_comp
  rw [hterm (r₀ + 1) hr₁, hterm (r₀ + 2) hr₂] at h0_comp h1_comp
  have hΦ0 : Φ x 0 = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left hfac_ne
    push_cast at h0_comp ⊢; linear_combination h0_comp
  have hΦ1 : Φ x 1 = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left hfac_ne
    push_cast at h1_comp ⊢; linear_combination -h1_comp
  ext i; fin_cases i <;> simp [hΦ0, hΦ1, (h23 x).1, (h23 x).2]

/-- On LeBrun--Zhang metrics (`d > 2`, `B > 0`), every parallel spinor vanishes identically. -/
theorem parallelSpinor_eq_zero_of_lebrunZhang {d : ℕ} {B : ℝ} (hd : 2 < d) (hB : 0 < B)
    {Φ : TauCeti.WithMetric (lebrunZhangMetric hd hB) → Fin 4 → ℂ}
    (hΦ : IsParallelSpinor (lebrunZhangThreshold_nonneg d B)
      (contDiffOn_lebrunZhangProfile (lt_trans one_lt_two hd) hB)
      (fun _ hr ↦ lebrunZhangProfile_pos (lt_trans one_lt_two hd) hB hr) Φ) :
    ∀ x, Φ x = 0 := parallelSpinor_eq_zero_of_eh_lebrunZhang hd hB hΦ

/-- On LeBrun--Zhang metrics (`d > 2`, `B > 0`), smooth parallel spinors form `⊥`. -/
theorem parallelSpinorSubmodule_lebrunZhang_eq_bot {d : ℕ} {B : ℝ} (hd : 2 < d) (hB : 0 < B) :
    parallelSpinorSectionSubmodule (lebrunZhangThreshold_nonneg d B)
      (contDiffOn_lebrunZhangProfile (lt_trans one_lt_two hd) hB)
      (fun _ hr ↦ lebrunZhangProfile_pos (lt_trans one_lt_two hd) hB hr) = ⊥ := by
  rw [eq_bot_iff]; intro Φ hΦ; rw [Submodule.mem_bot]; ext x i
  exact congrFun (parallelSpinor_eq_zero_of_eh_lebrunZhang hd hB
    ((isParallelSpinor_section_iff _ _ _ Φ).2 ((mem_parallelSpinorSectionSubmodule_iff _ _ _ _).1
      hΦ)) x) i

/-- On LeBrun--Zhang metrics (`d > 2`, `B > 0`), `MDifferentiable` parallel spinors form `⊥`. -/
theorem parallelSpinorDiffSubmodule_lebrunZhang_eq_bot {d : ℕ} {B : ℝ} (hd : 2 < d) (hB : 0 < B) :
    parallelSpinorDiffSubmodule (lebrunZhangThreshold_nonneg d B)
      (contDiffOn_lebrunZhangProfile (lt_trans one_lt_two hd) hB)
      (fun _ hr ↦ lebrunZhangProfile_pos (lt_trans one_lt_two hd) hB hr) = ⊥ := by
  rw [eq_bot_iff]; intro Φ hΦ; rw [Submodule.mem_bot]; ext x i
  exact congrFun (parallelSpinor_eq_zero_of_eh_lebrunZhang hd hB
    ((mem_parallelSpinorDiffSubmodule_iff _ _ _ _).1 hΦ) x) i

end LeBrunZhangNonexistence
end
end Papers.arxiv_2305_18344
