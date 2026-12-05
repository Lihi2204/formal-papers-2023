module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Frachon, Erik Nilsson, Sara Zahedi,
   "Divergence-free cut finite element methods for Stokes flow", arXiv:2304.14230 (v1),
   https://arxiv.org/abs/2304.14230, DOI: https://doi.org/10.1007/s10543-024-01040-x. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_14230.Methods

/-!
# Lowest-Order Discretizations, Pressure-Robustness Invariance, and 3D Alternative BCs

This module formalizes Remark 3 (`NumericalMethods.tex:317-319`), the pressure-robustness
invariance principle (`Section 7.2`, `NumericalExample.tex:341-358`, `\label{eq:presrob}`), and the
three-dimensional alternative vorticity-velocity boundary conditions (`Section 7.4`,
`NumericalExample.tex:657-661`) of `arXiv:2304.14230v1` under standard Lean axioms:

1. **Lowest-order discretizations (`Remark 3`, `NumericalMethods.tex:317-319`)**:
   `IsMethodNCLowestOrder`, `IsMethodC1LowestOrder`, `IsMethodC1LowestOrder_repaired` (replacing
   `\mathcal{B}` by `\mathcal{B}_0`), with `methodNCLowestOrder_discreteDiv_eq_zero`,
   `methodC1LowestOrder_discreteDiv_eq_zero`, and `methodC1LowestOrderRepaired_discreteDiv_eq_zero`
   showing that pointwise incompressibility `\mathrm{div}\,\mathbf{u}_h = 0` is preserved.
2. **Pressure-robustness invariance (`Section 7.2`, `\label{eq:presrob}`)**:
   `strongStokes_pressure_shift`, `coriolisForce2D`, `curlVec2D_coriolisForce2D`, and
   `methodNC_pressure_robust_of_strongNormalBC`.
3. **3D alternative boundary conditions (`Section 7.4`, `NumericalExample.tex:657-661`)**:
   `IsStrongVorticityStokes3DAltBC0` (`\mathbf{n}\times\boldsymbol{\omega}=\boldsymbol{\omega}_0`,
   `\mathbf{u}\cdot\mathbf{n}=u_0`), `IsStrongVorticityStokes3DAltBC1`
   (`\mathbf{n}\times\mathbf{u}=\mathbf{u}_0`, `p=p_0`), and `strongStokes3D_to_altBC0`,
   `strongStokes3D_to_altBC1`.
-/

public section

namespace Papers.arxiv_2304_14230

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

/-! ### 1. Remark 3: Lowest-Order Discretizations Replacing `\mathcal{B}` by `\mathcal{B}_0` -/

/-- Lowest-order variant of **Method NC** (`Remark 3`, `NumericalMethods.tex:317-319`):
replaces `\mathcal{B}(\mathbf{v}_h, p_h)` in the momentum equation by
`\mathcal{B}_0(\mathbf{v}_h, p_h)` to increase symmetry and sparsity. -/
def IsMethodNCLowestOrder (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h mu lambdaU lambdaT tauA tauB : ℝ) (f g : Vec2 → Vec2)
    {k : ℕ} {fam : HDivFamily}
    (u : VelocitySpace M k fam) (p : ZeroMeanPressureSpace M (pressureDegree fam k)) : Prop :=
  (∀ v : ZeroFluxVelocitySpace hB k fam,
    calA M hB h mu lambdaU lambdaT tauA u v.1 - calB0 M h tauB v.1 p.1 =
      rhsF M hB h mu lambdaU f g v.1) ∧
  (∀ q : BrokenPolySpace M (pressureDegree fam k),
    calB0 M h tauB u q = 0)

lemma isMethodNCLowestOrder_iff {M : CutMesh2D} {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal} {h mu lambdaU lambdaT tauA tauB : ℝ}
    {f g : Vec2 → Vec2} {k : ℕ} {fam : HDivFamily} {u : VelocitySpace M k fam}
    {p : ZeroMeanPressureSpace M (pressureDegree fam k)} :
    IsMethodNCLowestOrder M hB h mu lambdaU lambdaT tauA tauB f g u p ↔
      (∀ v : ZeroFluxVelocitySpace hB k fam,
        calA M hB h mu lambdaU lambdaT tauA u v.1 - calB0 M h tauB v.1 p.1 =
          rhsF M hB h mu lambdaU f g v.1) ∧
      (∀ q : BrokenPolySpace M (pressureDegree fam k),
        calB0 M h tauB u q = 0) := Iff.rfl

/-- Corollary of Theorem 1 for the lowest-order Method NC variant (`Remark 3`):
replacing `\mathcal{B}` by `\mathcal{B}_0` preserves `\mathrm{div}\,\mathbf{u}_h = 0`. -/
theorem methodNCLowestOrder_discreteDiv_eq_zero {M : CutMesh2D} (part : MacroElementPartition2D M)
    {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {h mu lambdaU lambdaT tauA tauB : ℝ} (hh : 0 < h) (htau : 0 < tauB)
    {f g : Vec2 → Vec2} {k : ℕ} {fam : HDivFamily}
    {u : VelocitySpace M k fam} {p : ZeroMeanPressureSpace M (pressureDegree fam k)}
    (hsol : IsMethodNCLowestOrder M hB h mu lambdaU lambdaT tauA tauB f g u p) :
    ∀ T ∈ M.activeElems, (discreteDiv u).1 T = 0 :=
  thm_divfree part hh htau hsol.2

/-- Lowest-order variant of **Method C1** (`Remark 3`, `NumericalMethods.tex:317-319`, literal `+`
sign): replaces `\mathcal{B}(\mathbf{v}_h, p_h)` in the momentum equation by
`\mathcal{B}_0(\mathbf{v}_h, p_h)`. -/
def IsMethodC1LowestOrder (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h mu lambdaUn tauM tauC tauA tauB : ℝ) (f g : Vec2 → Vec2)
    {k : ℕ} (w : VorticitySpace M k) (u : VelocitySpace M k .RT)
    (p : ZeroMeanPressureSpace M k) : Prop :=
  (∀ phi : VorticitySpace M k,
    formM M h mu tauM w phi - formC M h tauC phi u =
      ∑ T ∈ M.cutElems,
        bdryCellInner bdryOmega T
          (fun x ↦ ⟪g x, bdryTangent bdryNormal x⟫_ℝ)
          (fun x ↦ evalPoly2 (phi.1 T) x)) ∧
  (∀ v : ZeroFluxVelocitySpace hB k .RT,
    formACheck M hB h lambdaUn tauA u v.1 + formC M h tauC w v.1 - calB0 M h tauB v.1 p.1 =
      (∑ T ∈ M.activeElems,
        ∫ x in T.closedInterior ∩ M.omega, ⟪f x, evalVecPoly2 (v.1.1 T) x⟫_ℝ) +
      ∑ T ∈ M.cutElems,
        bdryCellInner bdryOmega T
          (fun x ↦ lambdaUn * h⁻¹ * ⟪g x, bdryNormal x⟫_ℝ)
          (fun x ↦ ⟪evalVecPoly2 (v.1.1 T) x, bdryNormal x⟫_ℝ)) ∧
  (∀ q : BrokenPolySpace M k,
    calB0 M h tauB u q = 0)

lemma isMethodC1LowestOrder_iff {M : CutMesh2D} {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal} {h mu lambdaUn tauM tauC tauA tauB : ℝ}
    {f g : Vec2 → Vec2} {k : ℕ} {w : VorticitySpace M k} {u : VelocitySpace M k .RT}
    {p : ZeroMeanPressureSpace M k} :
    IsMethodC1LowestOrder M hB h mu lambdaUn tauM tauC tauA tauB f g w u p ↔
      (∀ phi : VorticitySpace M k,
        formM M h mu tauM w phi - formC M h tauC phi u =
          ∑ T ∈ M.cutElems,
            bdryCellInner bdryOmega T
              (fun x ↦ ⟪g x, bdryTangent bdryNormal x⟫_ℝ)
              (fun x ↦ evalPoly2 (phi.1 T) x)) ∧
      (∀ v : ZeroFluxVelocitySpace hB k .RT,
        formACheck M hB h lambdaUn tauA u v.1 + formC M h tauC w v.1 - calB0 M h tauB v.1 p.1 =
          (∑ T ∈ M.activeElems,
            ∫ x in T.closedInterior ∩ M.omega, ⟪f x, evalVecPoly2 (v.1.1 T) x⟫_ℝ) +
          ∑ T ∈ M.cutElems,
            bdryCellInner bdryOmega T
              (fun x ↦ lambdaUn * h⁻¹ * ⟪g x, bdryNormal x⟫_ℝ)
              (fun x ↦ ⟪evalVecPoly2 (v.1.1 T) x, bdryNormal x⟫_ℝ)) ∧
      (∀ q : BrokenPolySpace M k,
        calB0 M h tauB u q = 0) := Iff.rfl

/-- Case-1 repaired lowest-order variant of **Method C1** (`Remark 3`,
`NumericalMethods.tex:317-319`, repaired `-` sign). -/
def IsMethodC1LowestOrder_repaired (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h mu lambdaUn tauM tauC tauA tauB : ℝ) (f g : Vec2 → Vec2)
    {k : ℕ} (w : VorticitySpace M k) (u : VelocitySpace M k .RT)
    (p : ZeroMeanPressureSpace M k) : Prop :=
  (∀ phi : VorticitySpace M k,
    formM M h mu tauM w phi - formC M h tauC phi u =
      -∑ T ∈ M.cutElems,
        bdryCellInner bdryOmega T
          (fun x ↦ ⟪g x, bdryTangent bdryNormal x⟫_ℝ)
          (fun x ↦ evalPoly2 (phi.1 T) x)) ∧
  (∀ v : ZeroFluxVelocitySpace hB k .RT,
    formACheck M hB h lambdaUn tauA u v.1 + formC M h tauC w v.1 - calB0 M h tauB v.1 p.1 =
      (∑ T ∈ M.activeElems,
        ∫ x in T.closedInterior ∩ M.omega, ⟪f x, evalVecPoly2 (v.1.1 T) x⟫_ℝ) +
      ∑ T ∈ M.cutElems,
        bdryCellInner bdryOmega T
          (fun x ↦ lambdaUn * h⁻¹ * ⟪g x, bdryNormal x⟫_ℝ)
          (fun x ↦ ⟪evalVecPoly2 (v.1.1 T) x, bdryNormal x⟫_ℝ)) ∧
  (∀ q : BrokenPolySpace M k,
    calB0 M h tauB u q = 0)

lemma isMethodC1LowestOrder_repaired_iff {M : CutMesh2D} {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {h mu lambdaUn tauM tauC tauA tauB : ℝ} {f g : Vec2 → Vec2} {k : ℕ}
    {w : VorticitySpace M k} {u : VelocitySpace M k .RT} {p : ZeroMeanPressureSpace M k} :
    IsMethodC1LowestOrder_repaired M hB h mu lambdaUn tauM tauC tauA tauB f g w u p ↔
      (∀ phi : VorticitySpace M k,
        formM M h mu tauM w phi - formC M h tauC phi u =
          -∑ T ∈ M.cutElems,
            bdryCellInner bdryOmega T
              (fun x ↦ ⟪g x, bdryTangent bdryNormal x⟫_ℝ)
              (fun x ↦ evalPoly2 (phi.1 T) x)) ∧
      (∀ v : ZeroFluxVelocitySpace hB k .RT,
        formACheck M hB h lambdaUn tauA u v.1 + formC M h tauC w v.1 - calB0 M h tauB v.1 p.1 =
          (∑ T ∈ M.activeElems,
            ∫ x in T.closedInterior ∩ M.omega, ⟪f x, evalVecPoly2 (v.1.1 T) x⟫_ℝ) +
          ∑ T ∈ M.cutElems,
            bdryCellInner bdryOmega T
              (fun x ↦ lambdaUn * h⁻¹ * ⟪g x, bdryNormal x⟫_ℝ)
              (fun x ↦ ⟪evalVecPoly2 (v.1.1 T) x, bdryNormal x⟫_ℝ)) ∧
      (∀ q : BrokenPolySpace M k,
        calB0 M h tauB u q = 0) := Iff.rfl

/-- Corollary of Theorem 1 for the lowest-order Method C1 variant (`Remark 3`). -/
theorem methodC1LowestOrder_discreteDiv_eq_zero {M : CutMesh2D} (part : MacroElementPartition2D M)
    {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {h mu lambdaUn tauM tauC tauA tauB : ℝ} (hh : 0 < h) (htau : 0 < tauB)
    {f g : Vec2 → Vec2} {k : ℕ}
    {w : VorticitySpace M k} {u : VelocitySpace M k .RT} {p : ZeroMeanPressureSpace M k}
    (hsol : IsMethodC1LowestOrder M hB h mu lambdaUn tauM tauC tauA tauB f g w u p) :
    ∀ T ∈ M.activeElems, (discreteDiv u).1 T = 0 := by
  have hB0 : ∀ q : BrokenPolySpace M (pressureDegree .RT k), calB0 M h tauB u q = 0 := by
    rw [pressureDegree_rt]
    exact hsol.2.2
  exact thm_divfree part hh htau hB0

/-- Corollary of Theorem 1 for the repaired lowest-order Method C1 variant (`Remark 3`). -/
theorem methodC1LowestOrderRepaired_discreteDiv_eq_zero {M : CutMesh2D}
    (part : MacroElementPartition2D M) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {h mu lambdaUn tauM tauC tauA tauB : ℝ} (hh : 0 < h) (htau : 0 < tauB)
    {f g : Vec2 → Vec2} {k : ℕ}
    {w : VorticitySpace M k} {u : VelocitySpace M k .RT} {p : ZeroMeanPressureSpace M k}
    (hsol : IsMethodC1LowestOrder_repaired M hB h mu lambdaUn tauM tauC tauA tauB f g w u p) :
    ∀ T ∈ M.activeElems, (discreteDiv u).1 T = 0 := by
  have hB0 : ∀ q : BrokenPolySpace M (pressureDegree .RT k), calB0 M h tauB u q = 0 := by
    rw [pressureDegree_rt]
    exact hsol.2.2
  exact thm_divfree part hh htau hB0

/-! ### 2. Section 7.2: Pressure-Robustness Invariance (`\label{eq:presrob}`) -/

private lemma partialDeriv2_add_local {f g : Vec2 → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (i : Fin 2) (x : Vec2) :
    partialDeriv2 i (fun y ↦ f y + g y) x = partialDeriv2 i f x + partialDeriv2 i g x := by
  have heq : (fun y ↦ f y + g y) = f + g := rfl
  simp [partialDeriv2_def, heq, fderiv_add hf.differentiableAt hg.differentiableAt]

private lemma partialDeriv2_neg_local (f : Vec2 → ℝ) (i : Fin 2) (x : Vec2) :
    partialDeriv2 i (fun y ↦ -f y) x = -partialDeriv2 i f x := by
  have heq : (fun y ↦ -f y) = -f := rfl
  simp [partialDeriv2_def, heq, fderiv_neg]

private lemma partialDeriv2_const_mul_local (c : ℝ) {f : Vec2 → ℝ}
    (hf : Differentiable ℝ f) (i : Fin 2) (x : Vec2) :
    partialDeriv2 i (fun y ↦ c * f y) x = c * partialDeriv2 i f x := by
  have heq : (fun y ↦ c * f y) = c • f := by ext y; simp [smul_eq_mul]
  simp [partialDeriv2_def, heq, fderiv_const_smul hf.differentiableAt]

/-- Continuous pressure-robustness shift (`NumericalExample.tex:351-355`, `\label{eq:presrob}`):
modifying the body force `\mathbf{f} \mapsto \mathbf{f} + \nabla\psi` shifts the pressure
`p \mapsto p + \psi` while leaving the velocity `\mathbf{u}` invariant. -/
theorem strongStokes_pressure_shift {Omega bdryOmega : Set Vec2} {mu : ℝ}
    {f g u : Vec2 → Vec2} {p psi : Vec2 → ℝ}
    (hp : Differentiable ℝ p) (hpsi : Differentiable ℝ psi)
    (hsol : IsStrongStokesSolution2D Omega bdryOmega mu f g u p) :
    IsStrongStokesSolution2D Omega bdryOmega mu
      (fun x ↦ f x + grad2D psi x) g u (fun x ↦ p x + psi x) := by
  rw [isStrongStokesSolution2D_iff] at hsol ⊢
  refine ⟨fun x hx ↦ ?_, hsol.2.1, hsol.2.2⟩
  have hgrad : grad2D (fun y ↦ p y + psi y) x = grad2D p x + grad2D psi x := by
    ext i
    rw [grad2D_apply, PiLp.add_apply, grad2D_apply, grad2D_apply]
    exact partialDeriv2_add_local hp hpsi i x
  rw [hgrad, ← add_assoc, hsol.1 x hx]

/-- Two-dimensional Coriolis force `\mathbf{c} \times \mathbf{u} = 2\Lambda(-u_2, u_1)^T`
(`NumericalExample.tex:342-344`). -/
def coriolisForce2D (lam : ℝ) (u : Vec2 → Vec2) (x : Vec2) : Vec2 :=
  vec2 (2 * lam * (-u x 1)) (2 * lam * u x 0)

lemma coriolisForce2D_def (lam : ℝ) (u : Vec2 → Vec2) (x : Vec2) :
    coriolisForce2D lam u x = vec2 (2 * lam * (-u x 1)) (2 * lam * u x 0) := by
  rw [coriolisForce2D]

/-- The 2D curl of the Coriolis force `\mathbf{c} \times \mathbf{u}` equals
`-2\Lambda\,\mathrm{div}\,\mathbf{u}`, hence vanishes identically whenever
`\mathrm{div}\,\mathbf{u} = 0` (`NumericalExample.tex:356`). -/
theorem curlVec2D_coriolisForce2D (lam : ℝ) {u : Vec2 → Vec2}
    (hu : Differentiable ℝ u) (x : Vec2) :
    curlVec2D (coriolisForce2D lam u) x = -(2 * lam * div2D u x) := by
  have hu0 : Differentiable ℝ (fun y ↦ u y 0) :=
    (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ).differentiable.comp hu
  have hu1 : Differentiable ℝ (fun y ↦ u y 1) :=
    (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).differentiable.comp hu
  have h0 : (fun y ↦ coriolisForce2D lam u y 0) = fun y ↦ (2 * lam) * (-u y 1) := by
    ext y; rw [coriolisForce2D_def, vec2_zero]
  have h1 : (fun y ↦ coriolisForce2D lam u y 1) = fun y ↦ (2 * lam) * u y 0 := by
    ext y; rw [coriolisForce2D_def, vec2_one]
  rw [curlVec2D_def, h0, h1,
    partialDeriv2_const_mul_local (2 * lam) (f := fun y ↦ -u y 1) hu1.neg,
    partialDeriv2_neg_local (fun y ↦ u y 1),
    partialDeriv2_const_mul_local (2 * lam) (f := fun y ↦ u y 0) hu0, div2D_def]
  ring

/-- Discrete pressure-robustness invariance (`\label{eq:presrob}`, `NumericalExample.tex:351-358`):
when the normal velocity condition is enforced strongly (`\mathbf{v}_h \cdot \mathbf{n} = 0`
on `\partial\Omega`), perturbing `\mathbf{f} \mapsto \mathbf{f} + \nabla\psi_h` by the gradient
of a globally continuous broken polynomial `\psi_h \in Q_{\hat{k},h}^0` satisfying
`b_0(\mathbf{v}_h, \psi_h) = -(\nabla\psi_h, \mathbf{v}_h)_\Omega` maps
`(\mathbf{u}_h, p_h) \mapsto (\mathbf{u}_h, p_h + \psi_h)` in Method NC with `\mathbf{u}_h`
unchanged. -/
theorem methodNC_pressure_robust_of_strongNormalBC
    {M : CutMesh2D} {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {h mu lambdaU lambdaT tauA tauB : ℝ} {f g : Vec2 → Vec2}
    (hf_int : IntegrableOn f M.omega)
    {k : ℕ} {fam : HDivFamily}
    {u : VelocitySpace M k fam} {p psi : ZeroMeanPressureSpace M (pressureDegree fam k)}
    (hpsi_cont : ∀ e ∈ M.ghostEdges, ∀ j ∈ Finset.range (pressureDegree fam k + 1),
      edgeJumpPoly e psi.1.1 j = 0)
    (hpsi_ibp : ∀ v : ZeroFluxVelocitySpace hB k fam,
      formB0 M v.1 psi.1 =
        -(∑ T ∈ M.activeElems,
          ∫ x in T.closedInterior ∩ M.omega,
            ⟪grad2D (evalPoly2 (psi.1.1 T)) x, evalVecPoly2 (v.1.1 T) x⟫_ℝ))
    (hbdry_strong : ∀ v : ZeroFluxVelocitySpace hB k fam,
      ∑ T ∈ M.cutElems,
        bdryCellInner bdryOmega T
          (fun x ↦ ⟪evalVecPoly2 (v.1.1 T) x, bdryNormal x⟫_ℝ)
          (fun x ↦ evalPoly2 (psi.1.1 T) x) = 0)
    (hsol : IsMethodNCSolution M hB h mu lambdaU lambdaT tauA tauB f g u p) :
    IsMethodNCSolution M hB h mu lambdaU lambdaT tauA tauB
      (fun x ↦ f x + ∑ T ∈ M.activeElems,
        Set.indicator (T.closedInterior ∩ M.omega)
          (fun y ↦ grad2D (evalPoly2 (psi.1.1 T)) y) x)
      g u (p + psi) := by
  rw [isMethodNCSolution_iff] at hsol ⊢
  refine ⟨fun v ↦ ?_, hsol.2⟩
  have hstab_psi : stabB M h tauB v.1 psi.1 = 0 := by
    rw [stabB_def]
    refine Finset.sum_eq_zero fun e he ↦ Finset.sum_eq_zero fun j hj ↦ ?_
    rw [hpsi_cont e he j hj, edgeInner_zero_right, mul_zero]
  have hformB_psi : formB M hB v.1 psi.1 = formB0 M v.1 psi.1 := by
    rw [formB_def, hbdry_strong v, sub_zero]
  have hcalB_psi : calB M hB h tauB v.1 psi.1 = formB0 M v.1 psi.1 := by
    rw [calB_def, hformB_psi, hstab_psi, add_zero]
  have hcalB_add :
      calB M hB h tauB v.1 (p + psi).1 = calB M hB h tauB v.1 p.1 + formB0 M v.1 psi.1 := by
    have hp_val : (p + psi).1 = p.1 + psi.1 := zeroMeanPressureSpace_add_val p psi
    rw [hp_val, calB_add_right, hcalB_psi]
  have hrhs_add : rhsF M hB h mu lambdaU
      (fun x ↦ f x + ∑ T ∈ M.activeElems,
        Set.indicator (T.closedInterior ∩ M.omega)
          (fun y ↦ grad2D (evalPoly2 (psi.1.1 T)) y) x) g v.1 =
      rhsF M hB h mu lambdaU f g v.1 - formB0 M v.1 psi.1 := by
    rw [rhsF_def, rhsF_def, hpsi_ibp v]
    have hbulk : (∑ T ∈ M.activeElems,
        ∫ x in T.closedInterior ∩ M.omega,
          ⟪f x + ∑ T' ∈ M.activeElems,
            Set.indicator (T'.closedInterior ∩ M.omega)
              (fun y ↦ grad2D (evalPoly2 (psi.1.1 T')) y) x,
            evalVecPoly2 (v.1.1 T) x⟫_ℝ) =
        (∑ T ∈ M.activeElems,
          ∫ x in T.closedInterior ∩ M.omega, ⟪f x, evalVecPoly2 (v.1.1 T) x⟫_ℝ) +
        ∑ T ∈ M.activeElems,
          ∫ x in T.closedInterior ∩ M.omega,
            ⟪grad2D (evalPoly2 (psi.1.1 T)) x, evalVecPoly2 (v.1.1 T) x⟫_ℝ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun T hT ↦ ?_
      have hgrad_cont : Continuous (grad2D (evalPoly2 (psi.1.1 T))) := by
        have heq : grad2D (evalPoly2 (psi.1.1 T)) =
            (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm ∘
              fun x i ↦ evalPoly2 (MvPolynomial.pderiv i (psi.1.1 T)) x := by
          ext x i; simp [evalPoly2_pderiv]
        rw [heq]
        exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.comp
          (continuous_pi fun i ↦ evalPoly2_continuous _)
      have hcont_inner : Continuous
          (fun x ↦ ⟪grad2D (evalPoly2 (psi.1.1 T)) x, evalVecPoly2 (v.1.1 T) x⟫_ℝ) :=
        hgrad_cont.inner (evalVecPoly2_continuous _)
      have hint_grad : IntegrableOn
          (fun x ↦ ⟪grad2D (evalPoly2 (psi.1.1 T)) x, evalVecPoly2 (v.1.1 T) x⟫_ℝ)
          (T.closedInterior ∩ M.omega) :=
        hcont_inner.continuousOn.integrableOn_compact
          (FiniteElement.isCompact_closedInterior T) |>.mono_set Set.inter_subset_left
      have hint_f : IntegrableOn
          (fun x ↦ ⟪f x, evalVecPoly2 (v.1.1 T) x⟫_ℝ) (T.closedInterior ∩ M.omega) := by
        obtain ⟨B, hB_v⟩ := (FiniteElement.isCompact_closedInterior T).exists_bound_of_continuousOn
          (evalVecPoly2_continuous (v.1.1 T)).continuousOn
        have hf_sub : AEStronglyMeasurable f (volume.restrict (T.closedInterior ∩ M.omega)) :=
          (hf_int.mono_set (s := T.closedInterior ∩ M.omega)
            Set.inter_subset_right).aestronglyMeasurable
        have hf0 : AEStronglyMeasurable (fun x ↦ f x 0)
            (volume.restrict (T.closedInterior ∩ M.omega)) :=
          (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hf_sub
        have hf1 : AEStronglyMeasurable (fun x ↦ f x 1)
            (volume.restrict (T.closedInterior ∩ M.omega)) :=
          (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hf_sub
        have hmeas_f : AEStronglyMeasurable
            (fun x ↦ ⟪f x, evalVecPoly2 (v.1.1 T) x⟫_ℝ)
            (volume.restrict (T.closedInterior ∩ M.omega)) := by
          have heq : (fun x ↦ ⟪f x, evalVecPoly2 (v.1.1 T) x⟫_ℝ) =
              fun x ↦ f x 0 * evalPoly2 (v.1.1 T 0) x + f x 1 * evalPoly2 (v.1.1 T 1) x := by
            ext x; simp [inner_vec2_eq]
          rw [heq]
          exact (hf0.mul (evalPoly2_continuous _).aestronglyMeasurable).add
            (hf1.mul (evalPoly2_continuous _).aestronglyMeasurable)
        refine ((hf_int.mono_set (s := T.closedInterior ∩ M.omega)
          Set.inter_subset_right).norm.const_mul B).mono' hmeas_f ?_
        refine (ae_restrict_iff' ((FiniteElement.isCompact_closedInterior T).measurableSet.inter
          M.omega_open.measurableSet)).mpr (Eventually.of_forall fun x hx ↦ ?_)
        calc ‖⟪f x, evalVecPoly2 (v.1.1 T) x⟫_ℝ‖
            ≤ ‖f x‖ * ‖evalVecPoly2 (v.1.1 T) x‖ := norm_inner_le_norm _ _
          _ ≤ ‖f x‖ * B := mul_le_mul_of_nonneg_left (hB_v x hx.1) (norm_nonneg _)
          _ = B * ‖f x‖ := mul_comm _ _
      have hae_eq : ∀ᵐ x ∂(volume.restrict (T.closedInterior ∩ M.omega)),
          ⟪f x + ∑ T' ∈ M.activeElems,
            Set.indicator (T'.closedInterior ∩ M.omega)
              (fun y ↦ grad2D (evalPoly2 (psi.1.1 T')) y) x,
            evalVecPoly2 (v.1.1 T) x⟫_ℝ =
          ⟪f x, evalVecPoly2 (v.1.1 T) x⟫_ℝ +
            ⟪grad2D (evalPoly2 (psi.1.1 T)) x, evalVecPoly2 (v.1.1 T) x⟫_ℝ := by
        have hdisj : ∀ T' ∈ M.activeElems, T' ≠ T →
            ∀ᵐ x ∂(volume.restrict (T.closedInterior ∩ M.omega)),
              x ∉ T'.closedInterior ∩ M.omega := by
          intro T' hT' hne
          have hT_bg := ((mem_activeTriangulation_iff _ _ _).mp (M.activeElems_def ▸ hT)).1
          have hT'_bg := ((mem_activeTriangulation_iff _ _ _).mp (M.activeElems_def ▸ hT')).1
          have hd := M.bgMesh_pairwiseDisjoint hT_bg hT'_bg hne.symm
          have hsub_fr : (T.closedInterior ∩ M.omega) ∩ (T'.closedInterior ∩ M.omega) ⊆
              frontier T.closedInterior := by
            intro x ⟨⟨hxT, _⟩, ⟨hxT', _⟩⟩
            rw [(FiniteElement.isCompact_closedInterior T).isClosed.frontier_eq]
            refine ⟨hxT, fun hx_int ↦ ?_⟩
            have hx_cl' := hxT'
            rw [← FiniteElement.closure_interior_closedInterior T'] at hx_cl'
            obtain ⟨y, hy_int', hy_ball⟩ :=
              mem_closure_iff_nhds.mp hx_cl' (interior T.closedInterior)
                (isOpen_interior.mem_nhds hx_int)
            exact Set.disjoint_left.mp hd hy_int' hy_ball
          have hnull : volume ((T.closedInterior ∩ M.omega) ∩ (T'.closedInterior ∩ M.omega)) = 0 :=
            measure_mono_null hsub_fr (FiniteElement.volume_frontier_closedInterior_eq_zero T)
          rw [ae_restrict_iff' ((FiniteElement.isCompact_closedInterior T).measurableSet.inter
            M.omega_open.measurableSet)]
          have hae0 : ∀ᵐ x, x ∉ (T.closedInterior ∩ M.omega) ∩ (T'.closedInterior ∩ M.omega) :=
            compl_mem_ae_iff.mpr (by simpa using hnull)
          exact hae0.mono fun x hx hxT hxT' ↦ hx ⟨hxT, hxT'⟩
        have hall_other : ∀ᵐ x ∂(volume.restrict (T.closedInterior ∩ M.omega)),
            ∀ T' ∈ M.activeElems, T' ≠ T → x ∉ T'.closedInterior ∩ M.omega := by
          refine (ae_ball_iff M.activeElems.countable_toSet).mpr fun T' hT' ↦ ?_
          by_cases hne : T' = T
          · exact Eventually.of_forall fun _ hne' ↦ absurd hne hne'
          · exact (hdisj T' hT' hne).mono fun _ hx _ ↦ hx
        have hall_ae : ∀ᵐ x ∂(volume.restrict (T.closedInterior ∩ M.omega)),
            x ∈ T.closedInterior ∩ M.omega ∧
              ∀ T' ∈ M.activeElems, T' ≠ T → x ∉ T'.closedInterior ∩ M.omega :=
          (ae_restrict_mem ((FiniteElement.isCompact_closedInterior T).measurableSet.inter
            M.omega_open.measurableSet)).and hall_other
        exact hall_ae.mono fun x ⟨hxT, hx_other⟩ ↦ by
          have hsum_ind : (∑ T' ∈ M.activeElems,
              Set.indicator (T'.closedInterior ∩ M.omega)
                (fun y ↦ grad2D (evalPoly2 (psi.1.1 T')) y) x) =
              grad2D (evalPoly2 (psi.1.1 T)) x := by
            rw [Finset.sum_eq_single T]
            · exact Set.indicator_of_mem hxT _
            · intro T' hT' hne
              exact Set.indicator_of_notMem (hx_other T' hT' hne) _
            · intro hnot; exact absurd hT hnot
          rw [hsum_ind, inner_add_left]
      rw [integral_congr_ae hae_eq, integral_add hint_f hint_grad]
    linarith [hsol.1 v]
  rw [hcalB_add, hrhs_add]
  linarith [hsol.1 v]

/-! ### 3. Section 7.4: 3D Alternative Boundary Conditions (`NumericalExample.tex:657-661`) -/

/-- Strong 3D vorticity-velocity-pressure Stokes system with the first alternative boundary
condition (`NumericalExample.tex:659`, `\mathbf{n}\times\boldsymbol{\omega} =
\boldsymbol{\omega}_0`, `\mathbf{u}\cdot\mathbf{n} = u_0`). -/
def IsStrongVorticityStokes3DAltBC0 (Omega bdryOmega : Set Vec3) (bdryNormal : Vec3 → Vec3)
    (mu : ℝ) (f omega0 : Vec3 → Vec3) (u0 : Vec3 → ℝ)
    (omega u : Vec3 → Vec3) (p : Vec3 → ℝ) : Prop :=
  (∀ x ∈ Omega, mu⁻¹ • omega x - curl3D u x = 0) ∧
  (∀ x ∈ Omega, curl3D omega x + grad3D p x = f x) ∧
  (∀ x ∈ Omega, div3D u x = 0) ∧
  (∀ x ∈ bdryOmega, cross3D (bdryNormal x) (omega x) = omega0 x) ∧
  (∀ x ∈ bdryOmega, ⟪u x, bdryNormal x⟫_ℝ = u0 x)

lemma isStrongVorticityStokes3DAltBC0_iff {Omega bdryOmega : Set Vec3} {bdryNormal : Vec3 → Vec3}
    {mu : ℝ} {f omega0 : Vec3 → Vec3} {u0 : Vec3 → ℝ} {omega u : Vec3 → Vec3} {p : Vec3 → ℝ} :
    IsStrongVorticityStokes3DAltBC0 Omega bdryOmega bdryNormal mu f omega0 u0 omega u p ↔
      (∀ x ∈ Omega, mu⁻¹ • omega x - curl3D u x = 0) ∧
      (∀ x ∈ Omega, curl3D omega x + grad3D p x = f x) ∧
      (∀ x ∈ Omega, div3D u x = 0) ∧
      (∀ x ∈ bdryOmega, cross3D (bdryNormal x) (omega x) = omega0 x) ∧
      (∀ x ∈ bdryOmega, ⟪u x, bdryNormal x⟫_ℝ = u0 x) := Iff.rfl

/-- Strong 3D vorticity-velocity-pressure Stokes system with the second alternative boundary
condition (`NumericalExample.tex:660`, `\mathbf{n}\times\mathbf{u} = \mathbf{u}_0`, `p = p_0`). -/
def IsStrongVorticityStokes3DAltBC1 (Omega bdryOmega : Set Vec3) (bdryNormal : Vec3 → Vec3)
    (mu : ℝ) (f u0 : Vec3 → Vec3) (p0 : Vec3 → ℝ)
    (omega u : Vec3 → Vec3) (p : Vec3 → ℝ) : Prop :=
  (∀ x ∈ Omega, mu⁻¹ • omega x - curl3D u x = 0) ∧
  (∀ x ∈ Omega, curl3D omega x + grad3D p x = f x) ∧
  (∀ x ∈ Omega, div3D u x = 0) ∧
  (∀ x ∈ bdryOmega, cross3D (bdryNormal x) (u x) = u0 x) ∧
  (∀ x ∈ bdryOmega, p x = p0 x)

lemma isStrongVorticityStokes3DAltBC1_iff {Omega bdryOmega : Set Vec3} {bdryNormal : Vec3 → Vec3}
    {mu : ℝ} {f u0 : Vec3 → Vec3} {p0 : Vec3 → ℝ} {omega u : Vec3 → Vec3} {p : Vec3 → ℝ} :
    IsStrongVorticityStokes3DAltBC1 Omega bdryOmega bdryNormal mu f u0 p0 omega u p ↔
      (∀ x ∈ Omega, mu⁻¹ • omega x - curl3D u x = 0) ∧
      (∀ x ∈ Omega, curl3D omega x + grad3D p x = f x) ∧
      (∀ x ∈ Omega, div3D u x = 0) ∧
      (∀ x ∈ bdryOmega, cross3D (bdryNormal x) (u x) = u0 x) ∧
      (∀ x ∈ bdryOmega, p x = p0 x) := Iff.rfl

/-- Any strong 3D vorticity-Stokes Dirichlet solution satisfies the first alternative boundary
system with induced data `\boldsymbol{\omega}_0 = \mathbf{n}\times\boldsymbol{\omega}` and
`u_0 = \mathbf{g}\cdot\mathbf{n}`. -/
theorem strongVorticityStokes3D_to_altBC0 {Omega bdryOmega : Set Vec3} (bdryNormal : Vec3 → Vec3)
    {mu : ℝ} {f g omega u : Vec3 → Vec3} {p : Vec3 → ℝ}
    (hsol : IsStrongVorticityStokesSolution3D Omega bdryOmega mu f g omega u p) :
    IsStrongVorticityStokes3DAltBC0 Omega bdryOmega bdryNormal mu f
      (fun x ↦ cross3D (bdryNormal x) (omega x))
      (fun x ↦ ⟪g x, bdryNormal x⟫_ℝ) omega u p := by
  rw [isStrongVorticityStokesSolution3D_iff] at hsol
  rw [isStrongVorticityStokes3DAltBC0_iff]
  refine ⟨hsol.1, hsol.2.1, hsol.2.2.1, fun _ _ ↦ rfl, fun x hx ↦ ?_⟩
  rw [hsol.2.2.2 x hx]

/-- Any strong 3D vorticity-Stokes Dirichlet solution satisfies the second alternative boundary
system with induced data `\mathbf{u}_0 = \mathbf{n}\times\mathbf{g}` and `p_0 = p`. -/
theorem strongVorticityStokes3D_to_altBC1 {Omega bdryOmega : Set Vec3} (bdryNormal : Vec3 → Vec3)
    {mu : ℝ} {f g omega u : Vec3 → Vec3} {p : Vec3 → ℝ}
    (hsol : IsStrongVorticityStokesSolution3D Omega bdryOmega mu f g omega u p) :
    IsStrongVorticityStokes3DAltBC1 Omega bdryOmega bdryNormal mu f
      (fun x ↦ cross3D (bdryNormal x) (g x)) p omega u p := by
  rw [isStrongVorticityStokesSolution3D_iff] at hsol
  rw [isStrongVorticityStokes3DAltBC1_iff]
  refine ⟨hsol.1, hsol.2.1, hsol.2.2.1, fun x hx ↦ ?_, fun _ _ ↦ rfl⟩
  rw [hsol.2.2.2 x hx]

end Papers.arxiv_2304_14230
