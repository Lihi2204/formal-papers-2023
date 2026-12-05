module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masato Kimura, Takeshi Takaishi, Yoshimi
   Tanaka, "What is the physical origin of the gradient flow structure of variational fracture
   models?", arXiv:2311.00730, https://arxiv.org/abs/2311.00730. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.WalpoleProjector
public import PaperLib.Analysis.Matrix.ContinuumStrain
public import Papers.arxiv_2311_00730.CrackEvolution
public import Papers.arxiv_2311_00730.VelocityLaw

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Irreversible Fracture Phase Field Model (F-PFM) and Energy Dissipation Identities

Formalization of Subsections 4.1, 4.3, and
Section 5 (`\label{Sec:conclusion}`, `\eqref{F-PFM2}`) of Kimura, Takaishi, and Tanaka
(`arXiv:2311.00730`):

1. **Spatial differential operators and linear elasticity**: Euclidean spatial gradient
   `scalarGrad`, scalar Laplacian `scalarLaplacian`, infinitesimal strain `pfmStrain`, and Cauchy
   stress `pfmStress` built on `Matrix.infinitesimalStrain`, `Matrix.deformationMatrix`, and
   `Elasticity.applyMatrix`.
2. **Ambrosio–Tortorelli regularized energies and dissipation identities**: regularized elastic
   energy `regElasticEnergy`, Ambrosio–Tortorelli surface energy `regSurfaceEnergy`, minimized
   regularized elastic energy `minRegElasticEnergy` with weak-equilibrium characterization, total
   regularized energy `regTotalEnergy`, external power `regEnergyInjectionRate`, time-derivative
   chain rule `hasDerivAt_regEnergySum`, the F-PFM energy dissipation identity
   (`hasDerivAt_regTotalEnergy_fpfm`, `\eqref{dissipation}`), and its nonlinear-viscosity
   generalization (`hasDerivAt_regTotalEnergy_nonlinear_fpfm`, `\eqref{F-PFM2}`).
3. **Dynamic and friction-regularized elasticity**: kinetic energy `regKineticEnergy` and the
   dynamic/friction dissipation identities (`hasDerivAt_regDynamicEnergy_fpfm`,
   `hasDerivAt_regEnergy_friction_fpfm`).

## Main declarations

- `Papers.arxiv_2311_00730.scalarGrad`, `Papers.arxiv_2311_00730.scalarLaplacian`,
  `Papers.arxiv_2311_00730.pfmStrain`, `Papers.arxiv_2311_00730.pfmStress`,
  `Papers.arxiv_2311_00730.regElasticEnergy`, `Papers.arxiv_2311_00730.regSurfaceEnergy`,
  `Papers.arxiv_2311_00730.minRegElasticEnergy`,
  `Papers.arxiv_2311_00730.minRegElasticEnergy_eq_of_weakEq`,
  `Papers.arxiv_2311_00730.regTotalEnergy`, `Papers.arxiv_2311_00730.regEnergyInjectionRate`,
  `Papers.arxiv_2311_00730.hasDerivAt_regEnergySum`,
  `Papers.arxiv_2311_00730.hasDerivAt_regTotalEnergy_fpfm`,
  `Papers.arxiv_2311_00730.hasDerivAt_regTotalEnergy_nonlinear_fpfm`,
  `Papers.arxiv_2311_00730.regKineticEnergy`,
  `Papers.arxiv_2311_00730.hasDerivAt_regDynamicEnergy_fpfm`,
  `Papers.arxiv_2311_00730.hasDerivAt_regEnergy_friction_fpfm`.

## Source correspondence

- `V-dep-Gc-v7.tex` (`arXiv:2311.00730`):
  - Section 4.1: `\eqref{fpfmeq}`, regularized energies `\cE_{el}`,
    `\cE_s`, `\cE_{el}^*`, `\cE_{tot}^*`, and energy dissipation identity `\eqref{dissipation}`.
  - Section 4.3: dynamic and friction-regularized elasticity equation.
  - Section 5: nonlinear F-PFM gradient flow `\eqref{F-PFM2}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_00730

open MeasureTheory Elasticity Matrix
open scoped Matrix.Norms.Frobenius InnerProductSpace ENNReal Topology

/-! ### 1. Spatial Differential Operators, Strain, and Stress -/

section SpatialOperators

variable {d : ℕ}

/-- Spatial gradient `\nabla z(x) \in \mathbb{R}^d` of a scalar field `z` on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def scalarGrad (z : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ i : Fin d, fderiv ℝ z x (EuclideanSpace.single i 1) • EuclideanSpace.single i 1

/-- Unfolding identity for `scalarGrad`. -/
theorem scalarGrad_def (z : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    scalarGrad z x =
      ∑ i : Fin d, fderiv ℝ z x (EuclideanSpace.single i 1) • EuclideanSpace.single i 1 := by rfl

/-- The `i`-th coordinate of `scalarGrad z x` is the `i`-th partial derivative of `z` at `x`. -/
@[simp, grind =]
theorem scalarGrad_apply (z : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (i : Fin d) : scalarGrad z x i = fderiv ℝ z x (EuclideanSpace.single i 1) := by
  rw [scalarGrad_def, WithLp.ofLp_sum, Finset.sum_apply]
  simp [PiLp.single_apply]

private lemma euclideanSpace_eq_sum_single (v : EuclideanSpace ℝ (Fin d)) :
    v = ∑ i : Fin d, v i • EuclideanSpace.single i 1 := by
  ext j
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp [PiLp.single_apply]

/-- Inner product of `scalarGrad z x` with a direction `v` equals `fderiv ℝ z x v`. -/
@[simp, grind =]
theorem inner_scalarGrad (z : EuclideanSpace ℝ (Fin d) → ℝ) (x v : EuclideanSpace ℝ (Fin d)) :
    ⟪scalarGrad z x, v⟫_ℝ = fderiv ℝ z x v := by
  rw [scalarGrad_def, sum_inner]
  simp only [real_inner_smul_left, RCLike.conj_to_real, EuclideanSpace.inner_single_left, one_mul]
  conv_rhs => rw [euclideanSpace_eq_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm]

/-- Linearity of `scalarGrad` under pointwise addition of differentiable scalar fields. -/
theorem scalarGrad_add {z₁ z₂ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (h₁ : DifferentiableAt ℝ z₁ x) (h₂ : DifferentiableAt ℝ z₂ x) :
    scalarGrad (fun y ↦ z₁ y + z₂ y) x = scalarGrad z₁ x + scalarGrad z₂ x := by
  ext i
  simp only [scalarGrad_apply, PiLp.add_apply]
  rw [fderiv_fun_add h₁ h₂, add_apply]

/-- Homogeneity of `scalarGrad` under scalar multiplication of differentiable scalar fields. -/
theorem scalarGrad_smul (c : ℝ) {z : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hz : DifferentiableAt ℝ z x) :
    scalarGrad (fun y ↦ c * z y) x = c • scalarGrad z x := by
  ext i
  simp only [scalarGrad_apply, PiLp.smul_apply, smul_eq_mul]
  rw [fderiv_const_mul hz c, smul_apply, smul_eq_mul]

/-- Spatial Laplacian `\Delta z(x) = \sum_i \partial_i^2 z(x)` of a scalar field `z` on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def scalarLaplacian (z : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d,
    fderiv ℝ (fun y ↦ fderiv ℝ z y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1)

/-- Unfolding identity for `scalarLaplacian`. -/
theorem scalarLaplacian_def (z : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    scalarLaplacian z x = ∑ i : Fin d,
      fderiv ℝ (fun y ↦ fderiv ℝ z y (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single i 1) := by rfl

/-- Infinitesimal strain tensor `e[u](x) = \frac{1}{2}(\nabla u(x) + \nabla u(x)^T)`. -/
noncomputable def pfmStrain (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.infinitesimalStrain (Matrix.deformationMatrix u x)

/-- Unfolding identity for `pfmStrain`. -/
theorem pfmStrain_def (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    pfmStrain u x = Matrix.infinitesimalStrain (Matrix.deformationMatrix u x) := by rfl

/-- `pfmStrain u x` is a symmetric matrix. -/
theorem isSymm_pfmStrain (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : (pfmStrain u x).IsSymm :=
  Matrix.isSymm_infinitesimalStrain _

private lemma deformationMatrix_add {u₁ u₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (h₁ : DifferentiableAt ℝ u₁ x) (h₂ : DifferentiableAt ℝ u₂ x) :
    Matrix.deformationMatrix (fun y ↦ u₁ y + u₂ y) x =
      Matrix.deformationMatrix u₁ x + Matrix.deformationMatrix u₂ x := by
  apply Matrix.toEuclideanLin.injective; ext v
  simp only [Matrix.deformationMatrix_mulVec, map_add, LinearMap.add_apply]
  rw [fderiv_fun_add h₁ h₂, add_apply]

private lemma deformationMatrix_sub {u₁ u₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (h₁ : DifferentiableAt ℝ u₁ x) (h₂ : DifferentiableAt ℝ u₂ x) :
    Matrix.deformationMatrix (fun y ↦ u₁ y - u₂ y) x =
      Matrix.deformationMatrix u₁ x - Matrix.deformationMatrix u₂ x := by
  apply Matrix.toEuclideanLin.injective; ext v
  simp only [Matrix.deformationMatrix_mulVec, map_sub, LinearMap.sub_apply]
  rw [fderiv_fun_sub h₁ h₂, sub_apply]

private lemma deformationMatrix_smul (c : ℝ)
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hu : DifferentiableAt ℝ u x) :
    Matrix.deformationMatrix (fun y ↦ c • u y) x = c • Matrix.deformationMatrix u x := by
  apply Matrix.toEuclideanLin.injective; ext v
  simp only [Matrix.deformationMatrix_mulVec, map_smul, LinearMap.smul_apply]
  rw [fderiv_fun_const_smul hu c, smul_apply]

/-- Additivity of `pfmStrain` at a point where both displacements are differentiable. -/
theorem pfmStrain_add {u₁ u₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (h₁ : DifferentiableAt ℝ u₁ x) (h₂ : DifferentiableAt ℝ u₂ x) :
    pfmStrain (fun y ↦ u₁ y + u₂ y) x = pfmStrain u₁ x + pfmStrain u₂ x := by
  rw [pfmStrain_def, deformationMatrix_add h₁ h₂, Matrix.infinitesimalStrain_add]; rfl

/-- Subtractivity of `pfmStrain` at a point where both displacements are differentiable. -/
theorem pfmStrain_sub {u₁ u₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (h₁ : DifferentiableAt ℝ u₁ x) (h₂ : DifferentiableAt ℝ u₂ x) :
    pfmStrain (fun y ↦ u₁ y - u₂ y) x = pfmStrain u₁ x - pfmStrain u₂ x := by
  ext i j
  simp only [pfmStrain_def, deformationMatrix_sub h₁ h₂, Matrix.infinitesimalStrain_apply,
    Matrix.sub_apply]
  ring

/-- Homogeneity of `pfmStrain` under scalar multiplication. -/
theorem pfmStrain_smul (c : ℝ) {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u x) :
    pfmStrain (fun y ↦ c • u y) x = c • pfmStrain u x := by
  ext i j
  simp only [pfmStrain_def, deformationMatrix_smul c hu, Matrix.infinitesimalStrain_apply,
    Matrix.smul_apply, smul_eq_mul]
  ring

/-- Linear elastic Cauchy stress tensor `\sigma[u](x) = C : e[u](x)`. -/
noncomputable def pfmStress (C : FourthOrderTensor (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  applyMatrix C (pfmStrain u x)

/-- Unfolding identity for `pfmStress`. -/
theorem pfmStress_def (C : FourthOrderTensor (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : pfmStress C u x = applyMatrix C (pfmStrain u x) := by rfl

/-- Under minor symmetry of `C`, `pfmStress C u x` is symmetric. -/
theorem isSymm_pfmStress {C : FourthOrderTensor (Fin d)} (hC : HasMinorSymm C)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    (pfmStress C u x).IsSymm := isSymm_applyMatrix_of_hasMinorSymm hC _

/-- Under major symmetry of `C`, `\sigma[u] : e[v] = \sigma[v] : e[u]`. -/
theorem inner_pfmStress_pfmStrain_comm {C : FourthOrderTensor (Fin d)} (hC : HasMajorSymm C)
    (u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪pfmStress C u x, pfmStrain v x⟫_ℝ = ⟪pfmStress C v x, pfmStrain u x⟫_ℝ := by
  rw [pfmStress_def, pfmStress_def, real_inner_comm,
    frobenius_inner_applyMatrix_of_hasMajorSymm hC]

end SpatialOperators

/-! ### 2. Ambrosio–Tortorelli Regularized Energies and Dissipation Identities -/

section RegularizedEnergies

variable {d : ℕ}

/-- Regularized elastic energy `\mathcal{E}_{el}(t, u, z)` (`\label{Subsec:fpfm-edi}`,
line 717). -/
noncomputable def regElasticEnergy (C : FourthOrderTensor (Fin d))
    (Ω ΓN : Set (EuclideanSpace ℝ (Fin d)))
    (f q : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μN : Measure (EuclideanSpace ℝ (Fin d))) (t : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ((1 / 2 : ℝ) * ∫ x in Ω, (1 - z x) ^ 2 * ⟪pfmStress C u x, pfmStrain u x⟫_ℝ) -
    (∫ x in Ω, ⟪f t x, u x⟫_ℝ) - ∫ x in ΓN, ⟪q t x, u x⟫_ℝ ∂μN

/-- Unfolding identity for `regElasticEnergy`. -/
theorem regElasticEnergy_def (C : FourthOrderTensor (Fin d))
    (Ω ΓN : Set (EuclideanSpace ℝ (Fin d)))
    (f q : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μN : Measure (EuclideanSpace ℝ (Fin d))) (t : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d) → ℝ) :
    regElasticEnergy C Ω ΓN f q μN t u z =
      ((1 / 2 : ℝ) * ∫ x in Ω, (1 - z x) ^ 2 * ⟪pfmStress C u x, pfmStrain u x⟫_ℝ) -
        (∫ x in Ω, ⟪f t x, u x⟫_ℝ) - ∫ x in ΓN, ⟪q t x, u x⟫_ℝ ∂μN := by rfl

/-- Ambrosio–Tortorelli regularized surface energy `\mathcal{E}_s(z)` (`\label{Subsec:fpfm-edi}`,
line 719). -/
noncomputable def regSurfaceEnergy (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (Gc ε : ℝ) (z : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x in Ω, Gc * (ε * ‖scalarGrad z x‖ ^ 2 + (1 / ε) * z x ^ 2)

/-- Unfolding identity for `regSurfaceEnergy`. -/
theorem regSurfaceEnergy_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (Gc ε : ℝ) (z : EuclideanSpace ℝ (Fin d) → ℝ) :
    regSurfaceEnergy Ω Gc ε z =
      (1 / 2 : ℝ) * ∫ x in Ω, Gc * (ε * ‖scalarGrad z x‖ ^ 2 + (1 / ε) * z x ^ 2) := by rfl

/-- Minimized regularized elastic energy `\mathcal{E}_{el}^*(t, z)` over displacements agreeing
with `g(t)` on `\Gamma_D` (`\label{Subsec:fpfm-edi}`, line 730). -/
noncomputable def minRegElasticEnergy (C : FourthOrderTensor (Fin d))
    (Ω ΓD ΓN : Set (EuclideanSpace ℝ (Fin d)))
    (f g q : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μN : Measure (EuclideanSpace ℝ (Fin d))) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  sInf ((fun v ↦ regElasticEnergy C Ω ΓN f q μN t v z) ''
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) | Set.EqOn v (g t) ΓD})

/-- Unfolding identity for `minRegElasticEnergy`. -/
theorem minRegElasticEnergy_def (C : FourthOrderTensor (Fin d))
    (Ω ΓD ΓN : Set (EuclideanSpace ℝ (Fin d)))
    (f g q : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μN : Measure (EuclideanSpace ℝ (Fin d))) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin d) → ℝ) :
    minRegElasticEnergy C Ω ΓD ΓN f g q μN t z =
      sInf ((fun v ↦ regElasticEnergy C Ω ΓN f q μN t v z) ''
        {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) | Set.EqOn v (g t) ΓD}) := by rfl

/-- Total regularized energy `\mathcal{E}_{tot}^*(t, z) := \mathcal{E}_{el}^*(t, z) +`
`\mathcal{E}_s(z)` (`\label{Subsec:fpfm-edi}`, line 732). -/
noncomputable def regTotalEnergy (C : FourthOrderTensor (Fin d))
    (Ω ΓD ΓN : Set (EuclideanSpace ℝ (Fin d)))
    (f g q : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μN : Measure (EuclideanSpace ℝ (Fin d))) (Gc ε t : ℝ)
    (z : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  minRegElasticEnergy C Ω ΓD ΓN f g q μN t z + regSurfaceEnergy Ω Gc ε z

/-- Unfolding identity for `regTotalEnergy`. -/
theorem regTotalEnergy_def (C : FourthOrderTensor (Fin d))
    (Ω ΓD ΓN : Set (EuclideanSpace ℝ (Fin d)))
    (f g q : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μN : Measure (EuclideanSpace ℝ (Fin d))) (Gc ε t : ℝ)
    (z : EuclideanSpace ℝ (Fin d) → ℝ) :
    regTotalEnergy C Ω ΓD ΓN f g q μN Gc ε t z =
      minRegElasticEnergy C Ω ΓD ΓN f g q μN t z + regSurfaceEnergy Ω Gc ε z := by rfl

/-- External energy injection rate `\dot{\mathcal{F}}(t, u, z)` (`\label{Subsec:fpfm-edi}`,
line 748). -/
noncomputable def regEnergyInjectionRate (C : FourthOrderTensor (Fin d))
    (Ω ΓD ΓN : Set (EuclideanSpace ℝ (Fin d)))
    (ft gt qt : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μD μN : Measure (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (∫ x in ΓD, ⟪gt t x, (1 - z x) ^ 2 • (pfmStress C u x).toEuclideanLin (ν x)⟫_ℝ ∂μD) -
    (∫ x in Ω, ⟪ft t x, u x⟫_ℝ) - ∫ x in ΓN, ⟪qt t x, u x⟫_ℝ ∂μN

/-- Unfolding identity for `regEnergyInjectionRate`. -/
theorem regEnergyInjectionRate_def (C : FourthOrderTensor (Fin d))
    (Ω ΓD ΓN : Set (EuclideanSpace ℝ (Fin d)))
    (ft gt qt : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μD μN : Measure (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d) → ℝ) :
    regEnergyInjectionRate C Ω ΓD ΓN ft gt qt μD μN ν t u z =
      (∫ x in ΓD, ⟪gt t x, (1 - z x) ^ 2 • (pfmStress C u x).toEuclideanLin (ν x)⟫_ℝ ∂μD) -
        (∫ x in Ω, ⟪ft t x, u x⟫_ℝ) - ∫ x in ΓN, ⟪qt t x, u x⟫_ℝ ∂μN := by rfl

/-- Exact quadratic expansion of `regElasticEnergy` under an additive displacement perturbation
`w` when `C` has major symmetry. -/
theorem regElasticEnergy_add_perturbation {C : FourthOrderTensor (Fin d)} (hC : HasMajorSymm C)
    {Ω ΓN : Set (EuclideanSpace ℝ (Fin d))}
    {f q : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {μN : Measure (EuclideanSpace ℝ (Fin d))} {t : ℝ}
    {u w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {z : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_diff : ∀ x, DifferentiableAt ℝ u x) (hw_diff : ∀ x, DifferentiableAt ℝ w x)
    (huu : IntegrableOn (fun x ↦ (1 - z x) ^ 2 * ⟪pfmStress C u x, pfmStrain u x⟫_ℝ) Ω)
    (huw : IntegrableOn (fun x ↦ (1 - z x) ^ 2 * ⟪pfmStress C u x, pfmStrain w x⟫_ℝ) Ω)
    (hww : IntegrableOn (fun x ↦ (1 - z x) ^ 2 * ⟪pfmStress C w x, pfmStrain w x⟫_ℝ) Ω)
    (hfu : IntegrableOn (fun x ↦ ⟪f t x, u x⟫_ℝ) Ω)
    (hfw : IntegrableOn (fun x ↦ ⟪f t x, w x⟫_ℝ) Ω)
    (hqu : IntegrableOn (fun x ↦ ⟪q t x, u x⟫_ℝ) ΓN μN)
    (hqw : IntegrableOn (fun x ↦ ⟪q t x, w x⟫_ℝ) ΓN μN) :
    regElasticEnergy C Ω ΓN f q μN t (fun x ↦ u x + w x) z =
      regElasticEnergy C Ω ΓN f q μN t u z +
        ((∫ x in Ω, (1 - z x) ^ 2 * ⟪pfmStress C u x, pfmStrain w x⟫_ℝ) -
          (∫ x in Ω, ⟪f t x, w x⟫_ℝ) - ∫ x in ΓN, ⟪q t x, w x⟫_ℝ ∂μN) +
        (1 / 2 : ℝ) * ∫ x in Ω, (1 - z x) ^ 2 * ⟪pfmStress C w x, pfmStrain w x⟫_ℝ := by
  have hpt : ∀ x,
      (1 - z x) ^ 2 * ⟪pfmStress C (fun y ↦ u y + w y) x, pfmStrain (fun y ↦ u y + w y) x⟫_ℝ =
        (1 - z x) ^ 2 * ⟪pfmStress C u x, pfmStrain u x⟫_ℝ +
          (2 * ((1 - z x) ^ 2 * ⟪pfmStress C u x, pfmStrain w x⟫_ℝ) +
            (1 - z x) ^ 2 * ⟪pfmStress C w x, pfmStrain w x⟫_ℝ) := fun x ↦ by
    have hs : pfmStrain (fun y ↦ u y + w y) x = pfmStrain u x + pfmStrain w x :=
      pfmStrain_add (hu_diff x) (hw_diff x)
    have hσ : pfmStress C (fun y ↦ u y + w y) x = pfmStress C u x + pfmStress C w x := by
      rw [pfmStress_def, hs, applyMatrix_add_right]; rfl
    rw [hσ, hs, inner_add_left, inner_add_right, inner_add_right,
      inner_pfmStress_pfmStrain_comm hC w u x]; ring
  have hint1 : IntegrableOn
      (fun x ↦ 2 * ((1 - z x) ^ 2 * ⟪pfmStress C u x, pfmStrain w x⟫_ℝ) +
        (1 - z x) ^ 2 * ⟪pfmStress C w x, pfmStrain w x⟫_ℝ) Ω :=
    (huw.const_mul 2).add hww
  have hint_strain :
      ∫ x in Ω, (1 - z x) ^ 2 *
          ⟪pfmStress C (fun y ↦ u y + w y) x, pfmStrain (fun y ↦ u y + w y) x⟫_ℝ =
        (∫ x in Ω, (1 - z x) ^ 2 * ⟪pfmStress C u x, pfmStrain u x⟫_ℝ) +
          (2 * (∫ x in Ω, (1 - z x) ^ 2 * ⟪pfmStress C u x, pfmStrain w x⟫_ℝ) +
            ∫ x in Ω, (1 - z x) ^ 2 * ⟪pfmStress C w x, pfmStrain w x⟫_ℝ) := by
    simp_rw [hpt]
    rw [integral_add huu hint1, integral_add (huw.const_mul 2) hww, integral_const_mul]
  have hint_f : ∫ x in Ω, ⟪f t x, u x + w x⟫_ℝ =
      (∫ x in Ω, ⟪f t x, u x⟫_ℝ) + ∫ x in Ω, ⟪f t x, w x⟫_ℝ := by
    simp_rw [inner_add_right]; exact integral_add hfu hfw
  have hint_q : ∫ x in ΓN, ⟪q t x, u x + w x⟫_ℝ ∂μN =
      (∫ x in ΓN, ⟪q t x, u x⟫_ℝ ∂μN) + ∫ x in ΓN, ⟪q t x, w x⟫_ℝ ∂μN := by
    simp_rw [inner_add_right]; exact integral_add hqu hqw
  rw [regElasticEnergy_def, regElasticEnergy_def, hint_strain, hint_f, hint_q]; ring

/-- Variational equilibrium characterization of `minRegElasticEnergy`: if `u` satisfies the
Dirichlet condition `Set.EqOn u (g t) ΓD` and the weak equilibrium equation for every admissible
test function `w` vanishing on `ΓD`, and `C` is symmetric positive-semidefinite on strains, then
`minRegElasticEnergy C Ω ΓD ΓN f g q μN t z = regElasticEnergy C Ω ΓN f q μN t u z`. -/
theorem minRegElasticEnergy_eq_of_weakEq {C : FourthOrderTensor (Fin d)} (hC : HasMajorSymm C)
    {Ω ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    {f g q : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {μN : Measure (EuclideanSpace ℝ (Fin d))} {t : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {z : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_dir : Set.EqOn u (g t) ΓD) (hu_diff : ∀ x, DifferentiableAt ℝ u x)
    (huu : IntegrableOn (fun x ↦ (1 - z x) ^ 2 * ⟪pfmStress C u x, pfmStrain u x⟫_ℝ) Ω)
    (hfu : IntegrableOn (fun x ↦ ⟪f t x, u x⟫_ℝ) Ω)
    (hqu : IntegrableOn (fun x ↦ ⟪q t x, u x⟫_ℝ) ΓN μN)
    (hpos : ∀ (w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x,
      0 ≤ ⟪pfmStress C w x, pfmStrain w x⟫_ℝ)
    (hweak : ∀ w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      Set.EqOn w 0 ΓD →
      ∫ x in Ω, (1 - z x) ^ 2 * ⟪pfmStress C u x, pfmStrain w x⟫_ℝ =
        (∫ x in Ω, ⟪f t x, w x⟫_ℝ) + ∫ x in ΓN, ⟪q t x, w x⟫_ℝ ∂μN)
    (hreg : ∀ v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      Set.EqOn v (g t) ΓD →
        (∀ x, DifferentiableAt ℝ (fun y ↦ v y - u y) x) ∧
        IntegrableOn (fun x ↦ (1 - z x) ^ 2 *
          ⟪pfmStress C u x, pfmStrain (fun y ↦ v y - u y) x⟫_ℝ) Ω ∧
        IntegrableOn (fun x ↦ (1 - z x) ^ 2 *
          ⟪pfmStress C (fun y ↦ v y - u y) x, pfmStrain (fun y ↦ v y - u y) x⟫_ℝ) Ω ∧
        IntegrableOn (fun x ↦ ⟪f t x, v x - u x⟫_ℝ) Ω ∧
        IntegrableOn (fun x ↦ ⟪q t x, v x - u x⟫_ℝ) ΓN μN) :
    minRegElasticEnergy C Ω ΓD ΓN f g q μN t z = regElasticEnergy C Ω ΓN f q μN t u z := by
  refine IsLeast.csInf_eq ⟨⟨u, hu_dir, rfl⟩, ?_⟩
  rintro _ ⟨v, hv_dir, rfl⟩
  let w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦ v y - u y
  have hw_dir : Set.EqOn w 0 ΓD := fun x hx ↦ by simp [w, hv_dir hx, hu_dir hx]
  obtain ⟨hw_diff, huw, hww, hfw, hqw⟩ := hreg v hv_dir
  have hv_eq : (fun y ↦ u y + w y) = v := funext fun y ↦ add_sub_cancel (u y) (v y)
  have hexp := regElasticEnergy_add_perturbation hC hu_diff hw_diff huu huw hww hfu hfw hqu hqw
  rw [hv_eq] at hexp
  have hw_lin : (∫ x in Ω, (1 - z x) ^ 2 * ⟪pfmStress C u x, pfmStrain w x⟫_ℝ) -
      (∫ x in Ω, ⟪f t x, w x⟫_ℝ) - ∫ x in ΓN, ⟪q t x, w x⟫_ℝ ∂μN = 0 := by
    linarith [hweak w hw_dir]
  have hw_quad : 0 ≤ (1 / 2 : ℝ) *
      ∫ x in Ω, (1 - z x) ^ 2 * ⟪pfmStress C w x, pfmStrain w x⟫_ℝ :=
    mul_nonneg (by positivity) (integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (hpos w x))
  linarith

/-- Time-derivative expansion of the combined regularized energy
`regElasticEnergy C Ω ΓN f q μN s (u s) (z s) + regSurfaceEnergy Ω Gc ε (z s)` at `s = t`. -/
theorem hasDerivAt_regEnergySum {C : FourthOrderTensor (Fin d)}
    {Ω ΓN : Set (EuclideanSpace ℝ (Fin d))}
    {f q : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {μN : Measure (EuclideanSpace ℝ (Fin d))} {Gc ε t : ℝ}
    {u ut ft qt : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {z zt : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hd_el : HasDerivAt
      (fun s ↦ ∫ x in Ω, (1 - z s x) ^ 2 * ⟪pfmStress C (u s) x, pfmStrain (u s) x⟫_ℝ)
      (∫ x in Ω, (-2 * (1 - z t x) * zt t x * ⟪pfmStress C (u t) x, pfmStrain (u t) x⟫_ℝ +
        2 * (1 - z t x) ^ 2 * ⟪pfmStress C (u t) x, pfmStrain (ut t) x⟫_ℝ)) t)
    (hd_f : HasDerivAt (fun s ↦ ∫ x in Ω, ⟪f s x, u s x⟫_ℝ)
      (∫ x in Ω, (⟪ft t x, u t x⟫_ℝ + ⟪f t x, ut t x⟫_ℝ)) t)
    (hd_q : HasDerivAt (fun s ↦ ∫ x in ΓN, ⟪q s x, u s x⟫_ℝ ∂μN)
      (∫ x in ΓN, (⟪qt t x, u t x⟫_ℝ + ⟪q t x, ut t x⟫_ℝ) ∂μN) t)
    (hd_s : HasDerivAt
      (fun s ↦ ∫ x in Ω, Gc * (ε * ‖scalarGrad (z s) x‖ ^ 2 + (1 / ε) * z s x ^ 2))
      (∫ x in Ω, Gc * (2 * ε * ⟪scalarGrad (z t) x, scalarGrad (zt t) x⟫_ℝ +
        2 * (1 / ε) * z t x * zt t x)) t)
    (hint1 : IntegrableOn
      (fun x ↦ (1 - z t x) * zt t x * ⟪pfmStress C (u t) x, pfmStrain (u t) x⟫_ℝ) Ω)
    (hint2 : IntegrableOn
      (fun x ↦ (1 - z t x) ^ 2 * ⟪pfmStress C (u t) x, pfmStrain (ut t) x⟫_ℝ) Ω)
    (hint3 : IntegrableOn (fun x ↦ ⟪ft t x, u t x⟫_ℝ) Ω)
    (hint4 : IntegrableOn (fun x ↦ ⟪f t x, ut t x⟫_ℝ) Ω)
    (hint5 : IntegrableOn (fun x ↦ ⟪qt t x, u t x⟫_ℝ) ΓN μN)
    (hint6 : IntegrableOn (fun x ↦ ⟪q t x, ut t x⟫_ℝ) ΓN μN)
    (hint7 : IntegrableOn (fun x ↦ Gc * ε * ⟪scalarGrad (z t) x, scalarGrad (zt t) x⟫_ℝ) Ω)
    (hint8 : IntegrableOn (fun x ↦ (Gc / ε) * z t x * zt t x) Ω) :
    HasDerivAt
      (fun s ↦ regElasticEnergy C Ω ΓN f q μN s (u s) (z s) + regSurfaceEnergy Ω Gc ε (z s))
      (-(∫ x in Ω, (1 - z t x) * zt t x * ⟪pfmStress C (u t) x, pfmStrain (u t) x⟫_ℝ) +
        (∫ x in Ω, (1 - z t x) ^ 2 * ⟪pfmStress C (u t) x, pfmStrain (ut t) x⟫_ℝ) -
        (∫ x in Ω, ⟪ft t x, u t x⟫_ℝ) - (∫ x in Ω, ⟪f t x, ut t x⟫_ℝ) -
        (∫ x in ΓN, ⟪qt t x, u t x⟫_ℝ ∂μN) - (∫ x in ΓN, ⟪q t x, ut t x⟫_ℝ ∂μN) +
        (∫ x in Ω, Gc * ε * ⟪scalarGrad (z t) x, scalarGrad (zt t) x⟫_ℝ) +
        ∫ x in Ω, (Gc / ε) * z t x * zt t x) t := by
  have hd_comb :=
    (((hd_el.const_mul (1 / 2 : ℝ)).sub hd_f).sub hd_q).add (hd_s.const_mul (1 / 2 : ℝ))
  have heq_lhs :
      (((fun s ↦ (1 / 2 : ℝ) *
          ∫ x in Ω, (1 - z s x) ^ 2 * ⟪pfmStress C (u s) x, pfmStrain (u s) x⟫_ℝ) -
        (fun s ↦ ∫ x in Ω, ⟪f s x, u s x⟫_ℝ)) - fun s ↦ ∫ x in ΓN, ⟪q s x, u s x⟫_ℝ ∂μN) +
      (fun s ↦ (1 / 2 : ℝ) * ∫ x in Ω, Gc * (ε * ‖scalarGrad (z s) x‖ ^ 2 + (1 / ε) * z s x ^ 2)) =
      fun s ↦ regElasticEnergy C Ω ΓN f q μN s (u s) (z s) + regSurfaceEnergy Ω Gc ε (z s) := by
    ext s; simp only [Pi.add_apply, Pi.sub_apply, regElasticEnergy_def, regSurfaceEnergy_def]
  rw [heq_lhs] at hd_comb
  refine hd_comb.congr_deriv ?_
  have heq_el :
      ∫ x in Ω, (-2 * (1 - z t x) * zt t x * ⟪pfmStress C (u t) x, pfmStrain (u t) x⟫_ℝ +
        2 * (1 - z t x) ^ 2 * ⟪pfmStress C (u t) x, pfmStrain (ut t) x⟫_ℝ) =
      (-2) * (∫ x in Ω, (1 - z t x) * zt t x * ⟪pfmStress C (u t) x, pfmStrain (u t) x⟫_ℝ) +
        2 * ∫ x in Ω, (1 - z t x) ^ 2 * ⟪pfmStress C (u t) x, pfmStrain (ut t) x⟫_ℝ := by
    rw [← integral_const_mul (-2), ← integral_const_mul 2,
      ← integral_add (hint1.const_mul (-2)) (hint2.const_mul 2)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
  have heq_s :
      ∫ x in Ω, Gc * (2 * ε * ⟪scalarGrad (z t) x, scalarGrad (zt t) x⟫_ℝ +
        2 * (1 / ε) * z t x * zt t x) =
      2 * (∫ x in Ω, Gc * ε * ⟪scalarGrad (z t) x, scalarGrad (zt t) x⟫_ℝ) +
        2 * ∫ x in Ω, (Gc / ε) * z t x * zt t x := by
    rw [← integral_const_mul 2, ← integral_const_mul 2,
      ← integral_add (hint7.const_mul 2) (hint8.const_mul 2)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
  rw [heq_el, integral_add hint3 hint4, integral_add hint5 hint6, heq_s]; ring

private lemma traction_eq_on_neumann {d : ℕ}
    {ΓN ΓN0 : Set (EuclideanSpace ℝ (Fin d))}
    {q : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {z : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {σν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hq0 : ∀ x ∈ ΓN0, q t x = 0) (hz0 : ∀ x ∈ ΓN \ ΓN0, z t x = 0)
    (hσ : ∀ x ∈ ΓN, σν x = q t x) : ∀ x ∈ ΓN, (1 - z t x) ^ 2 • σν x = q t x := by
  intro x hx
  by_cases hx0 : x ∈ ΓN0
  · simp [hσ x hx, hq0 x hx0]
  · simp [hσ x hx, hz0 x ⟨hx, hx0⟩]

private lemma phase_boundary_zero_of_split {d : ℕ}
    {Γ ΓN1 : Set (EuclideanSpace ℝ (Fin d))} {gν zt : EuclideanSpace ℝ (Fin d) → ℝ}
    (hsub : ΓN1 ⊆ Γ) (hneu : ∀ x ∈ Γ \ ΓN1, gν x = 0) (hdir : ∀ x ∈ ΓN1, zt x = 0) :
    ∀ x ∈ Γ, gν x * zt x = 0 := by
  intro x hx
  by_cases hx1 : x ∈ ΓN1
  · simp [hdir x hx1]
  · have _ := hsub; simp [hneu x ⟨hx, hx1⟩]

private lemma phase_bulk_integral_eq {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {Gc ε : ℝ} {z zt σe : EuclideanSpace ℝ (Fin d) → ℝ}
    (hint1 : IntegrableOn (fun x ↦ (1 - z x) * zt x * σe x) Ω)
    (hint8 : IntegrableOn (fun x ↦ (Gc / ε) * z x * zt x) Ω)
    (hint_lap : IntegrableOn (fun x ↦ Gc * ε * (scalarLaplacian z x * zt x)) Ω) :
    -(∫ x in Ω, (1 - z x) * zt x * σe x) +
        (-(Gc * ε * ∫ x in Ω, scalarLaplacian z x * zt x) + ∫ x in Ω, (Gc / ε) * z x * zt x) =
      -(∫ x in Ω, (Gc * ε * scalarLaplacian z x - (Gc / ε) * z x + (1 - z x) * σe x) * zt x) := by
  have h1 : (Gc * ε) * ∫ x in Ω, scalarLaplacian z x * zt x =
      ∫ x in Ω, Gc * ε * (scalarLaplacian z x * zt x) := (integral_const_mul (Gc * ε) _).symm
  have hsub := integral_sub hint_lap hint8
  have hadd := integral_add (hint_lap.sub hint8) hint1
  dsimp only [Pi.sub_apply, Pi.add_apply] at hsub hadd
  have hcong : ∫ x in Ω, ((Gc * ε * (scalarLaplacian z x * zt x) - (Gc / ε) * z x * zt x) +
      (1 - z x) * zt x * σe x) =
      ∫ x in Ω, (Gc * ε * scalarLaplacian z x - (Gc / ε) * z x + (1 - z x) * σe x) * zt x :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
  linarith

private lemma hasDerivAt_regEnergySum_of_dissipation {C : FourthOrderTensor (Fin d)}
    {Ω Γ ΓD ΓN ΓN0 : Set (EuclideanSpace ℝ (Fin d))}
    {f q : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {μD μN μΓ : Measure (EuclideanSpace ℝ (Fin d))}
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {Gc ε t D : ℝ}
    {u ut ft gt qt : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {z zt : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hΓ : MeasurableSet Γ) (hΓN : MeasurableSet ΓN)
    (hq0 : ∀ x ∈ ΓN0, q t x = 0) (hz0_ΓN1 : ∀ x ∈ ΓN \ ΓN0, z t x = 0) (hΓN1_sub : ΓN \ ΓN0 ⊆ Γ)
    (hz_neumann : ∀ x ∈ Γ \ (ΓN \ ΓN0), ⟪scalarGrad (z t) x, ν x⟫_ℝ = 0)
    (hzt_dirichlet : ∀ x ∈ ΓN \ ΓN0, zt t x = 0)
    (hweak_ut_gt :
      (∫ x in Ω, (1 - z t x) ^ 2 * ⟪pfmStress C (u t) x, pfmStrain (ut t) x⟫_ℝ) -
        (∫ x in Ω, ⟪f t x, ut t x⟫_ℝ) - (∫ x in ΓN, ⟪q t x, ut t x⟫_ℝ ∂μN) =
      (∫ x in Ω, (1 - z t x) ^ 2 * ⟪pfmStress C (u t) x, pfmStrain (gt t) x⟫_ℝ) -
        (∫ x in Ω, ⟪f t x, gt t x⟫_ℝ) - ∫ x in ΓN, ⟪q t x, gt t x⟫_ℝ ∂μN)
    (hgreen_el :
      ∫ x in Ω, (1 - z t x) ^ 2 * ⟪pfmStress C (u t) x, pfmStrain (gt t) x⟫_ℝ =
        (∫ x in Ω, ⟪f t x, gt t x⟫_ℝ) +
          (∫ x in ΓD,
            ⟪gt t x, (1 - z t x) ^ 2 • (pfmStress C (u t) x).toEuclideanLin (ν x)⟫_ℝ ∂μD) +
          ∫ x in ΓN, ⟪gt t x, (1 - z t x) ^ 2 • (pfmStress C (u t) x).toEuclideanLin (ν x)⟫_ℝ ∂μN)
    (hσ_neumann : ∀ x ∈ ΓN, (pfmStress C (u t) x).toEuclideanLin (ν x) = q t x)
    (hgreen_z :
      ∫ x in Ω, ⟪scalarGrad (z t) x, scalarGrad (zt t) x⟫_ℝ =
        -(∫ x in Ω, scalarLaplacian (z t) x * zt t x) +
          ∫ x in Γ, ⟪scalarGrad (z t) x, ν x⟫_ℝ * zt t x ∂μΓ)
    (hdiss_eq :
      ∫ x in Ω, (Gc * ε * scalarLaplacian (z t) x - (Gc / ε) * z t x +
          (1 - z t x) * ⟪pfmStress C (u t) x, pfmStrain (u t) x⟫_ℝ) * zt t x = D)
    (hd_sum : HasDerivAt
      (fun s ↦ regElasticEnergy C Ω ΓN f q μN s (u s) (z s) + regSurfaceEnergy Ω Gc ε (z s))
      (-(∫ x in Ω, (1 - z t x) * zt t x * ⟪pfmStress C (u t) x, pfmStrain (u t) x⟫_ℝ) +
        (∫ x in Ω, (1 - z t x) ^ 2 * ⟪pfmStress C (u t) x, pfmStrain (ut t) x⟫_ℝ) -
        (∫ x in Ω, ⟪ft t x, u t x⟫_ℝ) - (∫ x in Ω, ⟪f t x, ut t x⟫_ℝ) -
        (∫ x in ΓN, ⟪qt t x, u t x⟫_ℝ ∂μN) - (∫ x in ΓN, ⟪q t x, ut t x⟫_ℝ ∂μN) +
        (∫ x in Ω, Gc * ε * ⟪scalarGrad (z t) x, scalarGrad (zt t) x⟫_ℝ) +
        ∫ x in Ω, (Gc / ε) * z t x * zt t x) t)
    (hint1 : IntegrableOn
      (fun x ↦ (1 - z t x) * zt t x * ⟪pfmStress C (u t) x, pfmStrain (u t) x⟫_ℝ) Ω)
    (hint8 : IntegrableOn (fun x ↦ (Gc / ε) * z t x * zt t x) Ω)
    (hint_lap : IntegrableOn (fun x ↦ Gc * ε * (scalarLaplacian (z t) x * zt t x)) Ω) :
    HasDerivAt
      (fun s ↦ regElasticEnergy C Ω ΓN f q μN s (u s) (z s) + regSurfaceEnergy Ω Gc ε (z s))
      (-D + regEnergyInjectionRate C Ω ΓD ΓN ft gt qt μD μN ν t (u t) (z t)) t := by
  refine hd_sum.congr_deriv ?_
  have hΓN_eq :
      ∫ x in ΓN, ⟪gt t x, (1 - z t x) ^ 2 • (pfmStress C (u t) x).toEuclideanLin (ν x)⟫_ℝ ∂μN =
        ∫ x in ΓN, ⟪q t x, gt t x⟫_ℝ ∂μN :=
    setIntegral_congr_fun hΓN fun x hx ↦ by
      rw [traction_eq_on_neumann hq0 hz0_ΓN1 hσ_neumann x hx, real_inner_comm]
  have hbnd_z : ∫ x in Γ, ⟪scalarGrad (z t) x, ν x⟫_ℝ * zt t x ∂μΓ = 0 := by
    rw [setIntegral_congr_fun hΓ (phase_boundary_zero_of_split hΓN1_sub hz_neumann hzt_dirichlet),
      integral_zero]
  have hbulk_z :
      ∫ x in Ω, Gc * ε * ⟪scalarGrad (z t) x, scalarGrad (zt t) x⟫_ℝ =
        -(Gc * ε * ∫ x in Ω, scalarLaplacian (z t) x * zt t x) := by
    rw [integral_const_mul (Gc * ε), hgreen_z, hbnd_z, add_zero]; ring
  rw [hbulk_z, regEnergyInjectionRate_def]
  have hcombine := phase_bulk_integral_eq hint1 hint8 hint_lap
  rw [hdiss_eq] at hcombine; linarith

/-- **F-PFM Energy Dissipation Identity (`\eqref{dissipation}`,
line 742)**: along a solution `(u(t), z(t))` of `\eqref{fpfmeq}` with `\alpha > 0`,
`\varepsilon > 0`, `G_c > 0`, `q = 0` on `\Gamma_N^0`, `z = 0` on
`\Gamma_N^1 = \Gamma_N \setminus \Gamma_N^0`, and `\partial_\nu z = 0` on
`\Gamma \setminus \Gamma_N^1`,
`\frac{d}{dt}\mathcal{E}_{tot}^*(t, z(t)) = -\alpha \int_\Omega |\partial_t z|^2 \, dx`
`+ \dot{\mathcal{F}}(t, u(t), z(t))`. -/
theorem hasDerivAt_regTotalEnergy_fpfm {C : FourthOrderTensor (Fin d)}
    {Ω Γ ΓD ΓN ΓN0 : Set (EuclideanSpace ℝ (Fin d))}
    {f g q : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {μD μN μΓ : Measure (EuclideanSpace ℝ (Fin d))}
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {α Gc ε t : ℝ}
    {u ut ft gt qt : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {z zt : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hα : 0 < α) (hΓ : MeasurableSet Γ) (hΓN : MeasurableSet ΓN)
    (hmin_eq : ∀ᶠ s in 𝓝 t,
      minRegElasticEnergy C Ω ΓD ΓN f g q μN s (z s) = regElasticEnergy C Ω ΓN f q μN s (u s) (z s))
    (hq0 : ∀ x ∈ ΓN0, q t x = 0) (hz0_ΓN1 : ∀ x ∈ ΓN \ ΓN0, z t x = 0) (hΓN1_sub : ΓN \ ΓN0 ⊆ Γ)
    (hz_neumann : ∀ x ∈ Γ \ (ΓN \ ΓN0), ⟪scalarGrad (z t) x, ν x⟫_ℝ = 0)
    (hzt_dirichlet : ∀ x ∈ ΓN \ ΓN0, zt t x = 0)
    (hweak_ut_gt :
      (∫ x in Ω, (1 - z t x) ^ 2 * ⟪pfmStress C (u t) x, pfmStrain (ut t) x⟫_ℝ) -
        (∫ x in Ω, ⟪f t x, ut t x⟫_ℝ) - (∫ x in ΓN, ⟪q t x, ut t x⟫_ℝ ∂μN) =
      (∫ x in Ω, (1 - z t x) ^ 2 * ⟪pfmStress C (u t) x, pfmStrain (gt t) x⟫_ℝ) -
        (∫ x in Ω, ⟪f t x, gt t x⟫_ℝ) - ∫ x in ΓN, ⟪q t x, gt t x⟫_ℝ ∂μN)
    (hgreen_el :
      ∫ x in Ω, (1 - z t x) ^ 2 * ⟪pfmStress C (u t) x, pfmStrain (gt t) x⟫_ℝ =
        (∫ x in Ω, ⟪f t x, gt t x⟫_ℝ) +
          (∫ x in ΓD,
            ⟪gt t x, (1 - z t x) ^ 2 • (pfmStress C (u t) x).toEuclideanLin (ν x)⟫_ℝ ∂μD) +
          ∫ x in ΓN, ⟪gt t x, (1 - z t x) ^ 2 • (pfmStress C (u t) x).toEuclideanLin (ν x)⟫_ℝ ∂μN)
    (hσ_neumann : ∀ x ∈ ΓN, (pfmStress C (u t) x).toEuclideanLin (ν x) = q t x)
    (hgreen_z :
      ∫ x in Ω, ⟪scalarGrad (z t) x, scalarGrad (zt t) x⟫_ℝ =
        -(∫ x in Ω, scalarLaplacian (z t) x * zt t x) +
          ∫ x in Γ, ⟪scalarGrad (z t) x, ν x⟫_ℝ * zt t x ∂μΓ)
    (hfpfm_z : ∀ x,
      α * zt t x = posPart (Gc * ε * scalarLaplacian (z t) x - (Gc / ε) * z t x +
        (1 - z t x) * ⟪pfmStress C (u t) x, pfmStrain (u t) x⟫_ℝ))
    (hd_sum : HasDerivAt
      (fun s ↦ regElasticEnergy C Ω ΓN f q μN s (u s) (z s) + regSurfaceEnergy Ω Gc ε (z s))
      (-(∫ x in Ω, (1 - z t x) * zt t x * ⟪pfmStress C (u t) x, pfmStrain (u t) x⟫_ℝ) +
        (∫ x in Ω, (1 - z t x) ^ 2 * ⟪pfmStress C (u t) x, pfmStrain (ut t) x⟫_ℝ) -
        (∫ x in Ω, ⟪ft t x, u t x⟫_ℝ) - (∫ x in Ω, ⟪f t x, ut t x⟫_ℝ) -
        (∫ x in ΓN, ⟪qt t x, u t x⟫_ℝ ∂μN) - (∫ x in ΓN, ⟪q t x, ut t x⟫_ℝ ∂μN) +
        (∫ x in Ω, Gc * ε * ⟪scalarGrad (z t) x, scalarGrad (zt t) x⟫_ℝ) +
        ∫ x in Ω, (Gc / ε) * z t x * zt t x) t)
    (hint1 : IntegrableOn
      (fun x ↦ (1 - z t x) * zt t x * ⟪pfmStress C (u t) x, pfmStrain (u t) x⟫_ℝ) Ω)
    (hint8 : IntegrableOn (fun x ↦ (Gc / ε) * z t x * zt t x) Ω)
    (hint_lap : IntegrableOn (fun x ↦ Gc * ε * (scalarLaplacian (z t) x * zt t x)) Ω) :
    HasDerivAt (fun s ↦ regTotalEnergy C Ω ΓD ΓN f g q μN Gc ε s (z s))
      ((-α * ∫ x in Ω, (zt t x) ^ 2) +
        regEnergyInjectionRate C Ω ΓD ΓN ft gt qt μD μN ν t (u t) (z t)) t := by
  have hdiss_eq :
      ∫ x in Ω, (Gc * ε * scalarLaplacian (z t) x - (Gc / ε) * z t x +
          (1 - z t x) * ⟪pfmStress C (u t) x, pfmStrain (u t) x⟫_ℝ) * zt t x =
      α * ∫ x in Ω, (zt t x) ^ 2 := by
    rw [← integral_const_mul α]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦
      mul_eq_smul_sq_of_smul_eq_posPart hα (hfpfm_z x))
  have hev : (fun s ↦ regTotalEnergy C Ω ΓD ΓN f g q μN Gc ε s (z s)) =ᶠ[𝓝 t]
      (fun s ↦ regElasticEnergy C Ω ΓN f q μN s (u s) (z s) + regSurfaceEnergy Ω Gc ε (z s)) :=
    hmin_eq.mono fun s hs ↦ by simp only [regTotalEnergy_def, hs]
  refine ((hasDerivAt_regEnergySum_of_dissipation hΓ hΓN hq0 hz0_ΓN1 hΓN1_sub hz_neumann
    hzt_dirichlet hweak_ut_gt hgreen_el hσ_neumann hgreen_z hdiss_eq hd_sum hint1 hint8
    hint_lap).congr_of_eventuallyEq hev).congr_deriv (by ring)

/-- Pointwise dissipation identity for nonlinear viscosity: under `IsVelocityDissipation Gc αStar`,
if `0 ≤ v` and `αStar v = posPart c`, then `c * v = αStar v * v`. -/
theorem mul_eq_αStar_mul_of_αStar_eq_posPart {Gc : ℝ} {αStar : ℝ → ℝ}
    (hα : IsVelocityDissipation Gc αStar) {v c : ℝ} (hv : 0 ≤ v)
    (h : αStar v = posPart c) : c * v = αStar v * v := by
  have h' : αStar v = posPart ((c + Gc) - Gc) := by simpa [sub_add_cancel] using h
  simpa [sub_add_cancel] using mul_eq_αStar_mul_of_eq_posPart hα hv h'

/-- **Nonlinear F-PFM Energy Dissipation Identity (`\eqref{F-PFM2}`,
line 1001)**: for `\alpha^*(\partial_t z) = (-\delta \mathcal{E}_{tot}^*/\delta z)_+` under
`IsVelocityDissipation Gc αStar` with `\partial_t z \ge 0`,
`\frac{d}{dt}\mathcal{E}_{tot}^*(t, z(t)) = -\int_\Omega \alpha^*(\partial_t z) \partial_t z \, dx`
`+ \dot{\mathcal{F}}(t, u(t), z(t))`. -/
theorem hasDerivAt_regTotalEnergy_nonlinear_fpfm {C : FourthOrderTensor (Fin d)}
    {Ω Γ ΓD ΓN ΓN0 : Set (EuclideanSpace ℝ (Fin d))}
    {f g q : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {μD μN μΓ : Measure (EuclideanSpace ℝ (Fin d))}
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {αStar : ℝ → ℝ} {Gc ε t : ℝ}
    {u ut ft gt qt : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {z zt : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hαStar : IsVelocityDissipation Gc αStar) (hΓ : MeasurableSet Γ) (hΓN : MeasurableSet ΓN)
    (hmin_eq : ∀ᶠ s in 𝓝 t,
      minRegElasticEnergy C Ω ΓD ΓN f g q μN s (z s) = regElasticEnergy C Ω ΓN f q μN s (u s) (z s))
    (hq0 : ∀ x ∈ ΓN0, q t x = 0) (hz0_ΓN1 : ∀ x ∈ ΓN \ ΓN0, z t x = 0) (hΓN1_sub : ΓN \ ΓN0 ⊆ Γ)
    (hz_neumann : ∀ x ∈ Γ \ (ΓN \ ΓN0), ⟪scalarGrad (z t) x, ν x⟫_ℝ = 0)
    (hzt_dirichlet : ∀ x ∈ ΓN \ ΓN0, zt t x = 0) (hzt_nonneg : ∀ x, 0 ≤ zt t x)
    (hweak_ut_gt :
      (∫ x in Ω, (1 - z t x) ^ 2 * ⟪pfmStress C (u t) x, pfmStrain (ut t) x⟫_ℝ) -
        (∫ x in Ω, ⟪f t x, ut t x⟫_ℝ) - (∫ x in ΓN, ⟪q t x, ut t x⟫_ℝ ∂μN) =
      (∫ x in Ω, (1 - z t x) ^ 2 * ⟪pfmStress C (u t) x, pfmStrain (gt t) x⟫_ℝ) -
        (∫ x in Ω, ⟪f t x, gt t x⟫_ℝ) - ∫ x in ΓN, ⟪q t x, gt t x⟫_ℝ ∂μN)
    (hgreen_el :
      ∫ x in Ω, (1 - z t x) ^ 2 * ⟪pfmStress C (u t) x, pfmStrain (gt t) x⟫_ℝ =
        (∫ x in Ω, ⟪f t x, gt t x⟫_ℝ) +
          (∫ x in ΓD,
            ⟪gt t x, (1 - z t x) ^ 2 • (pfmStress C (u t) x).toEuclideanLin (ν x)⟫_ℝ ∂μD) +
          ∫ x in ΓN, ⟪gt t x, (1 - z t x) ^ 2 • (pfmStress C (u t) x).toEuclideanLin (ν x)⟫_ℝ ∂μN)
    (hσ_neumann : ∀ x ∈ ΓN, (pfmStress C (u t) x).toEuclideanLin (ν x) = q t x)
    (hgreen_z :
      ∫ x in Ω, ⟪scalarGrad (z t) x, scalarGrad (zt t) x⟫_ℝ =
        -(∫ x in Ω, scalarLaplacian (z t) x * zt t x) +
          ∫ x in Γ, ⟪scalarGrad (z t) x, ν x⟫_ℝ * zt t x ∂μΓ)
    (hfpfm_nl : ∀ x,
      αStar (zt t x) = posPart (Gc * ε * scalarLaplacian (z t) x - (Gc / ε) * z t x +
        (1 - z t x) * ⟪pfmStress C (u t) x, pfmStrain (u t) x⟫_ℝ))
    (hd_sum : HasDerivAt
      (fun s ↦ regElasticEnergy C Ω ΓN f q μN s (u s) (z s) + regSurfaceEnergy Ω Gc ε (z s))
      (-(∫ x in Ω, (1 - z t x) * zt t x * ⟪pfmStress C (u t) x, pfmStrain (u t) x⟫_ℝ) +
        (∫ x in Ω, (1 - z t x) ^ 2 * ⟪pfmStress C (u t) x, pfmStrain (ut t) x⟫_ℝ) -
        (∫ x in Ω, ⟪ft t x, u t x⟫_ℝ) - (∫ x in Ω, ⟪f t x, ut t x⟫_ℝ) -
        (∫ x in ΓN, ⟪qt t x, u t x⟫_ℝ ∂μN) - (∫ x in ΓN, ⟪q t x, ut t x⟫_ℝ ∂μN) +
        (∫ x in Ω, Gc * ε * ⟪scalarGrad (z t) x, scalarGrad (zt t) x⟫_ℝ) +
        ∫ x in Ω, (Gc / ε) * z t x * zt t x) t)
    (hint1 : IntegrableOn
      (fun x ↦ (1 - z t x) * zt t x * ⟪pfmStress C (u t) x, pfmStrain (u t) x⟫_ℝ) Ω)
    (hint8 : IntegrableOn (fun x ↦ (Gc / ε) * z t x * zt t x) Ω)
    (hint_lap : IntegrableOn (fun x ↦ Gc * ε * (scalarLaplacian (z t) x * zt t x)) Ω) :
    HasDerivAt (fun s ↦ regTotalEnergy C Ω ΓD ΓN f g q μN Gc ε s (z s))
      ((-(∫ x in Ω, αStar (zt t x) * zt t x)) +
        regEnergyInjectionRate C Ω ΓD ΓN ft gt qt μD μN ν t (u t) (z t)) t := by
  have hdiss_eq :
      ∫ x in Ω, (Gc * ε * scalarLaplacian (z t) x - (Gc / ε) * z t x +
          (1 - z t x) * ⟪pfmStress C (u t) x, pfmStrain (u t) x⟫_ℝ) * zt t x =
      ∫ x in Ω, αStar (zt t x) * zt t x :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦
      mul_eq_αStar_mul_of_αStar_eq_posPart hαStar (hzt_nonneg x) (hfpfm_nl x))
  have hev : (fun s ↦ regTotalEnergy C Ω ΓD ΓN f g q μN Gc ε s (z s)) =ᶠ[𝓝 t]
      (fun s ↦ regElasticEnergy C Ω ΓN f q μN s (u s) (z s) + regSurfaceEnergy Ω Gc ε (z s)) :=
    hmin_eq.mono fun s hs ↦ by simp only [regTotalEnergy_def, hs]
  exact (hasDerivAt_regEnergySum_of_dissipation hΓ hΓN hq0 hz0_ΓN1 hΓN1_sub hz_neumann
    hzt_dirichlet hweak_ut_gt hgreen_el hσ_neumann hgreen_z hdiss_eq hd_sum hint1 hint8
    hint_lap).congr_of_eventuallyEq hev

end RegularizedEnergies

/-! ### 3. Dynamic and Friction-Regularized Elasticity -/

section DynamicFrictionElasticity

variable {d : ℕ}

/-- Kinetic energy `\frac{1}{2} \int_\Omega \rho |\partial_t u|^2 \, dx` (`\label{Subsec:trqs}`,
line 951). -/
noncomputable def regKineticEnergy (Ω : Set (EuclideanSpace ℝ (Fin d))) (ρ : ℝ)
    (ut : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ∫ x in Ω, ρ * ‖ut x‖ ^ 2

/-- Unfolding identity for `regKineticEnergy`. -/
theorem regKineticEnergy_def (Ω : Set (EuclideanSpace ℝ (Fin d))) (ρ : ℝ)
    (ut : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    regKineticEnergy Ω ρ ut = (1 / 2 : ℝ) * ∫ x in Ω, ρ * ‖ut x‖ ^ 2 := by rfl

/-- At zero density `\rho = 0`, `regKineticEnergy` vanishes identically. -/
@[simp, grind =]
theorem regKineticEnergy_zero_density (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ut : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    regKineticEnergy Ω 0 ut = 0 := by simp [regKineticEnergy_def]

/-- **Dynamic & Friction-Regularized F-PFM Energy Dissipation Identity (`\label{Subsec:trqs}`,
line 951)**: for `\rho \partial_{tt} u + \alpha_u \partial_t u - \mathrm{div}((1 - z)^2 \sigma[u])`
`= f(t)`, `\frac{d}{dt}(\mathcal{E}_{kin} + \mathcal{E}_{el} + \mathcal{E}_s) =`
`-\alpha_u \int_\Omega |\partial_t u|^2 \, dx - \alpha \int_\Omega |\partial_t z|^2 \, dx`
`+ \dot{\mathcal{F}}(t, u(t), z(t))`. -/
theorem hasDerivAt_regDynamicEnergy_fpfm {C : FourthOrderTensor (Fin d)}
    {Ω Γ ΓD ΓN ΓN0 : Set (EuclideanSpace ℝ (Fin d))}
    {f q : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {μD μN μΓ : Measure (EuclideanSpace ℝ (Fin d))}
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {ρ αu α Gc ε t : ℝ}
    {u ut utt ft gt qt : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {divStress : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {z zt : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hα : 0 < α) (hΓ : MeasurableSet Γ) (hΓD : MeasurableSet ΓD) (hΓN : MeasurableSet ΓN)
    (hq0 : ∀ x ∈ ΓN0, q t x = 0) (hz0_ΓN1 : ∀ x ∈ ΓN \ ΓN0, z t x = 0) (hΓN1_sub : ΓN \ ΓN0 ⊆ Γ)
    (hz_neumann : ∀ x ∈ Γ \ (ΓN \ ΓN0), ⟪scalarGrad (z t) x, ν x⟫_ℝ = 0)
    (hzt_dirichlet : ∀ x ∈ ΓN \ ΓN0, zt t x = 0) (hut_dirichlet : ∀ x ∈ ΓD, ut t x = gt t x)
    (hdyn : ∀ x, ρ • utt t x + αu • ut t x - divStress x = f t x)
    (hgreen_dyn :
      ∫ x in Ω, (1 - z t x) ^ 2 * ⟪pfmStress C (u t) x, pfmStrain (ut t) x⟫_ℝ =
        -(∫ x in Ω, ⟪divStress x, ut t x⟫_ℝ) +
          (∫ x in ΓD,
            ⟪ut t x, (1 - z t x) ^ 2 • (pfmStress C (u t) x).toEuclideanLin (ν x)⟫_ℝ ∂μD) +
          ∫ x in ΓN, ⟪ut t x, (1 - z t x) ^ 2 • (pfmStress C (u t) x).toEuclideanLin (ν x)⟫_ℝ ∂μN)
    (hσ_neumann : ∀ x ∈ ΓN, (pfmStress C (u t) x).toEuclideanLin (ν x) = q t x)
    (hgreen_z :
      ∫ x in Ω, ⟪scalarGrad (z t) x, scalarGrad (zt t) x⟫_ℝ =
        -(∫ x in Ω, scalarLaplacian (z t) x * zt t x) +
          ∫ x in Γ, ⟪scalarGrad (z t) x, ν x⟫_ℝ * zt t x ∂μΓ)
    (hfpfm_z : ∀ x,
      α * zt t x = posPart (Gc * ε * scalarLaplacian (z t) x - (Gc / ε) * z t x +
        (1 - z t x) * ⟪pfmStress C (u t) x, pfmStrain (u t) x⟫_ℝ))
    (hd_kin : HasDerivAt (fun s ↦ ∫ x in Ω, ρ * ‖ut s x‖ ^ 2)
      (∫ x in Ω, 2 * ρ * ⟪utt t x, ut t x⟫_ℝ) t)
    (hd_sum : HasDerivAt
      (fun s ↦ regElasticEnergy C Ω ΓN f q μN s (u s) (z s) + regSurfaceEnergy Ω Gc ε (z s))
      (-(∫ x in Ω, (1 - z t x) * zt t x * ⟪pfmStress C (u t) x, pfmStrain (u t) x⟫_ℝ) +
        (∫ x in Ω, (1 - z t x) ^ 2 * ⟪pfmStress C (u t) x, pfmStrain (ut t) x⟫_ℝ) -
        (∫ x in Ω, ⟪ft t x, u t x⟫_ℝ) - (∫ x in Ω, ⟪f t x, ut t x⟫_ℝ) -
        (∫ x in ΓN, ⟪qt t x, u t x⟫_ℝ ∂μN) - (∫ x in ΓN, ⟪q t x, ut t x⟫_ℝ ∂μN) +
        (∫ x in Ω, Gc * ε * ⟪scalarGrad (z t) x, scalarGrad (zt t) x⟫_ℝ) +
        ∫ x in Ω, (Gc / ε) * z t x * zt t x) t)
    (hint_kin : IntegrableOn (fun x ↦ ρ * ⟪utt t x, ut t x⟫_ℝ) Ω)
    (hint_div : IntegrableOn (fun x ↦ ⟪divStress x, ut t x⟫_ℝ) Ω)
    (hint4 : IntegrableOn (fun x ↦ ⟪f t x, ut t x⟫_ℝ) Ω)
    (hint1 : IntegrableOn
      (fun x ↦ (1 - z t x) * zt t x * ⟪pfmStress C (u t) x, pfmStrain (u t) x⟫_ℝ) Ω)
    (hint8 : IntegrableOn (fun x ↦ (Gc / ε) * z t x * zt t x) Ω)
    (hint_lap : IntegrableOn (fun x ↦ Gc * ε * (scalarLaplacian (z t) x * zt t x)) Ω) :
    HasDerivAt
      (fun s ↦ regKineticEnergy Ω ρ (ut s) +
        regElasticEnergy C Ω ΓN f q μN s (u s) (z s) + regSurfaceEnergy Ω Gc ε (z s))
      (((-αu * ∫ x in Ω, ‖ut t x‖ ^ 2) - (α * ∫ x in Ω, (zt t x) ^ 2)) +
        regEnergyInjectionRate C Ω ΓD ΓN ft gt qt μD μN ν t (u t) (z t)) t := by
  have hd_tot := (hd_kin.const_mul (1 / 2 : ℝ)).add hd_sum
  have heq_fn :
      ((fun s ↦ (1 / 2 : ℝ) * ∫ x in Ω, ρ * ‖ut s x‖ ^ 2) +
        fun s ↦ regElasticEnergy C Ω ΓN f q μN s (u s) (z s) + regSurfaceEnergy Ω Gc ε (z s)) =
      fun s ↦ regKineticEnergy Ω ρ (ut s) +
        regElasticEnergy C Ω ΓN f q μN s (u s) (z s) + regSurfaceEnergy Ω Gc ε (z s) := by
    ext s; simp only [Pi.add_apply, regKineticEnergy_def]; ring
  rw [heq_fn] at hd_tot
  refine hd_tot.congr_deriv ?_
  have hkin_eq : (1 / 2 : ℝ) * ∫ x in Ω, 2 * ρ * ⟪utt t x, ut t x⟫_ℝ =
      ∫ x in Ω, ρ * ⟪utt t x, ut t x⟫_ℝ := by
    have hpt : ∀ x, 2 * ρ * ⟪utt t x, ut t x⟫_ℝ = 2 * (ρ * ⟪utt t x, ut t x⟫_ℝ) := fun _ ↦ by ring
    simp_rw [hpt]; rw [integral_const_mul 2]; ring
  have hΓD_eq :
      ∫ x in ΓD, ⟪ut t x, (1 - z t x) ^ 2 • (pfmStress C (u t) x).toEuclideanLin (ν x)⟫_ℝ ∂μD =
        ∫ x in ΓD, ⟪gt t x, (1 - z t x) ^ 2 • (pfmStress C (u t) x).toEuclideanLin (ν x)⟫_ℝ ∂μD :=
    setIntegral_congr_fun hΓD fun x hx ↦ by rw [hut_dirichlet x hx]
  have hΓN_eq :
      ∫ x in ΓN, ⟪ut t x, (1 - z t x) ^ 2 • (pfmStress C (u t) x).toEuclideanLin (ν x)⟫_ℝ ∂μN =
        ∫ x in ΓN, ⟪q t x, ut t x⟫_ℝ ∂μN :=
    setIntegral_congr_fun hΓN fun x hx ↦ by
      rw [traction_eq_on_neumann hq0 hz0_ΓN1 hσ_neumann x hx, real_inner_comm]
  have hmom_pt : ∀ x,
      ρ * ⟪utt t x, ut t x⟫_ℝ - ⟪divStress x, ut t x⟫_ℝ - ⟪f t x, ut t x⟫_ℝ =
        (-αu) * ‖ut t x‖ ^ 2 := fun x ↦ by
    have h1 : ⟪ρ • utt t x + αu • ut t x - divStress x, ut t x⟫_ℝ = ⟪f t x, ut t x⟫_ℝ := by
      rw [hdyn x]
    rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq] at h1
    linarith
  have hmom_int :
      (∫ x in Ω, ρ * ⟪utt t x, ut t x⟫_ℝ) - (∫ x in Ω, ⟪divStress x, ut t x⟫_ℝ) -
        ∫ x in Ω, ⟪f t x, ut t x⟫_ℝ = (-αu) * ∫ x in Ω, ‖ut t x‖ ^ 2 := by
    have hsub1 := integral_sub hint_kin hint_div
    have hsub2 := integral_sub (hint_kin.sub hint_div) hint4
    dsimp only [Pi.sub_apply] at hsub1 hsub2
    rw [← hsub1, ← hsub2, ← integral_const_mul (-αu)]
    exact integral_congr_ae (Filter.Eventually.of_forall hmom_pt)
  have hbnd_z : ∫ x in Γ, ⟪scalarGrad (z t) x, ν x⟫_ℝ * zt t x ∂μΓ = 0 := by
    rw [setIntegral_congr_fun hΓ (phase_boundary_zero_of_split hΓN1_sub hz_neumann hzt_dirichlet),
      integral_zero]
  have hbulk_z :
      ∫ x in Ω, Gc * ε * ⟪scalarGrad (z t) x, scalarGrad (zt t) x⟫_ℝ =
        -(Gc * ε * ∫ x in Ω, scalarLaplacian (z t) x * zt t x) := by
    rw [integral_const_mul (Gc * ε), hgreen_z, hbnd_z, add_zero]; ring
  have hdiss_eq :
      ∫ x in Ω, (Gc * ε * scalarLaplacian (z t) x - (Gc / ε) * z t x +
          (1 - z t x) * ⟪pfmStress C (u t) x, pfmStrain (u t) x⟫_ℝ) * zt t x =
      α * ∫ x in Ω, (zt t x) ^ 2 := by
    rw [← integral_const_mul α]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦
      mul_eq_smul_sq_of_smul_eq_posPart hα (hfpfm_z x))
  rw [hkin_eq, hgreen_dyn, hΓD_eq, hΓN_eq, hbulk_z, regEnergyInjectionRate_def]
  have hcombine := phase_bulk_integral_eq hint1 hint8 hint_lap
  rw [hdiss_eq] at hcombine; linarith [hmom_int]

/-- **Quasi-Stationary Friction-Regularized F-PFM Energy Dissipation Identity
(`\label{Subsec:trqs}`, lines 964–973)**: specializing `hasDerivAt_regDynamicEnergy_fpfm` to
negligible inertia `\rho = 0` and positive contact friction `\alpha_u > 0` yields
`\frac{d}{dt}(\mathcal{E}_{el} + \mathcal{E}_s) = -\alpha_u \int_\Omega |\partial_t u|^2 \, dx`
`- \alpha \int_\Omega |\partial_t z|^2 \, dx + \dot{\mathcal{F}}(t, u(t), z(t))`. -/
theorem hasDerivAt_regEnergy_friction_fpfm {C : FourthOrderTensor (Fin d)}
    {Ω Γ ΓD ΓN ΓN0 : Set (EuclideanSpace ℝ (Fin d))}
    {f q : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {μD μN μΓ : Measure (EuclideanSpace ℝ (Fin d))}
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {αu α Gc ε t : ℝ}
    {u ut ft gt qt : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {divStress : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {z zt : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hα : 0 < α) (hΓ : MeasurableSet Γ) (hΓD : MeasurableSet ΓD) (hΓN : MeasurableSet ΓN)
    (hq0 : ∀ x ∈ ΓN0, q t x = 0) (hz0_ΓN1 : ∀ x ∈ ΓN \ ΓN0, z t x = 0) (hΓN1_sub : ΓN \ ΓN0 ⊆ Γ)
    (hz_neumann : ∀ x ∈ Γ \ (ΓN \ ΓN0), ⟪scalarGrad (z t) x, ν x⟫_ℝ = 0)
    (hzt_dirichlet : ∀ x ∈ ΓN \ ΓN0, zt t x = 0) (hut_dirichlet : ∀ x ∈ ΓD, ut t x = gt t x)
    (hfric : ∀ x, αu • ut t x - divStress x = f t x)
    (hgreen_dyn :
      ∫ x in Ω, (1 - z t x) ^ 2 * ⟪pfmStress C (u t) x, pfmStrain (ut t) x⟫_ℝ =
        -(∫ x in Ω, ⟪divStress x, ut t x⟫_ℝ) +
          (∫ x in ΓD,
            ⟪ut t x, (1 - z t x) ^ 2 • (pfmStress C (u t) x).toEuclideanLin (ν x)⟫_ℝ ∂μD) +
          ∫ x in ΓN, ⟪ut t x, (1 - z t x) ^ 2 • (pfmStress C (u t) x).toEuclideanLin (ν x)⟫_ℝ ∂μN)
    (hσ_neumann : ∀ x ∈ ΓN, (pfmStress C (u t) x).toEuclideanLin (ν x) = q t x)
    (hgreen_z :
      ∫ x in Ω, ⟪scalarGrad (z t) x, scalarGrad (zt t) x⟫_ℝ =
        -(∫ x in Ω, scalarLaplacian (z t) x * zt t x) +
          ∫ x in Γ, ⟪scalarGrad (z t) x, ν x⟫_ℝ * zt t x ∂μΓ)
    (hfpfm_z : ∀ x,
      α * zt t x = posPart (Gc * ε * scalarLaplacian (z t) x - (Gc / ε) * z t x +
        (1 - z t x) * ⟪pfmStress C (u t) x, pfmStrain (u t) x⟫_ℝ))
    (hd_sum : HasDerivAt
      (fun s ↦ regElasticEnergy C Ω ΓN f q μN s (u s) (z s) + regSurfaceEnergy Ω Gc ε (z s))
      (-(∫ x in Ω, (1 - z t x) * zt t x * ⟪pfmStress C (u t) x, pfmStrain (u t) x⟫_ℝ) +
        (∫ x in Ω, (1 - z t x) ^ 2 * ⟪pfmStress C (u t) x, pfmStrain (ut t) x⟫_ℝ) -
        (∫ x in Ω, ⟪ft t x, u t x⟫_ℝ) - (∫ x in Ω, ⟪f t x, ut t x⟫_ℝ) -
        (∫ x in ΓN, ⟪qt t x, u t x⟫_ℝ ∂μN) - (∫ x in ΓN, ⟪q t x, ut t x⟫_ℝ ∂μN) +
        (∫ x in Ω, Gc * ε * ⟪scalarGrad (z t) x, scalarGrad (zt t) x⟫_ℝ) +
        ∫ x in Ω, (Gc / ε) * z t x * zt t x) t)
    (hint_div : IntegrableOn (fun x ↦ ⟪divStress x, ut t x⟫_ℝ) Ω)
    (hint4 : IntegrableOn (fun x ↦ ⟪f t x, ut t x⟫_ℝ) Ω)
    (hint1 : IntegrableOn
      (fun x ↦ (1 - z t x) * zt t x * ⟪pfmStress C (u t) x, pfmStrain (u t) x⟫_ℝ) Ω)
    (hint8 : IntegrableOn (fun x ↦ (Gc / ε) * z t x * zt t x) Ω)
    (hint_lap : IntegrableOn (fun x ↦ Gc * ε * (scalarLaplacian (z t) x * zt t x)) Ω) :
    HasDerivAt
      (fun s ↦ regElasticEnergy C Ω ΓN f q μN s (u s) (z s) + regSurfaceEnergy Ω Gc ε (z s))
      (((-αu * ∫ x in Ω, ‖ut t x‖ ^ 2) - (α * ∫ x in Ω, (zt t x) ^ 2)) +
        regEnergyInjectionRate C Ω ΓD ΓN ft gt qt μD μN ν t (u t) (z t)) t := by
  let utt0 : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun _ _ ↦ 0
  have hd_kin0 : HasDerivAt (fun s : ℝ ↦ ∫ x in Ω, (0 : ℝ) * ‖ut s x‖ ^ 2)
      (∫ x in Ω, 2 * (0 : ℝ) * ⟪utt0 t x, ut t x⟫_ℝ) t := by
    simp only [utt0, zero_mul, mul_zero, integral_zero]; exact hasDerivAt_const t (0 : ℝ)
  have h0 := hasDerivAt_regDynamicEnergy_fpfm (ρ := 0) (utt := utt0)
    hα hΓ hΓD hΓN hq0 hz0_ΓN1 hΓN1_sub hz_neumann hzt_dirichlet hut_dirichlet
    (fun x ↦ by simpa [utt0] using hfric x) hgreen_dyn hσ_neumann hgreen_z hfpfm_z
    hd_kin0 hd_sum (by simp) hint_div hint4 hint1 hint8 hint_lap
  simpa [regKineticEnergy_zero_density] using h0

end DynamicFrictionElasticity

end Papers.arxiv_2311_00730
