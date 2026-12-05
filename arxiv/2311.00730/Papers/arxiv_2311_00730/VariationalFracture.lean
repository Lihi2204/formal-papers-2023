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
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2311_00730.VelocityLaw
public import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quasi-Static Variational Fracture, Energy Release Rate, and Energy Dissipation Identity

Formalization under standard Lean axioms of Section 2 and Theorem
`\ref{th-edi}` (`\eqref{edi}`) from Subsection 3.2 of `arXiv:2311.00730`:

1. **Linearized kinematics, stress, and stored strain energy**: `linearStrain`, `linearStress`,
   `strainEnergyDensity`, major-symmetry reciprocity (`inner_applyMatrix_comm`,
   `inner_linearStress_linearStrain_comm`), quadratic expansion (`strainEnergyDensity_add`), and
   nonnegativity (`IsPosSemidefOnSymm`, `isPosSemidefOnSymm_isotropicElasticity`).
2. **Cracked-domain elastic energy, variational minimization, and monotonicity**:
   `admissibleDisplacements`, `testDisplacements`, `elasticEnergy` (`\eqref{Eel}`),
   `minElasticEnergy` (`\eqref{min}`), volume-nullity invariance of body-force integrals
   (`setIntegral_sdiff_eq_of_mem_admissibleCracks`), weak-equilibrium global minimization
   (`minElasticEnergy_eq_of_weak_equilibrium`), and energy decrease under crack growth
   (`minElasticEnergy_le_of_subset`, `minElasticEnergy_le_of_subset_of_minimizer`, `\eqref{mono}`).
3. **Fixed-crack energy conservation and energy profile**: `energyInjectionRate` (`\eqref{dotF}`),
   time-derivative identity along fixed-crack weak solutions
   (`hasDerivAt_minElasticEnergy_of_eq_energyInjectionRate`, `\eqref{dtE}`), `energyProfile`,
   `energyReleaseRate`, monotonicity (`antitoneOn_energyProfile`), nonnegativity
   (`energyReleaseRate_nonneg_of_antitoneOn`), and partial time derivative
   (`hasDerivAt_energyProfile_time`, `\eqref{dtEF}`).
4. **Total energy, Griffith theory, and velocity-dependent energy dissipation identity**:
   `totalEnergy` (`\eqref{Etot}`), `IsClassicalGriffithSol` (`\eqref{Griffith}`), chain-rule
   rate along a crack path (`hasDerivWithinAt_totalEnergy_crackPath`), classical Griffith energy
   conservation (`hasDerivWithinAt_totalEnergy_of_isClassicalGriffithSol`), and Theorem
   `\ref{th-edi}` (`hasDerivWithinAt_totalEnergy_of_isVelocityGriffithODESol`,
   `hasDerivWithinAt_totalEnergy_of_linear`, `\eqref{edi}`).
5. **Planar slit-crack elasticity benchmark**: non-degenerate uniaxial extension on `planarRect`
   with `planarSlit` (`d = 2`, `isotropicElasticity 1 1`) verifying joint non-vacuity.

## Main declarations

- `Papers.arxiv_2311_00730.linearStrain`, `Papers.arxiv_2311_00730.linearStress`,
  `Papers.arxiv_2311_00730.strainEnergyDensity`, `Papers.arxiv_2311_00730.IsPosSemidefOnSymm`,
  `Papers.arxiv_2311_00730.isPosSemidefOnSymm_isotropicElasticity`.
- `Papers.arxiv_2311_00730.admissibleDisplacements`,
  `Papers.arxiv_2311_00730.testDisplacements`, `Papers.arxiv_2311_00730.elasticEnergy`,
  `Papers.arxiv_2311_00730.minElasticEnergy`,
  `Papers.arxiv_2311_00730.minElasticEnergy_eq_of_weak_equilibrium`,
  `Papers.arxiv_2311_00730.minElasticEnergy_le_of_subset`,
  `Papers.arxiv_2311_00730.minElasticEnergy_le_of_subset_of_minimizer`.
- `Papers.arxiv_2311_00730.energyInjectionRate`,
  `Papers.arxiv_2311_00730.hasDerivAt_minElasticEnergy_of_eq_energyInjectionRate`,
  `Papers.arxiv_2311_00730.energyProfile`, `Papers.arxiv_2311_00730.antitoneOn_energyProfile`,
  `Papers.arxiv_2311_00730.energyReleaseRate`,
  `Papers.arxiv_2311_00730.energyReleaseRate_nonneg_of_antitoneOn`,
  `Papers.arxiv_2311_00730.hasDerivAt_energyProfile_time`.
- `Papers.arxiv_2311_00730.totalEnergy`, `Papers.arxiv_2311_00730.IsClassicalGriffithSol`,
  `Papers.arxiv_2311_00730.hasDerivWithinAt_totalEnergy_crackPath`,
  `Papers.arxiv_2311_00730.hasDerivWithinAt_totalEnergy_of_isClassicalGriffithSol`,
  `Papers.arxiv_2311_00730.hasDerivWithinAt_totalEnergy_of_isVelocityGriffithODESol`,
  `Papers.arxiv_2311_00730.hasDerivWithinAt_totalEnergy_of_linear`.
- `Papers.arxiv_2311_00730.planarStretch`,
  `Papers.arxiv_2311_00730.benchmark_planarSlit_variational_dissipation`.

## Source correspondence

- `V-dep-Gc-v7.tex` (`arXiv:2311.00730`):
  - Subsection 2.1: `\eqref{elas}`, `\eqref{ut}`, `\eqref{Eel}`,
    `\eqref{min}`, `\eqref{mono}`, `\eqref{dtE}`, `\eqref{dotF}`.
  - Subsection 2.2: energy profile `E(\ell, t)`, energy release rate
    `G(\ell, t)`, nonnegativity `G(\ell, t) \ge 0`, and `\eqref{dtEF}`.
  - Subsection 2.3: Griffith system `\eqref{Griffith}`, total energy
    `\eqref{Etot}`, and total energy balance.
  - Subsection 3.2: Theorem `\ref{th-edi}` (`\eqref{edi}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_00730

open MeasureTheory Elasticity Matrix
open scoped Matrix.Norms.Frobenius InnerProductSpace ENNReal

/-! ### 1. Linearized Strain, Cauchy Stress, and Stored Strain Energy Density -/

/-- Linearized infinitesimal strain tensor `e[u](x) = sym(Du(x))` of a displacement field
`u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)` at `x`. -/
noncomputable def linearStrain {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.infinitesimalStrain (Matrix.deformationMatrix u x)

/-- Unfolding identity for `linearStrain`. -/
theorem linearStrain_def {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    linearStrain u x = Matrix.infinitesimalStrain (Matrix.deformationMatrix u x) := by rfl

/-- The linearized strain tensor `linearStrain u x` is symmetric at every point `x`. -/
theorem isSymm_linearStrain {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : (linearStrain u x).IsSymm :=
  Matrix.isSymm_infinitesimalStrain _

@[simp]
theorem linearStrain_zero {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    linearStrain (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x = 0 := by
  ext i j
  simp [linearStrain_def, Matrix.deformationMatrix_def]

/-- Additivity of `linearStrain` at points where `u` and `v` are Fréchet differentiable. -/
theorem linearStrain_add {d : ℕ}
    {u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    linearStrain (u + v) x = linearStrain u x + linearStrain v x := by
  rw [linearStrain_def, linearStrain_def, linearStrain_def, Matrix.deformationMatrix_def,
    Matrix.deformationMatrix_def, Matrix.deformationMatrix_def, fderiv_add hu hv]
  have hadd : Matrix.toEuclideanLin.symm ((fderiv ℝ u x + fderiv ℝ v x :
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      Matrix.toEuclideanLin.symm (fderiv ℝ u x :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) +
      Matrix.toEuclideanLin.symm (fderiv ℝ v x :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :=
    map_add Matrix.toEuclideanLin.symm _ _
  rw [hadd, Matrix.infinitesimalStrain_add]

/-- Scalar multiplication rule for `linearStrain` at a Fréchet differentiable point. -/
theorem linearStrain_smul {d : ℕ} (c : ℝ)
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u x) :
    linearStrain (c • u) x = c • linearStrain u x := by
  rw [linearStrain_def, linearStrain_def, Matrix.deformationMatrix_def,
    Matrix.deformationMatrix_def, fderiv_const_smul hu c]
  have hsmul : Matrix.toEuclideanLin.symm ((c • fderiv ℝ u x :
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      c • Matrix.toEuclideanLin.symm (fderiv ℝ u x :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :=
    map_smul Matrix.toEuclideanLin.symm c _
  rw [hsmul, Matrix.infinitesimalStrain_def, Matrix.infinitesimalStrain_def,
    Matrix.transpose_smul, ← smul_add, smul_comm]

/-- Subtraction rule for `linearStrain` at points where `u` and `v` are Fréchet differentiable. -/
theorem linearStrain_sub {d : ℕ}
    {u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    linearStrain (u - v) x = linearStrain u x - linearStrain v x := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ v, linearStrain_add hu (hv.const_smul (-1 : ℝ)),
    linearStrain_smul (-1 : ℝ) hv, neg_one_smul, sub_eq_add_neg]

/-- Cauchy stress tensor `σ[u](x) = C : e[u](x)` induced by a fourth-order elasticity tensor `C`. -/
noncomputable def linearStress {d : ℕ} (C : FourthOrderTensor (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Elasticity.applyMatrix C (linearStrain u x)

/-- Unfolding identity for `linearStress`. -/
theorem linearStress_def {d : ℕ} (C : FourthOrderTensor (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    linearStress C u x = Elasticity.applyMatrix C (linearStrain u x) := by rfl

@[simp]
theorem linearStress_zero {d : ℕ} (C : FourthOrderTensor (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    linearStress C (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x = 0 := by
  rw [linearStress_def, linearStrain_zero, applyMatrix_zero_right]

/-- Additivity of `linearStress` at points where `u` and `v` are Fréchet differentiable. -/
theorem linearStress_add {d : ℕ} (C : FourthOrderTensor (Fin d))
    {u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    linearStress C (u + v) x = linearStress C u x + linearStress C v x := by
  rw [linearStress_def, linearStress_def, linearStress_def, linearStrain_add hu hv,
    applyMatrix_add_right]

/-- Scalar multiplication rule for `linearStress` at a Fréchet differentiable point. -/
theorem linearStress_smul {d : ℕ} (C : FourthOrderTensor (Fin d)) (c : ℝ)
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u x) :
    linearStress C (c • u) x = c • linearStress C u x := by
  rw [linearStress_def, linearStress_def, linearStrain_smul c hu, applyMatrix_smul_right]

/-- Stored elastic strain energy density `σ[u](x) : e[u](x)` in Frobenius inner product. -/
noncomputable def strainEnergyDensity {d : ℕ} (C : FourthOrderTensor (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪linearStress C u x, linearStrain u x⟫_ℝ

/-- Unfolding identity for `strainEnergyDensity`. -/
theorem strainEnergyDensity_def {d : ℕ} (C : FourthOrderTensor (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    strainEnergyDensity C u x = ⟪linearStress C u x, linearStrain u x⟫_ℝ := by rfl

@[simp]
theorem strainEnergyDensity_zero {d : ℕ} (C : FourthOrderTensor (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    strainEnergyDensity C (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x = 0 := by
  simp [strainEnergyDensity_def]

private lemma sum_comm_pairs {ι : Type*} [Fintype ι] (f : ι → ι → ι → ι → ℝ) :
    ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, f i j k l =
      ∑ k : ι, ∑ l : ι, ∑ i : ι, ∑ j : ι, f i j k l := by
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

/-- Under major symmetry `HasMajorSymm C`, double contraction is symmetric in the Frobenius
inner product: `⟪C : A, B⟫_ℝ = ⟪C : B, A⟫_ℝ`. -/
theorem inner_applyMatrix_comm {ι : Type*} [Fintype ι] {C : FourthOrderTensor ι}
    (hC : HasMajorSymm C) (A B : Matrix ι ι ℝ) :
    ⟪applyMatrix C A, B⟫_ℝ = ⟪applyMatrix C B, A⟫_ℝ := by
  simp only [frobenius_real_inner_eq_sum_mul, applyMatrix_apply, Finset.sum_mul]
  rw [sum_comm_pairs]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hasMajorSymm_iff.mp hC i j k l]
  ring

/-- Reciprocity `⟪σ[u](x), e[v](x)⟫_ℝ = ⟪σ[v](x), e[u](x)⟫_ℝ` under `HasMajorSymm C`. -/
theorem inner_linearStress_linearStrain_comm {d : ℕ} {C : FourthOrderTensor (Fin d)}
    (hC : HasMajorSymm C)
    (u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    ⟪linearStress C u x, linearStrain v x⟫_ℝ = ⟪linearStress C v x, linearStrain u x⟫_ℝ :=
  inner_applyMatrix_comm hC _ _

/-- Pointwise quadratic expansion of `strainEnergyDensity` under `HasMajorSymm C`. -/
theorem strainEnergyDensity_add {d : ℕ} {C : FourthOrderTensor (Fin d)} (hC : HasMajorSymm C)
    {u w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hu : DifferentiableAt ℝ u x) (hw : DifferentiableAt ℝ w x) :
    strainEnergyDensity C (u + w) x =
      strainEnergyDensity C u x + 2 * ⟪linearStress C u x, linearStrain w x⟫_ℝ +
        strainEnergyDensity C w x := by
  rw [strainEnergyDensity_def, linearStress_add C hu hw, linearStrain_add hu hw,
    inner_add_left, inner_add_right, inner_add_right, inner_linearStress_linearStrain_comm hC w u x]
  simp only [strainEnergyDensity_def]
  ring

/-- Positive semidefiniteness of a fourth-order elasticity tensor `C` on symmetric matrices. -/
def IsPosSemidefOnSymm {ι : Type*} [Fintype ι] (C : FourthOrderTensor ι) : Prop :=
  ∀ A : Matrix ι ι ℝ, A.IsSymm → 0 ≤ ⟪applyMatrix C A, A⟫_ℝ

/-- Unfolding identity for `IsPosSemidefOnSymm`. -/
theorem isPosSemidefOnSymm_def {ι : Type*} [Fintype ι] (C : FourthOrderTensor ι) :
    IsPosSemidefOnSymm C = ∀ A : Matrix ι ι ℝ, A.IsSymm → 0 ≤ ⟪applyMatrix C A, A⟫_ℝ := by rfl

@[simp, grind =]
theorem isPosSemidefOnSymm_iff {ι : Type*} [Fintype ι] {C : FourthOrderTensor ι} :
    IsPosSemidefOnSymm C ↔ ∀ A : Matrix ι ι ℝ, A.IsSymm → 0 ≤ ⟪applyMatrix C A, A⟫_ℝ := by rfl

/-- When `IsPosSemidefOnSymm C` holds, the stored strain energy density is everywhere
nonnegative. -/
theorem IsPosSemidefOnSymm.strainEnergyDensity_nonneg {d : ℕ} {C : FourthOrderTensor (Fin d)}
    (hC : IsPosSemidefOnSymm C)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ strainEnergyDensity C u x :=
  hC _ (isSymm_linearStrain u x)

/-- Exact spherical-deviatoric energy identity for `isotropicElasticity κ μ` on any symmetric
matrix `A`: `⟪L(κ, μ) : A, A⟫_ℝ = κ * (tr A)^2 + 2 μ * ‖dev A‖^2`. -/
theorem inner_applyMatrix_isotropicElasticity_of_isSymm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (κ μ : ℝ) {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    ⟪applyMatrix (isotropicElasticity κ μ) A, A⟫_ℝ =
      κ * A.trace ^ 2 + (2 * μ) * ‖deviatoric A‖ ^ 2 := by
  by_cases hne : Nonempty ι
  · have hd : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [isotropicElasticity_def, applyMatrix_isotropicTensor_of_isSymm _ _ hA, inner_add_left,
      frobenius_inner_smul_left, frobenius_inner_smul_left, RCLike.conj_to_real,
      RCLike.conj_to_real, frobenius_real_inner_eq_sum_mul]
    have htr : ∑ i : ι, ∑ j : ι, (1 : Matrix ι ι ℝ) i j * A i j = A.trace := by
      rw [Matrix.trace]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Ne.symm hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hdev : ⟪deviatoric A, A⟫_ℝ = ‖deviatoric A‖ ^ 2 := by
      rw [frobenius_inner_deviatoric_left, real_inner_self_eq_norm_sq]
    rw [htr, hdev]
    field_simp [hd]
  · have hemp : IsEmpty ι := not_nonempty_iff.mp hne
    have hA0 : A = 0 := by ext i; exact hemp.elim i
    simp [hA0]

/-- For nonnegative bulk and shear moduli `0 ≤ κ` and `0 ≤ μ`, `isotropicElasticity κ μ` is
positive semidefinite on symmetric matrices. -/
theorem isPosSemidefOnSymm_isotropicElasticity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ μ : ℝ} (hκ : 0 ≤ κ) (hμ : 0 ≤ μ) :
    IsPosSemidefOnSymm (isotropicElasticity κ μ : FourthOrderTensor ι) := by
  intro A hA
  rw [inner_applyMatrix_isotropicElasticity_of_isSymm κ μ hA]
  positivity

/-! ### 2. Admissible Displacements, Elastic Energy, Minimization, and Monotonicity -/

/-- Kinematical space `V(g; S)` of `C^1` displacements on `Ω \ S` agreeing with `g` on `ΓD`. -/
def admissibleDisplacements {d : ℕ}
    (Ω ΓD S : Set (EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :=
  {v | ContDiffOn ℝ 1 v (Ω \ S) ∧ Set.EqOn v g ΓD}

/-- Unfolding identity for `admissibleDisplacements`. -/
theorem admissibleDisplacements_def {d : ℕ}
    (Ω ΓD S : Set (EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    admissibleDisplacements Ω ΓD S g =
      {v | ContDiffOn ℝ 1 v (Ω \ S) ∧ Set.EqOn v g ΓD} := by rfl

@[simp, grind =]
theorem mem_admissibleDisplacements_iff {d : ℕ}
    {Ω ΓD S : Set (EuclideanSpace ℝ (Fin d))}
    {g v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    v ∈ admissibleDisplacements Ω ΓD S g ↔ ContDiffOn ℝ 1 v (Ω \ S) ∧ Set.EqOn v g ΓD := by rfl

/-- Test displacement space `V(0; S)` of `C^1` displacements on `Ω \ S` vanishing on `ΓD`. -/
def testDisplacements {d : ℕ}
    (Ω ΓD S : Set (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :=
  admissibleDisplacements Ω ΓD S 0

/-- Unfolding identity for `testDisplacements`. -/
theorem testDisplacements_def {d : ℕ}
    (Ω ΓD S : Set (EuclideanSpace ℝ (Fin d))) :
    testDisplacements Ω ΓD S = admissibleDisplacements Ω ΓD S 0 := by rfl

@[simp, grind =]
theorem mem_testDisplacements_iff {d : ℕ}
    {Ω ΓD S : Set (EuclideanSpace ℝ (Fin d))}
    {w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    w ∈ testDisplacements Ω ΓD S ↔ ContDiffOn ℝ 1 w (Ω \ S) ∧ Set.EqOn w 0 ΓD := by rfl

/-- Zero displacement belongs to `testDisplacements Ω ΓD S`. -/
theorem zero_mem_testDisplacements {d : ℕ}
    (Ω ΓD S : Set (EuclideanSpace ℝ (Fin d))) :
    (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) ∈ testDisplacements Ω ΓD S :=
  ⟨contDiffOn_const, fun _ _ ↦ rfl⟩

/-- Adding a test displacement preserves `admissibleDisplacements Ω ΓD S g`. -/
theorem add_mem_admissibleDisplacements {d : ℕ}
    {Ω ΓD S : Set (EuclideanSpace ℝ (Fin d))}
    {u w g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ admissibleDisplacements Ω ΓD S g) (hw : w ∈ testDisplacements Ω ΓD S) :
    u + w ∈ admissibleDisplacements Ω ΓD S g :=
  ⟨hu.1.add hw.1, fun x hx ↦ by simp [hu.2 hx, hw.2 hx]⟩

/-- The difference of two displacements in `admissibleDisplacements Ω ΓD S g` belongs to
`testDisplacements Ω ΓD S`. -/
theorem sub_mem_testDisplacements {d : ℕ}
    {Ω ΓD S : Set (EuclideanSpace ℝ (Fin d))}
    {u v g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ admissibleDisplacements Ω ΓD S g) (hv : v ∈ admissibleDisplacements Ω ΓD S g) :
    v - u ∈ testDisplacements Ω ΓD S :=
  ⟨hv.1.sub hu.1, fun x hx ↦ by simp [hv.2 hx, hu.2 hx]⟩

/-- Enlarging the crack `S ⊆ S'` enlarges `admissibleDisplacements Ω ΓD S g`. -/
theorem admissibleDisplacements_antitone_crack {d : ℕ}
    {Ω ΓD S S' : Set (EuclideanSpace ℝ (Fin d))}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hsub : S ⊆ S') :
    admissibleDisplacements Ω ΓD S g ⊆ admissibleDisplacements Ω ΓD S' g :=
  fun _ hv ↦ ⟨hv.1.mono (Set.sdiff_subset_sdiff_right hsub), hv.2⟩

/-- Total potential elastic energy `E_{el}(t, v; S)` of a displacement `v` at time `t`
(`\eqref{Eel}`):
`(1/2) ∫_{Ω \ S} σ[v] : e[v] dx - ∫_Ω f(t) · v dx - ∫_{ΓN} q(t) · v dμN`. -/
noncomputable def elasticEnergy {d : ℕ} (C : FourthOrderTensor (Fin d))
    (Ω ΓN : Set (EuclideanSpace ℝ (Fin d)))
    (f q : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μN : Measure (EuclideanSpace ℝ (Fin d))) (t : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (S : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  (1 / 2 : ℝ) * (∫ x in Ω \ S, strainEnergyDensity C v x) -
    (∫ x in Ω, ⟪f t x, v x⟫_ℝ) - (∫ x in ΓN, ⟪q t x, v x⟫_ℝ ∂μN)

/-- Unfolding identity for `elasticEnergy`. -/
theorem elasticEnergy_def {d : ℕ} (C : FourthOrderTensor (Fin d))
    (Ω ΓN : Set (EuclideanSpace ℝ (Fin d)))
    (f q : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μN : Measure (EuclideanSpace ℝ (Fin d))) (t : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    elasticEnergy C Ω ΓN f q μN t v S =
      (1 / 2 : ℝ) * (∫ x in Ω \ S, strainEnergyDensity C v x) -
        (∫ x in Ω, ⟪f t x, v x⟫_ℝ) - (∫ x in ΓN, ⟪q t x, v x⟫_ℝ ∂μN) := by rfl

/-- Minimum elastic energy `E_{el}^*(t; S) := inf_{v ∈ V(g(t); S)} E_{el}(t, v; S)`
(`\eqref{min}`). -/
noncomputable def minElasticEnergy {d : ℕ} (C : FourthOrderTensor (Fin d))
    (Ω ΓD ΓN : Set (EuclideanSpace ℝ (Fin d)))
    (g f q : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μN : Measure (EuclideanSpace ℝ (Fin d))) (t : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sInf ((fun v ↦ elasticEnergy C Ω ΓN f q μN t v S) '' admissibleDisplacements Ω ΓD S (g t))

/-- Unfolding identity for `minElasticEnergy`. -/
theorem minElasticEnergy_def {d : ℕ} (C : FourthOrderTensor (Fin d))
    (Ω ΓD ΓN : Set (EuclideanSpace ℝ (Fin d)))
    (g f q : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μN : Measure (EuclideanSpace ℝ (Fin d))) (t : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    minElasticEnergy C Ω ΓD ΓN g f q μN t S =
      sInf ((fun v ↦ elasticEnergy C Ω ΓN f q μN t v S) ''
        admissibleDisplacements Ω ΓD S (g t)) := by rfl

/-- Since an admissible crack `S ∈ admissibleCracks Ω ΓD` has zero Lebesgue volume, integrating
over `Ω \ S` agrees with integrating over `Ω`. -/
theorem setIntegral_sdiff_eq_of_mem_admissibleCracks {d : ℕ} [NeZero d]
    {Ω ΓD S : Set (EuclideanSpace ℝ (Fin d))} (hS : S ∈ admissibleCracks Ω ΓD)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ x in Ω \ S, h x = ∫ x in Ω, h x := by
  refine setIntegral_congr_set ?_
  have hnull : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), x ∉ S :=
    ae_iff.mpr (by simpa using volume_eq_zero_of_mem_admissibleCracks hS)
  filter_upwards [hnull] with x hx
  simp [hx]

/-- Quadratic variation identity for `elasticEnergy` at `u + w` when `S ∈ admissibleCracks Ω ΓD`
and `HasMajorSymm C`. -/
theorem elasticEnergy_add {d : ℕ} [NeZero d] {C : FourthOrderTensor (Fin d)}
    (hC : HasMajorSymm C) {Ω ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    {f q : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {μN : Measure (EuclideanSpace ℝ (Fin d))} {t : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : S ∈ admissibleCracks Ω ΓD)
    {u w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu_diff : ContDiffOn ℝ 1 u (Ω \ S)) (hw_diff : ContDiffOn ℝ 1 w (Ω \ S))
    (hu_int : IntegrableOn (strainEnergyDensity C u) (Ω \ S))
    (huw_int : IntegrableOn (fun x ↦ ⟪linearStress C u x, linearStrain w x⟫_ℝ) (Ω \ S))
    (hw_int : IntegrableOn (strainEnergyDensity C w) (Ω \ S))
    (hfu_int : IntegrableOn (fun x ↦ ⟪f t x, u x⟫_ℝ) Ω)
    (hfw_int : IntegrableOn (fun x ↦ ⟪f t x, w x⟫_ℝ) Ω)
    (hqu_int : IntegrableOn (fun x ↦ ⟪q t x, u x⟫_ℝ) ΓN μN)
    (hqw_int : IntegrableOn (fun x ↦ ⟪q t x, w x⟫_ℝ) ΓN μN) :
    elasticEnergy C Ω ΓN f q μN t (u + w) S =
      elasticEnergy C Ω ΓN f q μN t u S +
        ((∫ x in Ω \ S, ⟪linearStress C u x, linearStrain w x⟫_ℝ) -
          (∫ x in Ω \ S, ⟪f t x, w x⟫_ℝ) - (∫ x in ΓN, ⟪q t x, w x⟫_ℝ ∂μN)) +
        (1 / 2 : ℝ) * (∫ x in Ω \ S, strainEnergyDensity C w x) := by
  have hOpen : IsOpen (Ω \ S) := (mem_admissibleCracks_iff.mp hS).2.1
  have hstrain :
      ∫ x in Ω \ S, strainEnergyDensity C (u + w) x =
        ∫ x in Ω \ S,
          (strainEnergyDensity C u x + 2 * ⟪linearStress C u x, linearStrain w x⟫_ℝ +
            strainEnergyDensity C w x) := by
    refine setIntegral_congr_fun hOpen.measurableSet fun x hx ↦ ?_
    have hux : DifferentiableAt ℝ u x :=
      (hu_diff.differentiableOn one_ne_zero x hx).differentiableAt (hOpen.mem_nhds hx)
    have hwx : DifferentiableAt ℝ w x :=
      (hw_diff.differentiableOn one_ne_zero x hx).differentiableAt (hOpen.mem_nhds hx)
    exact strainEnergyDensity_add hC hux hwx
  have hstrain_split :
      ∫ x in Ω \ S,
        (strainEnergyDensity C u x + 2 * ⟪linearStress C u x, linearStrain w x⟫_ℝ +
          strainEnergyDensity C w x) =
      (∫ x in Ω \ S, strainEnergyDensity C u x) +
        2 * (∫ x in Ω \ S, ⟪linearStress C u x, linearStrain w x⟫_ℝ) +
        (∫ x in Ω \ S, strainEnergyDensity C w x) := by
    have h12 :
        ∫ x in Ω \ S,
          (strainEnergyDensity C u x + 2 * ⟪linearStress C u x, linearStrain w x⟫_ℝ) =
        (∫ x in Ω \ S, strainEnergyDensity C u x) +
          2 * (∫ x in Ω \ S, ⟪linearStress C u x, linearStrain w x⟫_ℝ) := by
      simpa [integral_const_mul] using integral_add hu_int (huw_int.const_mul 2)
    have h123 :
        ∫ x in Ω \ S,
          (strainEnergyDensity C u x + 2 * ⟪linearStress C u x, linearStrain w x⟫_ℝ +
            strainEnergyDensity C w x) =
        (∫ x in Ω \ S,
          (strainEnergyDensity C u x + 2 * ⟪linearStress C u x, linearStrain w x⟫_ℝ)) +
          (∫ x in Ω \ S, strainEnergyDensity C w x) := by
      simpa using integral_add (hu_int.add (huw_int.const_mul 2)) hw_int
    rw [h123, h12]
  have hf_split :
      ∫ x in Ω, ⟪f t x, (u + w) x⟫_ℝ =
        (∫ x in Ω, ⟪f t x, u x⟫_ℝ) + (∫ x in Ω \ S, ⟪f t x, w x⟫_ℝ) := by
    have hpt : (fun x ↦ ⟪f t x, (u + w) x⟫_ℝ) =
        fun x ↦ ⟪f t x, u x⟫_ℝ + ⟪f t x, w x⟫_ℝ := by
      ext x; simp [inner_add_right]
    rw [hpt, integral_add hfu_int hfw_int, setIntegral_sdiff_eq_of_mem_admissibleCracks hS]
  have hq_split :
      ∫ x in ΓN, ⟪q t x, (u + w) x⟫_ℝ ∂μN =
        (∫ x in ΓN, ⟪q t x, u x⟫_ℝ ∂μN) + (∫ x in ΓN, ⟪q t x, w x⟫_ℝ ∂μN) := by
    have hpt : (fun x ↦ ⟪q t x, (u + w) x⟫_ℝ) =
        fun x ↦ ⟪q t x, u x⟫_ℝ + ⟪q t x, w x⟫_ℝ := by
      ext x; simp [inner_add_right]
    rw [hpt, integral_add hqu_int hqw_int]
  rw [elasticEnergy_def, elasticEnergy_def, hstrain, hstrain_split, hf_split, hq_split]
  ring

/-- Variational characterization (`\eqref{ut}`–`\eqref{min}`): any weak equilibrium solution
`u ∈ admissibleDisplacements Ω ΓD S (g t)` globally minimizes `elasticEnergy C Ω ΓN f q μN t · S`
over `admissibleDisplacements Ω ΓD S (g t)` when `C` has major symmetry and positive
semidefinite strain energy. -/
theorem minElasticEnergy_eq_of_weak_equilibrium {d : ℕ} [NeZero d]
    {C : FourthOrderTensor (Fin d)} (hC_symm : HasMajorSymm C) (hC_psd : IsPosSemidefOnSymm C)
    {Ω ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    {g f q : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {μN : Measure (EuclideanSpace ℝ (Fin d))} {t : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : S ∈ admissibleCracks Ω ΓD)
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu_adm : u ∈ admissibleDisplacements Ω ΓD S (g t))
    (hweak : ∀ w ∈ testDisplacements Ω ΓD S,
      ∫ x in Ω \ S, ⟪linearStress C u x, linearStrain w x⟫_ℝ =
        (∫ x in Ω \ S, ⟪f t x, w x⟫_ℝ) + (∫ x in ΓN, ⟪q t x, w x⟫_ℝ ∂μN))
    (hint : ∀ v, (v ∈ admissibleDisplacements Ω ΓD S (g t) ∨ v ∈ testDisplacements Ω ΓD S) →
      IntegrableOn (strainEnergyDensity C v) (Ω \ S))
    (hint_fv : ∀ v ∈ admissibleDisplacements Ω ΓD S (g t),
      IntegrableOn (fun x ↦ ⟪f t x, v x⟫_ℝ) Ω)
    (hint_qv : ∀ v ∈ admissibleDisplacements Ω ΓD S (g t),
      IntegrableOn (fun x ↦ ⟪q t x, v x⟫_ℝ) ΓN μN) :
    BddBelow ((fun v ↦ elasticEnergy C Ω ΓN f q μN t v S) ''
        admissibleDisplacements Ω ΓD S (g t)) ∧
      minElasticEnergy C Ω ΓD ΓN g f q μN t S = elasticEnergy C Ω ΓN f q μN t u S := by
  have hle : ∀ v ∈ admissibleDisplacements Ω ΓD S (g t),
      elasticEnergy C Ω ΓN f q μN t u S ≤ elasticEnergy C Ω ΓN f q μN t v S := by
    intro v hv
    have hw_mem : v - u ∈ testDisplacements Ω ΓD S := sub_mem_testDisplacements hu_adm hv
    have huw_int :
        IntegrableOn (fun x ↦ ⟪linearStress C u x, linearStrain (v - u) x⟫_ℝ) (Ω \ S) := by
      have hOpen : IsOpen (Ω \ S) := (mem_admissibleCracks_iff.mp hS).2.1
      have hcomb : IntegrableOn (fun x ↦ (1 / 2 : ℝ) *
          (strainEnergyDensity C v x - strainEnergyDensity C u x -
            strainEnergyDensity C (v - u) x)) (Ω \ S) :=
        (((hint v (Or.inl hv)).sub (hint u (Or.inl hu_adm))).sub
          (hint (v - u) (Or.inr hw_mem))).const_mul (1 / 2 : ℝ)
      refine hcomb.congr_fun (fun x hx ↦ ?_) hOpen.measurableSet
      have hux : DifferentiableAt ℝ u x :=
        (hu_adm.1.differentiableOn one_ne_zero x hx).differentiableAt (hOpen.mem_nhds hx)
      have hwx : DifferentiableAt ℝ (v - u) x :=
        (hw_mem.1.differentiableOn one_ne_zero x hx).differentiableAt (hOpen.mem_nhds hx)
      have hex := strainEnergyDensity_add hC_symm hux hwx
      rw [add_sub_cancel] at hex
      linarith
    have hfv_u : IntegrableOn (fun x ↦ ⟪f t x, (v - u) x⟫_ℝ) Ω := by
      have heq : (fun x ↦ ⟪f t x, (v - u) x⟫_ℝ) =
          fun x ↦ ⟪f t x, v x⟫_ℝ - ⟪f t x, u x⟫_ℝ := by
        ext x; simp [inner_sub_right]
      rw [heq]; exact (hint_fv v hv).sub (hint_fv u hu_adm)
    have hqv_u : IntegrableOn (fun x ↦ ⟪q t x, (v - u) x⟫_ℝ) ΓN μN := by
      have heq : (fun x ↦ ⟪q t x, (v - u) x⟫_ℝ) =
          fun x ↦ ⟪q t x, v x⟫_ℝ - ⟪q t x, u x⟫_ℝ := by
        ext x; simp [inner_sub_right]
      rw [heq]; exact (hint_qv v hv).sub (hint_qv u hu_adm)
    have hexp := elasticEnergy_add hC_symm hS hu_adm.1 hw_mem.1 (hint u (Or.inl hu_adm)) huw_int
      (hint (v - u) (Or.inr hw_mem)) (hint_fv u hu_adm) hfv_u (hint_qv u hu_adm) hqv_u
    rw [add_sub_cancel] at hexp
    have hlin0 : (∫ x in Ω \ S, ⟪linearStress C u x, linearStrain (v - u) x⟫_ℝ) -
        (∫ x in Ω \ S, ⟪f t x, (v - u) x⟫_ℝ) - (∫ x in ΓN, ⟪q t x, (v - u) x⟫_ℝ ∂μN) = 0 := by
      rw [hweak (v - u) hw_mem]; ring
    have hquad : 0 ≤ (1 / 2 : ℝ) * (∫ x in Ω \ S, strainEnergyDensity C (v - u) x) :=
      mul_nonneg (by norm_num) (integral_nonneg fun x ↦ hC_psd.strainEnergyDensity_nonneg (v - u) x)
    linarith
  have hbdd : BddBelow ((fun v ↦ elasticEnergy C Ω ΓN f q μN t v S) ''
      admissibleDisplacements Ω ΓD S (g t)) := by
    refine ⟨elasticEnergy C Ω ΓN f q μN t u S, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact hle v hv
  refine ⟨hbdd, le_antisymm (csInf_le hbdd ⟨u, hu_adm, rfl⟩) ?_⟩
  refine le_csInf ⟨_, ⟨u, hu_adm, rfl⟩⟩ ?_
  rintro _ ⟨v, hv, rfl⟩
  exact hle v hv

/-- For a fixed displacement `v`, enlarging the crack `S ⊆ S'` reduces the potential elastic
energy when `IsPosSemidefOnSymm C`. -/
theorem elasticEnergy_le_of_subset {d : ℕ} {C : FourthOrderTensor (Fin d)}
    (hC_psd : IsPosSemidefOnSymm C) {Ω ΓN : Set (EuclideanSpace ℝ (Fin d))}
    {f q : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {μN : Measure (EuclideanSpace ℝ (Fin d))} {t : ℝ}
    {S S' : Set (EuclideanSpace ℝ (Fin d))} (hsub : S ⊆ S')
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hv_int : IntegrableOn (strainEnergyDensity C v) (Ω \ S)) :
    elasticEnergy C Ω ΓN f q μN t v S' ≤ elasticEnergy C Ω ΓN f q μN t v S := by
  rw [elasticEnergy_def, elasticEnergy_def]
  have hmono := setIntegral_mono_set hv_int
    (Filter.Eventually.of_forall fun x ↦ hC_psd.strainEnergyDensity_nonneg v x)
    (Filter.Eventually.of_forall fun _ hx ↦ Set.sdiff_subset_sdiff_right hsub hx)
  linarith

/-- Monotonicity of minimum elastic energy (`\eqref{mono}`): if `S ⊆ S'`, then
`E_{el}^*(t; S') ≤ E_{el}^*(t; S)` whenever `E_{el}(t, ·; S')` is bounded below on `V(g(t); S')`
and every `v ∈ V(g(t); S)` has integrable strain energy on `Ω \ S`. -/
theorem minElasticEnergy_le_of_subset {d : ℕ} {C : FourthOrderTensor (Fin d)}
    (hC_psd : IsPosSemidefOnSymm C) {Ω ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    {g f q : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {μN : Measure (EuclideanSpace ℝ (Fin d))} {t : ℝ}
    {S S' : Set (EuclideanSpace ℝ (Fin d))} (hsub : S ⊆ S')
    (hbdd' : BddBelow ((fun v ↦ elasticEnergy C Ω ΓN f q μN t v S') ''
      admissibleDisplacements Ω ΓD S' (g t)))
    (hne : (admissibleDisplacements Ω ΓD S (g t)).Nonempty)
    (hint : ∀ v ∈ admissibleDisplacements Ω ΓD S (g t),
      IntegrableOn (strainEnergyDensity C v) (Ω \ S)) :
    minElasticEnergy C Ω ΓD ΓN g f q μN t S' ≤ minElasticEnergy C Ω ΓD ΓN g f q μN t S := by
  rw [minElasticEnergy_def, minElasticEnergy_def]
  refine le_csInf (hne.image _) ?_
  rintro _ ⟨v, hv, rfl⟩
  exact (csInf_le hbdd' ⟨v, admissibleDisplacements_antitone_crack hsub hv, rfl⟩).trans
    (elasticEnergy_le_of_subset hC_psd hsub (hint v hv))

/-- Monotonicity of minimum elastic energy (`\eqref{mono}`) via a minimizer `u` on `S`: if
`S ⊆ S'` and `u ∈ V(g(t); S)` achieves `minElasticEnergy` on `S`, then
`E_{el}^*(t; S') ≤ E_{el}^*(t; S)`. -/
theorem minElasticEnergy_le_of_subset_of_minimizer {d : ℕ} {C : FourthOrderTensor (Fin d)}
    (hC_psd : IsPosSemidefOnSymm C) {Ω ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    {g f q : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {μN : Measure (EuclideanSpace ℝ (Fin d))} {t : ℝ}
    {S S' : Set (EuclideanSpace ℝ (Fin d))} (hsub : S ⊆ S')
    (hbdd' : BddBelow ((fun v ↦ elasticEnergy C Ω ΓN f q μN t v S') ''
      admissibleDisplacements Ω ΓD S' (g t)))
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu_adm : u ∈ admissibleDisplacements Ω ΓD S (g t))
    (hu_int : IntegrableOn (strainEnergyDensity C u) (Ω \ S))
    (hu_min : minElasticEnergy C Ω ΓD ΓN g f q μN t S = elasticEnergy C Ω ΓN f q μN t u S) :
    minElasticEnergy C Ω ΓD ΓN g f q μN t S' ≤ minElasticEnergy C Ω ΓD ΓN g f q μN t S := by
  rw [hu_min]
  exact (csInf_le hbdd' ⟨u, admissibleDisplacements_antitone_crack hsub hu_adm, rfl⟩).trans
    (elasticEnergy_le_of_subset hC_psd hsub hu_int)

/-! ### 3. Fixed-Crack Energy Conservation (`\eqref{dtE}`–`\eqref{dotF}`) -/

/-- Rate of external mechanical energy injection `\dot{F}(t, v; S)` (`\eqref{dotF}`):
`∫_{ΓD} ∂_t g(t) · (σ[v] ν) dμD - ∫_{Ω \ S} ∂_t f(t) · v dx - ∫_{ΓN} ∂_t q(t) · v dμN`. -/
noncomputable def energyInjectionRate {d : ℕ} (C : FourthOrderTensor (Fin d))
    (Ω ΓD ΓN : Set (EuclideanSpace ℝ (Fin d)))
    (g' f' q' : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μD μN : Measure (EuclideanSpace ℝ (Fin d))) (t : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (S : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  (∫ x in ΓD, ⟪g' t x, (linearStress C v x).toEuclideanLin (ν x)⟫_ℝ ∂μD) -
    (∫ x in Ω \ S, ⟪f' t x, v x⟫_ℝ) - (∫ x in ΓN, ⟪q' t x, v x⟫_ℝ ∂μN)

/-- Unfolding identity for `energyInjectionRate`. -/
theorem energyInjectionRate_def {d : ℕ} (C : FourthOrderTensor (Fin d))
    (Ω ΓD ΓN : Set (EuclideanSpace ℝ (Fin d)))
    (g' f' q' : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μD μN : Measure (EuclideanSpace ℝ (Fin d))) (t : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    energyInjectionRate C Ω ΓD ΓN g' f' q' ν μD μN t v S =
      (∫ x in ΓD, ⟪g' t x, (linearStress C v x).toEuclideanLin (ν x)⟫_ℝ ∂μD) -
        (∫ x in Ω \ S, ⟪f' t x, v x⟫_ℝ) - (∫ x in ΓN, ⟪q' t x, v x⟫_ℝ ∂μN) := by rfl

/-- Time differentiation of `τ ↦ elasticEnergy C Ω ΓN f q μN τ (u τ) S` at `t` under dominated
differentiation under the integral sign. -/
theorem hasDerivAt_elasticEnergy_of_dominated {d : ℕ} {C : FourthOrderTensor (Fin d)}
    {Ω ΓN : Set (EuclideanSpace ℝ (Fin d))}
    {f q u u' f' q' : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {μN : Measure (EuclideanSpace ℝ (Fin d))} {t : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))} {s : Set ℝ} (hs : s ∈ nhds t)
    {b1 b2 b3 : EuclideanSpace ℝ (Fin d) → ℝ}
    (h1_meas : ∀ᶠ τ in nhds t, AEStronglyMeasurable (fun x ↦ strainEnergyDensity C (u τ) x)
      (volume.restrict (Ω \ S)))
    (h1_int : Integrable (fun x ↦ strainEnergyDensity C (u t) x) (volume.restrict (Ω \ S)))
    (h1'_meas : AEStronglyMeasurable (fun x ↦ 2 * ⟪linearStress C (u t) x, linearStrain (u' t) x⟫_ℝ)
      (volume.restrict (Ω \ S)))
    (hb1_int : Integrable b1 (volume.restrict (Ω \ S)))
    (hb1 : ∀ᵐ x ∂(volume.restrict (Ω \ S)), ∀ τ ∈ s,
      ‖2 * ⟪linearStress C (u τ) x, linearStrain (u' τ) x⟫_ℝ‖ ≤ b1 x)
    (h1_deriv : ∀ᵐ x ∂(volume.restrict (Ω \ S)), ∀ τ ∈ s,
      HasDerivAt (fun r ↦ strainEnergyDensity C (u r) x)
        (2 * ⟪linearStress C (u τ) x, linearStrain (u' τ) x⟫_ℝ) τ)
    (h2_meas : ∀ᶠ τ in nhds t, AEStronglyMeasurable (fun x ↦ ⟪f τ x, u τ x⟫_ℝ)
      (volume.restrict Ω))
    (h2_int : Integrable (fun x ↦ ⟪f t x, u t x⟫_ℝ) (volume.restrict Ω))
    (h2'_meas : AEStronglyMeasurable (fun x ↦ ⟪f' t x, u t x⟫_ℝ + ⟪f t x, u' t x⟫_ℝ)
      (volume.restrict Ω))
    (hb2_int : Integrable b2 (volume.restrict Ω))
    (hb2 : ∀ᵐ x ∂(volume.restrict Ω), ∀ τ ∈ s,
      ‖⟪f' τ x, u τ x⟫_ℝ + ⟪f τ x, u' τ x⟫_ℝ‖ ≤ b2 x)
    (h2_deriv : ∀ᵐ x ∂(volume.restrict Ω), ∀ τ ∈ s,
      HasDerivAt (fun r ↦ ⟪f r x, u r x⟫_ℝ) (⟪f' τ x, u τ x⟫_ℝ + ⟪f τ x, u' τ x⟫_ℝ) τ)
    (h3_meas : ∀ᶠ τ in nhds t, AEStronglyMeasurable (fun x ↦ ⟪q τ x, u τ x⟫_ℝ)
      (μN.restrict ΓN))
    (h3_int : Integrable (fun x ↦ ⟪q t x, u t x⟫_ℝ) (μN.restrict ΓN))
    (h3'_meas : AEStronglyMeasurable (fun x ↦ ⟪q' t x, u t x⟫_ℝ + ⟪q t x, u' t x⟫_ℝ)
      (μN.restrict ΓN))
    (hb3_int : Integrable b3 (μN.restrict ΓN))
    (hb3 : ∀ᵐ x ∂(μN.restrict ΓN), ∀ τ ∈ s,
      ‖⟪q' τ x, u τ x⟫_ℝ + ⟪q τ x, u' τ x⟫_ℝ‖ ≤ b3 x)
    (h3_deriv : ∀ᵐ x ∂(μN.restrict ΓN), ∀ τ ∈ s,
      HasDerivAt (fun r ↦ ⟪q r x, u r x⟫_ℝ) (⟪q' τ x, u τ x⟫_ℝ + ⟪q τ x, u' τ x⟫_ℝ) τ) :
    HasDerivAt (fun τ ↦ elasticEnergy C Ω ΓN f q μN τ (u τ) S)
      ((∫ x in Ω \ S, ⟪linearStress C (u t) x, linearStrain (u' t) x⟫_ℝ) -
        (∫ x in Ω, ⟪f' t x, u t x⟫_ℝ + ⟪f t x, u' t x⟫_ℝ) -
        (∫ x in ΓN, ⟪q' t x, u t x⟫_ℝ + ⟪q t x, u' t x⟫_ℝ ∂μN)) t := by
  have hd1 := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs h1_meas h1_int h1'_meas
    hb1 hb1_int h1_deriv).2
  have hd2 := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs h2_meas h2_int h2'_meas
    hb2 hb2_int h2_deriv).2
  have hd3 := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs h3_meas h3_int h3'_meas
    hb3 hb3_int h3_deriv).2
  have hd1_half : HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * ∫ x in Ω \ S, strainEnergyDensity C (u τ) x)
      (∫ x in Ω \ S, ⟪linearStress C (u t) x, linearStrain (u' t) x⟫_ℝ) t := by
    refine (hd1.const_mul (1 / 2 : ℝ)).congr_deriv ?_
    rw [integral_const_mul]
    ring
  have hfun : (fun τ ↦ elasticEnergy C Ω ΓN f q μN τ (u τ) S) =
      fun τ ↦ (1 / 2 : ℝ) * (∫ x in Ω \ S, strainEnergyDensity C (u τ) x) -
        (∫ x in Ω, ⟪f τ x, u τ x⟫_ℝ) - (∫ x in ΓN, ⟪q τ x, u τ x⟫_ℝ ∂μN) := by
    ext τ; exact elasticEnergy_def C Ω ΓN f q μN τ (u τ) S
  rw [hfun]
  exact (hd1_half.sub hd2).sub hd3

/-- Fixed-crack energy conservation (`\eqref{dtE}`): along a smooth family `u(τ)` of weak
solutions on `Ω \ S` (`S ∈ admissibleCracks Ω ΓD`) satisfying `u'(t) - g'(t) ∈ testDisplacements`
and Green's boundary identity on `Ω \ S`, `(d/dt) E_{el}^*(t; S) = \dot{F}(t, u(t); S)`. -/
theorem hasDerivAt_minElasticEnergy_of_eq_energyInjectionRate {d : ℕ} [NeZero d]
    {C : FourthOrderTensor (Fin d)}
    {Ω ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    {g f q u u' g' f' q' : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {μD μN : Measure (EuclideanSpace ℝ (Fin d))} {t : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : S ∈ admissibleCracks Ω ΓD)
    (hmin : ∀ᶠ τ in nhds t,
      minElasticEnergy C Ω ΓD ΓN g f q μN τ S = elasticEnergy C Ω ΓN f q μN τ (u τ) S)
    (hdt : HasDerivAt (fun τ ↦ elasticEnergy C Ω ΓN f q μN τ (u τ) S)
      ((∫ x in Ω \ S, ⟪linearStress C (u t) x, linearStrain (u' t) x⟫_ℝ) -
        (∫ x in Ω, ⟪f' t x, u t x⟫_ℝ + ⟪f t x, u' t x⟫_ℝ) -
        (∫ x in ΓN, ⟪q' t x, u t x⟫_ℝ + ⟪q t x, u' t x⟫_ℝ ∂μN)) t)
    (hu'_diff : DifferentiableOn ℝ (u' t) (Ω \ S))
    (hg'_diff : DifferentiableOn ℝ (g' t) (Ω \ S))
    (hw_mem : u' t - g' t ∈ testDisplacements Ω ΓD S)
    (hweak : ∀ w ∈ testDisplacements Ω ΓD S,
      ∫ x in Ω \ S, ⟪linearStress C (u t) x, linearStrain w x⟫_ℝ =
        (∫ x in Ω \ S, ⟪f t x, w x⟫_ℝ) + (∫ x in ΓN, ⟪q t x, w x⟫_ℝ ∂μN))
    (hibp : ∫ x in Ω \ S, ⟪linearStress C (u t) x, linearStrain (g' t) x⟫_ℝ =
      (∫ x in Ω \ S, ⟪f t x, g' t x⟫_ℝ) + (∫ x in ΓN, ⟪q t x, g' t x⟫_ℝ ∂μN) +
        (∫ x in ΓD, ⟪g' t x, (linearStress C (u t) x).toEuclideanLin (ν x)⟫_ℝ ∂μD))
    (h1_int : IntegrableOn (fun x ↦ ⟪linearStress C (u t) x, linearStrain (u' t) x⟫_ℝ) (Ω \ S))
    (h2_int : IntegrableOn (fun x ↦ ⟪linearStress C (u t) x, linearStrain (g' t) x⟫_ℝ) (Ω \ S))
    (hf1_int : IntegrableOn (fun x ↦ ⟪f' t x, u t x⟫_ℝ) Ω)
    (hf2_int : IntegrableOn (fun x ↦ ⟪f t x, u' t x⟫_ℝ) Ω)
    (hf3_int : IntegrableOn (fun x ↦ ⟪f t x, g' t x⟫_ℝ) Ω)
    (hq1_int : IntegrableOn (fun x ↦ ⟪q' t x, u t x⟫_ℝ) ΓN μN)
    (hq2_int : IntegrableOn (fun x ↦ ⟪q t x, u' t x⟫_ℝ) ΓN μN)
    (hq3_int : IntegrableOn (fun x ↦ ⟪q t x, g' t x⟫_ℝ) ΓN μN) :
    HasDerivAt (fun τ ↦ minElasticEnergy C Ω ΓD ΓN g f q μN τ S)
      (energyInjectionRate C Ω ΓD ΓN g' f' q' ν μD μN t (u t) S) t := by
  have hOpen : IsOpen (Ω \ S) := (mem_admissibleCracks_iff.mp hS).2.1
  have hsub_strain :
      ∫ x in Ω \ S, ⟪linearStress C (u t) x, linearStrain (u' t - g' t) x⟫_ℝ =
        (∫ x in Ω \ S, ⟪linearStress C (u t) x, linearStrain (u' t) x⟫_ℝ) -
          (∫ x in Ω \ S, ⟪linearStress C (u t) x, linearStrain (g' t) x⟫_ℝ) := by
    have hcongr :
        ∫ x in Ω \ S, ⟪linearStress C (u t) x, linearStrain (u' t - g' t) x⟫_ℝ =
          ∫ x in Ω \ S,
            (⟪linearStress C (u t) x, linearStrain (u' t) x⟫_ℝ -
              ⟪linearStress C (u t) x, linearStrain (g' t) x⟫_ℝ) := by
      refine setIntegral_congr_fun hOpen.measurableSet fun x hx ↦ ?_
      have hux : DifferentiableAt ℝ (u' t) x := (hu'_diff x hx).differentiableAt (hOpen.mem_nhds hx)
      have hgx : DifferentiableAt ℝ (g' t) x := (hg'_diff x hx).differentiableAt (hOpen.mem_nhds hx)
      rw [linearStrain_sub hux hgx, inner_sub_right]
    rw [hcongr, integral_sub h1_int h2_int]
  have hf_sub :
      ∫ x in Ω \ S, ⟪f t x, (u' t - g' t) x⟫_ℝ =
        (∫ x in Ω, ⟪f t x, u' t x⟫_ℝ) - (∫ x in Ω \ S, ⟪f t x, g' t x⟫_ℝ) := by
    have hpt : (fun x ↦ ⟪f t x, (u' t - g' t) x⟫_ℝ) =
        fun x ↦ ⟪f t x, u' t x⟫_ℝ - ⟪f t x, g' t x⟫_ℝ := by
      ext x; simp [inner_sub_right]
    rw [hpt, integral_sub (hf2_int.mono_set Set.sdiff_subset) (hf3_int.mono_set Set.sdiff_subset),
      setIntegral_sdiff_eq_of_mem_admissibleCracks hS]
  have hq_sub :
      ∫ x in ΓN, ⟪q t x, (u' t - g' t) x⟫_ℝ ∂μN =
        (∫ x in ΓN, ⟪q t x, u' t x⟫_ℝ ∂μN) - (∫ x in ΓN, ⟪q t x, g' t x⟫_ℝ ∂μN) := by
    have hpt : (fun x ↦ ⟪q t x, (u' t - g' t) x⟫_ℝ) =
        fun x ↦ ⟪q t x, u' t x⟫_ℝ - ⟪q t x, g' t x⟫_ℝ := by
      ext x; simp [inner_sub_right]
    rw [hpt, integral_sub hq2_int hq3_int]
  have hf_split :
      ∫ x in Ω, ⟪f' t x, u t x⟫_ℝ + ⟪f t x, u' t x⟫_ℝ =
        (∫ x in Ω \ S, ⟪f' t x, u t x⟫_ℝ) + (∫ x in Ω, ⟪f t x, u' t x⟫_ℝ) := by
    rw [integral_add hf1_int hf2_int, setIntegral_sdiff_eq_of_mem_admissibleCracks hS]
  have hq_split :
      ∫ x in ΓN, ⟪q' t x, u t x⟫_ℝ + ⟪q t x, u' t x⟫_ℝ ∂μN =
        (∫ x in ΓN, ⟪q' t x, u t x⟫_ℝ ∂μN) + (∫ x in ΓN, ⟪q t x, u' t x⟫_ℝ ∂μN) :=
    integral_add hq1_int hq2_int
  have hw_eq := hweak (u' t - g' t) hw_mem
  rw [hsub_strain, hf_sub, hq_sub] at hw_eq
  refine (hdt.congr_of_eventuallyEq hmin).congr_deriv ?_
  rw [hf_split, hq_split, energyInjectionRate_def]
  linarith

/-! ### 4. Energy Profile and Energy Release Rate (`\label{Subsec:ep}`, `\eqref{dtEF}`) -/

/-- Energy profile `E(ℓ, t) := E_{el}^*(t; Σ_p(ℓ))` along a crack path `Sp`. -/
noncomputable def energyProfile {d : ℕ} (C : FourthOrderTensor (Fin d))
    (Ω ΓD ΓN : Set (EuclideanSpace ℝ (Fin d)))
    (g f q : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μN : Measure (EuclideanSpace ℝ (Fin d)))
    (Sp : ℝ → Set (EuclideanSpace ℝ (Fin d))) (ℓ t : ℝ) : ℝ :=
  minElasticEnergy C Ω ΓD ΓN g f q μN t (Sp ℓ)

/-- Unfolding identity for `energyProfile`. -/
theorem energyProfile_def {d : ℕ} (C : FourthOrderTensor (Fin d))
    (Ω ΓD ΓN : Set (EuclideanSpace ℝ (Fin d)))
    (g f q : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μN : Measure (EuclideanSpace ℝ (Fin d)))
    (Sp : ℝ → Set (EuclideanSpace ℝ (Fin d))) (ℓ t : ℝ) :
    energyProfile C Ω ΓD ΓN g f q μN Sp ℓ t =
      minElasticEnergy C Ω ΓD ΓN g f q μN t (Sp ℓ) := by rfl

/-- Along any crack path `Sp` on `[ℓ₀, ℓ₁]`, the energy profile `ℓ ↦ E(ℓ, t)` is antitone
(nonincreasing) on `[ℓ₀, ℓ₁]`. -/
theorem antitoneOn_energyProfile {d : ℕ} {C : FourthOrderTensor (Fin d)}
    (hC_psd : IsPosSemidefOnSymm C) {Ω ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    {g f q : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {μN : Measure (EuclideanSpace ℝ (Fin d))} {ℓ₀ ℓ₁ t : ℝ}
    {Sp : ℝ → Set (EuclideanSpace ℝ (Fin d))} (hSp : IsCrackPath Ω ΓD ℓ₀ ℓ₁ Sp)
    (hbdd : ∀ ℓ ∈ Set.Icc ℓ₀ ℓ₁,
      BddBelow ((fun v ↦ elasticEnergy C Ω ΓN f q μN t v (Sp ℓ)) ''
        admissibleDisplacements Ω ΓD (Sp ℓ) (g t)))
    (hne : ∀ ℓ ∈ Set.Icc ℓ₀ ℓ₁, (admissibleDisplacements Ω ΓD (Sp ℓ) (g t)).Nonempty)
    (hint : ∀ ℓ ∈ Set.Icc ℓ₀ ℓ₁, ∀ v ∈ admissibleDisplacements Ω ΓD (Sp ℓ) (g t),
      IntegrableOn (strainEnergyDensity C v) (Ω \ Sp ℓ)) :
    AntitoneOn (fun ℓ ↦ energyProfile C Ω ΓD ΓN g f q μN Sp ℓ t) (Set.Icc ℓ₀ ℓ₁) :=
  fun ℓ hℓ ℓ' hℓ' hle ↦
    minElasticEnergy_le_of_subset hC_psd ((isCrackPath_iff.mp hSp).2.2.1 hℓ hℓ' hle)
      (hbdd ℓ' hℓ') (hne ℓ hℓ) (hint ℓ hℓ)

/-- Energy release rate `G(ℓ, t) := -∂_ℓ E(ℓ, t)`. -/
noncomputable def energyReleaseRate (E : ℝ → ℝ → ℝ) (ℓ t : ℝ) : ℝ :=
  -deriv (fun s ↦ E s t) ℓ

/-- Unfolding identity for `energyReleaseRate`. -/
theorem energyReleaseRate_def (E : ℝ → ℝ → ℝ) (ℓ t : ℝ) :
    energyReleaseRate E ℓ t = -deriv (fun s ↦ E s t) ℓ := by rfl

/-- Nonnegativity `G(ℓ, t) ≥ 0` on `(ℓ₀, ℓ₁)` whenever `ℓ ↦ E(ℓ, t)` is antitone on `[ℓ₀, ℓ₁]`. -/
theorem energyReleaseRate_nonneg_of_antitoneOn {E : ℝ → ℝ → ℝ} {ℓ₀ ℓ₁ ℓ t : ℝ}
    (hanti : AntitoneOn (fun s ↦ E s t) (Set.Icc ℓ₀ ℓ₁)) (hℓ : ℓ ∈ Set.Ioo ℓ₀ ℓ₁) :
    0 ≤ energyReleaseRate E ℓ t := by
  rw [energyReleaseRate_def, Left.nonneg_neg_iff,
    ← derivWithin_of_mem_nhds (Icc_mem_nhds hℓ.1 hℓ.2)]
  exact hanti.derivWithin_nonpos

/-- Partial time derivative of the energy profile (`\eqref{dtEF}`):
`∂_t E(ℓ, t) = \dot{F}(t, u(t; Σ_p(ℓ)); Σ_p(ℓ))`. -/
theorem hasDerivAt_energyProfile_time {d : ℕ} {C : FourthOrderTensor (Fin d)}
    {Ω ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    {g f q g' f' q' : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {μD μN : Measure (EuclideanSpace ℝ (Fin d))}
    {Sp : ℝ → Set (EuclideanSpace ℝ (Fin d))}
    {u : ℝ → Set (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ℓ t : ℝ}
    (hdt : HasDerivAt (fun τ ↦ minElasticEnergy C Ω ΓD ΓN g f q μN τ (Sp ℓ))
      (energyInjectionRate C Ω ΓD ΓN g' f' q' ν μD μN t (u t (Sp ℓ)) (Sp ℓ)) t) :
    HasDerivAt (fun τ ↦ energyProfile C Ω ΓD ΓN g f q μN Sp ℓ τ)
      (energyInjectionRate C Ω ΓD ΓN g' f' q' ν μD μN t (u t (Sp ℓ)) (Sp ℓ)) t :=
  hdt

/-! ### 5. Total Energy, Classical Griffith Theory, and Theorem `\ref{th-edi}` -/

/-- Total energy `E_{tot}^*(t; S) := E_{el}^*(t; S) + G_c |S|` (`\eqref{Etot}`). -/
noncomputable def totalEnergy {d : ℕ} (C : FourthOrderTensor (Fin d)) (Gc : ℝ)
    (Ω ΓD ΓN : Set (EuclideanSpace ℝ (Fin d)))
    (g f q : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μN : Measure (EuclideanSpace ℝ (Fin d))) (t : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  minElasticEnergy C Ω ΓD ΓN g f q μN t S + Gc * crackMeasure S

/-- Unfolding identity for `totalEnergy`. -/
theorem totalEnergy_def {d : ℕ} (C : FourthOrderTensor (Fin d)) (Gc : ℝ)
    (Ω ΓD ΓN : Set (EuclideanSpace ℝ (Fin d)))
    (g f q : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μN : Measure (EuclideanSpace ℝ (Fin d))) (t : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    totalEnergy C Gc Ω ΓD ΓN g f q μN t S =
      minElasticEnergy C Ω ΓD ΓN g f q μN t S + Gc * crackMeasure S := by rfl

/-- Along a crack path `Sp` on `[ℓ₀, ℓ₁]`, `E_{tot}^*(t; Σ_p(ℓ)) = E(ℓ, t) + G_c ℓ`. -/
theorem totalEnergy_crackPath {d : ℕ} (C : FourthOrderTensor (Fin d)) (Gc : ℝ)
    (Ω ΓD ΓN : Set (EuclideanSpace ℝ (Fin d)))
    (g f q : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μN : Measure (EuclideanSpace ℝ (Fin d)))
    {ℓ₀ ℓ₁ : ℝ} {Sp : ℝ → Set (EuclideanSpace ℝ (Fin d))}
    (hSp : IsCrackPath Ω ΓD ℓ₀ ℓ₁ Sp) (t : ℝ) {ℓ : ℝ} (hℓ : ℓ ∈ Set.Icc ℓ₀ ℓ₁) :
    totalEnergy C Gc Ω ΓD ΓN g f q μN t (Sp ℓ) =
      energyProfile C Ω ΓD ΓN g f q μN Sp ℓ t + Gc * ℓ := by
  rw [totalEnergy_def, energyProfile_def, (isCrackPath_iff.mp hSp).2.2.2 ℓ hℓ]

/-- Classical Griffith evolution law (`\eqref{Griffith}`) on `[t₀, t₁]`:
`G_c > 0`, `L'(t) ≥ 0` (irreversibility), `G(L(t), t) ≤ G_c` (Griffith's criterion), and
`L'(t)(G_c - G(L(t), t)) = 0` (energy conservation). -/
def IsClassicalGriffithSol (Gc : ℝ) (E : ℝ → ℝ → ℝ) (L : ℝ → ℝ) (t₀ t₁ : ℝ) : Prop :=
  0 < Gc ∧ DifferentiableOn ℝ L (Set.Icc t₀ t₁) ∧
    ∀ t ∈ Set.Icc t₀ t₁,
      0 ≤ derivWithin L (Set.Icc t₀ t₁) t ∧
      energyReleaseRate E (L t) t ≤ Gc ∧
      derivWithin L (Set.Icc t₀ t₁) t * (Gc - energyReleaseRate E (L t) t) = 0

/-- Unfolding identity for `IsClassicalGriffithSol`. -/
theorem isClassicalGriffithSol_def (Gc : ℝ) (E : ℝ → ℝ → ℝ) (L : ℝ → ℝ) (t₀ t₁ : ℝ) :
    IsClassicalGriffithSol Gc E L t₀ t₁ =
      (0 < Gc ∧ DifferentiableOn ℝ L (Set.Icc t₀ t₁) ∧
        ∀ t ∈ Set.Icc t₀ t₁,
          0 ≤ derivWithin L (Set.Icc t₀ t₁) t ∧
          energyReleaseRate E (L t) t ≤ Gc ∧
          derivWithin L (Set.Icc t₀ t₁) t * (Gc - energyReleaseRate E (L t) t) = 0) := by rfl

@[simp, grind =]
theorem isClassicalGriffithSol_iff {Gc : ℝ} {E : ℝ → ℝ → ℝ} {L : ℝ → ℝ} {t₀ t₁ : ℝ} :
    IsClassicalGriffithSol Gc E L t₀ t₁ ↔
      0 < Gc ∧ DifferentiableOn ℝ L (Set.Icc t₀ t₁) ∧
        ∀ t ∈ Set.Icc t₀ t₁,
          0 ≤ derivWithin L (Set.Icc t₀ t₁) t ∧
          energyReleaseRate E (L t) t ≤ Gc ∧
          derivWithin L (Set.Icc t₀ t₁) t * (Gc - energyReleaseRate E (L t) t) = 0 := by rfl

/-- Total energy rate identity along any differentiable crack-length trajectory `L` on `[t₀, t₁]`
mapping into `[ℓ₀, ℓ₁]` (Subsection 2.3 and proof of Theorem `\ref{th-edi}`):
`(d/dt) E_{tot}^*(t; Σ_p(L(t))) = V(t)(G_c - G(L(t), t)) + \dot{F}(t, u(t; Σ_p(L(t))); Σ_p(L(t)))`.
-/
theorem hasDerivWithinAt_totalEnergy_crackPath {d : ℕ} {C : FourthOrderTensor (Fin d)}
    (Gc : ℝ) {Ω ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    {g f q g' f' q' : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {μD μN : Measure (EuclideanSpace ℝ (Fin d))}
    {ℓ₀ ℓ₁ : ℝ} {Sp : ℝ → Set (EuclideanSpace ℝ (Fin d))}
    (hSp : IsCrackPath Ω ΓD ℓ₀ ℓ₁ Sp)
    {u : ℝ → Set (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {t₀ t₁ t V : ℝ} {L : ℝ → ℝ}
    (ht : t ∈ Set.Icc t₀ t₁)
    (hL_mem : ∀ τ ∈ Set.Icc t₀ t₁, L τ ∈ Set.Icc ℓ₀ ℓ₁)
    (hL_deriv : HasDerivWithinAt L V (Set.Icc t₀ t₁) t)
    {DE : ℝ × ℝ →L[ℝ] ℝ}
    (hE_fderiv : HasFDerivAt
      (fun p : ℝ × ℝ ↦ energyProfile C Ω ΓD ΓN g f q μN Sp p.1 p.2) DE (L t, t))
    (hEt : HasDerivAt (fun τ ↦ energyProfile C Ω ΓD ΓN g f q μN Sp (L t) τ)
      (energyInjectionRate C Ω ΓD ΓN g' f' q' ν μD μN t (u t (Sp (L t))) (Sp (L t))) t) :
    HasDerivWithinAt (fun τ ↦ totalEnergy C Gc Ω ΓD ΓN g f q μN τ (Sp (L τ)))
      (V * (Gc - energyReleaseRate (energyProfile C Ω ΓD ΓN g f q μN Sp) (L t) t) +
        energyInjectionRate C Ω ΓD ΓN g' f' q' ν μD μN t (u t (Sp (L t))) (Sp (L t)))
      (Set.Icc t₀ t₁) t := by
  have hpath : HasDerivWithinAt (fun τ ↦ (L τ, τ)) (V, 1) (Set.Icc t₀ t₁) t :=
    hL_deriv.prodMk (hasDerivWithinAt_id t (Set.Icc t₀ t₁))
  have hcomp_fderiv : HasFDerivWithinAt
      ((fun p : ℝ × ℝ ↦ energyProfile C Ω ΓD ΓN g f q μN Sp p.1 p.2) ∘ fun τ ↦ (L τ, τ))
      (DE.comp (ContinuousLinearMap.toSpanSingleton ℝ (V, 1))) (Set.Icc t₀ t₁) t :=
    hE_fderiv.hasFDerivWithinAt.comp (f := fun τ ↦ (L τ, τ)) t hpath.hasFDerivWithinAt
      (Set.mapsTo_univ _ _)
  have hcomp : HasDerivWithinAt
      (fun τ ↦ energyProfile C Ω ΓD ΓN g f q μN Sp (L τ) τ) (DE (V, 1)) (Set.Icc t₀ t₁) t := by
    simpa [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply] using hcomp_fderiv.hasDerivWithinAt
  have hEℓ_deriv : HasDerivAt
      (fun s ↦ energyProfile C Ω ΓD ΓN g f q μN Sp s t) (DE (1, 0)) (L t) := by
    have hs : HasDerivAt (fun s : ℝ ↦ (s, t)) (1, 0) (L t) :=
      (hasDerivAt_id (L t)).prodMk (hasDerivAt_const (L t) t)
    have h1 : HasDerivAt
        ((fun p : ℝ × ℝ ↦ energyProfile C Ω ΓD ΓN g f q μN Sp p.1 p.2) ∘ fun s : ℝ ↦ (s, t))
        (DE (1, 0)) (L t) := by
      simpa using (hE_fderiv.comp (L t) hs.hasFDerivAt).hasDerivAt
    exact h1
  have hEt_deriv : HasDerivAt
      (fun τ ↦ energyProfile C Ω ΓD ΓN g f q μN Sp (L t) τ) (DE (0, 1)) t := by
    have hτ : HasDerivAt (fun τ : ℝ ↦ (L t, τ)) (0, 1) t :=
      (hasDerivAt_const t (L t)).prodMk (hasDerivAt_id t)
    have h2 : HasDerivAt
        ((fun p : ℝ × ℝ ↦ energyProfile C Ω ΓD ΓN g f q μN Sp p.1 p.2) ∘ fun τ : ℝ ↦ (L t, τ))
        (DE (0, 1)) t := by
      simpa using (hE_fderiv.comp t hτ.hasFDerivAt).hasDerivAt
    exact h2
  have hDE10 : DE (1, 0) = -energyReleaseRate (energyProfile C Ω ΓD ΓN g f q μN Sp) (L t) t := by
    rw [energyReleaseRate_def, hEℓ_deriv.deriv, neg_neg]
  have hDE01 : DE (0, 1) =
      energyInjectionRate C Ω ΓD ΓN g' f' q' ν μD μN t (u t (Sp (L t))) (Sp (L t)) :=
    hEt_deriv.deriv.symm.trans hEt.deriv
  have hpair : (V, (1 : ℝ)) = V • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have hDE_eval : DE (V, 1) =
      V * (-energyReleaseRate (energyProfile C Ω ΓD ΓN g f q μN Sp) (L t) t) +
        energyInjectionRate C Ω ΓD ΓN g' f' q' ν μD μN t (u t (Sp (L t))) (Sp (L t)) := by
    rw [hpair, map_add, map_smul, smul_eq_mul, hDE10, hDE01]
  have hGcL : HasDerivWithinAt (fun τ ↦ Gc * L τ) (Gc * V) (Set.Icc t₀ t₁) t :=
    hL_deriv.const_mul Gc
  have hsum : HasDerivWithinAt
      (fun τ ↦ energyProfile C Ω ΓD ΓN g f q μN Sp (L τ) τ + Gc * L τ)
      (V * (Gc - energyReleaseRate (energyProfile C Ω ΓD ΓN g f q μN Sp) (L t) t) +
        energyInjectionRate C Ω ΓD ΓN g' f' q' ν μD μN t (u t (Sp (L t))) (Sp (L t)))
      (Set.Icc t₀ t₁) t := by
    refine (hcomp.add hGcL).congr_deriv ?_
    rw [hDE_eval]
    ring
  exact hsum.congr
    (fun τ hτ ↦ totalEnergy_crackPath C Gc Ω ΓD ΓN g f q μN hSp τ (hL_mem τ hτ))
    (totalEnergy_crackPath C Gc Ω ΓD ΓN g f q μN hSp t (hL_mem t ht))

/-- Classical Griffith energy conservation (Subsection 2.3): under `IsClassicalGriffithSol`,
`(d/dt) E_{tot}^*(t; Σ_p(L(t))) = \dot{F}(t, u(t; Σ_p(L(t))); Σ_p(L(t)))`. -/
theorem hasDerivWithinAt_totalEnergy_of_isClassicalGriffithSol {d : ℕ}
    {C : FourthOrderTensor (Fin d)} {Gc : ℝ}
    {Ω ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    {g f q g' f' q' : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {μD μN : Measure (EuclideanSpace ℝ (Fin d))}
    {ℓ₀ ℓ₁ : ℝ} {Sp : ℝ → Set (EuclideanSpace ℝ (Fin d))}
    (hSp : IsCrackPath Ω ΓD ℓ₀ ℓ₁ Sp)
    {u : ℝ → Set (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {t₀ t₁ t : ℝ} {L : ℝ → ℝ}
    (hGriffith : IsClassicalGriffithSol Gc (energyProfile C Ω ΓD ΓN g f q μN Sp) L t₀ t₁)
    (ht : t ∈ Set.Icc t₀ t₁)
    (hL_mem : ∀ τ ∈ Set.Icc t₀ t₁, L τ ∈ Set.Icc ℓ₀ ℓ₁)
    {DE : ℝ × ℝ →L[ℝ] ℝ}
    (hE_fderiv : HasFDerivAt
      (fun p : ℝ × ℝ ↦ energyProfile C Ω ΓD ΓN g f q μN Sp p.1 p.2) DE (L t, t))
    (hEt : HasDerivAt (fun τ ↦ energyProfile C Ω ΓD ΓN g f q μN Sp (L t) τ)
      (energyInjectionRate C Ω ΓD ΓN g' f' q' ν μD μN t (u t (Sp (L t))) (Sp (L t))) t) :
    HasDerivWithinAt (fun τ ↦ totalEnergy C Gc Ω ΓD ΓN g f q μN τ (Sp (L τ)))
      (energyInjectionRate C Ω ΓD ΓN g' f' q' ν μD μN t (u t (Sp (L t))) (Sp (L t)))
      (Set.Icc t₀ t₁) t := by
  have hcr := hasDerivWithinAt_totalEnergy_crackPath Gc hSp ht hL_mem
    (hGriffith.2.1 t ht).hasDerivWithinAt hE_fderiv hEt
  refine hcr.congr_deriv ?_
  rw [(hGriffith.2.2 t ht).2.2, zero_add]

/-- **Theorem `\ref{th-edi}` (`\eqref{edi}`, Energy dissipation identity)**: for a solution `L` on
`[t₀, t₁]` (`t₀ < t₁`) of the velocity-dependent crack-tip ODE `\eqref{G2I2}` under
`IsVelocityDissipation Gc αStar` and coercivity `αStar V → +∞`, setting `Σ(t) := Σ_p(L(t))` and
`V(t) := L'(t)`, we have
`(d/dt) E_{tot}^*(t; Σ(t)) = -α^*(V(t)) V(t) + \dot{F}(t, u(t; Σ(t)); Σ(t))`. -/
theorem hasDerivWithinAt_totalEnergy_of_isVelocityGriffithODESol {d : ℕ}
    {C : FourthOrderTensor (Fin d)} {Gc : ℝ} {αStar : ℝ → ℝ}
    (hα : IsVelocityDissipation Gc αStar)
    (hcoerc : Filter.Tendsto αStar Filter.atTop Filter.atTop)
    {Ω ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    {g f q g' f' q' : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {μD μN : Measure (EuclideanSpace ℝ (Fin d))}
    {ℓ₀ ℓ₁ : ℝ} {Sp : ℝ → Set (EuclideanSpace ℝ (Fin d))}
    (hSp : IsCrackPath Ω ΓD ℓ₀ ℓ₁ Sp)
    {u : ℝ → Set (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {t₀ t₁ t : ℝ} (ht₀₁ : t₀ < t₁) {L : ℝ → ℝ}
    (hL : IsVelocityGriffithODESol Gc αStar
      (fun ℓ τ ↦ energyReleaseRate (energyProfile C Ω ΓD ΓN g f q μN Sp) ℓ τ) t₀ t₁ ℓ₀ L)
    (ht : t ∈ Set.Icc t₀ t₁)
    (hL_mem : ∀ τ ∈ Set.Icc t₀ t₁, L τ ∈ Set.Icc ℓ₀ ℓ₁)
    {DE : ℝ × ℝ →L[ℝ] ℝ}
    (hE_fderiv : HasFDerivAt
      (fun p : ℝ × ℝ ↦ energyProfile C Ω ΓD ΓN g f q μN Sp p.1 p.2) DE (L t, t))
    (hEt : HasDerivAt (fun τ ↦ energyProfile C Ω ΓD ΓN g f q μN Sp (L t) τ)
      (energyInjectionRate C Ω ΓD ΓN g' f' q' ν μD μN t (u t (Sp (L t))) (Sp (L t))) t) :
    HasDerivWithinAt (fun τ ↦ totalEnergy C Gc Ω ΓD ΓN g f q μN τ (Sp (L τ)))
      (-αStar (derivWithin L (Set.Icc t₀ t₁) t) * derivWithin L (Set.Icc t₀ t₁) t +
        energyInjectionRate C Ω ΓD ΓN g' f' q' ν μD μN t (u t (Sp (L t))) (Sp (L t)))
      (Set.Icc t₀ t₁) t := by
  let E := energyProfile C Ω ΓD ΓN g f q μN Sp
  let V := derivWithin L (Set.Icc t₀ t₁) t
  have hstate : IsVelocityGriffithState Gc αStar (energyReleaseRate E (L t) t) V :=
    hL.isVelocityGriffithState ht₀₁ hα hcoerc ht
  have hdiss : V * (Gc - energyReleaseRate E (L t) t) = -αStar V * V := by
    have hmul := sub_mul_eq_αStar_mul_of_isVelocityGriffithState hstate
    linear_combination -hmul
  have hcr := hasDerivWithinAt_totalEnergy_crackPath Gc hSp ht hL_mem
    ((isVelocityGriffithODESol_iff.mp hL).2.2 t ht).differentiableWithinAt.hasDerivWithinAt
    hE_fderiv hEt
  refine hcr.congr_deriv ?_
  rw [hdiss]

/-- Linear specialization of Theorem `\ref{th-edi}` for `α^*(V) = α V` (`α > 0`, `G_c > 0`):
`(d/dt) E_{tot}^*(t; Σ(t)) = -α V(t)^2 + \dot{F}(t, u(t; Σ(t)); Σ(t))`. -/
theorem hasDerivWithinAt_totalEnergy_of_linear {d : ℕ}
    {C : FourthOrderTensor (Fin d)} {Gc α : ℝ} (hGc : 0 < Gc) (hα : 0 < α)
    {Ω ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    {g f q g' f' q' : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {μD μN : Measure (EuclideanSpace ℝ (Fin d))}
    {ℓ₀ ℓ₁ : ℝ} {Sp : ℝ → Set (EuclideanSpace ℝ (Fin d))}
    (hSp : IsCrackPath Ω ΓD ℓ₀ ℓ₁ Sp)
    {u : ℝ → Set (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {t₀ t₁ t : ℝ} (ht₀₁ : t₀ < t₁) {L : ℝ → ℝ}
    (hL : IsVelocityGriffithODESol Gc (linearVelocityDissipation α)
      (fun ℓ τ ↦ energyReleaseRate (energyProfile C Ω ΓD ΓN g f q μN Sp) ℓ τ) t₀ t₁ ℓ₀ L)
    (ht : t ∈ Set.Icc t₀ t₁)
    (hL_mem : ∀ τ ∈ Set.Icc t₀ t₁, L τ ∈ Set.Icc ℓ₀ ℓ₁)
    {DE : ℝ × ℝ →L[ℝ] ℝ}
    (hE_fderiv : HasFDerivAt
      (fun p : ℝ × ℝ ↦ energyProfile C Ω ΓD ΓN g f q μN Sp p.1 p.2) DE (L t, t))
    (hEt : HasDerivAt (fun τ ↦ energyProfile C Ω ΓD ΓN g f q μN Sp (L t) τ)
      (energyInjectionRate C Ω ΓD ΓN g' f' q' ν μD μN t (u t (Sp (L t))) (Sp (L t))) t) :
    HasDerivWithinAt (fun τ ↦ totalEnergy C Gc Ω ΓD ΓN g f q μN τ (Sp (L τ)))
      (-α * derivWithin L (Set.Icc t₀ t₁) t ^ 2 +
        energyInjectionRate C Ω ΓD ΓN g' f' q' ν μD μN t (u t (Sp (L t))) (Sp (L t)))
      (Set.Icc t₀ t₁) t := by
  have h := hasDerivWithinAt_totalEnergy_of_isVelocityGriffithODESol
    (isVelocityDissipation_linear hGc hα) (tendsto_linearVelocityDissipation_atTop hα)
    hSp ht₀₁ hL ht hL_mem hE_fderiv hEt
  refine h.congr_deriv ?_
  rw [linearVelocityDissipation_def]
  ring

/-! ### 6. Planar Slit-Crack Benchmark Instantiation (`d = 2`, `isotropicElasticity 1 1`) -/

/-- Non-degenerate uniaxial stretch displacement `u(t, x) = (t x₀, 0)` on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarStretch (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 (t * x 0)

/-- Unfolding identity for `planarStretch`. -/
theorem planarStretch_def (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarStretch t x = EuclideanSpace.single 0 (t * x 0) := by rfl

/-- Exact linearized strain of `planarStretch t`: `e[u(t)](x) = diag(t, 0)`. -/
theorem linearStrain_planarStretch (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    linearStrain (planarStretch t) x = Matrix.of ![![t, 0], ![0, 0]] := by
  let F : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![t, 0], ![0, 0]]
  have hlin : planarStretch t = fun Y ↦ F.toEuclideanLin Y + 0 := by
    ext Y i
    fin_cases i <;> simp [planarStretch_def, Matrix.toEuclideanLin, Matrix.vecHead, F]
  have hF : Matrix.deformationMatrix (planarStretch t) x = F := by
    rw [hlin]
    exact Matrix.deformationMatrix_affine F 0 x
  rw [linearStrain_def, hF]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.infinitesimalStrain_apply, F]
  ring

/-- Exact Cauchy stress of `planarStretch t` under `isotropicElasticity 1 1` (`d = 2`):
`σ[u(t)](x) = diag(2t, 0)`. -/
theorem linearStress_planarStretch (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    linearStress (isotropicElasticity 1 1) (planarStretch t) x =
      Matrix.of ![![2 * t, 0], ![0, 0]] := by
  rw [linearStress_def, linearStrain_planarStretch, isotropicElasticity_def]
  have h2 : (Fintype.card (Fin 2) : ℝ) * 1 = 2 := by norm_num
  have h2' : (2 : ℝ) * 1 = 2 := by norm_num
  rw [h2, h2', isotropicTensor_def, applyMatrix_add_left, applyMatrix_smul_left,
    applyMatrix_smul_left, ← smul_add, ← applyMatrix_add_left,
    sphericalProjector_add_deviatoricProjector,
    applyMatrix_symmIdentity_of_isSymm (by ext i j; fin_cases i <;> fin_cases j <;> simp)]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Exact stored strain energy density of `planarStretch t` under `isotropicElasticity 1 1`:
`σ[u(t)](x) : e[u(t)](x) = 2 t^2`. -/
theorem strainEnergyDensity_planarStretch (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    strainEnergyDensity (isotropicElasticity 1 1) (planarStretch t) x = 2 * t ^ 2 := by
  rw [strainEnergyDensity_def, linearStress_planarStretch, linearStrain_planarStretch,
    frobenius_real_inner_eq_sum_mul]
  simp [Fin.sum_univ_two]
  ring

/-- Two-dimensional Lebesgue volume of `planarRect = (0, 2) × (-1, 1)` equals `ENNReal.ofReal 4`. -/
theorem volume_planarRect : volume planarRect = ENNReal.ofReal 4 := by
  let e := EuclideanSpace.consEquivL ℝ 1
  have hmp : MeasurePreserving e volume volume := EuclideanSpace.measurePreserving_consEquivL 1
  have hmeas : MeasurableSet planarRect := by
    rw [planarRect_def]
    exact (measurableSet_Ioo.preimage (PiLp.continuous_apply 2 _ 0).measurable).inter
      (measurableSet_Ioo.preimage (PiLp.continuous_apply 2 _ 1).measurable)
  have hpre : e ⁻¹' planarRect =
      Set.Ioo (0 : ℝ) 2 ×ˢ ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) ⁻¹' Set.Ioo (-1) 1) := by
    ext ⟨a, y⟩
    dsimp only [e]
    simp [mem_planarRect_iff, EuclideanSpace.consEquivL_apply]
  have hmp1 : MeasurePreserving (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) volume volume :=
    TauCeti.volume_preserving_euclideanSpace_proj (0 : Fin 1)
  rw [← hmp.measure_preimage hmeas.nullMeasurableSet, hpre,
    Measure.volume_eq_prod, Measure.prod_prod,
    hmp1.measure_preimage (measurableSet_Ioo (α := ℝ)).nullMeasurableSet,
    Real.volume_Ioo, Real.volume_Ioo]
  norm_num [← ENNReal.ofReal_mul]

/-- Real Lebesgue measure of `planarRect \ planarSlit ℓ` equals `4` for every `ℓ : ℝ`. -/
theorem volume_real_planarRect_sdiff_planarSlit (ℓ : ℝ) :
    volume.real (planarRect \ planarSlit ℓ) = 4 := by
  have hnull : volume (planarSlit ℓ) = 0 :=
    volume_eq_zero_of_mem_admissibleCracks (planarSlit_mem_admissibleCracks ℓ)
  have hae : planarRect \ planarSlit ℓ =ᵐ[volume] planarRect := by
    have hnot : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))), x ∉ planarSlit ℓ :=
      ae_iff.mpr (by simp only [not_not]; exact hnull)
    filter_upwards [hnot] with x hx
    simp [hx]
  rw [measureReal_def, measure_congr hae, volume_planarRect, ENNReal.toReal_ofReal (by norm_num)]

/-- Joint non-vacuity benchmark on `(planarRect, planarTopBottom)` with `planarSlit` (`d = 2`,
`isotropicElasticity 1 1`): the uniaxial stretch `planarStretch t` has strictly positive strain
energy `4 t^2` (`t ≠ 0`), `planarSlit` is a valid crack path on `[0, 2]`, and for `G_c = 1`,
`α = 1`, and arrested length `L(t) = 1 / 2` on `[0, 1]`, `IsClassicalGriffithSol`,
`IsVelocityGriffithODESol`, and Theorem `\ref{th-edi}` all hold jointly. -/
theorem benchmark_planarSlit_variational_dissipation :
    let C : FourthOrderTensor (Fin 2) := isotropicElasticity 1 1
    HasMajorSymm C ∧ IsPosSemidefOnSymm C ∧
    IsCrackPath planarRect planarTopBottom 0 2 planarSlit ∧
    (∀ ℓ t : ℝ,
      (1 / 2 : ℝ) * (∫ x in planarRect \ planarSlit ℓ, strainEnergyDensity C (planarStretch t) x) =
        4 * t ^ 2) ∧
    let E : ℝ → ℝ → ℝ := fun _ t ↦ 4 * t ^ 2
    let L : ℝ → ℝ := fun _ ↦ 1 / 2
    IsClassicalGriffithSol 1 E L 0 1 ∧
    IsVelocityGriffithODESol 1 (linearVelocityDissipation 1)
      (fun ℓ t ↦ energyReleaseRate E ℓ t) 0 1 (1 / 2) L ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun τ ↦ E (L τ) τ + 1 * L τ) (8 * t) (Set.Icc 0 1) t := by
  dsimp only
  refine ⟨by rw [isotropicElasticity_def]; exact hasMajorSymm_isotropicTensor _ _,
    isPosSemidefOnSymm_isotropicElasticity zero_le_one zero_le_one,
    isCrackPath_planarSlit le_rfl le_rfl, ?_, ?_, ?_, ?_⟩
  · intro ℓ t
    simp_rw [strainEnergyDensity_planarStretch]
    rw [setIntegral_const, smul_eq_mul, volume_real_planarRect_sdiff_planarSlit]
    ring
  · have hG : ∀ ℓ t : ℝ, energyReleaseRate (fun _ τ ↦ 4 * τ ^ 2) ℓ t = 0 := fun ℓ t ↦ by
      rw [energyReleaseRate_def, deriv_const, neg_zero]
    have hderiv0 : ∀ t : ℝ, derivWithin (fun _ : ℝ ↦ (1 / 2 : ℝ)) (Set.Icc 0 1) t = 0 :=
      fun t ↦ congrFun (derivWithin_const (Set.Icc 0 1) (1 / 2 : ℝ)) t
    refine ⟨zero_lt_one, differentiableOn_const _, fun t _ ↦ ?_⟩
    rw [hderiv0 t, hG]
    norm_num
  · have hG : ∀ ℓ t : ℝ, energyReleaseRate (fun _ τ ↦ 4 * τ ^ 2) ℓ t = 0 := fun ℓ t ↦ by
      rw [energyReleaseRate_def, deriv_const, neg_zero]
    rw [isVelocityGriffithODESol_iff]
    refine ⟨rfl, continuousOn_const, fun t _ ↦ ?_⟩
    rw [hG, zero_sub, inverseMobility_linear zero_lt_one, posPart_eq_zero (by norm_num), mul_zero]
    exact hasDerivWithinAt_const t _ _
  · intro t _
    have hd : HasDerivAt (fun τ : ℝ ↦ 4 * τ ^ 2 + 1 * (1 / 2 : ℝ)) (8 * t) t := by
      refine (((hasDerivAt_pow 2 t).const_mul 4).add_const _).congr_deriv ?_
      ring
    exact hd.hasDerivWithinAt

end Papers.arxiv_2311_00730
