module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sankalp Tiwari, Anindya Chatterjee,
   "Solution of planar elastic stress problems using stress basis functions", arXiv:2304.13251,
   https://arxiv.org/abs/2304.13251. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.Orthotropic
public import PaperLib.Analysis.Elasticity.PlaneVoigt
public import PaperLib.Analysis.Elasticity.Poromechanics
public import PaperLib.Geometry.SmoothBoundary.Basic

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions, Plane-Strain Constitutive Tensors, and Tensor Integration by Parts

Foundational definitions for the formalization of `arXiv:2304.13251v1` (*Solution of planar
elastic stress problems using stress basis functions*, Tiwari & Chatterjee):

1. **Planar trace and boundary traction**: `planarTrace`, `stressTraction`, and linearity APIs
   over canonical `Matrix (Fin d) (Fin d) ℝ` and `TauCeti.PDE.boundaryOutwardUnitNormal`.
2. **Admissible stress spaces**: `IsRegularStressOn`,
   `IsTractionAdmissible` ($\tilde{\mathcal{Q}}$), `IsEquilibriumStress` ($\mathcal{Q}$),
   `IsResidualStress` ($\mathcal{Q}_R$), `IsBodyForceStress` ($\mathcal{Q}_b$), and
   `IsCompatibleStrain`.
3. **Variational energy functionals**: `strainEnergy` ($\mathcal{E}$), `complianceBilin`,
   `traceEnergy` ($\mathcal{T}$), `bodyForceTraceEnergy` ($\mathcal{T}_b$), and the plane-strain
   Hooke tensors `planeStrainCompliance` and `planeStrainStiffness` via
   `Elasticity.isotropicTensor`.
4. **Tensor integration by parts**: `gaussGreen_tensor_displacement` bridging
   `Elasticity.tensorDiv` and `TauCeti.PDE.gaussGreen_outward`.

## Main declarations

- `Papers.arxiv_2304_13251.planarTrace`
- `Papers.arxiv_2304_13251.stressTraction`
- `Papers.arxiv_2304_13251.IsRegularStressOn`
- `Papers.arxiv_2304_13251.IsTractionAdmissible`
- `Papers.arxiv_2304_13251.IsEquilibriumStress`
- `Papers.arxiv_2304_13251.IsResidualStress`
- `Papers.arxiv_2304_13251.IsBodyForceStress`
- `Papers.arxiv_2304_13251.IsCompatibleStrain`
- `Papers.arxiv_2304_13251.planeStrainCompliance`
- `Papers.arxiv_2304_13251.planeStrainStiffness`
- `Papers.arxiv_2304_13251.strainEnergy`
- `Papers.arxiv_2304_13251.complianceBilin`
- `Papers.arxiv_2304_13251.traceEnergy`
- `Papers.arxiv_2304_13251.bodyForceTraceEnergy`
- `Papers.arxiv_2304_13251.gaussGreen_tensor_displacement`

## Source correspondence

- `ManuscriptArXiv.tex:68-105` (notation, `edefQ`, `tildQ`, `\mathcal{E}`, `\mathcal{T}`)
- `ManuscriptArXiv.tex:153-158, 199-203, 256-260` (`\bar{\sigma}`, `L2e`, `ss`)
- `ManuscriptArXiv.tex:432-435, 800-816, 1310-1331`
  (`\mathcal{Q}_R`, `\mathcal{Q}_b`, `\mathcal{T}_b`)

## Formalization Notes

None in this core-definitions module.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_13251

open Elasticity Matrix MeasureTheory Set TauCeti.PDE
open scoped ContDiff InnerProductSpace Matrix.Norms.Frobenius Topology

/-! ### 1. Matrix Inner Product Identities, Planar Trace, and Boundary Traction -/

section PlanarTraceAndTraction

variable {d : ℕ}

/-- Frobenius inner product of any square matrix with the identity equals its trace. -/
@[grind =]
theorem frobenius_inner_one_right (A : Matrix (Fin d) (Fin d) ℝ) :
    ⟪A, (1 : Matrix (Fin d) (Fin d) ℝ)⟫_ℝ = A.trace := by
  rw [frobenius_real_inner_eq_sum_mul, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp [Matrix.diag]
  · intro j _ hji; simp [Matrix.one_apply_ne (Ne.symm hji)]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Frobenius inner product with `1` on the left equals the trace. -/
@[grind =]
theorem frobenius_inner_one_left (A : Matrix (Fin d) (Fin d) ℝ) :
    ⟪(1 : Matrix (Fin d) (Fin d) ℝ), A⟫_ℝ = A.trace := by
  rw [real_inner_comm, frobenius_inner_one_right]

/-- Matrix multiplication by a symmetric matrix is self-adjoint for the Euclidean inner product. -/
theorem inner_toEuclideanLin_comm {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm)
    (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪A.toEuclideanLin u, v⟫_ℝ = ⟪u, A.toEuclideanLin v⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  change ∑ i : Fin d, v i * (A.mulVec u) i = ∑ i : Fin d, (A.mulVec v) i * u i
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hA.apply i j]; ring

/-- The planar trace `\bar{\sigma} = \sigma_{xx} + \sigma_{yy}` of a `2 × 2` stress matrix. -/
def planarTrace (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := A.trace

/-- Definitional unfolding of `planarTrace`. -/
theorem planarTrace_def (A : Matrix (Fin 2) (Fin 2) ℝ) : planarTrace A = A.trace := by rfl

/-- Coordinate expansion of the planar trace. -/
theorem planarTrace_apply (A : Matrix (Fin 2) (Fin 2) ℝ) : planarTrace A = A 0 0 + A 1 1 := by
  rw [planarTrace_def, Matrix.trace_fin_two]

@[simp, grind =]
theorem planarTrace_zero : planarTrace (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
  simp [planarTrace_apply]

@[simp, grind =]
theorem planarTrace_one : planarTrace (1 : Matrix (Fin 2) (Fin 2) ℝ) = 2 := by
  norm_num [planarTrace_apply]

@[simp, grind =]
theorem planarTrace_add (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    planarTrace (A + B) = planarTrace A + planarTrace B := by
  simp only [planarTrace_apply, Matrix.add_apply]; ring

@[simp, grind =]
theorem planarTrace_sub (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    planarTrace (A - B) = planarTrace A - planarTrace B := by
  simp only [planarTrace_apply, Matrix.sub_apply]; ring

@[simp, grind =]
theorem planarTrace_neg (A : Matrix (Fin 2) (Fin 2) ℝ) : planarTrace (-A) = -planarTrace A := by
  simp only [planarTrace_apply, Matrix.neg_apply]; ring

@[simp, grind =]
theorem planarTrace_smul (c : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    planarTrace (c • A) = c * planarTrace A := by
  simp only [planarTrace_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- In 3D plane strain (`σ₂₂ = ν (σ₀₀ + σ₁₁)`), the full 3D trace equals `(1 + ν) * \bar{σ}`
(`ManuscriptArXiv.tex`, Footnote 2). -/
theorem planeStrain_trace3D_eq (ν : ℝ) (σ : Matrix (Fin 2) (Fin 2) ℝ) :
    σ 0 0 + σ 1 1 + ν * planarTrace σ = (1 + ν) * planarTrace σ := by
  rw [planarTrace_apply]; ring

/-- Boundary surface traction `\bm{\sigma} \bm{n}` evaluated using the canonical outward unit
normal `TauCeti.PDE.boundaryOutwardUnitNormal Ω`. -/
def stressTraction (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (σ x).toEuclideanLin (boundaryOutwardUnitNormal Ω x)

/-- Definitional unfolding of `stressTraction`. -/
theorem stressTraction_def (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    stressTraction σ Ω x = (σ x).toEuclideanLin (boundaryOutwardUnitNormal Ω x) := by rfl

@[simp, grind =]
theorem stressTraction_apply (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    stressTraction σ Ω x i = ∑ j : Fin d, σ x i j * boundaryOutwardUnitNormal Ω x j := by rfl

@[simp, grind =]
theorem stressTraction_zero (Ω : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    stressTraction (fun _ ↦ (0 : Matrix (Fin d) (Fin d) ℝ)) Ω x = 0 := by
  ext i; simp

theorem stressTraction_add (σ₁ σ₂ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    stressTraction (fun y ↦ σ₁ y + σ₂ y) Ω x =
      stressTraction σ₁ Ω x + stressTraction σ₂ Ω x := by
  ext i; simp [add_mul, Finset.sum_add_distrib]

theorem stressTraction_sub (σ₁ σ₂ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    stressTraction (fun y ↦ σ₁ y - σ₂ y) Ω x =
      stressTraction σ₁ Ω x - stressTraction σ₂ Ω x := by
  ext i; simp [sub_mul, Finset.sum_sub_distrib]

theorem stressTraction_smul (c : ℝ) (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    stressTraction (fun y ↦ c • σ y) Ω x = c • stressTraction σ Ω x := by
  ext i; simp [mul_assoc, Finset.mul_sum]

end PlanarTraceAndTraction

/-! ### 2. Admissible Stress Sets and Strain Compatibility -/

section AdmissibleStresses

variable {d : ℕ}

/-- A stress tensor field `σ` is regular on an open neighborhood `W` if its entries are `C¹` on
`W` and `σ x` is symmetric for every `x ∈ W`. -/
def IsRegularStressOn (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (W : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  (∀ x ∈ W, (σ x).IsSymm) ∧ ∀ i j, ContDiffOn ℝ 1 (fun x ↦ σ x i j) W

/-- Definitional unfolding of `IsRegularStressOn`. -/
theorem isRegularStressOn_def (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (W : Set (EuclideanSpace ℝ (Fin d))) :
    IsRegularStressOn σ W =
      ((∀ x ∈ W, (σ x).IsSymm) ∧ ∀ i j, ContDiffOn ℝ 1 (fun x ↦ σ x i j) W) := by rfl

@[simp, grind =]
theorem isRegularStressOn_iff {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {W : Set (EuclideanSpace ℝ (Fin d))} :
    IsRegularStressOn σ W ↔
      (∀ x ∈ W, (σ x).IsSymm) ∧ ∀ i j, ContDiffOn ℝ 1 (fun x ↦ σ x i j) W := by
  rw [isRegularStressOn_def]

theorem IsRegularStressOn.zero (W : Set (EuclideanSpace ℝ (Fin d))) :
    IsRegularStressOn (fun _ ↦ (0 : Matrix (Fin d) (Fin d) ℝ)) W :=
  isRegularStressOn_iff.mpr ⟨fun _ _ ↦ Matrix.isSymm_zero, fun _ _ ↦ contDiffOn_const⟩

theorem IsRegularStressOn.add {σ₁ σ₂ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {W : Set (EuclideanSpace ℝ (Fin d))}
    (h₁ : IsRegularStressOn σ₁ W) (h₂ : IsRegularStressOn σ₂ W) :
    IsRegularStressOn (fun x ↦ σ₁ x + σ₂ x) W := by
  rw [isRegularStressOn_iff] at h₁ h₂ ⊢
  exact ⟨fun x hx ↦ (h₁.1 x hx).add (h₂.1 x hx), fun i j ↦ (h₁.2 i j).add (h₂.2 i j)⟩

theorem IsRegularStressOn.sub {σ₁ σ₂ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {W : Set (EuclideanSpace ℝ (Fin d))}
    (h₁ : IsRegularStressOn σ₁ W) (h₂ : IsRegularStressOn σ₂ W) :
    IsRegularStressOn (fun x ↦ σ₁ x - σ₂ x) W := by
  rw [isRegularStressOn_iff] at h₁ h₂ ⊢
  exact ⟨fun x hx ↦ (h₁.1 x hx).sub (h₂.1 x hx), fun i j ↦ (h₁.2 i j).sub (h₂.2 i j)⟩

theorem IsRegularStressOn.smul (c : ℝ) {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {W : Set (EuclideanSpace ℝ (Fin d))} (hσ : IsRegularStressOn σ W) :
    IsRegularStressOn (fun x ↦ c • σ x) W := by
  rw [isRegularStressOn_iff] at hσ ⊢
  exact ⟨fun x hx ↦ (hσ.1 x hx).smul c, fun i j ↦ contDiffOn_const.mul (hσ.2 i j)⟩

theorem IsRegularStressOn.continuousOn {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {W : Set (EuclideanSpace ℝ (Fin d))} (hσ : IsRegularStressOn σ W) :
    ContinuousOn σ W := by
  rw [isRegularStressOn_iff] at hσ
  refine continuousOn_iff_continuous_domRestrict.mpr (continuous_matrix fun i j ↦ ?_)
  exact continuousOn_iff_continuous_domRestrict.mp (hσ.2 i j).continuousOn

theorem IsRegularStressOn.differentiableAt_entry
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW : IsOpen W) (hσ : IsRegularStressOn σ W)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ W) (i j : Fin d) :
    DifferentiableAt ℝ (fun y ↦ σ y i j) x :=
  ((isRegularStressOn_iff.mp hσ).2 i j).differentiableOn (by simp) |>.differentiableAt
    (hW.mem_nhds hx)

theorem IsRegularStressOn.continuousOn_tensorDiv
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW : IsOpen W) (hσ : IsRegularStressOn σ W) :
    ContinuousOn (tensorDiv σ) W := by
  have hσ' := isRegularStressOn_iff.mp hσ
  have hcoord : ∀ i : Fin d, ContinuousOn (fun x ↦ tensorDiv σ x i) W := fun i ↦ by
    have hterm : ∀ j : Fin d,
        ContinuousOn (fun x ↦ fderiv ℝ (fun y ↦ σ y i j) x (EuclideanSpace.single j (1 : ℝ))) W :=
      fun j ↦ by
        have hf := (hσ'.2 i j).continuousOn_fderivWithin hW.uniqueDiffOn (by simp)
        have hf' : ContinuousOn (fun x ↦ fderiv ℝ (fun y ↦ σ y i j) x) W :=
          hf.congr fun x hx ↦ (fderivWithin_of_isOpen hW hx).symm
        exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).continuous
          |>.comp_continuousOn hf'
    have hsum : ∀ s : Finset (Fin d),
        ContinuousOn (fun x ↦ ∑ j ∈ s, fderiv ℝ (fun y ↦ σ y i j) x
          (EuclideanSpace.single j (1 : ℝ))) W := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | insert a s ha ih =>
        have hstep :
            (fun x ↦ ∑ j ∈ insert a s, fderiv ℝ (fun y ↦ σ y i j) x
              (EuclideanSpace.single j (1 : ℝ))) =
            fun x ↦ fderiv ℝ (fun y ↦ σ y i a) x (EuclideanSpace.single a (1 : ℝ)) +
              ∑ j ∈ s, fderiv ℝ (fun y ↦ σ y i j) x (EuclideanSpace.single j (1 : ℝ)) := by
          ext x; exact Finset.sum_insert ha
        rw [hstep]
        exact (hterm a).add ih
    simpa only [tensorDiv_apply] using hsum Finset.univ
  have hpi : ContinuousOn (fun x i ↦ tensorDiv σ x i) W := continuousOn_pi.mpr hcoord
  exact (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearEquiv.continuous
    |>.comp_continuousOn hpi

/-- Traction-admissible stress set `\tilde{\mathcal{Q}}`: regular symmetric stress fields on `W`
satisfying `\sigma n = \tau` on `frontier \Omega`. -/
def IsTractionAdmissible (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (Ω W : Set (EuclideanSpace ℝ (Fin d)))
    (τ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsRegularStressOn σ W ∧ ∀ x ∈ frontier Ω, stressTraction σ Ω x = τ x

theorem isTractionAdmissible_def (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (Ω W : Set (EuclideanSpace ℝ (Fin d)))
    (τ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsTractionAdmissible σ Ω W τ =
      (IsRegularStressOn σ W ∧ ∀ x ∈ frontier Ω, stressTraction σ Ω x = τ x) := by rfl

@[simp, grind =]
theorem isTractionAdmissible_iff {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {Ω W : Set (EuclideanSpace ℝ (Fin d))}
    {τ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    IsTractionAdmissible σ Ω W τ ↔
      IsRegularStressOn σ W ∧ ∀ x ∈ frontier Ω, stressTraction σ Ω x = τ x := by
  rw [isTractionAdmissible_def]

/-- Equilibrium stress set `\mathcal{Q}`: traction-admissible symmetric stress fields with
`\mathrm{div}\,\sigma = 0` on `\Omega`. -/
def IsEquilibriumStress (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (Ω W : Set (EuclideanSpace ℝ (Fin d)))
    (τ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsTractionAdmissible σ Ω W τ ∧ ∀ x ∈ Ω, tensorDiv σ x = 0

theorem isEquilibriumStress_def (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (Ω W : Set (EuclideanSpace ℝ (Fin d)))
    (τ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsEquilibriumStress σ Ω W τ =
      (IsTractionAdmissible σ Ω W τ ∧ ∀ x ∈ Ω, tensorDiv σ x = 0) := by rfl

@[simp, grind =]
theorem isEquilibriumStress_iff {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {Ω W : Set (EuclideanSpace ℝ (Fin d))}
    {τ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    IsEquilibriumStress σ Ω W τ ↔
      IsTractionAdmissible σ Ω W τ ∧ ∀ x ∈ Ω, tensorDiv σ x = 0 := by
  rw [isEquilibriumStress_def]

/-- Residual stress set `\mathcal{Q}_R`: self-equilibrated, traction-free symmetric stress fields on
`\Omega`. -/
def IsResidualStress (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (Ω W : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsEquilibriumStress σ Ω W (fun _ ↦ 0)

theorem isResidualStress_def (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (Ω W : Set (EuclideanSpace ℝ (Fin d))) :
    IsResidualStress σ Ω W = IsEquilibriumStress σ Ω W (fun _ ↦ 0) := by rfl

@[simp, grind =]
theorem isResidualStress_iff {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {Ω W : Set (EuclideanSpace ℝ (Fin d))} :
    IsResidualStress σ Ω W ↔
      IsRegularStressOn σ W ∧
        (∀ x ∈ frontier Ω, stressTraction σ Ω x = 0) ∧
        (∀ x ∈ Ω, tensorDiv σ x = 0) := by
  rw [isResidualStress_def, isEquilibriumStress_iff, isTractionAdmissible_iff, and_assoc]

/-- The difference of two equilibrium stresses in `\mathcal{Q}` for the same traction `\tau` is a
residual stress in `\mathcal{Q}_R`. -/
theorem isResidualStress_sub {σ₁ σ₂ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {Ω W : Set (EuclideanSpace ℝ (Fin d))} {τ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hW : IsOpen W) (hΩW : Ω ⊆ W)
    (h₁ : IsEquilibriumStress σ₁ Ω W τ) (h₂ : IsEquilibriumStress σ₂ Ω W τ) :
    IsResidualStress (fun x ↦ σ₁ x - σ₂ x) Ω W := by
  rcases isEquilibriumStress_iff.mp h₁ with ⟨h1t, h1d⟩
  rcases isTractionAdmissible_iff.mp h1t with ⟨h1r, h1f⟩
  rcases isEquilibriumStress_iff.mp h₂ with ⟨h2t, h2d⟩
  rcases isTractionAdmissible_iff.mp h2t with ⟨h2r, h2f⟩
  refine isResidualStress_iff.mpr ⟨h1r.sub h2r, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [stressTraction_sub, h1f x hx, h2f x hx, sub_self]
  · ext i
    simp only [tensorDiv_apply, PiLp.zero_apply]
    have hdiff : ∀ j : Fin d,
        fderiv ℝ (fun y ↦ σ₁ y i j - σ₂ y i j) x =
          fderiv ℝ (fun y ↦ σ₁ y i j) x - fderiv ℝ (fun y ↦ σ₂ y i j) x := fun j ↦
      fderiv_sub (h1r.differentiableAt_entry hW (hΩW hx) i j)
        (h2r.differentiableAt_entry hW (hΩW hx) i j)
    have heq :
        (∑ j : Fin d, fderiv ℝ (fun y ↦ (σ₁ y - σ₂ y) i j) x (EuclideanSpace.single j (1 : ℝ))) =
          tensorDiv σ₁ x i - tensorDiv σ₂ x i := by
      simp only [Matrix.sub_apply, tensorDiv_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hdiff j, FunLike.coe_sub, Pi.sub_apply]
    rw [heq, h1d x hx, h2d x hx, PiLp.zero_apply, sub_self]

/-- Any sum `\sigma + c \eta` of an equilibrium stress `\sigma \in \mathcal{Q}` and a scaled
residual stress `c \cdot \eta \in \mathcal{Q}_R` stays in `\mathcal{Q}`. -/
theorem isEquilibriumStress_add_smul {σ η : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {Ω W : Set (EuclideanSpace ℝ (Fin d))} {τ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hW : IsOpen W) (hΩW : Ω ⊆ W) (c : ℝ)
    (hσ : IsEquilibriumStress σ Ω W τ) (hη : IsResidualStress η Ω W) :
    IsEquilibriumStress (fun x ↦ σ x + c • η x) Ω W τ := by
  rcases isEquilibriumStress_iff.mp hσ with ⟨hσt, hσd⟩
  rcases isTractionAdmissible_iff.mp hσt with ⟨hσr, hσf⟩
  rcases isResidualStress_iff.mp hη with ⟨hηr, hηf, hηd⟩
  refine isEquilibriumStress_iff.mpr
    ⟨isTractionAdmissible_iff.mpr ⟨hσr.add (hηr.smul c), fun x hx ↦ ?_⟩, fun x hx ↦ ?_⟩
  · rw [stressTraction_add, stressTraction_smul, hσf x hx, hηf x hx, smul_zero, add_zero]
  · ext i
    simp only [tensorDiv_apply, PiLp.zero_apply]
    have hdiff : ∀ j : Fin d,
        fderiv ℝ (fun y ↦ σ y i j + c * η y i j) x =
          fderiv ℝ (fun y ↦ σ y i j) x + c • fderiv ℝ (fun y ↦ η y i j) x := fun j ↦ by
      have hc : (fun y ↦ c * η y i j) = fun y ↦ c • η y i j := rfl
      rw [fderiv_fun_add (hσr.differentiableAt_entry hW (hΩW hx) i j)
        ((hηr.differentiableAt_entry hW (hΩW hx) i j).const_mul c), hc,
        fderiv_fun_const_smul (hηr.differentiableAt_entry hW (hΩW hx) i j)]
    have heq :
        (∑ j : Fin d, fderiv ℝ (fun y ↦ (σ y + c • η y) i j) x
            (EuclideanSpace.single j (1 : ℝ))) =
          tensorDiv σ x i + c * tensorDiv η x i := by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, tensorDiv_apply, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hdiff j, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [heq, hσd x hx, hηd x hx, PiLp.zero_apply, mul_zero, add_zero]

/-- Body-force equilibrium stress set `\mathcal{Q}_b`: traction-admissible symmetric stress fields
satisfying `\mathrm{div}\,\sigma + b = 0` on `\Omega`. -/
def IsBodyForceStress (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (Ω W : Set (EuclideanSpace ℝ (Fin d)))
    (b τ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsTractionAdmissible σ Ω W τ ∧ ∀ x ∈ Ω, tensorDiv σ x + b x = 0

theorem isBodyForceStress_def (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (Ω W : Set (EuclideanSpace ℝ (Fin d)))
    (b τ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsBodyForceStress σ Ω W b τ =
      (IsTractionAdmissible σ Ω W τ ∧ ∀ x ∈ Ω, tensorDiv σ x + b x = 0) := by rfl

@[simp, grind =]
theorem isBodyForceStress_iff {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {Ω W : Set (EuclideanSpace ℝ (Fin d))}
    {b τ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    IsBodyForceStress σ Ω W b τ ↔
      IsTractionAdmissible σ Ω W τ ∧ ∀ x ∈ Ω, tensorDiv σ x + b x = 0 := by
  rw [isBodyForceStress_def]

/-- Difference of two stresses in `\mathcal{Q}_b` is a residual stress in `\mathcal{Q}_R`. -/
theorem isResidualStress_sub_of_bodyForce
    {σ₁ σ₂ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {Ω W : Set (EuclideanSpace ℝ (Fin d))}
    {b τ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hW : IsOpen W) (hΩW : Ω ⊆ W)
    (h₁ : IsBodyForceStress σ₁ Ω W b τ) (h₂ : IsBodyForceStress σ₂ Ω W b τ) :
    IsResidualStress (fun x ↦ σ₁ x - σ₂ x) Ω W := by
  rcases isBodyForceStress_iff.mp h₁ with ⟨h1t, h1d⟩
  rcases isTractionAdmissible_iff.mp h1t with ⟨h1r, h1f⟩
  rcases isBodyForceStress_iff.mp h₂ with ⟨h2t, h2d⟩
  rcases isTractionAdmissible_iff.mp h2t with ⟨h2r, h2f⟩
  refine isResidualStress_iff.mpr ⟨h1r.sub h2r, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [stressTraction_sub, h1f x hx, h2f x hx, sub_self]
  · have hsum : tensorDiv σ₁ x = tensorDiv σ₂ x := by
      calc tensorDiv σ₁ x = -b x := eq_neg_of_add_eq_zero_left (h1d x hx)
        _ = tensorDiv σ₂ x := (eq_neg_of_add_eq_zero_left (h2d x hx)).symm
    ext i
    simp only [tensorDiv_apply, PiLp.zero_apply]
    have hdiff : ∀ j : Fin d,
        fderiv ℝ (fun y ↦ σ₁ y i j - σ₂ y i j) x =
          fderiv ℝ (fun y ↦ σ₁ y i j) x - fderiv ℝ (fun y ↦ σ₂ y i j) x := fun j ↦
      fderiv_sub (h1r.differentiableAt_entry hW (hΩW hx) i j)
        (h2r.differentiableAt_entry hW (hΩW hx) i j)
    have heq :
        (∑ j : Fin d, fderiv ℝ (fun y ↦ (σ₁ y - σ₂ y) i j) x (EuclideanSpace.single j (1 : ℝ))) =
          tensorDiv σ₁ x i - tensorDiv σ₂ x i := by
      simp only [Matrix.sub_apply, tensorDiv_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hdiff j, FunLike.coe_sub, Pi.sub_apply]
    rw [heq, hsum, sub_self]

/-- Adding a scaled residual stress `c • \eta` to `\sigma \in \mathcal{Q}_b` preserves
`\mathcal{Q}_b`. -/
theorem isBodyForceStress_add_smul {σ η : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {Ω W : Set (EuclideanSpace ℝ (Fin d))}
    {b τ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hW : IsOpen W) (hΩW : Ω ⊆ W) (c : ℝ)
    (hσ : IsBodyForceStress σ Ω W b τ) (hη : IsResidualStress η Ω W) :
    IsBodyForceStress (fun x ↦ σ x + c • η x) Ω W b τ := by
  rcases isBodyForceStress_iff.mp hσ with ⟨hσt, hσd⟩
  rcases isTractionAdmissible_iff.mp hσt with ⟨hσr, hσf⟩
  rcases isResidualStress_iff.mp hη with ⟨hηr, hηf, hηd⟩
  refine isBodyForceStress_iff.mpr
    ⟨isTractionAdmissible_iff.mpr ⟨hσr.add (hηr.smul c), fun x hx ↦ ?_⟩, fun x hx ↦ ?_⟩
  · rw [stressTraction_add, stressTraction_smul, hσf x hx, hηf x hx, smul_zero, add_zero]
  · have hdiv : tensorDiv (fun x ↦ σ x + c • η x) x = tensorDiv σ x := by
      ext i
      have hdiff : ∀ j : Fin d,
          fderiv ℝ (fun y ↦ σ y i j + c * η y i j) x =
            fderiv ℝ (fun y ↦ σ y i j) x + c • fderiv ℝ (fun y ↦ η y i j) x := fun j ↦ by
        have hc : (fun y ↦ c * η y i j) = fun y ↦ c • η y i j := rfl
        rw [fderiv_fun_add (hσr.differentiableAt_entry hW (hΩW hx) i j)
          ((hηr.differentiableAt_entry hW (hΩW hx) i j).const_mul c), hc,
          fderiv_fun_const_smul (hηr.differentiableAt_entry hW (hΩW hx) i j)]
      have heq :
          (∑ j : Fin d, fderiv ℝ (fun y ↦ (σ y + c • η y) i j) x
              (EuclideanSpace.single j (1 : ℝ))) =
            tensorDiv σ x i + c * tensorDiv η x i := by
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, tensorDiv_apply,
          Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hdiff j, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [tensorDiv_apply, heq, hηd x hx, PiLp.zero_apply, mul_zero, add_zero]
    rw [hdiv, hσd x hx]

/-- Global strain compatibility on `W`: a strain tensor field `\epsilon` equals the symmetric
displacement gradient `\nabla_s u` of a `C¹` displacement field `u : ℝ^d → ℝ^d` on `W`. -/
def IsCompatibleStrain (ε : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (W : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
    ContDiffOn ℝ 1 u W ∧ ∀ x ∈ W, ε x = Matrix.infinitesimalStrain (Matrix.deformationMatrix u x)

theorem isCompatibleStrain_def (ε : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (W : Set (EuclideanSpace ℝ (Fin d))) :
    IsCompatibleStrain ε W =
      ∃ u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        ContDiffOn ℝ 1 u W ∧
          ∀ x ∈ W, ε x = Matrix.infinitesimalStrain (Matrix.deformationMatrix u x) := by rfl

@[simp, grind =]
theorem isCompatibleStrain_iff {ε : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {W : Set (EuclideanSpace ℝ (Fin d))} :
    IsCompatibleStrain ε W ↔
      ∃ u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        ContDiffOn ℝ 1 u W ∧
          ∀ x ∈ W, ε x = Matrix.infinitesimalStrain (Matrix.deformationMatrix u x) := by
  rw [isCompatibleStrain_def]

end AdmissibleStresses

/-! ### 3. Plane-Strain Hooke Tensors and Energy Functionals -/

section ConstitutiveAndEnergies

variable {d : ℕ}

/-- Plane-strain isotropic compliance tensor `C⁻¹` with Young's modulus `Y` and Poisson ratio
`\nu`, represented on `Elasticity.isotropicTensor` (`ManuscriptArXiv.tex:258`). -/
def planeStrainCompliance (Y ν : ℝ) : FourthOrderTensor (Fin 2) :=
  isotropicTensor ((1 + ν) * (1 - 2 * ν) / Y) ((1 + ν) / Y)

theorem planeStrainCompliance_def (Y ν : ℝ) :
    planeStrainCompliance Y ν =
      isotropicTensor ((1 + ν) * (1 - 2 * ν) / Y) ((1 + ν) / Y) := by rfl

/-- Plane-strain isotropic stiffness tensor `C` with Young's modulus `Y` and Poisson ratio `\nu`,
represented on `Elasticity.isotropicTensor` (`ManuscriptArXiv.tex:201`). -/
def planeStrainStiffness (Y ν : ℝ) : FourthOrderTensor (Fin 2) :=
  isotropicTensor (Y / ((1 + ν) * (1 - 2 * ν))) (Y / (1 + ν))

theorem planeStrainStiffness_def (Y ν : ℝ) :
    planeStrainStiffness Y ν =
      isotropicTensor (Y / ((1 + ν) * (1 - 2 * ν))) (Y / (1 + ν)) := by rfl

theorem isHookeTensor_planeStrainCompliance (Y ν : ℝ) :
    IsHookeTensor (planeStrainCompliance Y ν) := by
  rw [planeStrainCompliance_def, isHookeTensor_iff]
  exact ⟨hasMinorSymm_isotropicTensor _ _, hasMajorSymm_isotropicTensor _ _⟩

theorem isHookeTensor_planeStrainStiffness (Y ν : ℝ) :
    IsHookeTensor (planeStrainStiffness Y ν) := by
  rw [planeStrainStiffness_def, isHookeTensor_iff]
  exact ⟨hasMinorSymm_isotropicTensor _ _, hasMajorSymm_isotropicTensor _ _⟩

/-- Matrix-action formula for plane-strain compliance on any symmetric `2 × 2` stress `σ`:
`C⁻¹ σ = ((1 + ν) / Y) • (σ - (ν * \bar{σ}) • 1)`. -/
theorem applyMatrix_planeStrainCompliance (Y ν : ℝ) {σ : Matrix (Fin 2) (Fin 2) ℝ}
    (hσ : σ.IsSymm) :
    applyMatrix (planeStrainCompliance Y ν) σ =
      ((1 + ν) / Y) • (σ - (ν * planarTrace σ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  rw [planeStrainCompliance_def, applyMatrix_isotropicTensor_of_isSymm _ _ hσ, Fintype.card_fin]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    deviatoric_apply, Fintype.card_fin, planarTrace_def]
  ring

/-- Componentwise stress-strain relations matching `ManuscriptArXiv.tex` Eq. (`\ref{ss}`, L258). -/
theorem applyMatrix_planeStrainCompliance_apply (Y ν : ℝ) {σ : Matrix (Fin 2) (Fin 2) ℝ}
    (hσ : σ.IsSymm) :
    applyMatrix (planeStrainCompliance Y ν) σ 0 0 =
        ((1 - ν ^ 2) * σ 0 0 - ν * (1 + ν) * σ 1 1) / Y ∧
      applyMatrix (planeStrainCompliance Y ν) σ 1 1 =
        ((1 - ν ^ 2) * σ 1 1 - ν * (1 + ν) * σ 0 0) / Y ∧
      applyMatrix (planeStrainCompliance Y ν) σ 0 1 = ((1 + ν) / Y) * σ 0 1 := by
  rw [applyMatrix_planeStrainCompliance Y ν hσ]
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul, planarTrace_apply]
  refine ⟨?_, ?_, ?_⟩ <;> norm_num <;> ring

/-- Matrix-action formula for plane-strain stiffness on any symmetric `2 × 2` strain `ε`:
`C ε = (Y / ((1 + ν) * (1 - 2 * ν))) • ((1 - 2 * ν) • ε + (ν * \bar{ε}) • 1)`. -/
theorem applyMatrix_planeStrainStiffness (Y ν : ℝ) {ε : Matrix (Fin 2) (Fin 2) ℝ}
    (hε : ε.IsSymm) (h1 : 1 + ν ≠ 0) (h2 : 1 - 2 * ν ≠ 0) :
    applyMatrix (planeStrainStiffness Y ν) ε =
      (Y / ((1 + ν) * (1 - 2 * ν))) •
        ((1 - 2 * ν) • ε + (ν * planarTrace ε) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  have h2' : 1 - ν * 2 ≠ 0 := fun h ↦ h2 (by linarith)
  rw [planeStrainStiffness_def, applyMatrix_isotropicTensor_of_isSymm _ _ hε, Fintype.card_fin]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, deviatoric_apply,
    Fintype.card_fin, planarTrace_def]
  field_simp [h1, h2, h2']
  ring

/-- Componentwise stiffness stress-strain relations matching `ManuscriptArXiv.tex` Eq. (`\ref{ss}`,
L201). -/
theorem applyMatrix_planeStrainStiffness_apply (Y ν : ℝ) {ε : Matrix (Fin 2) (Fin 2) ℝ}
    (hε : ε.IsSymm) (h1 : 1 + ν ≠ 0) (h2 : 1 - 2 * ν ≠ 0) :
    applyMatrix (planeStrainStiffness Y ν) ε 0 0 =
        Y * (ε 0 0 * (1 - ν) + ν * ε 1 1) / ((1 + ν) * (1 - 2 * ν)) ∧
      applyMatrix (planeStrainStiffness Y ν) ε 1 1 =
        Y * (ε 1 1 * (1 - ν) + ν * ε 0 0) / ((1 + ν) * (1 - 2 * ν)) ∧
      applyMatrix (planeStrainStiffness Y ν) ε 0 1 = Y * ε 0 1 / (1 + ν) := by
  rw [applyMatrix_planeStrainStiffness Y ν hε h1 h2]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul, planarTrace_apply]
  refine ⟨?_, ?_, ?_⟩
  · norm_num; ring
  · norm_num; ring
  · have h2' : 1 - ν * 2 ≠ 0 := fun h ↦ h2 (by linarith)
    norm_num; field_simp [h1, h2, h2']

/-- Plane-strain stiffness and compliance are mutual tensor inverses (`C : C⁻¹ = I_sym`). -/
theorem tensorComp_planeStrainStiffness_compliance {Y ν : ℝ}
    (hY : Y ≠ 0) (h1 : 1 + ν ≠ 0) (h2 : 1 - 2 * ν ≠ 0) :
    tensorComp (planeStrainStiffness Y ν) (planeStrainCompliance Y ν) = symmIdentity := by
  have ha : Y / ((1 + ν) * (1 - 2 * ν)) ≠ 0 := div_ne_zero hY (mul_ne_zero h1 h2)
  have hb : Y / (1 + ν) ≠ 0 := div_ne_zero hY h1
  have hinv := tensorComp_isotropicTensor_inv (ι := Fin 2) ha hb
  rw [planeStrainStiffness_def, planeStrainCompliance_def,
    ← inv_div Y ((1 + ν) * (1 - 2 * ν)), ← inv_div Y (1 + ν)]
  exact hinv

/-- Plane-strain compliance applied to plane-strain stiffness recovers any symmetric strain. -/
theorem applyMatrix_planeStrainCompliance_stiffness {Y ν : ℝ}
    (hY : Y ≠ 0) (h1 : 1 + ν ≠ 0) (h2 : 1 - 2 * ν ≠ 0)
    {ε : Matrix (Fin 2) (Fin 2) ℝ} (hε : ε.IsSymm) :
    applyMatrix (planeStrainCompliance Y ν) (applyMatrix (planeStrainStiffness Y ν) ε) = ε := by
  have h2' : 1 - ν * 2 ≠ 0 := fun h ↦ h2 (by linarith)
  have hsymm :
      ((Y / ((1 + ν) * (1 - 2 * ν))) •
        ((1 - 2 * ν) • ε + (ν * planarTrace ε) • (1 : Matrix (Fin 2) (Fin 2) ℝ))).IsSymm :=
    ((hε.smul _).add (Matrix.isSymm_one.smul _)).smul _
  rw [applyMatrix_planeStrainStiffness Y ν hε h1 h2, applyMatrix_planeStrainCompliance Y ν hsymm]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul,
    planarTrace_apply]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp [hY, h1, h2, h2'] <;> ring

/-- Plane-strain compliance quadratic energy decomposes into trace and deviatoric parts. -/
theorem frobenius_inner_planeStrainCompliance_self (Y ν : ℝ) {σ : Matrix (Fin 2) (Fin 2) ℝ}
    (hσ : σ.IsSymm) :
    ⟪applyMatrix (planeStrainCompliance Y ν) σ, σ⟫_ℝ =
      ((1 + ν) / Y) * (‖σ‖ ^ 2 - ν * (planarTrace σ) ^ 2) := by
  rw [applyMatrix_planeStrainCompliance Y ν hσ, frobenius_inner_smul_left, RCLike.conj_to_real,
    inner_sub_left, frobenius_inner_smul_left, RCLike.conj_to_real, frobenius_inner_one_left,
    real_inner_self_eq_norm_sq, planarTrace_def]
  ring

/-- Sharp upper and lower Frobenius coercivity bounds for plane-strain compliance in the positive
elasticity regime `0 < Y`, `-1 < ν`, `ν < 1 / 2`. -/
theorem planeStrainCompliance_coercive_bounds {Y ν : ℝ} (hY : 0 < Y) (h1 : -1 < ν) (_h2 : ν < 1 / 2)
    {σ : Matrix (Fin 2) (Fin 2) ℝ} (hσ : σ.IsSymm) :
    ((1 + ν) * min 1 (1 - 2 * ν) / Y) * ‖σ‖ ^ 2 ≤
        ⟪applyMatrix (planeStrainCompliance Y ν) σ, σ⟫_ℝ ∧
      ⟪applyMatrix (planeStrainCompliance Y ν) σ, σ⟫_ℝ ≤
        ((1 + ν) * max 1 (1 - 2 * ν) / Y) * ‖σ‖ ^ 2 := by
  have htr_le : (planarTrace σ) ^ 2 ≤ 2 * ‖σ‖ ^ 2 := by
    rw [planarTrace_apply, ← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
    simp only [Fin.sum_univ_two]
    nlinarith [sq_nonneg (σ 0 0 - σ 1 1), sq_nonneg (σ 0 1), sq_nonneg (σ 1 0)]
  rw [frobenius_inner_planeStrainCompliance_self Y ν hσ]
  have hpos : 0 < (1 + ν) / Y := div_pos (by linarith) hY
  have hnonneg : 0 ≤ ‖σ‖ ^ 2 := sq_nonneg _
  constructor
  · by_cases hν : 0 ≤ ν
    · have hmin : min 1 (1 - 2 * ν) = 1 - 2 * ν := min_eq_right (by linarith)
      rw [hmin]
      have hmid : (1 - 2 * ν) * ‖σ‖ ^ 2 ≤ ‖σ‖ ^ 2 - ν * (planarTrace σ) ^ 2 := by
        nlinarith [htr_le, hν]
      nlinarith [mul_le_mul_of_nonneg_left hmid hpos.le,
        show ((1 + ν) * (1 - 2 * ν) / Y) * ‖σ‖ ^ 2 = ((1 + ν) / Y) * ((1 - 2 * ν) * ‖σ‖ ^ 2) by
          ring]
    · have hνlt : ν < 0 := not_le.mp hν
      have hmin : min 1 (1 - 2 * ν) = 1 := min_eq_left (by linarith)
      rw [hmin]
      have hmid : 1 * ‖σ‖ ^ 2 ≤ ‖σ‖ ^ 2 - ν * (planarTrace σ) ^ 2 := by
        nlinarith [sq_nonneg (planarTrace σ), hνlt]
      nlinarith [mul_le_mul_of_nonneg_left hmid hpos.le,
        show ((1 + ν) * 1 / Y) * ‖σ‖ ^ 2 = ((1 + ν) / Y) * (1 * ‖σ‖ ^ 2) by ring]
  · by_cases hν : 0 ≤ ν
    · have hmax : max 1 (1 - 2 * ν) = 1 := max_eq_left (by linarith)
      rw [hmax]
      have hmid : ‖σ‖ ^ 2 - ν * (planarTrace σ) ^ 2 ≤ 1 * ‖σ‖ ^ 2 := by
        nlinarith [sq_nonneg (planarTrace σ), hν]
      nlinarith [mul_le_mul_of_nonneg_left hmid hpos.le,
        show ((1 + ν) * 1 / Y) * ‖σ‖ ^ 2 = ((1 + ν) / Y) * (1 * ‖σ‖ ^ 2) by ring]
    · have hνlt : ν < 0 := not_le.mp hν
      have hmax : max 1 (1 - 2 * ν) = 1 - 2 * ν := max_eq_right (by linarith)
      rw [hmax]
      have hmid : ‖σ‖ ^ 2 - ν * (planarTrace σ) ^ 2 ≤ (1 - 2 * ν) * ‖σ‖ ^ 2 := by
        nlinarith [htr_le, hνlt]
      nlinarith [mul_le_mul_of_nonneg_left hmid hpos.le,
        show ((1 + ν) * (1 - 2 * ν) / Y) * ‖σ‖ ^ 2 = ((1 + ν) / Y) * ((1 - 2 * ν) * ‖σ‖ ^ 2) by
          ring]

/-- Strict positive-definiteness of plane-strain compliance on nonzero symmetric stresses for
`0 < Y` and `-1 < ν < 1 / 2`. -/
theorem frobenius_inner_planeStrainCompliance_pos {Y ν : ℝ} (hY : 0 < Y) (h1 : -1 < ν)
    (h2 : ν < 1 / 2) {σ : Matrix (Fin 2) (Fin 2) ℝ} (hσ : σ.IsSymm) (hne : σ ≠ 0) :
    0 < ⟪applyMatrix (planeStrainCompliance Y ν) σ, σ⟫_ℝ := by
  have hnorm : 0 < ‖σ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hmin : 0 < min (1 : ℝ) (1 - 2 * ν) := lt_min zero_lt_one (by linarith)
  have hc : 0 < (1 + ν) * min 1 (1 - 2 * ν) / Y := div_pos (mul_pos (by linarith) hmin) hY
  exact lt_of_lt_of_le (mul_pos hc hnorm) (planeStrainCompliance_coercive_bounds hY h1 h2 hσ).1

/-- Strain energy functional `\mathcal{E}(\sigma) = \int_\Omega C^{-1}\sigma \cdot \sigma \, dA`
(`ManuscriptArXiv.tex:102`). -/
def strainEnergy (CInv : EuclideanSpace ℝ (Fin d) → FourthOrderTensor (Fin d))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∫ x in Ω, ⟪applyMatrix (CInv x) (σ x), σ x⟫_ℝ

theorem strainEnergy_def (CInv : EuclideanSpace ℝ (Fin d) → FourthOrderTensor (Fin d))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    strainEnergy CInv Ω σ = ∫ x in Ω, ⟪applyMatrix (CInv x) (σ x), σ x⟫_ℝ := by rfl

/-- Compliance bilinear form `(σ₁, σ₂) ↦ \int_\Omega \langle C⁻¹ σ₁, σ₂\rangle \, dA`. -/
def complianceBilin (CInv : EuclideanSpace ℝ (Fin d) → FourthOrderTensor (Fin d))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (σ₁ σ₂ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∫ x in Ω, ⟪applyMatrix (CInv x) (σ₁ x), σ₂ x⟫_ℝ

theorem complianceBilin_def (CInv : EuclideanSpace ℝ (Fin d) → FourthOrderTensor (Fin d))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (σ₁ σ₂ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    complianceBilin CInv Ω σ₁ σ₂ = ∫ x in Ω, ⟪applyMatrix (CInv x) (σ₁ x), σ₂ x⟫_ℝ := by rfl

@[simp, grind =]
theorem complianceBilin_self (CInv : EuclideanSpace ℝ (Fin d) → FourthOrderTensor (Fin d))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    complianceBilin CInv Ω σ σ = strainEnergy CInv Ω σ := by
  rw [complianceBilin_def, strainEnergy_def]

/-- Bridge to PaperLib's `Elasticity.hookeStoredEnergy` (`\mathcal{E} = 2 \int W`). -/
theorem strainEnergy_eq_two_mul_hookeStoredEnergy
    (CInv : EuclideanSpace ℝ (Fin d) → FourthOrderTensor (Fin d))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    strainEnergy CInv Ω σ = 2 * ∫ x in Ω, hookeStoredEnergy (CInv x) (σ x) := by
  rw [strainEnergy_def, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [hookeStoredEnergy_def]; ring

/-- Planar trace energy functional `\mathcal{T}(\sigma) = \int_\Omega \bar{\sigma}^2 \, dA`
(`ManuscriptArXiv.tex:157`). -/
def traceEnergy (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (σ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  ∫ x in Ω, planarTrace (σ x) ^ 2

theorem traceEnergy_def (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (σ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ) :
    traceEnergy Ω σ = ∫ x in Ω, planarTrace (σ x) ^ 2 := by rfl

/-- Body-force planar trace energy functional
`\mathcal{T}_b(\sigma) = \int_\Omega (\bar{\sigma} - V/(1-\nu))^2 \, dA`
(`ManuscriptArXiv.tex:802, 1314`). -/
def bodyForceTraceEnergy (ν : ℝ) (V : EuclideanSpace ℝ (Fin 2) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (σ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  ∫ x in Ω, (planarTrace (σ x) - V x / (1 - ν)) ^ 2

theorem bodyForceTraceEnergy_def (ν : ℝ) (V : EuclideanSpace ℝ (Fin 2) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (σ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ) :
    bodyForceTraceEnergy ν V Ω σ =
      ∫ x in Ω, (planarTrace (σ x) - V x / (1 - ν)) ^ 2 := by rfl

end ConstitutiveAndEnergies

/-! ### 4. Tensor Integration by Parts on Compact Smooth Domains -/

section TensorIBP

variable {d : ℕ}

private theorem vectorDiv_eq_divVec {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hv : DifferentiableAt ℝ v x) :
    vectorDiv v x = divVec v x := by
  rw [vectorDiv_eq_sum_fderiv hv, divVec_eq_sum_single hv]

private theorem contDiffOn_toEuclideanLin_apply
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {W : Set (EuclideanSpace ℝ (Fin d))}
    (hσ : IsRegularStressOn σ W) (hq : ContDiffOn ℝ 1 q W) :
    ContDiffOn ℝ 1 (fun y ↦ (σ y).toEuclideanLin (q y)) W := by
  have hσ' := (isRegularStressOn_iff.mp hσ).2
  have hpi : ContDiffOn ℝ 1 (fun y (i : Fin d) ↦ ((σ y).toEuclideanLin (q y)) i) W := by
    refine contDiffOn_pi.mpr fun i ↦ ?_
    have hsum : (fun y ↦ ((σ y).toEuclideanLin (q y)) i) =
        fun y ↦ ∑ j : Fin d, σ y i j * q y j := by
      funext y
      change ((σ y).mulVec (q y)) i = ∑ j : Fin d, σ y i j * q y j
      simp [Matrix.mulVec, dotProduct]
    rw [hsum]
    refine ContDiffOn.sum fun j _ ↦ ?_
    have hqj : ContDiffOn ℝ 1 (fun y ↦ q y j) W :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp_contDiffOn hq
    exact (hσ' i j).mul hqj
  exact (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearEquiv.contDiff
    |>.comp_contDiffOn hpi

private theorem continuousOn_deformationMatrix
    {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW : IsOpen W) (hq : ContDiffOn ℝ 1 q W) :
    ContinuousOn (Matrix.deformationMatrix q) W := by
  have hf := hq.continuousOn_fderivWithin hW.uniqueDiffOn (by simp)
  have hf' : ContinuousOn (fderiv ℝ q) W := hf.congr fun x hx ↦ (fderivWithin_of_isOpen hW hx).symm
  refine continuousOn_iff_continuous_domRestrict.mpr (continuous_matrix fun i j ↦ ?_)
  have hcol : ContinuousOn (fun x ↦ fderiv ℝ q x (EuclideanSpace.single j (1 : ℝ))) W :=
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace.single j (1 : ℝ))).continuous.comp_continuousOn hf'
  have hcoord : ContinuousOn (fun x ↦ (fderiv ℝ q x (EuclideanSpace.single j (1 : ℝ))) i) W :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hcol
  have hcongr : ContinuousOn (fun x ↦ Matrix.deformationMatrix q x i j) W := by
    refine hcoord.congr fun x hx ↦ ?_
    have h1 := Matrix.deformationMatrix_mulVec q x (EuclideanSpace.single j (1 : ℝ))
    have h2 : ((Matrix.deformationMatrix q x).toEuclideanLin (EuclideanSpace.single j (1 : ℝ))) i =
        Matrix.deformationMatrix q x i j := by
      change ((Matrix.deformationMatrix q x).mulVec (EuclideanSpace.single j (1 : ℝ))) i = _
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
      · simp [EuclideanSpace.single]
      · intro k _ hkj; simp [EuclideanSpace.single, hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    exact h2.symm.trans (congrArg (fun v ↦ v i) h1)
  exact continuousOn_iff_continuous_domRestrict.mp hcongr

/-- **Tensor Integration by Parts on Compact Smooth Domains** (`d ≥ 2`): for any `C¹` symmetric
stress field `σ` and `C¹` vector field `q` on an open neighborhood `W` of `Ω`,
`∫_Ω ⟪div σ, q⟫ + ∫_Ω ⟪σ, ε(∇q)⟫ = ∫_{∂Ω} ⟪q, σ n⟫ dA`. -/
theorem gaussGreen_tensor_displacement (hd : 2 ≤ d)
    {Ω W : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsCompactSmoothDomain Ω) (hW : IsOpen W) (hΩW : Ω ⊆ W)
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hσ : IsRegularStressOn σ W) (hq : ContDiffOn ℝ 1 q W) :
    (∫ x in Ω, ⟪tensorDiv σ x, q x⟫_ℝ) +
        (∫ x in Ω, ⟪σ x, Matrix.infinitesimalStrain (Matrix.deformationMatrix q x)⟫_ℝ) =
      ∫ x, ⟪q x, stressTraction σ Ω x⟫_ℝ ∂surfaceMeasure Ω := by
  classical
  have hσsymm : ∀ x ∈ W, (σ x).IsSymm := (isRegularStressOn_iff.mp hσ).1
  have hF_cd : ContDiffOn ℝ 1 (fun y ↦ (σ y).toEuclideanLin (q y)) W :=
    contDiffOn_toEuclideanLin_apply hσ hq
  have hdiv_eq :
      ∫ x in Ω, vectorDiv (fun y ↦ (σ y).toEuclideanLin (q y)) x =
        ∫ x in Ω, divVec (fun y ↦ (σ y).toEuclideanLin (q y)) x := by
    refine setIntegral_congr_fun hΩ.isClosed.measurableSet fun x hx ↦ ?_
    exact vectorDiv_eq_divVec
      ((hF_cd.differentiableOn (by simp)).differentiableAt (hW.mem_nhds (hΩW hx)))
  have h_div_int : IntegrableOn (fun x ↦ ⟪tensorDiv σ x, q x⟫_ℝ) Ω := by
    have hcont : ContinuousOn (fun x ↦ ⟪tensorDiv σ x, q x⟫_ℝ) W :=
      (hσ.continuousOn_tensorDiv hW).inner hq.continuousOn
    exact (hcont.mono hΩW).integrableOn_compact hΩ.isCompact
  have h_pair_int :
      IntegrableOn (fun x ↦ ⟪σ x, Matrix.infinitesimalStrain (Matrix.deformationMatrix q x)⟫_ℝ)
        Ω := by
    have hdef_cont : ContinuousOn (Matrix.deformationMatrix q) W :=
      continuousOn_deformationMatrix hW hq
    have hstrain_cont :
        ContinuousOn (fun x ↦ Matrix.infinitesimalStrain (Matrix.deformationMatrix q x)) W := by
      refine continuousOn_iff_continuous_domRestrict.mpr (continuous_matrix fun i j ↦ ?_)
      have hcongr : ContinuousOn
          (fun x ↦ Matrix.infinitesimalStrain (Matrix.deformationMatrix q x) i j) W := by
        have hij : ContinuousOn (fun x ↦ Matrix.deformationMatrix q x i j) W := by
          refine continuousOn_iff_continuous_domRestrict.mpr ?_
          exact (continuous_apply j).comp
            ((continuous_apply i).comp (continuousOn_iff_continuous_domRestrict.mp hdef_cont))
        have hji : ContinuousOn (fun x ↦ Matrix.deformationMatrix q x j i) W := by
          refine continuousOn_iff_continuous_domRestrict.mpr ?_
          exact (continuous_apply i).comp
            ((continuous_apply j).comp (continuousOn_iff_continuous_domRestrict.mp hdef_cont))
        have hsum_cont : ContinuousOn
            (fun x ↦ (1 / 2 : ℝ) * (Matrix.deformationMatrix q x i j +
              Matrix.deformationMatrix q x j i)) W :=
          continuousOn_const.mul (hij.add hji)
        exact hsum_cont.congr fun x _ ↦
          Matrix.infinitesimalStrain_apply (Matrix.deformationMatrix q x) i j
      exact continuousOn_iff_continuous_domRestrict.mp hcongr
    have hcont :
        ContinuousOn (fun x ↦ ⟪σ x, Matrix.infinitesimalStrain (Matrix.deformationMatrix q x)⟫_ℝ)
          W := hσ.continuousOn.inner hstrain_cont
    exact (hcont.mono hΩW).integrableOn_compact hΩ.isCompact
  let σext : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ :=
    fun y ↦ if y ∈ W then σ y else 0
  have hsymm_W : ∀ y, (σext y).IsSymm := fun y ↦ by
    dsimp only [σext]
    split_ifs with hy
    · exact hσsymm y hy
    · exact Matrix.isSymm_zero
  have hteq : ∀ x ∈ Ω, tensorDiv σext x = tensorDiv σ x := fun x hx ↦ by
    have hxW : x ∈ W := hΩW hx
    ext i; simp only [tensorDiv_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hev : (fun y ↦ σext y i j) =ᶠ[𝓝 x] (fun y ↦ σ y i j) := by
      filter_upwards [hW.mem_nhds hxW] with y hy; simp [σext, hy]
    rw [hev.fderiv_eq]
  have hibp := integral_tensorDiv_inner_eq_infinitesimalStrain (μ := volume)
    (σ := σext) (q := q) hΩ.isClosed.measurableSet
    (fun x hx i j ↦ by
      have hxW : x ∈ W := hΩW hx
      have hev : (fun y ↦ σext y i j) =ᶠ[𝓝 x] (fun y ↦ σ y i j) := by
        filter_upwards [hW.mem_nhds hxW] with y hy; simp [σext, hy]
      exact (hσ.differentiableAt_entry hW hxW i j).congr_of_eventuallyEq hev)
    (fun x hx ↦ (hq.differentiableOn (by simp)).differentiableAt (hW.mem_nhds (hΩW hx)))
    hsymm_W
    (h_div_int.congr_fun (fun x hx ↦ by rw [hteq x hx]) hΩ.isClosed.measurableSet)
    (h_pair_int.congr_fun (fun x hx ↦ by simp [σext, hΩW hx]) hΩ.isClosed.measurableSet)
  have heq_div_L :
      (∫ x in Ω, ⟪tensorDiv σext x, q x⟫_ℝ) = ∫ x in Ω, ⟪tensorDiv σ x, q x⟫_ℝ :=
    setIntegral_congr_fun hΩ.isClosed.measurableSet fun x hx ↦ by rw [hteq x hx]
  have heq_pair_L :
      (∫ x in Ω, ⟪σext x, Matrix.infinitesimalStrain (Matrix.deformationMatrix q x)⟫_ℝ) =
        ∫ x in Ω, ⟪σ x, Matrix.infinitesimalStrain (Matrix.deformationMatrix q x)⟫_ℝ :=
    setIntegral_congr_fun hΩ.isClosed.measurableSet fun x hx ↦ by simp [σext, hΩW hx]
  have heq_vec_L :
      (∫ x in Ω, vectorDiv (fun y ↦ (σext y).toEuclideanLin (q y)) x) =
        ∫ x in Ω, vectorDiv (fun y ↦ (σ y).toEuclideanLin (q y)) x := by
    refine setIntegral_congr_fun hΩ.isClosed.measurableSet fun x hx ↦ ?_
    have hev : (fun y ↦ (σext y).toEuclideanLin (q y)) =ᶠ[𝓝 x]
        fun y ↦ (σ y).toEuclideanLin (q y) := by
      filter_upwards [hW.mem_nhds (hΩW hx)] with y hy; simp [σext, hy]
    rw [vectorDiv_def, vectorDiv_def, Matrix.deformationMatrix_def, Matrix.deformationMatrix_def,
      hev.fderiv_eq]
  rw [heq_div_L, heq_pair_L, heq_vec_L] at hibp
  have hgg := gaussGreen_outward hd hΩ hW hΩW hF_cd
  have hbdry :
      (∫ x, ⟪(σ x).toEuclideanLin (q x), boundaryOutwardUnitNormal Ω x⟫_ℝ ∂surfaceMeasure Ω) =
        ∫ x, ⟪q x, stressTraction σ Ω x⟫_ℝ ∂surfaceMeasure Ω := by
    rw [← hΩ.surfaceMeasure_interior]
    refine integral_congr_ae ?_
    filter_upwards [ae_surfaceMeasure_frontier (interior Ω)] with x hx
    have hxΩ : x ∈ Ω := hΩ.frontier_subset (hΩ.frontier_interior ▸ hx)
    rw [inner_toEuclideanLin_comm (hσsymm x (hΩW hxΩ)), stressTraction_def]
  linarith [hibp, hdiv_eq, hgg, hbdry]

/-- Orthogonal pairing of any regular residual stress `η ∈ \mathcal{Q}_R` with any compatible
strain `\nabla_s u`: `\int_\Omega \langle \eta, \nabla_s u \rangle = 0`. -/
theorem integral_residual_inner_infinitesimalStrain_eq_zero (hd : 2 ≤ d)
    {Ω W : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsCompactSmoothDomain Ω) (hW : IsOpen W) (hΩW : Ω ⊆ W)
    {η : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hη : IsResidualStress η Ω W) (hu : ContDiffOn ℝ 1 u W) :
    ∫ x in Ω, ⟪η x, Matrix.infinitesimalStrain (Matrix.deformationMatrix u x)⟫_ℝ = 0 := by
  rcases isResidualStress_iff.mp hη with ⟨hηr, hηf, hηd⟩
  have hibp := gaussGreen_tensor_displacement hd hΩ hW hΩW hηr hu
  have hdiv0 : ∫ x in Ω, ⟪tensorDiv η x, u x⟫_ℝ = 0 := by
    calc ∫ x in Ω, ⟪tensorDiv η x, u x⟫_ℝ
        = ∫ x in Ω, (0 : ℝ) := setIntegral_congr_fun hΩ.isClosed.measurableSet fun x hx ↦ by
            rw [hηd x hx, inner_zero_left]
      _ = 0 := by simp
  have hbdry0 : ∫ x, ⟪u x, stressTraction η Ω x⟫_ℝ ∂surfaceMeasure Ω = 0 := by
    rw [← hΩ.surfaceMeasure_interior]
    calc ∫ x, ⟪u x, stressTraction η Ω x⟫_ℝ ∂surfaceMeasure (interior Ω)
        = ∫ _, (0 : ℝ) ∂surfaceMeasure (interior Ω) := by
            refine integral_congr_ae ?_
            filter_upwards [ae_surfaceMeasure_frontier (interior Ω)] with x hx
            rw [hΩ.frontier_interior] at hx
            rw [hηf x hx, inner_zero_right]
      _ = 0 := by simp
  linarith

end TensorIBP

end Papers.arxiv_2304_13251
