module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gauthier Wissocq, Rémi Abgrall, "A new
   local and explicit kinetic method for linear and non-linear convection-diffusion problems
   with finite kinetic speeds: II. Multi-dimensional case", arXiv:2312.16323,
   https://arxiv.org/abs/2312.16323. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_16323/README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Core Definitions for Multi-Dimensional Collision-Matrix Kinetic Models

Canonical matrix, Kronecker-product, and block-partitioned definitions for multi-dimensional
convection-diffusion systems, zero-diffusion BGK kinetic models, moments matrices, collision
matrices, regularized collision models, and Chapman-Enskog Jacobian blocks from Wissocq and
Abgrall (`arXiv:2312.16323`, Sections 2--3).

## Main declarations

- `ConvectionDiffusionSystem`, `IsEntropyCompatibleSystem`: multi-dimensional convection-diffusion
  PDE data and Hessian entropy compatibility.
- `kineticProjector`, `kineticVelMatrix`, `IsValidMaxwellian`: kinetic projector $\mathbb{P}$,
  diagonal velocity matrices $\Lambda_i$, and Maxwellian consistency conditions.
- `MomentRow`, `firstOrderBlock`, `reducedMomentsMatrix`, `momentsMatrix`,
  `momentsRowEquiv`, `momentsMatrixSq`, `IsInvertibleMomentsMatrix`, `momentsInv`:
  moments matrix $\mathbf{Q}$ and block-invertibility helpers.
- `distMoments`, `maxwellianMoments`, `momentCollisionBlock`, `collisionMatrix`,
  `regCollisionInvBlock`, `regCollisionInv`: moments, collision matrix $\Omega$, and regularized
  collision inverse.
- `jFluxMatrix`, `jVelMatrix`: Chapman-Enskog Jacobian blocks $\mathbf{J}_{\mathbf{f}}$ and
  $\mathbf{J}_\Lambda$.

## Source correspondence

- `main.tex` (`arXiv:2312.16323`):
  - Section 2.1: `ConvectionDiffusionSystem`,
    `blockDiffusionMatrix`, `IsEntropyCompatibleSystem`.
  - Section 2.2:
    `kineticProjector`, `kineticVelMatrix`, `IsValidMaxwellian`.
  - Section 3.1:
    `MomentRow`, `firstOrderBlock`, `reducedMomentsMatrix`, `momentsMatrix`,
    `IsInvertibleMomentsMatrix`, `momentsInv`, `distMoments`, `maxwellianMoments`,
    `momentCollisionBlock`, `collisionMatrix`.
  - Section 3.2: `jFluxMatrix`, `jVelMatrix`, `regCollisionInvBlock`, `regCollisionInv`.

## Formalization Notes

None in this module; verified discrepancies are recorded in `Errata.lean`.
-/

public section

open Matrix
open scoped Kronecker

namespace Papers.arxiv_2312_16323

/-! ### 1. Multi-Dimensional Convection-Diffusion Problem and Entropy Compatibility -/

section ConvectionDiffusion

/-- A multi-dimensional convection-diffusion system with `d` spatial dimensions and `p` conserved
variables: flux maps `flux i : (Fin p → ℝ) → (Fin p → ℝ)` and diffusion block matrices
`diff i j : Matrix (Fin p) (Fin p) ℝ`. -/
@[ext]
structure ConvectionDiffusionSystem (d p : ℕ) where
  /-- Convective flux vector `f_i(u)` in spatial direction `i`. -/
  flux : Fin d → (Fin p → ℝ) → (Fin p → ℝ)
  /-- `(i, j)`-th `p × p` diffusion tensor block `D_{ij}(u)`. -/
  diff : (Fin p → ℝ) → Fin d → Fin d → Matrix (Fin p) (Fin p) ℝ

/-- The assembled `dp × dp` block diffusion matrix `D(u) = (D_{ij}(u))_{i,j}` indexed by
`(Fin d × Fin p)`. -/
def blockDiffusionMatrix {d p : ℕ} (sys : ConvectionDiffusionSystem d p)
    (u : Fin p → ℝ) : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ :=
  Matrix.of fun ⟨i, r⟩ ⟨j, c⟩ ↦ sys.diff u i j r c

lemma blockDiffusionMatrix_def {d p : ℕ} (sys : ConvectionDiffusionSystem d p)
    (u : Fin p → ℝ) :
    blockDiffusionMatrix sys u =
      Matrix.of fun ⟨i, r⟩ ⟨j, c⟩ ↦ sys.diff u i j r c := by rfl

@[simp, grind =]
lemma blockDiffusionMatrix_apply {d p : ℕ} (sys : ConvectionDiffusionSystem d p)
    (u : Fin p → ℝ) (i j : Fin d) (r c : Fin p) :
    blockDiffusionMatrix sys u (i, r) (j, c) = sys.diff u i j r c := by rfl

/-- Entropy compatibility of a convection-diffusion system on an open domain `Ω ⊆ ℝ^p`:
`η : (Fin p → ℝ) → ℝ` is strictly convex and twice differentiable on `Ω` with Hessian matrix
`A₀(u)` positive-definite, entropy flux `g i` satisfying `∇_u η(u)ᵀ ∇_u f_i(u) = ∇_u g_i(u)`, and
diffusion compatibility `Wᵀ (D (I_d ⊗ A₀⁻¹)) W ≥ 0` on `Ω`. -/
def IsEntropyCompatibleSystem {d p : ℕ} (sys : ConvectionDiffusionSystem d p)
    (Ω : Set (Fin p → ℝ)) (η : (Fin p → ℝ) → ℝ) (g : Fin d → (Fin p → ℝ) → ℝ)
    (A₀ : (Fin p → ℝ) → Matrix (Fin p) (Fin p) ℝ) : Prop :=
  StrictConvexOn ℝ Ω η ∧
    (∀ u ∈ Ω, DifferentiableAt ℝ η u ∧
      ∀ r : Fin p, DifferentiableAt ℝ (fun x ↦ fderiv ℝ η x (Pi.single r 1)) u) ∧
    (∀ u ∈ Ω, ∀ r c : Fin p,
      A₀ u r c = fderiv ℝ (fun x ↦ fderiv ℝ η x (Pi.single r 1)) u (Pi.single c 1)) ∧
    (∀ u ∈ Ω, (A₀ u).PosDef) ∧
    (∀ u ∈ Ω, ∀ i : Fin d,
      DifferentiableAt ℝ (sys.flux i) u ∧ DifferentiableAt ℝ (g i) u) ∧
    (∀ u ∈ Ω, ∀ i : Fin d, ∀ v : Fin p → ℝ,
      dotProduct (fun r ↦ fderiv ℝ η u (Pi.single r 1))
        (fun r ↦ (fderiv ℝ (sys.flux i) u v) r) = fderiv ℝ (g i) u v) ∧
    (∀ u ∈ Ω, ∀ W : Fin d × Fin p → ℝ,
      0 ≤ dotProduct W
        ((blockDiffusionMatrix sys u * ((1 : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ (A₀ u)⁻¹)) *ᵥ W))

lemma isEntropyCompatibleSystem_def {d p : ℕ} (sys : ConvectionDiffusionSystem d p)
    (Ω : Set (Fin p → ℝ)) (η : (Fin p → ℝ) → ℝ) (g : Fin d → (Fin p → ℝ) → ℝ)
    (A₀ : (Fin p → ℝ) → Matrix (Fin p) (Fin p) ℝ) :
    IsEntropyCompatibleSystem sys Ω η g A₀ =
      (StrictConvexOn ℝ Ω η ∧
        (∀ u ∈ Ω, DifferentiableAt ℝ η u ∧
          ∀ r : Fin p, DifferentiableAt ℝ (fun x ↦ fderiv ℝ η x (Pi.single r 1)) u) ∧
        (∀ u ∈ Ω, ∀ r c : Fin p,
          A₀ u r c = fderiv ℝ (fun x ↦ fderiv ℝ η x (Pi.single r 1)) u (Pi.single c 1)) ∧
        (∀ u ∈ Ω, (A₀ u).PosDef) ∧
        (∀ u ∈ Ω, ∀ i : Fin d,
          DifferentiableAt ℝ (sys.flux i) u ∧ DifferentiableAt ℝ (g i) u) ∧
        (∀ u ∈ Ω, ∀ i : Fin d, ∀ v : Fin p → ℝ,
          dotProduct (fun r ↦ fderiv ℝ η u (Pi.single r 1))
            (fun r ↦ (fderiv ℝ (sys.flux i) u v) r) = fderiv ℝ (g i) u v) ∧
        (∀ u ∈ Ω, ∀ W : Fin d × Fin p → ℝ,
          0 ≤ dotProduct W
            ((blockDiffusionMatrix sys u *
              ((1 : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ (A₀ u)⁻¹)) *ᵥ W))) := by rfl

/-- Classical solution predicate for the target convection-diffusion equation Eq. (1)
(, `main.tex:96`) on a spacetime set `U ⊆ ℝ × ℝ^d`:
`∂_t u + ∑_i ∂_{x_i} f_i(u) = ∑_i ∂_{x_i} (∑_j D_{ij}(u) ∂_{x_j} u)`. -/
noncomputable def IsConvectionDiffusionSolution {d p : ℕ} (sys : ConvectionDiffusionSystem d p)
    (U : Set (ℝ × (Fin d → ℝ))) (u : ℝ × (Fin d → ℝ) → (Fin p → ℝ)) : Prop :=
  ∀ t x, (t, x) ∈ U →
    let ux : (Fin d → ℝ) → (Fin p → ℝ) := fun y ↦ u (t, y)
    let diffFlux : Fin d → (Fin d → ℝ) → (Fin p → ℝ) := fun i y ↦
      ∑ j : Fin d, sys.diff (ux y) i j *ᵥ fderiv ℝ ux y (Pi.single j 1)
    DifferentiableAt ℝ u (t, x) ∧
      DifferentiableAt ℝ ux x ∧
      (∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ sys.flux i (ux y)) x) ∧
      (∀ i : Fin d, DifferentiableAt ℝ (diffFlux i) x) ∧
      fderiv ℝ u (t, x) (1, 0) +
          ∑ i : Fin d, fderiv ℝ (fun y ↦ sys.flux i (ux y)) x (Pi.single i 1) =
        ∑ i : Fin d, fderiv ℝ (diffFlux i) x (Pi.single i 1)

lemma isConvectionDiffusionSolution_def {d p : ℕ} (sys : ConvectionDiffusionSystem d p)
    (U : Set (ℝ × (Fin d → ℝ))) (u : ℝ × (Fin d → ℝ) → (Fin p → ℝ)) :
    IsConvectionDiffusionSolution sys U u =
      ∀ t x, (t, x) ∈ U →
        let ux : (Fin d → ℝ) → (Fin p → ℝ) := fun y ↦ u (t, y)
        let diffFlux : Fin d → (Fin d → ℝ) → (Fin p → ℝ) := fun i y ↦
          ∑ j : Fin d, sys.diff (ux y) i j *ᵥ fderiv ℝ ux y (Pi.single j 1)
        DifferentiableAt ℝ u (t, x) ∧
          DifferentiableAt ℝ ux x ∧
          (∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ sys.flux i (ux y)) x) ∧
          (∀ i : Fin d, DifferentiableAt ℝ (diffFlux i) x) ∧
          fderiv ℝ u (t, x) (1, 0) +
              ∑ i : Fin d, fderiv ℝ (fun y ↦ sys.flux i (ux y)) x (Pi.single i 1) =
            ∑ i : Fin d, fderiv ℝ (diffFlux i) x (Pi.single i 1) := by rfl

end ConvectionDiffusion

/-! ### 2. Kinetic Projector, Velocity Matrices, and Maxwellian Conditions -/

section KineticSetup

/-- The kinetic projector `ℙ = [I_p, ..., I_p] ∈ M_{p × kp}(ℝ)`. -/
def kineticProjector (k p : ℕ) : Matrix (Fin p) (Fin k × Fin p) ℝ :=
  Matrix.of fun r ⟨_, c⟩ ↦ if r = c then 1 else 0

lemma kineticProjector_def (k p : ℕ) :
    kineticProjector k p = Matrix.of fun r ⟨_, c⟩ ↦ if r = c then 1 else 0 := by rfl

@[simp, grind =]
lemma kineticProjector_apply (k p : ℕ) (r : Fin p) (w : Fin k) (c : Fin p) :
    kineticProjector k p r (w, c) = if r = c then 1 else 0 := by rfl

/-- Applying `kineticProjector k p` to a distribution vector sums across all `k` kinetic waves. -/
@[simp, grind =]
theorem kineticProjector_mulVec (k p : ℕ) (F : Fin k × Fin p → ℝ) (r : Fin p) :
    (kineticProjector k p *ᵥ F) r = ∑ w : Fin k, F (w, r) := by
  simp only [Matrix.mulVec, dotProduct, kineticProjector_apply, Fintype.sum_prod_type,
    ite_mul, one_mul, zero_mul]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Finset.sum_eq_single r]
  · simp
  · intro c _ hc; simp [hc.symm]
  · intro hr; exact absurd (Finset.mem_univ r) hr

/-- The diagonal `kp × kp` kinetic velocity matrix `Λ_i = diag(vel i) ⊗ I_p`. -/
def kineticVelMatrix {k : ℕ} (p : ℕ) (vel : Fin k → ℝ) :
    Matrix (Fin k × Fin p) (Fin k × Fin p) ℝ :=
  Matrix.diagonal vel ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)

lemma kineticVelMatrix_def {k : ℕ} (p : ℕ) (vel : Fin k → ℝ) :
    kineticVelMatrix p vel = Matrix.diagonal vel ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ) := by rfl

@[simp, grind =]
lemma kineticVelMatrix_apply {k : ℕ} (p : ℕ) (vel : Fin k → ℝ) (w₁ w₂ : Fin k) (r₁ r₂ : Fin p) :
    kineticVelMatrix p vel (w₁, r₁) (w₂, r₂) =
      if w₁ = w₂ ∧ r₁ = r₂ then vel w₁ else 0 := by
  simp only [kineticVelMatrix_def, Matrix.kronecker_apply, Matrix.diagonal_apply,
    Matrix.one_apply]
  split_ifs <;> simp_all

/-- Applying `kineticVelMatrix p vel` to `F` scales wave `w` by `vel w`. -/
@[simp, grind =]
theorem kineticVelMatrix_mulVec {k : ℕ} (p : ℕ) (vel : Fin k → ℝ) (F : Fin k × Fin p → ℝ)
    (w : Fin k) (r : Fin p) :
    (kineticVelMatrix p vel *ᵥ F) (w, r) = vel w * F (w, r) := by
  simp only [Matrix.mulVec, dotProduct, kineticVelMatrix_def, Matrix.kronecker_apply,
    Matrix.diagonal_apply, Matrix.one_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single w]
  · simp
  · intro w' _ hw'
    simp [hw'.symm]
  · intro hw; exact absurd (Finset.mem_univ w) hw

/-- Two kinetic velocity matrices `Λ_i` and `Λ_j` commute and multiply componentwise. -/
theorem kineticVelMatrix_mul {k : ℕ} (p : ℕ) (v₁ v₂ : Fin k → ℝ) :
    kineticVelMatrix p v₁ * kineticVelMatrix p v₂ =
      kineticVelMatrix p (fun w ↦ v₁ w * v₂ w) := by
  simp only [kineticVelMatrix_def, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    Matrix.diagonal_mul_diagonal]

/-- Componentwise application of `ℙ * Λ_i` to a distribution vector `F`. -/
@[simp, grind =]
theorem kineticProjector_mul_kineticVelMatrix_mulVec {k : ℕ} (p : ℕ) (vel : Fin k → ℝ)
    (F : Fin k × Fin p → ℝ) (r : Fin p) :
    ((kineticProjector k p * kineticVelMatrix p vel) *ᵥ F) r =
      ∑ w : Fin k, vel w * F (w, r) := by
  rw [← Matrix.mulVec_mulVec, kineticProjector_mulVec]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [kineticVelMatrix_mulVec]

/-- Consistency conditions for a Maxwellian `M : (Fin p → ℝ) → (Fin k × Fin p → ℝ)` with
respect to convective fluxes `f : Fin d → (Fin p → ℝ) → (Fin p → ℝ)` and kinetic velocities
`vel : Fin d → Fin k → ℝ`: `ℙ M(u) = u` and `ℙ Λ_i M(u) = f_i(u)` for all `i`. -/
def IsValidMaxwellian {d k p : ℕ} (vel : Fin d → Fin k → ℝ)
    (flux : Fin d → (Fin p → ℝ) → (Fin p → ℝ))
    (M : (Fin p → ℝ) → (Fin k × Fin p → ℝ)) : Prop :=
  (∀ u : Fin p → ℝ, kineticProjector k p *ᵥ M u = u) ∧
    ∀ (u : Fin p → ℝ) (i : Fin d),
      kineticProjector k p *ᵥ (kineticVelMatrix p (vel i) *ᵥ M u) = flux i u

lemma isValidMaxwellian_def {d k p : ℕ} (vel : Fin d → Fin k → ℝ)
    (flux : Fin d → (Fin p → ℝ) → (Fin p → ℝ))
    (M : (Fin p → ℝ) → (Fin k × Fin p → ℝ)) :
    IsValidMaxwellian vel flux M =
      ((∀ u : Fin p → ℝ, kineticProjector k p *ᵥ M u = u) ∧
        ∀ (u : Fin p → ℝ) (i : Fin d),
          kineticProjector k p *ᵥ (kineticVelMatrix p (vel i) *ᵥ M u) = flux i u) := by rfl

@[simp, grind =]
lemma isValidMaxwellian_iff {d k p : ℕ} {vel : Fin d → Fin k → ℝ}
    {flux : Fin d → (Fin p → ℝ) → (Fin p → ℝ)}
    {M : (Fin p → ℝ) → (Fin k × Fin p → ℝ)} :
    IsValidMaxwellian vel flux M ↔
      (∀ u : Fin p → ℝ, kineticProjector k p *ᵥ M u = u) ∧
        ∀ (u : Fin p → ℝ) (i : Fin d),
          kineticProjector k p *ᵥ (kineticVelMatrix p (vel i) *ᵥ M u) = flux i u := by
  exact Iff.rfl

end KineticSetup

/-! ### 3. Moments Matrix, Moments, Collision Matrix, and Regularization -/

section MomentsAndCollision

/-- Row index type of the block moments matrix `Q`, partitioned into zeroth-order moments (`Fin p`),
first-order moments (`Fin d × Fin p`), and high-order moments (`Fin h × Fin p`). -/
abbrev MomentRow (d h p : ℕ) : Type := (Fin p ⊕ (Fin d × Fin p)) ⊕ (Fin h × Fin p)

/-- Reduced (zeroth + first order) moment row index type `Fin p ⊕ (Fin d × Fin p)`. -/
abbrev ReducedMomentRow (d p : ℕ) : Type := Fin p ⊕ (Fin d × Fin p)

/-- Canonical equivalence between the block moment row index `MomentRow d h p` and
`Fin k × Fin p` when `1 + d + h = k`. -/
def momentRowEquiv {d h k p : ℕ} (hk : 1 + d + h = k) :
    MomentRow d h p ≃ Fin k × Fin p :=
  let e1 : (Fin p ⊕ (Fin d × Fin p)) ⊕ (Fin h × Fin p) ≃ ((Fin 1 ⊕ Fin d) ⊕ Fin h) × Fin p :=
    { toFun := fun x ↦ match x with
        | Sum.inl (Sum.inl r) => (Sum.inl (Sum.inl 0), r)
        | Sum.inl (Sum.inr (i, r)) => (Sum.inl (Sum.inr i), r)
        | Sum.inr (l, r) => (Sum.inr l, r)
      invFun := fun ⟨x, r⟩ ↦ match x with
        | Sum.inl (Sum.inl _) => Sum.inl (Sum.inl r)
        | Sum.inl (Sum.inr i) => Sum.inl (Sum.inr (i, r))
        | Sum.inr l => Sum.inr (l, r)
      left_inv := fun x ↦ by
        rcases x with (r | ⟨i, r⟩) | ⟨l, r⟩ <;> simp
      right_inv := fun ⟨x, r⟩ ↦ by
        rcases x with (a | i) | l
        · fin_cases a; rfl
        · rfl
        · rfl }
  let e2 : (Fin 1 ⊕ Fin d) ⊕ Fin h ≃ Fin k :=
    ((finSumFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv).trans
      (Fin.castOrderIso hk).toEquiv
  e1.trans (Equiv.prodCongr e2 (Equiv.refl _))

@[simp, grind =]
lemma momentRowEquiv_apply_inl_inl {d h k p : ℕ} (hk : 1 + d + h = k) (r : Fin p) :
    momentRowEquiv hk (Sum.inl (Sum.inl r)) = (⟨0, by omega⟩, r) := by
  refine Prod.ext (Fin.ext ?_) rfl
  simp [momentRowEquiv, finSumFinEquiv]

@[simp, grind =]
lemma momentRowEquiv_apply_inl_inr {d h k p : ℕ} (hk : 1 + d + h = k)
    (i : Fin d) (r : Fin p) :
    momentRowEquiv hk (Sum.inl (Sum.inr (i, r))) = (⟨1 + i.val, by omega⟩, r) := by
  refine Prod.ext (Fin.ext ?_) rfl
  simp [momentRowEquiv, finSumFinEquiv]

@[simp, grind =]
lemma momentRowEquiv_apply_inr {d h k p : ℕ} (hk : 1 + d + h = k) (l : Fin h) (r : Fin p) :
    momentRowEquiv hk (Sum.inr (l, r)) = (⟨1 + d + l.val, by omega⟩, r) := by
  refine Prod.ext (Fin.ext ?_) rfl
  simp [momentRowEquiv, finSumFinEquiv]

lemma momentRowEquiv_symm_zero {d h k p : ℕ} (hk : 1 + d + h = k) (r : Fin p) :
    (momentRowEquiv hk).symm (⟨0, by omega⟩, r) = Sum.inl (Sum.inl r) := by
  rw [← momentRowEquiv_apply_inl_inl hk r, Equiv.symm_apply_apply]

lemma momentRowEquiv_symm_first {d h k p : ℕ} (hk : 1 + d + h = k) (i : Fin d) (r : Fin p) :
    (momentRowEquiv hk).symm (⟨1 + i.val, by omega⟩, r) = Sum.inl (Sum.inr (i, r)) := by
  rw [← momentRowEquiv_apply_inl_inr hk i r, Equiv.symm_apply_apply]

lemma momentRowEquiv_symm_high {d h k p : ℕ} (hk : 1 + d + h = k) (l : Fin h) (r : Fin p) :
    (momentRowEquiv hk).symm (⟨1 + d + l.val, by omega⟩, r) = Sum.inr (l, r) := by
  rw [← momentRowEquiv_apply_inr hk l r, Equiv.symm_apply_apply]

/-- The `dp × kp` first-order moments matrix block `[ℙ Λ₁; ...; ℙ Λ_d]`. -/
def firstOrderBlock {d k : ℕ} (p : ℕ) (vel : Fin d → Fin k → ℝ) :
    Matrix (Fin d × Fin p) (Fin k × Fin p) ℝ :=
  Matrix.of fun ⟨i, r⟩ c ↦ (kineticProjector k p * kineticVelMatrix p (vel i)) r c

lemma firstOrderBlock_def {d k : ℕ} (p : ℕ) (vel : Fin d → Fin k → ℝ) :
    firstOrderBlock p vel =
      Matrix.of fun ⟨i, r⟩ c ↦ (kineticProjector k p * kineticVelMatrix p (vel i)) r c := by rfl

@[simp, grind =]
lemma firstOrderBlock_apply {d k : ℕ} (p : ℕ) (vel : Fin d → Fin k → ℝ)
    (i : Fin d) (r : Fin p) (w : Fin k) (c : Fin p) :
    firstOrderBlock p vel (i, r) (w, c) =
      (kineticProjector k p * kineticVelMatrix p (vel i)) r (w, c) := by rfl

/-- Applying `firstOrderBlock p vel` to `F` produces the vector `(ℙ Λ_i F)_i`. -/
@[simp, grind =]
theorem firstOrderBlock_mulVec {d k : ℕ} (p : ℕ) (vel : Fin d → Fin k → ℝ)
    (F : Fin k × Fin p → ℝ) (i : Fin d) (r : Fin p) :
    (firstOrderBlock p vel *ᵥ F) (i, r) =
      (kineticProjector k p *ᵥ (kineticVelMatrix p (vel i) *ᵥ F)) r := by
  rw [Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, firstOrderBlock_def, Matrix.of_apply]

/-- The reduced moments matrix `Q̄ = [ℙ; ℙ Λ₁; ...; ℙ Λ_d]` of size `(d + 1)p × kp`. -/
def reducedMomentsMatrix {d k : ℕ} (p : ℕ) (vel : Fin d → Fin k → ℝ) :
    Matrix (ReducedMomentRow d p) (Fin k × Fin p) ℝ :=
  Matrix.fromRows (kineticProjector k p) (firstOrderBlock p vel)

lemma reducedMomentsMatrix_def {d k : ℕ} (p : ℕ) (vel : Fin d → Fin k → ℝ) :
    reducedMomentsMatrix p vel =
      Matrix.fromRows (kineticProjector k p) (firstOrderBlock p vel) := by rfl

@[simp, grind =]
lemma reducedMomentsMatrix_toRows₁ {d k : ℕ} (p : ℕ) (vel : Fin d → Fin k → ℝ) :
    (reducedMomentsMatrix p vel).toRows₁ = kineticProjector k p := by rfl

@[simp, grind =]
lemma reducedMomentsMatrix_toRows₂ {d k : ℕ} (p : ℕ) (vel : Fin d → Fin k → ℝ) :
    (reducedMomentsMatrix p vel).toRows₂ = firstOrderBlock p vel := by rfl

/-- The full moments matrix `Q = [Q̄; H]` of size `(1 + d + h)p × kp`. -/
def momentsMatrix {d h k p : ℕ} (vel : Fin d → Fin k → ℝ)
    (H : Matrix (Fin h × Fin p) (Fin k × Fin p) ℝ) :
    Matrix (MomentRow d h p) (Fin k × Fin p) ℝ :=
  Matrix.fromRows (reducedMomentsMatrix p vel) H

lemma momentsMatrix_def {d h k p : ℕ} (vel : Fin d → Fin k → ℝ)
    (H : Matrix (Fin h × Fin p) (Fin k × Fin p) ℝ) :
    momentsMatrix vel H = Matrix.fromRows (reducedMomentsMatrix p vel) H := by rfl

@[simp, grind =]
lemma momentsMatrix_toRows₁ {d h k p : ℕ} (vel : Fin d → Fin k → ℝ)
    (H : Matrix (Fin h × Fin p) (Fin k × Fin p) ℝ) :
    (momentsMatrix vel H).toRows₁ = reducedMomentsMatrix p vel := by rfl

@[simp, grind =]
lemma momentsMatrix_toRows₂ {d h k p : ℕ} (vel : Fin d → Fin k → ℝ)
    (H : Matrix (Fin h × Fin p) (Fin k × Fin p) ℝ) :
    (momentsMatrix vel H).toRows₂ = H := by rfl

/-- Square reindexing of a rectangular `MomentRow d h p × (Fin k × Fin p)` matrix onto
`Fin k × Fin p` when `1 + d + h = k`. -/
def momentsMatrixSq {d h k p : ℕ} (hk : 1 + d + h = k)
    (Q : Matrix (MomentRow d h p) (Fin k × Fin p) ℝ) :
    Matrix (Fin k × Fin p) (Fin k × Fin p) ℝ :=
  Q.reindex (momentRowEquiv hk) (Equiv.refl _)

lemma momentsMatrixSq_def {d h k p : ℕ} (hk : 1 + d + h = k)
    (Q : Matrix (MomentRow d h p) (Fin k × Fin p) ℝ) :
    momentsMatrixSq hk Q = Q.reindex (momentRowEquiv hk) (Equiv.refl _) := by rfl

/-- Determinant of a moments matrix `Q` (with respect to the canonical row-to-column bijection). -/
noncomputable def momentsDet {d h k p : ℕ} (hk : 1 + d + h = k)
    (Q : Matrix (MomentRow d h p) (Fin k × Fin p) ℝ) : ℝ :=
  (momentsMatrixSq hk Q).det

lemma momentsDet_def {d h k p : ℕ} (hk : 1 + d + h = k)
    (Q : Matrix (MomentRow d h p) (Fin k × Fin p) ℝ) :
    momentsDet hk Q = (momentsMatrixSq hk Q).det := by rfl

/-- Invertibility predicate `det(Q) ≠ 0` for a moments matrix `Q`. -/
def IsInvertibleMomentsMatrix {d h k p : ℕ} (hk : 1 + d + h = k)
    (Q : Matrix (MomentRow d h p) (Fin k × Fin p) ℝ) : Prop :=
  IsUnit (momentsMatrixSq hk Q)

lemma isInvertibleMomentsMatrix_def {d h k p : ℕ} (hk : 1 + d + h = k)
    (Q : Matrix (MomentRow d h p) (Fin k × Fin p) ℝ) :
    IsInvertibleMomentsMatrix hk Q = IsUnit (momentsMatrixSq hk Q) := by rfl

@[simp, grind =]
lemma isInvertibleMomentsMatrix_iff_det_ne_zero {d h k p : ℕ} (hk : 1 + d + h = k)
    (Q : Matrix (MomentRow d h p) (Fin k × Fin p) ℝ) :
    IsInvertibleMomentsMatrix hk Q ↔ momentsDet hk Q ≠ 0 := by
  rw [isInvertibleMomentsMatrix_def, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    momentsDet_def]

/-- Two-sided inverse `Q⁻¹ : Matrix (Fin k × Fin p) (MomentRow d h p) ℝ` of a moments matrix
`Q` when `1 + d + h = k`. -/
noncomputable def momentsInv {d h k p : ℕ} (hk : 1 + d + h = k)
    (Q : Matrix (MomentRow d h p) (Fin k × Fin p) ℝ) :
    Matrix (Fin k × Fin p) (MomentRow d h p) ℝ :=
  (momentsMatrixSq hk Q)⁻¹.reindex (Equiv.refl _) (momentRowEquiv hk).symm

lemma momentsInv_def {d h k p : ℕ} (hk : 1 + d + h = k)
    (Q : Matrix (MomentRow d h p) (Fin k × Fin p) ℝ) :
    momentsInv hk Q =
      (momentsMatrixSq hk Q)⁻¹.reindex (Equiv.refl _) (momentRowEquiv hk).symm := by rfl

/-- Right-inverse identity `Q * Q⁻¹ = I` for an invertible moments matrix. -/
theorem momentsMatrix_mul_inv {d h k p : ℕ} (hk : 1 + d + h = k)
    {Q : Matrix (MomentRow d h p) (Fin k × Fin p) ℝ}
    (hQ : IsInvertibleMomentsMatrix hk Q) :
    Q * momentsInv hk Q = 1 := by
  rw [isInvertibleMomentsMatrix_def, Matrix.isUnit_iff_isUnit_det] at hQ
  have hQ' : Q = (momentsMatrixSq hk Q).reindex (momentRowEquiv hk).symm (Equiv.refl _) := by
    ext r c; simp [momentsMatrixSq_def]
  rw [momentsInv_def]
  nth_rw 1 [hQ']
  have hmul :
      (momentsMatrixSq hk Q).reindex (momentRowEquiv hk).symm (Equiv.refl _) *
          (momentsMatrixSq hk Q)⁻¹.reindex (Equiv.refl _) (momentRowEquiv hk).symm =
        (momentsMatrixSq hk Q * (momentsMatrixSq hk Q)⁻¹).reindex
          (momentRowEquiv hk).symm (momentRowEquiv hk).symm := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm,
      Equiv.refl_apply, Equiv.symm_symm]
  rw [hmul, Matrix.mul_nonsing_inv _ hQ]
  ext i j
  simp [Matrix.one_apply]

/-- Left-inverse identity `Q⁻¹ * Q = I` for an invertible moments matrix. -/
theorem inv_mul_momentsMatrix {d h k p : ℕ} (hk : 1 + d + h = k)
    {Q : Matrix (MomentRow d h p) (Fin k × Fin p) ℝ}
    (hQ : IsInvertibleMomentsMatrix hk Q) :
    momentsInv hk Q * Q = 1 := by
  rw [isInvertibleMomentsMatrix_def, Matrix.isUnit_iff_isUnit_det] at hQ
  have hQ' : Q = (momentsMatrixSq hk Q).reindex (momentRowEquiv hk).symm (Equiv.refl _) := by
    ext r c; simp [momentsMatrixSq_def]
  rw [momentsInv_def]
  nth_rw 2 [hQ']
  have hmul :
      (momentsMatrixSq hk Q)⁻¹.reindex (Equiv.refl _) (momentRowEquiv hk).symm *
          (momentsMatrixSq hk Q).reindex (momentRowEquiv hk).symm (Equiv.refl _) =
        ((momentsMatrixSq hk Q)⁻¹ * momentsMatrixSq hk Q).reindex
          (Equiv.refl _) (Equiv.refl _) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm,
      Equiv.refl_apply, Equiv.symm_symm]
    exact Equiv.sum_comp (momentRowEquiv hk) fun r ↦
      (momentsMatrixSq hk Q)⁻¹ i r * (momentsMatrixSq hk Q) r j
  rw [hmul, Matrix.nonsing_inv_mul _ hQ]
  ext i j
  rfl

/-- Moments `m^F = Q F` of a distribution vector `F` (Definition 2). -/
def distMoments {d h k p : ℕ} (Q : Matrix (MomentRow d h p) (Fin k × Fin p) ℝ)
    (F : Fin k × Fin p → ℝ) : MomentRow d h p → ℝ :=
  Q *ᵥ F

lemma distMoments_def {d h k p : ℕ} (Q : Matrix (MomentRow d h p) (Fin k × Fin p) ℝ)
    (F : Fin k × Fin p → ℝ) :
    distMoments Q F = Q *ᵥ F := by rfl

@[simp, grind =]
lemma distMoments_apply {d h k p : ℕ} (Q : Matrix (MomentRow d h p) (Fin k × Fin p) ℝ)
    (F : Fin k × Fin p → ℝ) (i : MomentRow d h p) :
    distMoments Q F i = (Q *ᵥ F) i := by rfl

/-- Moments `m^M = Q M(ℙ F)` of the Maxwellian state (Definition 2). -/
def maxwellianMoments {d h k p : ℕ} (Q : Matrix (MomentRow d h p) (Fin k × Fin p) ℝ)
    (M : (Fin p → ℝ) → (Fin k × Fin p → ℝ)) (F : Fin k × Fin p → ℝ) : MomentRow d h p → ℝ :=
  Q *ᵥ M (kineticProjector k p *ᵥ F)

lemma maxwellianMoments_def {d h k p : ℕ} (Q : Matrix (MomentRow d h p) (Fin k × Fin p) ℝ)
    (M : (Fin p → ℝ) → (Fin k × Fin p → ℝ)) (F : Fin k × Fin p → ℝ) :
    maxwellianMoments Q M F = Q *ᵥ M (kineticProjector k p *ᵥ F) := by rfl

@[simp, grind =]
lemma maxwellianMoments_apply {d h k p : ℕ} (Q : Matrix (MomentRow d h p) (Fin k × Fin p) ℝ)
    (M : (Fin p → ℝ) → (Fin k × Fin p → ℝ)) (F : Fin k × Fin p → ℝ) (i : MomentRow d h p) :
    maxwellianMoments Q M F i = (Q *ᵥ M (kineticProjector k p *ᵥ F)) i := by rfl

/-- Block collision matrix `C = blockDiag(α I_p, C̃, α I_{hp})` in the moments basis. -/
def momentCollisionBlock (d h p : ℕ) (α : ℝ)
    (C_tilde : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ) :
    Matrix (MomentRow d h p) (MomentRow d h p) ℝ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks (α • (1 : Matrix (Fin p) (Fin p) ℝ)) 0 0 C_tilde) 0
    0 (α • (1 : Matrix (Fin h × Fin p) (Fin h × Fin p) ℝ))

lemma momentCollisionBlock_def (d h p : ℕ) (α : ℝ)
    (C_tilde : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ) :
    momentCollisionBlock d h p α C_tilde =
      Matrix.fromBlocks
        (Matrix.fromBlocks (α • (1 : Matrix (Fin p) (Fin p) ℝ)) 0 0 C_tilde) 0
        0 (α • (1 : Matrix (Fin h × Fin p) (Fin h × Fin p) ℝ)) := by rfl

@[simp, grind =]
lemma momentCollisionBlock_toBlocks₁₁ (d h p : ℕ) (α : ℝ)
    (C_tilde : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ) :
    (momentCollisionBlock d h p α C_tilde).toBlocks₁₁ =
      Matrix.fromBlocks (α • (1 : Matrix (Fin p) (Fin p) ℝ)) 0 0 C_tilde := by rfl

@[simp, grind =]
lemma momentCollisionBlock_toBlocks₁₂ (d h p : ℕ) (α : ℝ)
    (C_tilde : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ) :
    (momentCollisionBlock d h p α C_tilde).toBlocks₁₂ = 0 := by rfl

@[simp, grind =]
lemma momentCollisionBlock_toBlocks₂₁ (d h p : ℕ) (α : ℝ)
    (C_tilde : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ) :
    (momentCollisionBlock d h p α C_tilde).toBlocks₂₁ = 0 := by rfl

@[simp, grind =]
lemma momentCollisionBlock_toBlocks₂₂ (d h p : ℕ) (α : ℝ)
    (C_tilde : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ) :
    (momentCollisionBlock d h p α C_tilde).toBlocks₂₂ =
      α • (1 : Matrix (Fin h × Fin p) (Fin h × Fin p) ℝ) := by rfl

/-- Collision matrix `Ω = Q⁻¹ C Q` in distribution space. -/
noncomputable def collisionMatrix {d h k p : ℕ} (hk : 1 + d + h = k)
    (Q : Matrix (MomentRow d h p) (Fin k × Fin p) ℝ)
    (C : Matrix (MomentRow d h p) (MomentRow d h p) ℝ) :
    Matrix (Fin k × Fin p) (Fin k × Fin p) ℝ :=
  momentsInv hk Q * C * Q

lemma collisionMatrix_def {d h k p : ℕ} (hk : 1 + d + h = k)
    (Q : Matrix (MomentRow d h p) (Fin k × Fin p) ℝ)
    (C : Matrix (MomentRow d h p) (MomentRow d h p) ℝ) :
    collisionMatrix hk Q C = momentsInv hk Q * C * Q := by rfl

/-- Block inverse collision matrix `blockDiag(0, C̃⁻¹, 0)` in the moments basis for regularized
kinetic models (Definition 3). -/
def regCollisionInvBlock (d h p : ℕ)
    (C_tilde_inv : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ) :
    Matrix (MomentRow d h p) (MomentRow d h p) ℝ :=
  Matrix.fromBlocks (Matrix.fromBlocks 0 0 0 C_tilde_inv) 0 0 0

lemma regCollisionInvBlock_def (d h p : ℕ)
    (C_tilde_inv : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ) :
    regCollisionInvBlock d h p C_tilde_inv =
      Matrix.fromBlocks (Matrix.fromBlocks 0 0 0 C_tilde_inv) 0 0 0 := by rfl

@[simp, grind =]
lemma regCollisionInvBlock_toBlocks₁₁ (d h p : ℕ)
    (C_tilde_inv : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ) :
    (regCollisionInvBlock d h p C_tilde_inv).toBlocks₁₁ =
      Matrix.fromBlocks 0 0 0 C_tilde_inv := by rfl

@[simp, grind =]
lemma regCollisionInvBlock_toBlocks₁₂ (d h p : ℕ)
    (C_tilde_inv : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ) :
    (regCollisionInvBlock d h p C_tilde_inv).toBlocks₁₂ = 0 := by rfl

@[simp, grind =]
lemma regCollisionInvBlock_toBlocks₂₁ (d h p : ℕ)
    (C_tilde_inv : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ) :
    (regCollisionInvBlock d h p C_tilde_inv).toBlocks₂₁ = 0 := by rfl

@[simp, grind =]
lemma regCollisionInvBlock_toBlocks₂₂ (d h p : ℕ)
    (C_tilde_inv : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ) :
    (regCollisionInvBlock d h p C_tilde_inv).toBlocks₂₂ = 0 := by rfl

/-- Regularized inverse collision matrix `Ω⁻¹ = Q⁻¹ blockDiag(0, C̃⁻¹, 0) Q` (Definition 3). -/
noncomputable def regCollisionInv {d h k p : ℕ} (hk : 1 + d + h = k)
    (Q : Matrix (MomentRow d h p) (Fin k × Fin p) ℝ)
    (C_tilde_inv : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ) :
    Matrix (Fin k × Fin p) (Fin k × Fin p) ℝ :=
  momentsInv hk Q * regCollisionInvBlock d h p C_tilde_inv * Q

lemma regCollisionInv_def {d h k p : ℕ} (hk : 1 + d + h = k)
    (Q : Matrix (MomentRow d h p) (Fin k × Fin p) ℝ)
    (C_tilde_inv : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ) :
    regCollisionInv hk Q C_tilde_inv =
      momentsInv hk Q * regCollisionInvBlock d h p C_tilde_inv * Q := by rfl

end MomentsAndCollision

/-! ### 4. Chapman-Enskog Jacobian Blocks -/

section ChapmanEnskogBlocks

/-- Matrix representation of the Fréchet derivative `Df_i(u) ∈ M_{p × p}(ℝ)` of a flux
`f_i : (Fin p → ℝ) → (Fin p → ℝ)`. -/
noncomputable def fluxJacobian {p : ℕ} (f_i : (Fin p → ℝ) → (Fin p → ℝ))
    (u : Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun r c ↦ (fderiv ℝ f_i u (Pi.single c 1)) r

lemma fluxJacobian_def {p : ℕ} (f_i : (Fin p → ℝ) → (Fin p → ℝ)) (u : Fin p → ℝ) :
    fluxJacobian f_i u = Matrix.of fun r c ↦ (fderiv ℝ f_i u (Pi.single c 1)) r := by rfl

@[simp, grind =]
lemma fluxJacobian_apply {p : ℕ} (f_i : (Fin p → ℝ) → (Fin p → ℝ)) (u : Fin p → ℝ)
    (r c : Fin p) :
    fluxJacobian f_i u r c = (fderiv ℝ f_i u (Pi.single c 1)) r := by rfl

/-- Matrix representation of the Fréchet derivative `DM(u) ∈ M_{kp × p}(ℝ)` of a Maxwellian
`M : (Fin p → ℝ) → (Fin k × Fin p → ℝ)`. -/
noncomputable def maxwellianJacobian {k p : ℕ} (M : (Fin p → ℝ) → (Fin k × Fin p → ℝ))
    (u : Fin p → ℝ) : Matrix (Fin k × Fin p) (Fin p) ℝ :=
  Matrix.of fun wr c ↦ (fderiv ℝ M u (Pi.single c 1)) wr

lemma maxwellianJacobian_def {k p : ℕ} (M : (Fin p → ℝ) → (Fin k × Fin p → ℝ))
    (u : Fin p → ℝ) :
    maxwellianJacobian M u =
      Matrix.of fun wr c ↦ (fderiv ℝ M u (Pi.single c 1)) wr := by rfl

@[simp, grind =]
lemma maxwellianJacobian_apply {k p : ℕ} (M : (Fin p → ℝ) → (Fin k × Fin p → ℝ))
    (u : Fin p → ℝ) (wr : Fin k × Fin p) (c : Fin p) :
    maxwellianJacobian M u wr c = (fderiv ℝ M u (Pi.single c 1)) wr := by rfl

/-- The `(dp × dp)` Chapman-Enskog convective Jacobian block matrix
`J_f(u) = (f'_i(u) f'_j(u))_{i,j}`. -/
noncomputable def jFluxMatrix {d p : ℕ} (flux : Fin d → (Fin p → ℝ) → (Fin p → ℝ))
    (u : Fin p → ℝ) : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ :=
  Matrix.of fun ⟨i, r⟩ ⟨j, c⟩ ↦ (fluxJacobian (flux i) u * fluxJacobian (flux j) u) r c

lemma jFluxMatrix_def {d p : ℕ} (flux : Fin d → (Fin p → ℝ) → (Fin p → ℝ)) (u : Fin p → ℝ) :
    jFluxMatrix flux u =
      Matrix.of fun ⟨i, r⟩ ⟨j, c⟩ ↦
        (fluxJacobian (flux i) u * fluxJacobian (flux j) u) r c := by rfl

@[simp, grind =]
lemma jFluxMatrix_apply {d p : ℕ} (flux : Fin d → (Fin p → ℝ) → (Fin p → ℝ))
    (u : Fin p → ℝ) (i j : Fin d) (r c : Fin p) :
    jFluxMatrix flux u (i, r) (j, c) =
      (fluxJacobian (flux i) u * fluxJacobian (flux j) u) r c := by rfl

/-- The `(dp × dp)` Chapman-Enskog kinetic velocity Jacobian block matrix
`J_Λ(u) = (ℙ Λ_i Λ_j M'(u))_{i,j}`. -/
noncomputable def jVelMatrix {d k p : ℕ} (vel : Fin d → Fin k → ℝ)
    (M : (Fin p → ℝ) → (Fin k × Fin p → ℝ)) (u : Fin p → ℝ) :
    Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ :=
  Matrix.of fun ⟨i, r⟩ ⟨j, c⟩ ↦
    (kineticProjector k p * kineticVelMatrix p (vel i) * kineticVelMatrix p (vel j) *
      maxwellianJacobian M u) r c

lemma jVelMatrix_def {d k p : ℕ} (vel : Fin d → Fin k → ℝ)
    (M : (Fin p → ℝ) → (Fin k × Fin p → ℝ)) (u : Fin p → ℝ) :
    jVelMatrix vel M u =
      Matrix.of fun ⟨i, r⟩ ⟨j, c⟩ ↦
        (kineticProjector k p * kineticVelMatrix p (vel i) * kineticVelMatrix p (vel j) *
          maxwellianJacobian M u) r c := by rfl

@[simp, grind =]
lemma jVelMatrix_apply {d k p : ℕ} (vel : Fin d → Fin k → ℝ)
    (M : (Fin p → ℝ) → (Fin k × Fin p → ℝ)) (u : Fin p → ℝ)
    (i j : Fin d) (r c : Fin p) :
    jVelMatrix vel M u (i, r) (j, c) =
      (kineticProjector k p * kineticVelMatrix p (vel i) * kineticVelMatrix p (vel j) *
        maxwellianJacobian M u) r c := by rfl

end ChapmanEnskogBlocks

end Papers.arxiv_2312_16323
