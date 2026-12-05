module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pawan Goyal, Süleyman Yıldız, Peter Benner,
   "Deep Learning for Structure-Preserving Universal Stable Koopman-Inspired Embeddings for
   Nonlinear Canonical Hamiltonian Dynamics", arXiv:2308.13835 (v1),
   https://arxiv.org/abs/2308.13835. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.FixedTimeLyapunov
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.Order.Bounds.Defs
public import TauCeti.Geometry.Symplectic.Hamiltonian.Basic
public import TauCeti.Geometry.Symplectic.StandardCompatible

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Canonical Hamiltonian Systems, Symplectic Liftings, and Embedding Objectives

Core definitions for `arXiv:2308.13835v1` (*Deep Learning for Structure-Preserving Universal Stable
Koopman-Inspired Embeddings for Nonlinear Canonical Hamiltonian Dynamics*, by Pawan Goyal,
Süleyman Yıldız, and Peter Benner):

1. **Canonical Hamiltonian systems (Section 2, Eq. `(2.1)`)**: The standard $2n \times 2n$
   symplectic matrix $\mathbf{J}_{2n} = \begin{bmatrix} 0 & I_n \\ -I_n & 0 \end{bmatrix}$
   (`paperSymplecticMatrix`), Hamiltonian vector fields on `EuclideanSpace ℝ (Fin n ⊕ Fin n)`
   (`paperHamiltonianVectorField`), bridges to Mathlib's `gradient` and
   `TauCeti.stdSymplecticForm.hamiltonianVectorField`, integral curves
   (`IsCanonicalHamiltonianTrajectory`), and energy conservation
   (`energy_const_along_canonical_trajectory`).
2. **Symplectic transformations and liftings (Section 2, Definition 1)**: Differentiable maps
satisfying
   $(d\boldsymbol{\psi}_x)^\top \mathbf{J}_{2m} (d\boldsymbol{\psi}_x) = \mathbf{J}_{2n}$
   (`IsSymplecticTransformation`), symplectic liftings (`IsSymplecticLifting`), rank-derived
   dimension inequality $n \le m$ (`IsSymplecticTransformation.dim_le`), and composition closure.
3. **Embedding objectives and stability (Section 3.1, Eqs. `(3.3)`–`(3.9)`)**: Pointwise squared
   autoencoder, derivative, symplectic, and total objectives (`autoencoderLoss`, `derivativeLoss`,
   `symplecticLoss`, `totalEmbeddingLoss`), zero-loss characterization
   (`totalEmbeddingLoss_eq_zero_iff`), coercivity (`IsCoerciveHamiltonian`), Lagrange trajectory
   boundedness (`IsLagrangeStableHamiltonian`, `trajectory_norm_bdd_of_radiallyUnbounded`), and
   smallest-singular-value quadratic-form bounds (`min_singularValue_mul_norm_sq_le_quadForm`).

## Main declarations

* `Papers.arxiv_2308_13835.paperSymplecticMatrix`,
  `Papers.arxiv_2308_13835.paperHamiltonianVectorField`,
  `Papers.arxiv_2308_13835.IsCanonicalHamiltonianTrajectory`,
  `Papers.arxiv_2308_13835.energy_const_along_canonical_trajectory`
* `Papers.arxiv_2308_13835.IsSymplecticTransformation`,
  `Papers.arxiv_2308_13835.IsSymplecticLifting`,
  `Papers.arxiv_2308_13835.IsSymplecticTransformation.dim_le`
* `Papers.arxiv_2308_13835.totalEmbeddingLoss_eq_zero_iff`,
  `Papers.arxiv_2308_13835.IsCoerciveHamiltonian`,
  `Papers.arxiv_2308_13835.IsLagrangeStableHamiltonian`,
  `Papers.arxiv_2308_13835.trajectory_norm_bdd_of_radiallyUnbounded`

## Source correspondence

* `Canconical_Hamiltonian_Lifting_Stable.tex`, Section 2 and Section 3.1.

## Formalization Notes

* In Definition 1 (`Canconical_Hamiltonian_Lifting_Stable.tex:226`), the text writes $m \ge 0$
  for a symplectic lifting (whereas Section 3.1, line 272 writes $m \ge n$). Since
  $\mathrm{rank}(\mathbf{J}_{2n}) = 2n$, $(d\boldsymbol{\psi}_x)^\top \mathbf{J}_{2m}
  (d\boldsymbol{\psi}_x) = \mathbf{J}_{2n}$ implies $n \le m$ automatically
  (`IsSymplecticTransformation.dim_le`).
-/

@[expose] public section

open Filter Matrix PaperLib Topology
open scoped InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2308_13835

/-! ### 1. Canonical Symplectic Matrix and Hamiltonian Equations -/

section SymplecticMatrix

/-- The canonical $2n \times 2n$ symplectic matrix
$\mathbf{J}_{2n} = \begin{bmatrix} 0 & I_n \\ -I_n & 0 \end{bmatrix}$ from Eq. `(2.1)`,
which equals `-Matrix.J (Fin n) ℝ` in Mathlib's sign convention. -/
def paperSymplecticMatrix (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 0 1 (-1) 0

/-- Definitional expansion of `paperSymplecticMatrix`. -/
theorem paperSymplecticMatrix_def (n : ℕ) :
    paperSymplecticMatrix n = Matrix.fromBlocks 0 1 (-1) 0 := rfl

/-- `paperSymplecticMatrix n` is the negation of Mathlib's `Matrix.J (Fin n) ℝ`. -/
theorem paperSymplecticMatrix_eq_neg_J (n : ℕ) :
    paperSymplecticMatrix n = -Matrix.J (Fin n) ℝ := by
  rw [paperSymplecticMatrix_def, Matrix.J, Matrix.fromBlocks_neg]
  simp

/-- `paperSymplecticMatrix n` is skew-symmetric: $\mathbf{J}_{2n}^\top = -\mathbf{J}_{2n}$. -/
@[simp]
theorem paperSymplecticMatrix_transpose (n : ℕ) :
    (paperSymplecticMatrix n)ᵀ = -paperSymplecticMatrix n := by
  rw [paperSymplecticMatrix_eq_neg_J, Matrix.transpose_neg, Matrix.J_transpose, neg_neg]

/-- $\mathbf{J}_{2n}^2 = -\mathbf{I}_{2n}$. -/
@[simp]
theorem paperSymplecticMatrix_sq (n : ℕ) :
    paperSymplecticMatrix n * paperSymplecticMatrix n = -1 := by
  rw [paperSymplecticMatrix_eq_neg_J, neg_mul_neg, Matrix.J_squared]

/-- $\mathbf{J}_{2n}^\top \mathbf{J}_{2n} = \mathbf{I}_{2n}$. -/
theorem paperSymplecticMatrix_transpose_mul_self (n : ℕ) :
    (paperSymplecticMatrix n)ᵀ * paperSymplecticMatrix n = 1 := by
  rw [paperSymplecticMatrix_transpose, neg_mul, paperSymplecticMatrix_sq, neg_neg]

/-- $\mathbf{J}_{2n} \mathbf{J}_{2n}^\top = \mathbf{I}_{2n}$. -/
theorem paperSymplecticMatrix_mul_transpose_self (n : ℕ) :
    paperSymplecticMatrix n * (paperSymplecticMatrix n)ᵀ = 1 := by
  rw [paperSymplecticMatrix_transpose, mul_neg, paperSymplecticMatrix_sq, neg_neg]

/-- The rank of `paperSymplecticMatrix n` over `ℝ` is `2 * n`. -/
theorem rank_paperSymplecticMatrix (n : ℕ) :
    (paperSymplecticMatrix n).rank = 2 * n := by
  have h1 : (paperSymplecticMatrix n).rank =
      ((paperSymplecticMatrix n)ᵀ * paperSymplecticMatrix n).rank := by
    have hle1 : ((paperSymplecticMatrix n)ᵀ * paperSymplecticMatrix n).rank ≤
        (paperSymplecticMatrix n).rank := Matrix.rank_mul_le_right _ _
    have hle2 : (paperSymplecticMatrix n).rank ≤
        ((paperSymplecticMatrix n)ᵀ * paperSymplecticMatrix n).rank := by
      rw [paperSymplecticMatrix_transpose_mul_self, Matrix.rank_one]
      exact Matrix.rank_le_card_width (paperSymplecticMatrix n)
    exact le_antisymm hle2 hle1
  rw [h1, paperSymplecticMatrix_transpose_mul_self, Matrix.rank_one, Fintype.card_sum,
    Fintype.card_fin, ← two_mul]

/-- The bilinear form induced by `paperSymplecticMatrix n` on `EuclideanSpace ℝ (Fin n ⊕ Fin n)`
agrees with `TauCeti.stdSymplecticForm` on `(Fin n → ℝ) × (Fin n → ℝ)` via `(q, p) ↦ Sum.elim q p`.
-/
theorem dotProduct_paperSymplecticMatrix_eq_stdSymplecticForm (n : ℕ)
    (q₁ p₁ q₂ p₂ : Fin n → ℝ) :
    Sum.elim q₁ p₁ ⬝ᵥ (paperSymplecticMatrix n *ᵥ Sum.elim q₂ p₂) =
      TauCeti.stdSymplecticForm
        (WithLp.toLp 2 q₁, WithLp.toLp 2 p₁) (WithLp.toLp 2 q₂, WithLp.toLp 2 p₂) := by
  rw [TauCeti.stdSymplecticForm_apply]
  simp only [paperSymplecticMatrix_def, dotProduct, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, Matrix.mulVec, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.one_apply,
    Matrix.neg_apply, zero_mul, Finset.sum_const_zero, ite_mul, one_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, neg_mul, Finset.sum_neg_distrib,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [sub_eq_add_neg]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ ↦ by simp only [zero_add, mul_comm]
  · rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [add_zero]; ring

end SymplecticMatrix

/-! ### 2. Canonical Hamiltonian Vector Field and Energy Conservation -/

section HamiltonianSystem

/-- The canonical Hamiltonian vector field $\mathbf{J}_{2n} \nabla_x \mathcal{H}(x)$ on
`EuclideanSpace ℝ (Fin n ⊕ Fin n)` from Eq. `(2.1)`, where $\nabla_x \mathcal{H}(x)$ is the
Riesz gradient of `fderiv ℝ H x`. -/
noncomputable def paperHamiltonianVectorField {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
  (paperSymplecticMatrix n).toEuclideanLin
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n ⊕ Fin n))).symm (fderiv ℝ H x))

/-- Definitional expansion of `paperHamiltonianVectorField`. -/
theorem paperHamiltonianVectorField_def {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    paperHamiltonianVectorField H x =
      (paperSymplecticMatrix n).toEuclideanLin
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n ⊕ Fin n))).symm (fderiv ℝ H x)) :=
  rfl

/-- `paperHamiltonianVectorField H x` agrees with `(paperSymplecticMatrix n).toEuclideanLin
(gradient H x)` using Mathlib's `gradient`. -/
theorem paperHamiltonianVectorField_eq_toEuclideanLin_gradient {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    paperHamiltonianVectorField H x = (paperSymplecticMatrix n).toEuclideanLin (gradient H x) :=
  rfl

/-- Canonical split `(q, p)` of `x : EuclideanSpace ℝ (Fin n ⊕ Fin n)` in
`EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)`. -/
def splitPhaseSpace {n : ℕ} (x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  (WithLp.toLp 2 fun i ↦ x.ofLp (Sum.inl i), WithLp.toLp 2 fun i ↦ x.ofLp (Sum.inr i))

/-- Inverse assembly `Sum.elim q p` from `EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)`
into `EuclideanSpace ℝ (Fin n ⊕ Fin n)`. -/
def joinPhaseSpace {n : ℕ} (qp : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
  WithLp.toLp 2 (Sum.elim qp.1.ofLp qp.2.ofLp)

@[simp]
theorem joinPhaseSpace_splitPhaseSpace {n : ℕ} (x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    joinPhaseSpace (splitPhaseSpace x) = x := by
  refine PiLp.ext fun i ↦ ?_
  cases i <;> rfl

@[simp]
theorem splitPhaseSpace_joinPhaseSpace {n : ℕ}
    (qp : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    splitPhaseSpace (joinPhaseSpace qp) = qp := by
  ext i <;> rfl

private def joinPhaseSpaceCLM (n : ℕ) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →L[ℝ]
      EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
  { toFun := joinPhaseSpace
    map_add' := fun _ _ ↦ PiLp.ext fun i ↦ by cases i <;> rfl
    map_smul' := fun _ _ ↦ PiLp.ext fun i ↦ by cases i <;> rfl
    cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
      cases i with
      | inl j => exact (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j).comp continuous_fst
      | inr j => exact (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j).comp continuous_snd) }

/-- Under `splitPhaseSpace`, `paperHamiltonianVectorField H x` matches
`TauCeti.stdSymplecticForm.hamiltonianVectorField` on
`EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)`. -/
theorem splitPhaseSpace_paperHamiltonianVectorField_eq_stdSymplecticForm {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    (hH : DifferentiableAt ℝ H x) :
    splitPhaseSpace (paperHamiltonianVectorField H x) =
      TauCeti.stdSymplecticForm.hamiltonianVectorField
        (fun qp ↦ H (joinPhaseSpace qp)) (splitPhaseSpace x) := by
  rw [TauCeti.SymplecticForm.eq_hamiltonianVectorField_iff]
  intro v
  have h1 : TauCeti.stdSymplecticForm (splitPhaseSpace (paperHamiltonianVectorField H x)) v =
      (paperHamiltonianVectorField H x).ofLp ⬝ᵥ
        (paperSymplecticMatrix n *ᵥ (joinPhaseSpace v).ofLp) := by
    have hdot := dotProduct_paperSymplecticMatrix_eq_stdSymplecticForm n
      (splitPhaseSpace (paperHamiltonianVectorField H x)).1.ofLp
      (splitPhaseSpace (paperHamiltonianVectorField H x)).2.ofLp
      v.1.ofLp v.2.ofLp
    have hleft : Sum.elim (splitPhaseSpace (paperHamiltonianVectorField H x)).1.ofLp
        (splitPhaseSpace (paperHamiltonianVectorField H x)).2.ofLp =
        (paperHamiltonianVectorField H x).ofLp := by
      ext i
      cases i <;> rfl
    rw [hleft] at hdot
    exact hdot.symm
  rw [h1, paperHamiltonianVectorField_def]
  set g := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n ⊕ Fin n))).symm (fderiv ℝ H x)
  have hmul : ((paperSymplecticMatrix n).toEuclideanLin g).ofLp ⬝ᵥ
      (paperSymplecticMatrix n *ᵥ (joinPhaseSpace v).ofLp) =
      g.ofLp ⬝ᵥ (joinPhaseSpace v).ofLp := by
    calc ((paperSymplecticMatrix n).toEuclideanLin g).ofLp ⬝ᵥ
          (paperSymplecticMatrix n *ᵥ (joinPhaseSpace v).ofLp)
      _ = (paperSymplecticMatrix n *ᵥ g.ofLp) ⬝ᵥ
            (paperSymplecticMatrix n *ᵥ (joinPhaseSpace v).ofLp) := rfl
      _ = (g.ofLp ᵥ* (paperSymplecticMatrix n)ᵀ) ⬝ᵥ
            (paperSymplecticMatrix n *ᵥ (joinPhaseSpace v).ofLp) := by
          rw [← Matrix.transpose_transpose (paperSymplecticMatrix n), Matrix.mulVec_transpose,
            Matrix.transpose_transpose]
      _ = ((g.ofLp ᵥ* (paperSymplecticMatrix n)ᵀ) ᵥ* paperSymplecticMatrix n) ⬝ᵥ
            (joinPhaseSpace v).ofLp := by
          rw [Matrix.dotProduct_mulVec]
      _ = (g.ofLp ᵥ* ((paperSymplecticMatrix n)ᵀ * paperSymplecticMatrix n)) ⬝ᵥ
            (joinPhaseSpace v).ofLp := by
          rw [Matrix.vecMul_vecMul]
      _ = g.ofLp ⬝ᵥ (joinPhaseSpace v).ofLp := by
          rw [paperSymplecticMatrix_transpose_mul_self, Matrix.vecMul_one]
  have hinner : g.ofLp ⬝ᵥ (joinPhaseSpace v).ofLp = fderiv ℝ H x (joinPhaseSpace v) := by
    have h2 : g.ofLp ⬝ᵥ (joinPhaseSpace v).ofLp = ⟪g, joinPhaseSpace v⟫_ℝ := by
      rw [PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [h2, InnerProductSpace.toDual_symm_apply]
  have hchain : fderiv ℝ (fun qp ↦ H (joinPhaseSpace qp)) (splitPhaseSpace x) v =
      fderiv ℝ H x (joinPhaseSpace v) := by
    have hcomp : (fun qp ↦ H (joinPhaseSpace qp)) = H ∘ (joinPhaseSpaceCLM n) := rfl
    have h1 : (joinPhaseSpaceCLM n) (splitPhaseSpace x) = x :=
      joinPhaseSpace_splitPhaseSpace x
    rw [hcomp, fderiv_comp]
    · rw [h1, ContinuousLinearMap.comp_apply, ContinuousLinearMap.fderiv]
      rfl
    · rwa [h1]
    · exact (joinPhaseSpaceCLM n).differentiableAt
  rw [hmul, hinner, hchain]

/-- `paperHamiltonianVectorField H x` is orthogonal to the gradient of `H` at `x`:
$\langle \nabla_x \mathcal{H}(x), \mathbf{J}_{2n} \nabla_x \mathcal{H}(x) \rangle = 0$. -/
theorem fderiv_apply_paperHamiltonianVectorField {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    fderiv ℝ H x (paperHamiltonianVectorField H x) = 0 := by
  set g := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n ⊕ Fin n))).symm (fderiv ℝ H x)
  have hdual : fderiv ℝ H x (paperHamiltonianVectorField H x) =
      ⟪g, (paperSymplecticMatrix n).toEuclideanLin g⟫_ℝ := by
    rw [paperHamiltonianVectorField_def]
    exact (InnerProductSpace.toDual_symm_apply).symm
  rw [hdual, PiLp.inner_apply]
  have hsum : ∑ i : Fin n ⊕ Fin n,
      inner ℝ (g i) (((paperSymplecticMatrix n).toEuclideanLin g) i) =
      g.ofLp ⬝ᵥ (paperSymplecticMatrix n *ᵥ g.ofLp) := by
    simp only [RCLike.inner_apply, conj_trivial, dotProduct, mulVec]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hsum]
  have hskew : g.ofLp ⬝ᵥ (paperSymplecticMatrix n *ᵥ g.ofLp) =
      -(g.ofLp ⬝ᵥ (paperSymplecticMatrix n *ᵥ g.ofLp)) := by
    calc g.ofLp ⬝ᵥ (paperSymplecticMatrix n *ᵥ g.ofLp)
      _ = (paperSymplecticMatrix n *ᵥ g.ofLp) ⬝ᵥ g.ofLp := dotProduct_comm _ _
      _ = g.ofLp ⬝ᵥ ((paperSymplecticMatrix n)ᵀ *ᵥ g.ofLp) := by
          rw [← Matrix.transpose_transpose (paperSymplecticMatrix n), mulVec_transpose,
            dotProduct_mulVec, Matrix.transpose_transpose]
      _ = g.ofLp ⬝ᵥ ((-paperSymplecticMatrix n) *ᵥ g.ofLp) := by
          rw [paperSymplecticMatrix_transpose]
      _ = -(g.ofLp ⬝ᵥ (paperSymplecticMatrix n *ᵥ g.ofLp)) := by
          rw [Matrix.neg_mulVec, dotProduct_neg]
  linarith

/-- A trajectory $x : \mathbb{R} \to \mathbb{R}^{2n}$ is a forward solution of the canonical
Hamiltonian system `(2.1)` with Hamiltonian $\mathcal{H}$ and initial condition $x_0$ if
$x(0) = x_0$, $\mathcal{H}$ is differentiable along $x(t)$ for $t \ge 0$, and
$\dot{x}(t) = \mathbf{J}_{2n} \nabla_x \mathcal{H}(x(t))$ for all $t \ge 0$. -/
def IsCanonicalHamiltonianTrajectory {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (x : ℝ → EuclideanSpace ℝ (Fin n ⊕ Fin n)) : Prop :=
  x 0 = x₀ ∧
    (∀ t : ℝ, 0 ≤ t → DifferentiableAt ℝ H (x t)) ∧
    (∀ t : ℝ, 0 ≤ t → HasDerivAt x (paperHamiltonianVectorField H (x t)) t)

/-- Definitional expansion of `IsCanonicalHamiltonianTrajectory`. -/
theorem isCanonicalHamiltonianTrajectory_def {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (x : ℝ → EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    IsCanonicalHamiltonianTrajectory H x₀ x =
      (x 0 = x₀ ∧
        (∀ t : ℝ, 0 ≤ t → DifferentiableAt ℝ H (x t)) ∧
        (∀ t : ℝ, 0 ≤ t → HasDerivAt x (paperHamiltonianVectorField H (x t)) t)) :=
  rfl

/-- **Conservation of the Hamiltonian (Section 2, line 218)**: along any canonical Hamiltonian
trajectory $x(t)$ starting at $x_0$, $\mathcal{H}(x(t)) = \mathcal{H}(x_0)$ for all $t \ge 0$. -/
theorem energy_const_along_canonical_trajectory {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    {x : ℝ → EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    (hx : IsCanonicalHamiltonianTrajectory H x₀ x) {t : ℝ} (ht : 0 ≤ t) :
    H (x t) = H x₀ := by
  obtain ⟨hx0, hHdiff, hxdot⟩ := hx
  have hd : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivWithinAt (H ∘ x) 0 (Set.Icc (0 : ℝ) t) s := by
    intro s hs
    have hcomp : HasDerivAt (H ∘ x)
        (fderiv ℝ H (x s) (paperHamiltonianVectorField H (x s))) s :=
      (hHdiff s hs.1).hasFDerivAt.comp_hasDerivAt s (hxdot s hs.1)
    rw [fderiv_apply_paperHamiltonianVectorField] at hcomp
    exact hcomp.hasDerivWithinAt
  have hconst := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := H ∘ x) (f' := fun _ ↦ (0 : ℝ)) (C := 0) hd (fun _ _ ↦ by simp)
    (convex_Icc 0 t) ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩
  have heq : H (x t) = H (x 0) := sub_eq_zero.mp (by simpa [Real.norm_eq_abs] using hconst)
  rwa [hx0] at heq

end HamiltonianSystem

/-! ### 3. Symplectic Transformations and Symplectic Liftings (Definition 1) -/

section SymplecticTransformation

/-- The Jacobian matrix $d\boldsymbol{\psi}_x \in \mathbb{R}^{2m \times 2n}$ of a map
$\boldsymbol{\psi} : \mathbb{R}^{2n} \to \mathbb{R}^{2m}$ at $x$, expressed in the standard
Euclidean coordinates on `Fin n ⊕ Fin n` and `Fin m ⊕ Fin m`. -/
noncomputable def jacobianMatrix {n m : ℕ}
    (ψ : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin m ⊕ Fin m))
    (x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : Matrix (Fin m ⊕ Fin m) (Fin n ⊕ Fin n) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n ⊕ Fin n) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin m ⊕ Fin m) ℝ).toBasis
    (fderiv ℝ ψ x).toLinearMap

/-- Definitional expansion of `jacobianMatrix`. -/
theorem jacobianMatrix_def {n m : ℕ}
    (ψ : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin m ⊕ Fin m))
    (x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    jacobianMatrix ψ x =
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n ⊕ Fin n) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin m ⊕ Fin m) ℝ).toBasis
        (fderiv ℝ ψ x).toLinearMap :=
  rfl

/-- **Definition 1**: A differentiable map
$\boldsymbol{\psi} : \mathbb{R}^{2n} \to \mathbb{R}^{2m}$ is a *symplectic transformation* if
$(d\boldsymbol{\psi}_x)^\top \mathbf{J}_{2m} (d\boldsymbol{\psi}_x) = \mathbf{J}_{2n}$ for all
$x \in \mathbb{R}^{2n}$. -/
def IsSymplecticTransformation {n m : ℕ}
    (ψ : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin m ⊕ Fin m)) : Prop :=
  Differentiable ℝ ψ ∧
    ∀ x : EuclideanSpace ℝ (Fin n ⊕ Fin n),
      (jacobianMatrix ψ x)ᵀ * paperSymplecticMatrix m * jacobianMatrix ψ x =
        paperSymplecticMatrix n

/-- Definitional expansion of `IsSymplecticTransformation`. -/
theorem isSymplecticTransformation_def {n m : ℕ}
    (ψ : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin m ⊕ Fin m)) :
    IsSymplecticTransformation ψ =
      (Differentiable ℝ ψ ∧
        ∀ x : EuclideanSpace ℝ (Fin n ⊕ Fin n),
          (jacobianMatrix ψ x)ᵀ * paperSymplecticMatrix m * jacobianMatrix ψ x =
            paperSymplecticMatrix n) :=
  rfl

/-- **Symplectic lifting (Definition 1, line 226 & Section 3.1, line 272)**: A symplectic
transformation $\boldsymbol{\psi} : \mathbb{R}^{2n} \to \mathbb{R}^{2m}$ with $n \le m$. -/
def IsSymplecticLifting {n m : ℕ}
    (ψ : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin m ⊕ Fin m)) : Prop :=
  n ≤ m ∧ IsSymplecticTransformation ψ

/-- Definitional expansion of `IsSymplecticLifting`. -/
theorem isSymplecticLifting_def {n m : ℕ}
    (ψ : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin m ⊕ Fin m)) :
    IsSymplecticLifting ψ = (n ≤ m ∧ IsSymplecticTransformation ψ) := rfl

/-- Any symplectic transformation $\boldsymbol{\psi} : \mathbb{R}^{2n} \to \mathbb{R}^{2m}$
automatically satisfies $n \le m$ by rank monotonicity of $(d\boldsymbol{\psi}_0)^\top
\mathbf{J}_{2m} (d\boldsymbol{\psi}_0) = \mathbf{J}_{2n}$. -/
theorem IsSymplecticTransformation.dim_le {n m : ℕ}
    {ψ : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin m ⊕ Fin m)}
    (hψ : IsSymplecticTransformation ψ) : n ≤ m := by
  have heq := hψ.2 0
  have hrank_lhs :
      ((jacobianMatrix ψ 0)ᵀ * paperSymplecticMatrix m * jacobianMatrix ψ 0).rank ≤ 2 * m := by
    calc ((jacobianMatrix ψ 0)ᵀ * paperSymplecticMatrix m * jacobianMatrix ψ 0).rank
      _ ≤ ((jacobianMatrix ψ 0)ᵀ * paperSymplecticMatrix m).rank := Matrix.rank_mul_le_left _ _
      _ ≤ (paperSymplecticMatrix m).rank := Matrix.rank_mul_le_right _ _
      _ = 2 * m := rank_paperSymplecticMatrix m
  rw [heq, rank_paperSymplecticMatrix n] at hrank_lhs
  omega

/-- Every symplectic transformation is automatically a symplectic lifting ($n \le m$). -/
theorem IsSymplecticTransformation.isSymplecticLifting {n m : ℕ}
    {ψ : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin m ⊕ Fin m)}
    (hψ : IsSymplecticTransformation ψ) : IsSymplecticLifting ψ :=
  ⟨hψ.dim_le, hψ⟩

/-- `IsSymplecticLifting ψ` is equivalent to `IsSymplecticTransformation ψ`. -/
theorem isSymplecticLifting_iff_isSymplecticTransformation {n m : ℕ}
    (ψ : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin m ⊕ Fin m)) :
    IsSymplecticLifting ψ ↔ IsSymplecticTransformation ψ :=
  ⟨fun h ↦ h.2, fun h ↦ h.isSymplecticLifting⟩

/-- The identity map on $\mathbb{R}^{2n}$ is a symplectic transformation. -/
theorem isSymplecticTransformation_id (n : ℕ) :
    IsSymplecticTransformation (id : EuclideanSpace ℝ (Fin n ⊕ Fin n) → _) := by
  refine ⟨differentiable_id, fun x ↦ ?_⟩
  have hjac : jacobianMatrix (id : EuclideanSpace ℝ (Fin n ⊕ Fin n) → _) x = 1 := by
    rw [jacobianMatrix_def, fderiv_id]
    exact LinearMap.toMatrix_id (v₁ := (EuclideanSpace.basisFun (Fin n ⊕ Fin n) ℝ).toBasis)
  simp [hjac]

/-- Composition of two symplectic transformations is a symplectic transformation. -/
theorem IsSymplecticTransformation.comp {n m k : ℕ}
    {ψ₁ : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin m ⊕ Fin m)}
    {ψ₂ : EuclideanSpace ℝ (Fin m ⊕ Fin m) → EuclideanSpace ℝ (Fin k ⊕ Fin k)}
    (hψ₁ : IsSymplecticTransformation ψ₁) (hψ₂ : IsSymplecticTransformation ψ₂) :
    IsSymplecticTransformation (ψ₂ ∘ ψ₁) := by
  refine ⟨hψ₂.1.comp hψ₁.1, fun x ↦ ?_⟩
  have hchain : jacobianMatrix (ψ₂ ∘ ψ₁) x = jacobianMatrix ψ₂ (ψ₁ x) * jacobianMatrix ψ₁ x := by
    rw [jacobianMatrix_def, jacobianMatrix_def, jacobianMatrix_def,
      fderiv_comp x (hψ₂.1 (ψ₁ x)) (hψ₁.1 x), ContinuousLinearMap.toLinearMap_comp,
      LinearMap.toMatrix_comp (EuclideanSpace.basisFun (Fin n ⊕ Fin n) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin m ⊕ Fin m) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin k ⊕ Fin k) ℝ).toBasis]
  calc (jacobianMatrix (ψ₂ ∘ ψ₁) x)ᵀ * paperSymplecticMatrix k * jacobianMatrix (ψ₂ ∘ ψ₁) x
    _ = (jacobianMatrix ψ₁ x)ᵀ * ((jacobianMatrix ψ₂ (ψ₁ x))ᵀ *
          paperSymplecticMatrix k * jacobianMatrix ψ₂ (ψ₁ x)) * jacobianMatrix ψ₁ x := by
        rw [hchain, Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
    _ = (jacobianMatrix ψ₁ x)ᵀ * paperSymplecticMatrix m * jacobianMatrix ψ₁ x := by
        rw [hψ₂.2 (ψ₁ x)]
    _ = paperSymplecticMatrix n := hψ₁.2 x

end SymplecticTransformation

/-! ### 4. Embedding Loss Functions and Stability Predicates (Section 3.1) -/

section LossesAndStability

/-- Pointwise squared autoencoder reconstruction loss
$\mathcal{L}_{\mathrm{encdec}}(x) = \|x - \psi(\phi(x))\|_2^2$ from Eq. `(3.3)`; averaging over
samples yields the MSE objective of line 278. -/
noncomputable def autoencoderLoss {n m : ℕ}
    (φ : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin m ⊕ Fin m))
    (ψ : EuclideanSpace ℝ (Fin m ⊕ Fin m) → EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : ℝ :=
  ‖x - ψ (φ x)‖ ^ 2

/-- Definitional expansion of `autoencoderLoss`. -/
theorem autoencoderLoss_def {n m : ℕ}
    (φ : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin m ⊕ Fin m))
    (ψ : EuclideanSpace ℝ (Fin m ⊕ Fin m) → EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    autoencoderLoss φ ψ x = ‖x - ψ (φ x)‖ ^ 2 := rfl

/-- Pointwise squared dynamics time-derivative consistency loss
$\mathcal{L}_{\mathrm{deri}}(x, \dot{x}) = \|d\phi_x(\dot{x}) - \mathbf{J}_{2m} \nabla_y
\mathcal{H}(\phi(x))\|_2^2$ from Eq. `(3.5)`. -/
noncomputable def derivativeLoss {n m : ℕ}
    (φ : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin m ⊕ Fin m))
    (H : EuclideanSpace ℝ (Fin m ⊕ Fin m) → ℝ)
    (x xdot : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : ℝ :=
  ‖fderiv ℝ φ x xdot - paperHamiltonianVectorField H (φ x)‖ ^ 2

/-- Definitional expansion of `derivativeLoss`. -/
theorem derivativeLoss_def {n m : ℕ}
    (φ : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin m ⊕ Fin m))
    (H : EuclideanSpace ℝ (Fin m ⊕ Fin m) → ℝ)
    (x xdot : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    derivativeLoss φ H x xdot =
      ‖fderiv ℝ φ x xdot - paperHamiltonianVectorField H (φ x)‖ ^ 2 := rfl

/-- Pointwise squared symplectic regularization loss
$\mathcal{L}_{\mathrm{symp}}(x) =
  \|(d\phi_x)^\top \mathbf{J}_{2m} (d\phi_x) - \mathbf{J}_{2n}\|_F^2$
from Eq. `(3.6)`. -/
noncomputable def symplecticLoss {n m : ℕ}
    (φ : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin m ⊕ Fin m))
    (x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : ℝ :=
  ‖(jacobianMatrix φ x)ᵀ * paperSymplecticMatrix m * jacobianMatrix φ x -
    paperSymplecticMatrix n‖ ^ 2

/-- Definitional expansion of `symplecticLoss`. -/
theorem symplecticLoss_def {n m : ℕ}
    (φ : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin m ⊕ Fin m))
    (x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    symplecticLoss φ x =
      ‖(jacobianMatrix φ x)ᵀ * paperSymplecticMatrix m * jacobianMatrix φ x -
        paperSymplecticMatrix n‖ ^ 2 := rfl

/-- Total weighted training objective
$\mathcal{L} = \lambda_1 \mathcal{L}_{\mathrm{encdec}} + \lambda_2 \mathcal{L}_{\mathrm{symp}} +
\lambda_3 \mathcal{L}_{\mathrm{deri}}$ from Eq. `(3.7)`. -/
noncomputable def totalEmbeddingLoss {n m : ℕ}
    (lam1 lam2 lam3 : ℝ)
    (φ : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin m ⊕ Fin m))
    (ψ : EuclideanSpace ℝ (Fin m ⊕ Fin m) → EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (H : EuclideanSpace ℝ (Fin m ⊕ Fin m) → ℝ)
    (x xdot : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : ℝ :=
  lam1 * autoencoderLoss φ ψ x + lam2 * symplecticLoss φ x +
    lam3 * derivativeLoss φ H x xdot

/-- Definitional expansion of `totalEmbeddingLoss`. -/
theorem totalEmbeddingLoss_def {n m : ℕ}
    (lam1 lam2 lam3 : ℝ)
    (φ : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin m ⊕ Fin m))
    (ψ : EuclideanSpace ℝ (Fin m ⊕ Fin m) → EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (H : EuclideanSpace ℝ (Fin m ⊕ Fin m) → ℝ)
    (x xdot : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    totalEmbeddingLoss lam1 lam2 lam3 φ ψ H x xdot =
      lam1 * autoencoderLoss φ ψ x + lam2 * symplecticLoss φ x +
        lam3 * derivativeLoss φ H x xdot := rfl

/-- Nonnegativity of `autoencoderLoss`. -/
theorem autoencoderLoss_nonneg {n m : ℕ}
    (φ : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin m ⊕ Fin m))
    (ψ : EuclideanSpace ℝ (Fin m ⊕ Fin m) → EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : 0 ≤ autoencoderLoss φ ψ x := sq_nonneg _

/-- Nonnegativity of `derivativeLoss`. -/
theorem derivativeLoss_nonneg {n m : ℕ}
    (φ : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin m ⊕ Fin m))
    (H : EuclideanSpace ℝ (Fin m ⊕ Fin m) → ℝ)
    (x xdot : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : 0 ≤ derivativeLoss φ H x xdot := sq_nonneg _

/-- Nonnegativity of `symplecticLoss`. -/
theorem symplecticLoss_nonneg {n m : ℕ}
    (φ : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin m ⊕ Fin m))
    (x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : 0 ≤ symplecticLoss φ x := sq_nonneg _

/-- Nonnegativity of `totalEmbeddingLoss` for nonnegative weights $\lambda_1, \lambda_2, \lambda_3$.
-/
theorem totalEmbeddingLoss_nonneg {n m : ℕ} {lam1 lam2 lam3 : ℝ}
    (h1 : 0 ≤ lam1) (h2 : 0 ≤ lam2) (h3 : 0 ≤ lam3)
    (φ : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin m ⊕ Fin m))
    (ψ : EuclideanSpace ℝ (Fin m ⊕ Fin m) → EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (H : EuclideanSpace ℝ (Fin m ⊕ Fin m) → ℝ)
    (x xdot : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    0 ≤ totalEmbeddingLoss lam1 lam2 lam3 φ ψ H x xdot := by
  rw [totalEmbeddingLoss_def]
  have ha := autoencoderLoss_nonneg φ ψ x
  have hs := symplecticLoss_nonneg φ x
  have hd := derivativeLoss_nonneg φ H x xdot
  positivity

/-- For strictly positive weights $\lambda_1, \lambda_2, \lambda_3 > 0$, vanishing of
`totalEmbeddingLoss` at $(x, \dot{x})$ characterizes exact autoencoder reconstruction
$\psi(\phi(x)) = x$, pointwise symplecticity of $\phi$, and canonical Hamiltonian dynamics
pushforward $d\phi_x(\dot{x}) = \mathbf{J}_{2m} \nabla_y \mathcal{H}(\phi(x))$. -/
theorem totalEmbeddingLoss_eq_zero_iff {n m : ℕ} {lam1 lam2 lam3 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3)
    (φ : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin m ⊕ Fin m))
    (ψ : EuclideanSpace ℝ (Fin m ⊕ Fin m) → EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (H : EuclideanSpace ℝ (Fin m ⊕ Fin m) → ℝ)
    (x xdot : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    totalEmbeddingLoss lam1 lam2 lam3 φ ψ H x xdot = 0 ↔
      ψ (φ x) = x ∧
        (jacobianMatrix φ x)ᵀ * paperSymplecticMatrix m * jacobianMatrix φ x =
          paperSymplecticMatrix n ∧
        fderiv ℝ φ x xdot = paperHamiltonianVectorField H (φ x) := by
  rw [totalEmbeddingLoss_def]
  have ha_nn : 0 ≤ lam1 * autoencoderLoss φ ψ x :=
    mul_nonneg h1.le (autoencoderLoss_nonneg φ ψ x)
  have hs_nn : 0 ≤ lam2 * symplecticLoss φ x :=
    mul_nonneg h2.le (symplecticLoss_nonneg φ x)
  have hd_nn : 0 ≤ lam3 * derivativeLoss φ H x xdot :=
    mul_nonneg h3.le (derivativeLoss_nonneg φ H x xdot)
  constructor
  · intro hzero
    have ha0 : lam1 * autoencoderLoss φ ψ x = 0 := by linarith
    have hs0 : lam2 * symplecticLoss φ x = 0 := by linarith
    have hd0 : lam3 * derivativeLoss φ H x xdot = 0 := by linarith
    have ha_eq : autoencoderLoss φ ψ x = 0 := (mul_eq_zero.mp ha0).resolve_left h1.ne'
    have hs_eq : symplecticLoss φ x = 0 := (mul_eq_zero.mp hs0).resolve_left h2.ne'
    have hd_eq : derivativeLoss φ H x xdot = 0 := (mul_eq_zero.mp hd0).resolve_left h3.ne'
    refine ⟨?_, ?_, ?_⟩
    · rw [autoencoderLoss_def, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at ha_eq
      exact ha_eq.symm
    · rw [symplecticLoss_def, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hs_eq
      exact hs_eq
    · rw [derivativeLoss_def, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hd_eq
      exact hd_eq
  · rintro ⟨hrec, hsymp, hderi⟩
    rw [autoencoderLoss_def, symplecticLoss_def, derivativeLoss_def, hrec, hsymp, hderi]
    simp

/-- `ODE.IsRadiallyUnbounded H` is equivalent to $\lim_{\|y\| \to \infty} H(y) = +\infty$
(`Tendsto H (Filter.comap norm atTop) atTop`, Eq. `(3.9)`). -/
theorem radiallyUnbounded_iff_tendsto_atTop {E : Type*} [NormedAddCommGroup E] (H : E → ℝ) :
    ODE.IsRadiallyUnbounded H ↔ Tendsto H (Filter.comap norm atTop) atTop := by
  rw [ODE.isRadiallyUnbounded_iff, tendsto_atTop]
  simp only [Filter.eventually_comap, Filter.eventually_atTop]
  constructor
  · intro h R
    obtain ⟨r, _, hr⟩ := h R
    exact ⟨r, fun b hb x hx ↦ hr x (hx ▸ hb)⟩
  · intro h R
    obtain ⟨r₀, hr₀⟩ := h R
    exact ⟨max r₀ 1, by positivity, fun x hx ↦ hr₀ ‖x‖ ((le_max_left r₀ 1).trans hx) x rfl⟩

/-- Coercivity hypothesis of Section 3.1 (Eq. `(3.9)`): a Hamiltonian $H : E \to \mathbb{R}$ is
bounded from below (`BddBelow (Set.range H)`) and radially unbounded (`ODE.IsRadiallyUnbounded H`).
-/
def IsCoerciveHamiltonian {E : Type*} [NormedAddCommGroup E] (H : E → ℝ) : Prop :=
  BddBelow (Set.range H) ∧ ODE.IsRadiallyUnbounded H

/-- Definitional expansion of `IsCoerciveHamiltonian`. -/
theorem isCoerciveHamiltonian_def {E : Type*} [NormedAddCommGroup E] (H : E → ℝ) :
    IsCoerciveHamiltonian H = (BddBelow (Set.range H) ∧ ODE.IsRadiallyUnbounded H) := rfl

/-- Lagrange / bounded stability of a canonical Hamiltonian system (Section 3.1, line 288):
every canonical Hamiltonian trajectory $x(t)$ starting at $x_0$ remains uniformly bounded in
Euclidean norm for all $t \ge 0$. -/
def IsLagrangeStableHamiltonian {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ) : Prop :=
  ∀ (x₀ : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (x : ℝ → EuclideanSpace ℝ (Fin n ⊕ Fin n)),
    IsCanonicalHamiltonianTrajectory H x₀ x →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 0 ≤ t → ‖x t‖ ≤ B

/-- Definitional expansion of `IsLagrangeStableHamiltonian`. -/
theorem isLagrangeStableHamiltonian_def {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ) :
    IsLagrangeStableHamiltonian H =
      (∀ (x₀ : EuclideanSpace ℝ (Fin n ⊕ Fin n))
        (x : ℝ → EuclideanSpace ℝ (Fin n ⊕ Fin n)),
        IsCanonicalHamiltonianTrajectory H x₀ x →
          ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 0 ≤ t → ‖x t‖ ≤ B) :=
  rfl

/-- **Sufficiency for bounded stability (Section 3.1, Eq. `(3.9)`)**: if $H$ is radially unbounded,
then along any canonical Hamiltonian trajectory $x(t)$ with $x(0) = x_0$, energy conservation
$H(x(t)) = H(x_0)$ confines $x(t)$ to a bounded ball $\|x(t)\| \le B$ for all $t \ge 0$. -/
theorem trajectory_norm_bdd_of_radiallyUnbounded {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ}
    (hru : ODE.IsRadiallyUnbounded H)
    {x₀ : EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    {x : ℝ → EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    (hx : IsCanonicalHamiltonianTrajectory H x₀ x) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 0 ≤ t → ‖x t‖ ≤ B := by
  rw [ODE.isRadiallyUnbounded_iff] at hru
  obtain ⟨R, hRpos, hR⟩ := hru (H x₀ + 1)
  refine ⟨R, hRpos.le, fun t ht ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hgt := hR (x t) hlt.le
  have heq := energy_const_along_canonical_trajectory hx ht
  linarith

/-- Every radially unbounded Hamiltonian is Lagrange-stable on
`EuclideanSpace ℝ (Fin n ⊕ Fin n)`. -/
theorem isLagrangeStableHamiltonian_of_radiallyUnbounded {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ}
    (hru : ODE.IsRadiallyUnbounded H) :
    IsLagrangeStableHamiltonian H :=
  fun _ _ hx ↦ trajectory_norm_bdd_of_radiallyUnbounded hru hx

/-- Every coercive Hamiltonian is Lagrange-stable. -/
theorem IsCoerciveHamiltonian.isLagrangeStableHamiltonian {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ}
    (hH : IsCoerciveHamiltonian H) :
    IsLagrangeStableHamiltonian H :=
  isLagrangeStableHamiltonian_of_radiallyUnbounded hH.2

/-! ### 5. Positive-Definite Quadratic Form and Smallest Singular Value Bound -/

/-- The smallest singular value $\sigma_{\min}(Q)$ of a nonempty finite real matrix
$Q \in \mathbb{R}^{k \times k}$ is strictly positive whenever $Q$ is positive definite. -/
theorem min_singularValue_pos_of_posDef {k : ℕ} [NeZero k]
    {Q : Matrix (Fin k) (Fin k) ℝ} (hQ : Q.PosDef) :
    0 < Q.singularValue (k - 1) := by
  rw [Matrix.singularValue_pos_iff]
  have hunit : IsUnit Q := hQ.isUnit
  have hrank : Q.rank = k := by
    rw [Matrix.rank_of_isUnit Q hunit, Fintype.card_fin]
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  omega

/-- Lower Rayleigh-quotient bound via the smallest singular value $\sigma_{\min}(Q)$ for a
symmetric positive-definite matrix $Q \in \mathbb{R}^{k \times k}$:
$\sigma_{\min}(Q) \|z\|_2^2 \le z^\top Q z$ for all $z \in \mathbb{R}^k$. -/
theorem min_singularValue_mul_norm_sq_le_quadForm {k : ℕ} [NeZero k]
    {Q : Matrix (Fin k) (Fin k) ℝ} (hQ : Q.PosDef)
    (z : EuclideanSpace ℝ (Fin k)) :
    Q.singularValue (k - 1) * ‖z‖ ^ 2 ≤ z.ofLp ⬝ᵥ (Q *ᵥ z.ofLp) := by
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
  have hherm : Q.IsHermitian := hQ.isHermitian
  have hQ_pos : ∀ i : Fin k, 0 < hherm.eigenvalues i := fun i ↦ hQ.eigenvalues_pos i
  let b := hherm.eigenvectorBasis
  have hQbi : ∀ i : Fin k, Q.toEuclideanLin (b i) = hherm.eigenvalues i • b i := by
    intro i
    refine PiLp.ext fun j ↦ ?_
    simpa using congrFun (hherm.mulVec_eigenvectorBasis i) j
  have hquad_eig : z.ofLp ⬝ᵥ (Q *ᵥ z.ofLp) =
      ∑ i : Fin k, hherm.eigenvalues i * (b.repr z i) ^ 2 := by
    have h1 : z.ofLp ⬝ᵥ (Q *ᵥ z.ofLp) = ⟪z, Q.toEuclideanLin z⟫_ℝ := by
      rw [PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial, dotProduct, mulVec]
      refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [h1]
    have hQz : Q.toEuclideanLin z =
        ∑ i : Fin k, (hherm.eigenvalues i * b.repr z i) • b i := by
      conv_lhs => rw [← b.sum_repr z]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, hQbi i, smul_smul, mul_comm]
    nth_rw 1 [← b.sum_repr z]
    rw [hQz, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
        b.orthonormal.norm_eq_one i]
      ring
    · intro j _ hji
      rw [real_inner_smul_left, real_inner_smul_right, b.orthonormal.inner_eq_zero hji.symm,
        mul_zero, mul_zero]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  have heig_ge_sv : ∀ i : Fin k, Q.singularValue (k - 1) ≤ hherm.eigenvalues i := by
    intro i
    have hmin_le : Q.singularValue (k - 1) * ‖b i‖ ≤ ‖Q.toEuclideanLin (b i)‖ :=
      Matrix.singularValue_min_mul_norm_le_norm_apply hk Q (b i)
    have hbi_norm : ‖b i‖ = 1 := b.orthonormal.norm_eq_one i
    rw [hbi_norm, mul_one, hQbi i, norm_smul, hbi_norm, mul_one,
      Real.norm_of_nonneg (hQ_pos i).le] at hmin_le
    exact hmin_le
  have hnorm_sq : ‖z‖ ^ 2 = ∑ i : Fin k, (b.repr z i) ^ 2 := by
    rw [← b.repr.norm_map z, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  rw [hquad_eig, hnorm_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact mul_le_mul_of_nonneg_right (heig_ge_sv i) (sq_nonneg _)

end LossesAndStability

end Papers.arxiv_2308_13835
