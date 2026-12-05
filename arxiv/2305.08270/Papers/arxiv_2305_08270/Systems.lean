module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hannes Gernandt, Friedrich Philipp, Till Preuster, Manuel Schaller, "On the equivalence of
geometric and descriptor representations of linear port-Hamiltonian systems", arXiv:2305.08270
(v1), https://arxiv.org/abs/2305.08270. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.LinearAlgebra.Submodule.AdjointRelation
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Matrix.Order

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Geometric and Descriptor Representations of Linear Port-Hamiltonian Systems

This module formalizes Section 3 of Gernandt, Philipp, Preuster, and
Schaller (`arXiv:2305.08270v1`), introducing stationary finite-dimensional geometric
port-Hamiltonian systems via Dirac, Lagrange, and maximal resistive linear relations and
port-Hamiltonian differential-algebraic descriptor systems, together with their trajectories on
$[0, \infty)$ and power-balance laws.

## Main declarations

* `Papers.arxiv_2305_08270.fromBlocksFin`, `Papers.arxiv_2305_08270.fromBlocksFin_def`,
  `Papers.arxiv_2305_08270.conjTranspose_fromBlocksFin`,
  `Papers.arxiv_2305_08270.fromBlocksFin_mul_fromBlocksFin`,
  `Papers.arxiv_2305_08270.fromBlocksFin_one`, `Papers.arxiv_2305_08270.fromBlocksFin_zero`,
  `Papers.arxiv_2305_08270.fromBlocksFin_neg`: reindexed $2 \times 2$ block matrices.
* `Papers.arxiv_2305_08270.euclidAppend₂`, `Papers.arxiv_2305_08270.euclidAppend₂_def`,
  `Papers.arxiv_2305_08270.euclidAppend₃`, `Papers.arxiv_2305_08270.euclidAppend₃_def`,
  `Papers.arxiv_2305_08270.euclidFirstBlock`,
  `Papers.arxiv_2305_08270.euclidFirstBlock_def`,
  `Papers.arxiv_2305_08270.euclidSecondBlock`,
  `Papers.arxiv_2305_08270.euclidSecondBlock_def`: Euclidean block concatenation and projections
  with `@[simp]` algebraic, inner-product, `Matrix.toEuclideanLin`, `ContinuousOn`, `ContDiffOn`,
  and `derivWithin` preservation lemmas on `Set.Ici (0 : ℝ)`.
* `Papers.arxiv_2305_08270.GeometricPHSystem`,
  `Papers.arxiv_2305_08270.GeometricPHSystem.IsSolutionWith`,
  `Papers.arxiv_2305_08270.GeometricPHSystem.IsSolution`,
  `Papers.arxiv_2305_08270.GeometricPHSystem.IsSolutionWith.power_balance_eq`,
  `Papers.arxiv_2305_08270.GeometricPHSystem.IsSolutionWith.power_balance_le`,
  `Papers.arxiv_2305_08270.GeometricPHSystem.IsSolution.exists_power_balance`: geometric
  port-Hamiltonian systems and their power-balance laws.
* `Papers.arxiv_2305_08270.dissipationBlock`,
  `Papers.arxiv_2305_08270.dissipationBlock_def`,
  `Papers.arxiv_2305_08270.PHDescriptorSystem`,
  `Papers.arxiv_2305_08270.PHDescriptorSystem.rawW`,
  `Papers.arxiv_2305_08270.PHDescriptorSystem.dissipationW`,
  `Papers.arxiv_2305_08270.PHDescriptorSystem.hamiltonian`,
  `Papers.arxiv_2305_08270.PHDescriptorSystem.halfHamiltonian`,
  `Papers.arxiv_2305_08270.PHDescriptorSystem.IsSolution`,
  `Papers.arxiv_2305_08270.PHDescriptorSystem.contDiffOn_mul_E_iff_pinv_mul_E`,
  `Papers.arxiv_2305_08270.PHDescriptorSystem.norm_sq_sqrt_dissipationW`,
  `Papers.arxiv_2305_08270.PHDescriptorSystem.IsSolution.contDiffOn_hamiltonian`,
  `Papers.arxiv_2305_08270.PHDescriptorSystem.IsSolution.contDiffOn_halfHamiltonian`,
  `Papers.arxiv_2305_08270.PHDescriptorSystem.IsSolution.derivWithin_halfHamiltonian`,
  `Papers.arxiv_2305_08270.PHDescriptorSystem.IsSolution.derivWithin_hamiltonian`: descriptor
  systems, Moore–Penrose regularity equivalence, and `CFC.sqrt` Hamiltonian power balance.
* `Papers.arxiv_2305_08270.exists_unscaled_hamiltonian_power_balance_counterexample`,
  `Papers.arxiv_2305_08270.dampedOscillatorGeometric`,
  `Papers.arxiv_2305_08270.dampedOscillatorDescriptor`: normalization discrepancy witness and
  concrete non-degenerate $2 \times 2$ harmonic oscillator instantiations.

## Source correspondence

* `arXiv:2305.08270v1`, Section 3:
  - `\label{subsec:geom}`,
    `\label{eq:implicit_PBE}`: `Papers.arxiv_2305_08270.GeometricPHSystem`,
    `Papers.arxiv_2305_08270.GeometricPHSystem.IsSolutionWith`,
    `Papers.arxiv_2305_08270.GeometricPHSystem.IsSolution`,
    `Papers.arxiv_2305_08270.GeometricPHSystem.IsSolutionWith.power_balance_eq`,
    `Papers.arxiv_2305_08270.GeometricPHSystem.IsSolutionWith.power_balance_le`,
    `Papers.arxiv_2305_08270.GeometricPHSystem.IsSolution.exists_power_balance`.
  - `\label{subsec:dae}`, `\label{eq:energybalance}`:
    `Papers.arxiv_2305_08270.dissipationBlock`,
    `Papers.arxiv_2305_08270.PHDescriptorSystem`,
    `Papers.arxiv_2305_08270.PHDescriptorSystem.rawW`,
    `Papers.arxiv_2305_08270.PHDescriptorSystem.dissipationW`,
    `Papers.arxiv_2305_08270.PHDescriptorSystem.hamiltonian`,
    `Papers.arxiv_2305_08270.PHDescriptorSystem.halfHamiltonian`,
    `Papers.arxiv_2305_08270.PHDescriptorSystem.IsSolution`,
    `Papers.arxiv_2305_08270.PHDescriptorSystem.isSolution_iff_block`,
    `Papers.arxiv_2305_08270.PHDescriptorSystem.contDiffOn_mul_E_iff_pinv_mul_E`,
    `Papers.arxiv_2305_08270.PHDescriptorSystem.norm_sq_sqrt_dissipationW`,
    `Papers.arxiv_2305_08270.PHDescriptorSystem.IsSolution.contDiffOn_hamiltonian`,
    `Papers.arxiv_2305_08270.PHDescriptorSystem.IsSolution.contDiffOn_halfHamiltonian`,
    `Papers.arxiv_2305_08270.PHDescriptorSystem.IsSolution.derivWithin_halfHamiltonian`,
    `Papers.arxiv_2305_08270.PHDescriptorSystem.IsSolution.derivWithin_hamiltonian`.

## Formalization notes

* Normalization factor $\frac{1}{2}$ between `\label{d:mehrmann}` and `\label{lem:hamiltonian}`:
  `\label{d:mehrmann}` defines $H(z) = z^* Q^* E z$ without $\frac{1}{2}$ (and
  `\label{lem:hamiltonian}` writes $H \circ z \in C^1([0, \infty); \mathbb{K}^n)$ for scalar
  $H \circ z$), whereas the proof of `\label{lem:hamiltonian}` uses $\frac{1}{2} z^* Q^* E z$ to
  obtain factor $1$ in `\label{eq:energybalance}`. Both factor-$1$ (`halfHamiltonian`) and
  factor-$2$ (`hamiltonian`) laws are proved here, together with
  `Papers.arxiv_2305_08270.exists_unscaled_hamiltonian_power_balance_counterexample`.
-/

public section

namespace Papers.arxiv_2305_08270

open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder

section BlockFin

variable {n₁ m₁ n₂ m₂ : ℕ} {R : Type*}

/-- Reindexed `2 × 2` block matrix on `Fin (n₁ + m₁) × Fin (n₂ + m₂)` via `finSumFinEquiv.symm`. -/
def fromBlocksFin (A : Matrix (Fin n₁) (Fin n₂) R) (B : Matrix (Fin n₁) (Fin m₂) R)
    (C : Matrix (Fin m₁) (Fin n₂) R) (D : Matrix (Fin m₁) (Fin m₂) R) :
    Matrix (Fin (n₁ + m₁)) (Fin (n₂ + m₂)) R :=
  (Matrix.fromBlocks A B C D).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

/-- Definitional unfolding of `Papers.arxiv_2305_08270.fromBlocksFin`. -/
theorem fromBlocksFin_def (A : Matrix (Fin n₁) (Fin n₂) R) (B : Matrix (Fin n₁) (Fin m₂) R)
    (C : Matrix (Fin m₁) (Fin n₂) R) (D : Matrix (Fin m₁) (Fin m₂) R) :
    fromBlocksFin A B C D =
      (Matrix.fromBlocks A B C D).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by rfl

@[simp] theorem fromBlocksFin_apply_castAdd_castAdd (A : Matrix (Fin n₁) (Fin n₂) R)
    (B : Matrix (Fin n₁) (Fin m₂) R) (C : Matrix (Fin m₁) (Fin n₂) R)
    (D : Matrix (Fin m₁) (Fin m₂) R) (i : Fin n₁) (j : Fin n₂) :
    fromBlocksFin A B C D (Fin.castAdd m₁ i) (Fin.castAdd m₂ j) = A i j := by
  simp [fromBlocksFin]

@[simp] theorem fromBlocksFin_apply_castAdd_natAdd (A : Matrix (Fin n₁) (Fin n₂) R)
    (B : Matrix (Fin n₁) (Fin m₂) R) (C : Matrix (Fin m₁) (Fin n₂) R)
    (D : Matrix (Fin m₁) (Fin m₂) R) (i : Fin n₁) (j : Fin m₂) :
    fromBlocksFin A B C D (Fin.castAdd m₁ i) (Fin.natAdd n₂ j) = B i j := by
  simp [fromBlocksFin]

@[simp] theorem fromBlocksFin_apply_natAdd_castAdd (A : Matrix (Fin n₁) (Fin n₂) R)
    (B : Matrix (Fin n₁) (Fin m₂) R) (C : Matrix (Fin m₁) (Fin n₂) R)
    (D : Matrix (Fin m₁) (Fin m₂) R) (i : Fin m₁) (j : Fin n₂) :
    fromBlocksFin A B C D (Fin.natAdd n₁ i) (Fin.castAdd m₂ j) = C i j := by
  simp [fromBlocksFin]

@[simp] theorem fromBlocksFin_apply_natAdd_natAdd (A : Matrix (Fin n₁) (Fin n₂) R)
    (B : Matrix (Fin n₁) (Fin m₂) R) (C : Matrix (Fin m₁) (Fin n₂) R)
    (D : Matrix (Fin m₁) (Fin m₂) R) (i : Fin m₁) (j : Fin m₂) :
    fromBlocksFin A B C D (Fin.natAdd n₁ i) (Fin.natAdd n₂ j) = D i j := by
  simp [fromBlocksFin]

/-- Conjugate transpose of a `Fin`-indexed `2 × 2` block matrix. -/
@[simp] theorem conjTranspose_fromBlocksFin [Star R] (A : Matrix (Fin n₁) (Fin n₂) R)
    (B : Matrix (Fin n₁) (Fin m₂) R) (C : Matrix (Fin m₁) (Fin n₂) R)
    (D : Matrix (Fin m₁) (Fin m₂) R) :
    (fromBlocksFin A B C D)ᴴ = fromBlocksFin Aᴴ Cᴴ Bᴴ Dᴴ := by
  rw [fromBlocksFin, Matrix.conjTranspose_submatrix, Matrix.fromBlocks_conjTranspose,
    fromBlocksFin]

/-- Block multiplication law for `fromBlocksFin`. -/
@[simp] theorem fromBlocksFin_mul_fromBlocksFin {n₃ m₃ : ℕ} [Semiring R]
    (A₁ : Matrix (Fin n₁) (Fin n₂) R) (B₁ : Matrix (Fin n₁) (Fin m₂) R)
    (C₁ : Matrix (Fin m₁) (Fin n₂) R) (D₁ : Matrix (Fin m₁) (Fin m₂) R)
    (A₂ : Matrix (Fin n₂) (Fin n₃) R) (B₂ : Matrix (Fin n₂) (Fin m₃) R)
    (C₂ : Matrix (Fin m₂) (Fin n₃) R) (D₂ : Matrix (Fin m₂) (Fin m₃) R) :
    fromBlocksFin A₁ B₁ C₁ D₁ * fromBlocksFin A₂ B₂ C₂ D₂ =
      fromBlocksFin (A₁ * A₂ + B₁ * C₂) (A₁ * B₂ + B₁ * D₂)
        (C₁ * A₂ + D₁ * C₂) (C₁ * B₂ + D₁ * D₂) := by
  rw [fromBlocksFin, fromBlocksFin, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply,
    fromBlocksFin]

/-- Diagonal identity blocks assemble to `1` under `fromBlocksFin`. -/
@[simp] theorem fromBlocksFin_one {n m : ℕ} [Zero R] [One R] :
    fromBlocksFin (1 : Matrix (Fin n) (Fin n) R) 0 0 (1 : Matrix (Fin m) (Fin m) R) = 1 := by
  rw [fromBlocksFin, Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]

/-- Four zero blocks assemble to `0` under `fromBlocksFin`. -/
@[simp] theorem fromBlocksFin_zero [Zero R] :
    fromBlocksFin (0 : Matrix (Fin n₁) (Fin n₂) R) (0 : Matrix (Fin n₁) (Fin m₂) R)
      (0 : Matrix (Fin m₁) (Fin n₂) R) (0 : Matrix (Fin m₁) (Fin m₂) R) = 0 := by
  rw [fromBlocksFin, Matrix.fromBlocks_zero]; rfl

/-- Negation distributes into the four blocks of `fromBlocksFin`. -/
theorem fromBlocksFin_neg [Neg R] (A : Matrix (Fin n₁) (Fin n₂) R)
    (B : Matrix (Fin n₁) (Fin m₂) R) (C : Matrix (Fin m₁) (Fin n₂) R)
    (D : Matrix (Fin m₁) (Fin m₂) R) :
    -fromBlocksFin A B C D = fromBlocksFin (-A) (-B) (-C) (-D) := by
  ext i j
  change -Matrix.fromBlocks A B C D (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) =
    Matrix.fromBlocks (-A) (-B) (-C) (-D) (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> rfl

end BlockFin

section BlockVectorDefs

variable {𝕜 : Type*} {n₁ n₂ n r m k : ℕ}

/-- Concatenates `v₁ ∈ 𝕜^{n₁}` and `v₂ ∈ 𝕜^{n₂}` into `EuclideanSpace 𝕜 (Fin (n₁ + n₂))`. -/
def euclidAppend₂ (v₁ : EuclideanSpace 𝕜 (Fin n₁)) (v₂ : EuclideanSpace 𝕜 (Fin n₂)) :
    EuclideanSpace 𝕜 (Fin (n₁ + n₂)) := WithLp.toLp 2 (Fin.addCases v₁.ofLp v₂.ofLp)
/-- Definitional unfolding of `Papers.arxiv_2305_08270.euclidAppend₂`. -/
theorem euclidAppend₂_def (v₁ : EuclideanSpace 𝕜 (Fin n₁)) (v₂ : EuclideanSpace 𝕜 (Fin n₂)) :
    euclidAppend₂ v₁ v₂ = WithLp.toLp 2 (Fin.addCases v₁.ofLp v₂.ofLp) := by rfl

/-- Concatenates three Euclidean vectors into `EuclideanSpace 𝕜 (Fin (n + r + m))`. -/
def euclidAppend₃ (v₁ : EuclideanSpace 𝕜 (Fin n)) (v₂ : EuclideanSpace 𝕜 (Fin r))
    (v₃ : EuclideanSpace 𝕜 (Fin m)) : EuclideanSpace 𝕜 (Fin (n + r + m)) :=
  euclidAppend₂ (euclidAppend₂ v₁ v₂) v₃
/-- Definitional unfolding of `Papers.arxiv_2305_08270.euclidAppend₃`. -/
theorem euclidAppend₃_def (v₁ : EuclideanSpace 𝕜 (Fin n)) (v₂ : EuclideanSpace 𝕜 (Fin r))
    (v₃ : EuclideanSpace 𝕜 (Fin m)) :
    euclidAppend₃ v₁ v₂ v₃ = euclidAppend₂ (euclidAppend₂ v₁ v₂) v₃ := by rfl

/-- Projects `z ∈ 𝕜^{n + k}` onto its first `n` coordinates. -/
def euclidFirstBlock (z : EuclideanSpace 𝕜 (Fin (n + k))) : EuclideanSpace 𝕜 (Fin n) :=
  WithLp.toLp 2 (fun i ↦ z.ofLp (Fin.castAdd k i))
/-- Definitional unfolding of `Papers.arxiv_2305_08270.euclidFirstBlock`. -/
theorem euclidFirstBlock_def (z : EuclideanSpace 𝕜 (Fin (n + k))) :
    euclidFirstBlock z = WithLp.toLp 2 (fun i ↦ z.ofLp (Fin.castAdd k i)) := by rfl

/-- Projects `z ∈ 𝕜^{n + k}` onto its last `k` coordinates. -/
def euclidSecondBlock (z : EuclideanSpace 𝕜 (Fin (n + k))) : EuclideanSpace 𝕜 (Fin k) :=
  WithLp.toLp 2 (fun i ↦ z.ofLp (Fin.natAdd n i))
/-- Definitional unfolding of `Papers.arxiv_2305_08270.euclidSecondBlock`. -/
theorem euclidSecondBlock_def (z : EuclideanSpace 𝕜 (Fin (n + k))) :
    euclidSecondBlock z = WithLp.toLp 2 (fun i ↦ z.ofLp (Fin.natAdd n i)) := by rfl

@[simp] theorem ofLp_euclidAppend₂_castAdd (v₁ : EuclideanSpace 𝕜 (Fin n₁))
    (v₂ : EuclideanSpace 𝕜 (Fin n₂)) (i : Fin n₁) :
    (euclidAppend₂ v₁ v₂).ofLp (Fin.castAdd n₂ i) = v₁.ofLp i := by simp [euclidAppend₂]
@[simp] theorem ofLp_euclidAppend₂_natAdd (v₁ : EuclideanSpace 𝕜 (Fin n₁))
    (v₂ : EuclideanSpace 𝕜 (Fin n₂)) (j : Fin n₂) :
    (euclidAppend₂ v₁ v₂).ofLp (Fin.natAdd n₁ j) = v₂.ofLp j := by simp [euclidAppend₂]
@[simp] theorem ofLp_euclidFirstBlock (z : EuclideanSpace 𝕜 (Fin (n + k))) (i : Fin n) :
    (euclidFirstBlock z).ofLp i = z.ofLp (Fin.castAdd k i) := by rfl
@[simp] theorem ofLp_euclidSecondBlock (z : EuclideanSpace 𝕜 (Fin (n + k))) (j : Fin k) :
    (euclidSecondBlock z).ofLp j = z.ofLp (Fin.natAdd n j) := by rfl
@[simp] theorem euclidFirstBlock_euclidAppend₂ (v₁ : EuclideanSpace 𝕜 (Fin n₁))
    (v₂ : EuclideanSpace 𝕜 (Fin n₂)) : euclidFirstBlock (euclidAppend₂ v₁ v₂) = v₁ := by ext i; simp
@[simp] theorem euclidSecondBlock_euclidAppend₂ (v₁ : EuclideanSpace 𝕜 (Fin n₁))
    (v₂ : EuclideanSpace 𝕜 (Fin n₂)) : euclidSecondBlock (euclidAppend₂ v₁ v₂) = v₂ := by
  ext j; simp
@[simp] theorem euclidAppend₂_blocks (z : EuclideanSpace 𝕜 (Fin (n₁ + n₂))) :
    euclidAppend₂ (euclidFirstBlock z) (euclidSecondBlock z) = z := by
  ext i; refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;> simp
@[simp] theorem euclidAppend₂_inj {u₁ v₁ : EuclideanSpace 𝕜 (Fin n₁)}
    {u₂ v₂ : EuclideanSpace 𝕜 (Fin n₂)} :
    euclidAppend₂ u₁ u₂ = euclidAppend₂ v₁ v₂ ↔ u₁ = v₁ ∧ u₂ = v₂ :=
  ⟨fun h ↦ ⟨by simpa using congrArg euclidFirstBlock h,
      by simpa using congrArg euclidSecondBlock h⟩, fun ⟨h₁, h₂⟩ ↦ by rw [h₁, h₂]⟩
@[simp] theorem euclidAppend₃_inj {u₁ v₁ : EuclideanSpace 𝕜 (Fin n)}
    {u₂ v₂ : EuclideanSpace 𝕜 (Fin r)} {u₃ v₃ : EuclideanSpace 𝕜 (Fin m)} :
    euclidAppend₃ u₁ u₂ u₃ = euclidAppend₃ v₁ v₂ v₃ ↔ u₁ = v₁ ∧ u₂ = v₂ ∧ u₃ = v₃ := by
  rw [euclidAppend₃_def, euclidAppend₃_def, euclidAppend₂_inj, euclidAppend₂_inj, and_assoc]
@[simp] theorem euclidAppend₂_smul {S : Type*} [SMul S 𝕜] (c : S)
    (v₁ : EuclideanSpace 𝕜 (Fin n₁)) (v₂ : EuclideanSpace 𝕜 (Fin n₂)) :
    euclidAppend₂ (c • v₁) (c • v₂) = c • euclidAppend₂ v₁ v₂ := by
  ext i; refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;> simp
@[simp] theorem euclidFirstBlock_smul {S : Type*} [SMul S 𝕜] (c : S)
    (z : EuclideanSpace 𝕜 (Fin (n + k))) :
    euclidFirstBlock (c • z) = c • euclidFirstBlock z := by ext i; simp
@[simp] theorem euclidSecondBlock_smul {S : Type*} [SMul S 𝕜] (c : S)
    (z : EuclideanSpace 𝕜 (Fin (n + k))) :
    euclidSecondBlock (c • z) = c • euclidSecondBlock z := by ext j; simp

end BlockVectorDefs

section BlockVectorsRCLike

variable {𝕜 : Type*} [RCLike 𝕜]

@[simp] theorem euclidAppend₂_zero {n₁ n₂ : ℕ} :
    euclidAppend₂ (0 : EuclideanSpace 𝕜 (Fin n₁)) (0 : EuclideanSpace 𝕜 (Fin n₂)) = 0 := by
  ext i; refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;> simp
@[simp] theorem euclidAppend₂_add {n₁ n₂ : ℕ} (u₁ v₁ : EuclideanSpace 𝕜 (Fin n₁))
    (u₂ v₂ : EuclideanSpace 𝕜 (Fin n₂)) :
    euclidAppend₂ (u₁ + v₁) (u₂ + v₂) = euclidAppend₂ u₁ u₂ + euclidAppend₂ v₁ v₂ := by
  ext i; refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;> simp
@[simp] theorem euclidFirstBlock_add {n k : ℕ} (x y : EuclideanSpace 𝕜 (Fin (n + k))) :
    euclidFirstBlock (x + y) = euclidFirstBlock x + euclidFirstBlock y := by ext i; simp
@[simp] theorem euclidSecondBlock_add {n k : ℕ} (x y : EuclideanSpace 𝕜 (Fin (n + k))) :
    euclidSecondBlock (x + y) = euclidSecondBlock x + euclidSecondBlock y := by ext j; simp
@[simp] theorem euclidAppend₂_neg {n₁ n₂ : ℕ} (v₁ : EuclideanSpace 𝕜 (Fin n₁))
    (v₂ : EuclideanSpace 𝕜 (Fin n₂)) :
    euclidAppend₂ (-v₁) (-v₂) = -euclidAppend₂ v₁ v₂ := by
  ext i; refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;> simp

private lemma inner_eq_star_dotProduct {k : ℕ} (x y : EuclideanSpace 𝕜 (Fin k)) :
    ⟪x, y⟫_𝕜 = star x.ofLp ⬝ᵥ y.ofLp := by simp [PiLp.inner_apply, dotProduct, mul_comm]
private lemma inner_toEuclideanLin_left {k₁ k₂ : ℕ} (A : Matrix (Fin k₂) (Fin k₁) 𝕜)
    (x : EuclideanSpace 𝕜 (Fin k₁)) (y : EuclideanSpace 𝕜 (Fin k₂)) :
    ⟪Matrix.toEuclideanLin A x, y⟫_𝕜 = ⟪x, Matrix.toEuclideanLin Aᴴ y⟫_𝕜 := by
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
private lemma inner_toEuclideanLin_right {k₁ k₂ : ℕ} (A : Matrix (Fin k₁) (Fin k₂) 𝕜)
    (x : EuclideanSpace 𝕜 (Fin k₁)) (y : EuclideanSpace 𝕜 (Fin k₂)) :
    ⟪x, Matrix.toEuclideanLin A y⟫_𝕜 = ⟪Matrix.toEuclideanLin Aᴴ x, y⟫_𝕜 := by
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

@[simp] theorem inner_euclidAppend₂ {n₁ n₂ : ℕ} (u₁ v₁ : EuclideanSpace 𝕜 (Fin n₁))
    (u₂ v₂ : EuclideanSpace 𝕜 (Fin n₂)) :
    ⟪euclidAppend₂ u₁ u₂, euclidAppend₂ v₁ v₂⟫_𝕜 = ⟪u₁, v₁⟫_𝕜 + ⟪u₂, v₂⟫_𝕜 := by
  simp [PiLp.inner_apply, Fin.sum_univ_add]
@[simp] theorem inner_euclidAppend₃ {n r m : ℕ} (u₁ v₁ : EuclideanSpace 𝕜 (Fin n))
    (u₂ v₂ : EuclideanSpace 𝕜 (Fin r)) (u₃ v₃ : EuclideanSpace 𝕜 (Fin m)) :
    ⟪euclidAppend₃ u₁ u₂ u₃, euclidAppend₃ v₁ v₂ v₃⟫_𝕜 =
      ⟪u₁, v₁⟫_𝕜 + ⟪u₂, v₂⟫_𝕜 + ⟪u₃, v₃⟫_𝕜 := by
  rw [euclidAppend₃_def, euclidAppend₃_def, inner_euclidAppend₂, inner_euclidAppend₂]
@[simp] theorem norm_sq_euclidAppend₂ {n₁ n₂ : ℕ} (v₁ : EuclideanSpace 𝕜 (Fin n₁))
    (v₂ : EuclideanSpace 𝕜 (Fin n₂)) :
    ‖euclidAppend₂ v₁ v₂‖ ^ 2 = ‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 := by
  have h := congrArg RCLike.re (inner_euclidAppend₂ v₁ v₁ v₂ v₂)
  simpa only [inner_self_eq_norm_sq_to_K, map_add, RCLike.re_ofReal_pow] using h

/-- Action of `Matrix.toEuclideanLin (fromBlocksFin A B C D)` on a two-block vector. -/
@[simp] theorem toEuclideanLin_fromBlocksFin_euclidAppend₂ {n₁ m₁ n₂ m₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin n₂) 𝕜) (B : Matrix (Fin n₁) (Fin m₂) 𝕜)
    (C : Matrix (Fin m₁) (Fin n₂) 𝕜) (D : Matrix (Fin m₁) (Fin m₂) 𝕜)
    (v₁ : EuclideanSpace 𝕜 (Fin n₂)) (v₂ : EuclideanSpace 𝕜 (Fin m₂)) :
    Matrix.toEuclideanLin (fromBlocksFin A B C D) (euclidAppend₂ v₁ v₂) =
      euclidAppend₂ (Matrix.toEuclideanLin A v₁ + Matrix.toEuclideanLin B v₂)
        (Matrix.toEuclideanLin C v₁ + Matrix.toEuclideanLin D v₂) := by
  ext k; refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k <;>
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_add]

private noncomputable def toRealCLM {n₁ n₂ : ℕ}
    (L : EuclideanSpace 𝕜 (Fin n₁) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n₂)) :
    EuclideanSpace 𝕜 (Fin n₁) →L[ℝ] EuclideanSpace 𝕜 (Fin n₂) :=
  L.toContinuousLinearMap.restrictScalars ℝ

@[simp] private lemma toRealCLM_apply {n₁ n₂ : ℕ}
    (L : EuclideanSpace 𝕜 (Fin n₁) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n₂))
    (v : EuclideanSpace 𝕜 (Fin n₁)) : toRealCLM L v = L v := by simp [toRealCLM]

variable (𝕜) in
private def euclidFirstBlockLM (n k : ℕ) :
    EuclideanSpace 𝕜 (Fin (n + k)) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n) :=
  { toFun := euclidFirstBlock, map_add' := euclidFirstBlock_add,
    map_smul' := euclidFirstBlock_smul }

variable (𝕜) in
private def euclidSecondBlockLM (n k : ℕ) :
    EuclideanSpace 𝕜 (Fin (n + k)) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin k) :=
  { toFun := euclidSecondBlock, map_add' := euclidSecondBlock_add,
    map_smul' := euclidSecondBlock_smul }

variable (𝕜) in
private def euclidInlLM (n₁ n₂ : ℕ) :
    EuclideanSpace 𝕜 (Fin n₁) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin (n₁ + n₂)) where
  toFun v₁ := euclidAppend₂ v₁ 0
  map_add' u₁ v₁ := by rw [← euclidAppend₂_add, add_zero]
  map_smul' c v₁ := by rw [← euclidAppend₂_smul, smul_zero]; rfl

variable (𝕜) in
private def euclidInrLM (n₁ n₂ : ℕ) :
    EuclideanSpace 𝕜 (Fin n₂) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin (n₁ + n₂)) where
  toFun v₂ := euclidAppend₂ 0 v₂
  map_add' u₂ v₂ := by rw [← euclidAppend₂_add, add_zero]
  map_smul' c v₂ := by rw [← euclidAppend₂_smul, smul_zero]; rfl

private lemma euclidAppend₂_eq_inl_add_inr {n₁ n₂ : ℕ}
    (v₁ : EuclideanSpace 𝕜 (Fin n₁)) (v₂ : EuclideanSpace 𝕜 (Fin n₂)) :
    euclidAppend₂ v₁ v₂ = euclidInlLM 𝕜 n₁ n₂ v₁ + euclidInrLM 𝕜 n₁ n₂ v₂ := by
  change euclidAppend₂ v₁ v₂ = euclidAppend₂ v₁ 0 + euclidAppend₂ 0 v₂
  rw [← euclidAppend₂_add, add_zero, zero_add]

private lemma continuousOn_of_linearMap {n₁ n₂ : ℕ}
    (L : EuclideanSpace 𝕜 (Fin n₁) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n₂))
    {f : ℝ → EuclideanSpace 𝕜 (Fin n₁)} (hf : ContinuousOn f (Set.Ici 0)) :
    ContinuousOn (fun t ↦ L (f t)) (Set.Ici 0) := by
  have heq : (fun t ↦ L (f t)) = ⇑(toRealCLM L) ∘ f := funext fun t ↦ (toRealCLM_apply L (f t)).symm
  rw [heq]; exact (toRealCLM L).continuous.comp_continuousOn hf

private lemma contDiffOn_of_linearMap {n₁ n₂ : ℕ} {k : WithTop ℕ∞}
    (L : EuclideanSpace 𝕜 (Fin n₁) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n₂))
    {f : ℝ → EuclideanSpace 𝕜 (Fin n₁)} (hf : ContDiffOn ℝ k f (Set.Ici 0)) :
    ContDiffOn ℝ k (fun t ↦ L (f t)) (Set.Ici 0) := by
  have heq : (fun t ↦ L (f t)) = ⇑(toRealCLM L) ∘ f := funext fun t ↦ (toRealCLM_apply L (f t)).symm
  rw [heq]; exact (toRealCLM L).contDiff.comp_contDiffOn hf

private lemma hasDerivWithinAt_of_linearMap {n₁ n₂ : ℕ}
    (L : EuclideanSpace 𝕜 (Fin n₁) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n₂))
    {f : ℝ → EuclideanSpace 𝕜 (Fin n₁)} {f' : EuclideanSpace 𝕜 (Fin n₁)}
    {t : ℝ} (hf : HasDerivWithinAt f f' (Set.Ici 0) t) :
    HasDerivWithinAt (fun s ↦ L (f s)) (L f') (Set.Ici 0) t := by
  have heq : (fun s ↦ L (f s)) = ⇑(toRealCLM L) ∘ f := funext fun s ↦ (toRealCLM_apply L (f s)).symm
  rw [heq, ← toRealCLM_apply L f']; exact (toRealCLM L).hasFDerivAt.comp_hasDerivWithinAt t hf

/-- Continuity of `Matrix.toEuclideanLin M` along a curve on `Set.Ici (0 : ℝ)`. -/
theorem continuousOn_toEuclideanLin {n₁ n₂ : ℕ} (M : Matrix (Fin n₁) (Fin n₂) 𝕜)
    {f : ℝ → EuclideanSpace 𝕜 (Fin n₂)} (hf : ContinuousOn f (Set.Ici 0)) :
    ContinuousOn (fun t ↦ Matrix.toEuclideanLin M (f t)) (Set.Ici 0) :=
  continuousOn_of_linearMap (Matrix.toEuclideanLin M) hf
/-- Continuity of `Papers.arxiv_2305_08270.euclidFirstBlock` along a curve on
`Set.Ici (0 : ℝ)`. -/
theorem continuousOn_euclidFirstBlock {n k : ℕ} {f : ℝ → EuclideanSpace 𝕜 (Fin (n + k))}
    (hf : ContinuousOn f (Set.Ici 0)) :
    ContinuousOn (fun t ↦ euclidFirstBlock (f t)) (Set.Ici 0) :=
  continuousOn_of_linearMap (euclidFirstBlockLM 𝕜 n k) hf
/-- Continuity of `Papers.arxiv_2305_08270.euclidSecondBlock` along a curve on
`Set.Ici (0 : ℝ)`. -/
theorem continuousOn_euclidSecondBlock {n k : ℕ} {f : ℝ → EuclideanSpace 𝕜 (Fin (n + k))}
    (hf : ContinuousOn f (Set.Ici 0)) :
    ContinuousOn (fun t ↦ euclidSecondBlock (f t)) (Set.Ici 0) :=
  continuousOn_of_linearMap (euclidSecondBlockLM 𝕜 n k) hf
/-- Continuity of `Papers.arxiv_2305_08270.euclidAppend₂` along curves on `Set.Ici (0 : ℝ)`. -/
theorem continuousOn_euclidAppend₂ {n₁ n₂ : ℕ} {f₁ : ℝ → EuclideanSpace 𝕜 (Fin n₁)}
    {f₂ : ℝ → EuclideanSpace 𝕜 (Fin n₂)} (hf₁ : ContinuousOn f₁ (Set.Ici 0))
    (hf₂ : ContinuousOn f₂ (Set.Ici 0)) :
    ContinuousOn (fun t ↦ euclidAppend₂ (f₁ t) (f₂ t)) (Set.Ici 0) := by
  simp_rw [euclidAppend₂_eq_inl_add_inr]
  exact (continuousOn_of_linearMap (euclidInlLM 𝕜 n₁ n₂) hf₁).add
    (continuousOn_of_linearMap (euclidInrLM 𝕜 n₁ n₂) hf₂)
@[simp] theorem continuousOn_euclidAppend₂_iff {n₁ n₂ : ℕ} {f₁ : ℝ → EuclideanSpace 𝕜 (Fin n₁)}
    {f₂ : ℝ → EuclideanSpace 𝕜 (Fin n₂)} :
    ContinuousOn (fun t ↦ euclidAppend₂ (f₁ t) (f₂ t)) (Set.Ici 0) ↔
      ContinuousOn f₁ (Set.Ici 0) ∧ ContinuousOn f₂ (Set.Ici 0) :=
  ⟨fun h ↦ ⟨by simpa using continuousOn_euclidFirstBlock h,
      by simpa using continuousOn_euclidSecondBlock h⟩,
    fun ⟨h₁, h₂⟩ ↦ continuousOn_euclidAppend₂ h₁ h₂⟩

/-- `C^k` regularity of `Matrix.toEuclideanLin M` along a curve on `Set.Ici (0 : ℝ)`. -/
theorem contDiffOn_toEuclideanLin {n₁ n₂ : ℕ} {k : WithTop ℕ∞} (M : Matrix (Fin n₁) (Fin n₂) 𝕜)
    {f : ℝ → EuclideanSpace 𝕜 (Fin n₂)} (hf : ContDiffOn ℝ k f (Set.Ici 0)) :
    ContDiffOn ℝ k (fun t ↦ Matrix.toEuclideanLin M (f t)) (Set.Ici 0) :=
  contDiffOn_of_linearMap (Matrix.toEuclideanLin M) hf
/-- `C^k` regularity of `Papers.arxiv_2305_08270.euclidFirstBlock` along a curve on
`Set.Ici (0 : ℝ)`. -/
theorem contDiffOn_euclidFirstBlock {n m : ℕ} {k : WithTop ℕ∞}
    {f : ℝ → EuclideanSpace 𝕜 (Fin (n + m))} (hf : ContDiffOn ℝ k f (Set.Ici 0)) :
    ContDiffOn ℝ k (fun t ↦ euclidFirstBlock (f t)) (Set.Ici 0) :=
  contDiffOn_of_linearMap (euclidFirstBlockLM 𝕜 n m) hf
/-- `C^k` regularity of `Papers.arxiv_2305_08270.euclidSecondBlock` along a curve on
`Set.Ici (0 : ℝ)`. -/
theorem contDiffOn_euclidSecondBlock {n m : ℕ} {k : WithTop ℕ∞}
    {f : ℝ → EuclideanSpace 𝕜 (Fin (n + m))} (hf : ContDiffOn ℝ k f (Set.Ici 0)) :
    ContDiffOn ℝ k (fun t ↦ euclidSecondBlock (f t)) (Set.Ici 0) :=
  contDiffOn_of_linearMap (euclidSecondBlockLM 𝕜 n m) hf
/-- `C^k` regularity of `Papers.arxiv_2305_08270.euclidAppend₂` along curves on
`Set.Ici (0 : ℝ)`. -/
theorem contDiffOn_euclidAppend₂ {n₁ n₂ : ℕ} {k : WithTop ℕ∞}
    {f₁ : ℝ → EuclideanSpace 𝕜 (Fin n₁)} {f₂ : ℝ → EuclideanSpace 𝕜 (Fin n₂)}
    (hf₁ : ContDiffOn ℝ k f₁ (Set.Ici 0)) (hf₂ : ContDiffOn ℝ k f₂ (Set.Ici 0)) :
    ContDiffOn ℝ k (fun t ↦ euclidAppend₂ (f₁ t) (f₂ t)) (Set.Ici 0) := by
  simp_rw [euclidAppend₂_eq_inl_add_inr]
  exact (contDiffOn_of_linearMap (euclidInlLM 𝕜 n₁ n₂) hf₁).add
    (contDiffOn_of_linearMap (euclidInrLM 𝕜 n₁ n₂) hf₂)
@[simp] theorem contDiffOn_euclidAppend₂_iff {n₁ n₂ : ℕ} {k : WithTop ℕ∞}
    {f₁ : ℝ → EuclideanSpace 𝕜 (Fin n₁)} {f₂ : ℝ → EuclideanSpace 𝕜 (Fin n₂)} :
    ContDiffOn ℝ k (fun t ↦ euclidAppend₂ (f₁ t) (f₂ t)) (Set.Ici 0) ↔
      ContDiffOn ℝ k f₁ (Set.Ici 0) ∧ ContDiffOn ℝ k f₂ (Set.Ici 0) :=
  ⟨fun h ↦ ⟨by simpa using contDiffOn_euclidFirstBlock h,
      by simpa using contDiffOn_euclidSecondBlock h⟩,
    fun ⟨h₁, h₂⟩ ↦ contDiffOn_euclidAppend₂ h₁ h₂⟩

/-- Commutation of `derivWithin` on `Set.Ici (0 : ℝ)` with `Matrix.toEuclideanLin M`. -/
theorem derivWithin_toEuclideanLin {n₁ n₂ : ℕ} (M : Matrix (Fin n₁) (Fin n₂) 𝕜)
    {f : ℝ → EuclideanSpace 𝕜 (Fin n₂)} {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ))
    (hf : DifferentiableWithinAt ℝ f (Set.Ici 0) t) :
    derivWithin (fun s ↦ Matrix.toEuclideanLin M (f s)) (Set.Ici 0) t =
      Matrix.toEuclideanLin M (derivWithin f (Set.Ici 0) t) :=
  (hasDerivWithinAt_of_linearMap (Matrix.toEuclideanLin M) hf.hasDerivWithinAt).derivWithin
    (uniqueDiffOn_Ici 0 t ht)
/-- Commutation of `derivWithin` on `Set.Ici (0 : ℝ)` with
`Papers.arxiv_2305_08270.euclidFirstBlock`. -/
theorem derivWithin_euclidFirstBlock {n k : ℕ} {f : ℝ → EuclideanSpace 𝕜 (Fin (n + k))}
    {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) (hf : DifferentiableWithinAt ℝ f (Set.Ici 0) t) :
    derivWithin (fun s ↦ euclidFirstBlock (f s)) (Set.Ici 0) t =
      euclidFirstBlock (derivWithin f (Set.Ici 0) t) :=
  (hasDerivWithinAt_of_linearMap (euclidFirstBlockLM 𝕜 n k) hf.hasDerivWithinAt).derivWithin
    (uniqueDiffOn_Ici 0 t ht)
/-- Commutation of `derivWithin` on `Set.Ici (0 : ℝ)` with
`Papers.arxiv_2305_08270.euclidSecondBlock`. -/
theorem derivWithin_euclidSecondBlock {n k : ℕ} {f : ℝ → EuclideanSpace 𝕜 (Fin (n + k))}
    {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) (hf : DifferentiableWithinAt ℝ f (Set.Ici 0) t) :
    derivWithin (fun s ↦ euclidSecondBlock (f s)) (Set.Ici 0) t =
      euclidSecondBlock (derivWithin f (Set.Ici 0) t) :=
  (hasDerivWithinAt_of_linearMap (euclidSecondBlockLM 𝕜 n k) hf.hasDerivWithinAt).derivWithin
    (uniqueDiffOn_Ici 0 t ht)
/-- Commutation of `derivWithin` on `Set.Ici (0 : ℝ)` with
`Papers.arxiv_2305_08270.euclidAppend₂`. -/
theorem derivWithin_euclidAppend₂ {n₁ n₂ : ℕ} {f₁ : ℝ → EuclideanSpace 𝕜 (Fin n₁)}
    {f₂ : ℝ → EuclideanSpace 𝕜 (Fin n₂)} {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ))
    (hf₁ : DifferentiableWithinAt ℝ f₁ (Set.Ici 0) t)
    (hf₂ : DifferentiableWithinAt ℝ f₂ (Set.Ici 0) t) :
    derivWithin (fun s ↦ euclidAppend₂ (f₁ s) (f₂ s)) (Set.Ici 0) t =
      euclidAppend₂ (derivWithin f₁ (Set.Ici 0) t) (derivWithin f₂ (Set.Ici 0) t) := by
  have hd : HasDerivWithinAt (fun s ↦ euclidInlLM 𝕜 n₁ n₂ (f₁ s) + euclidInrLM 𝕜 n₁ n₂ (f₂ s))
      (euclidInlLM 𝕜 n₁ n₂ (derivWithin f₁ (Set.Ici 0) t) +
        euclidInrLM 𝕜 n₁ n₂ (derivWithin f₂ (Set.Ici 0) t)) (Set.Ici 0) t :=
    (hasDerivWithinAt_of_linearMap (euclidInlLM 𝕜 n₁ n₂) hf₁.hasDerivWithinAt).add
      (hasDerivWithinAt_of_linearMap (euclidInrLM 𝕜 n₁ n₂) hf₂.hasDerivWithinAt)
  simp_rw [← euclidAppend₂_eq_inl_add_inr] at hd; exact hd.derivWithin (uniqueDiffOn_Ici 0 t ht)

end BlockVectorsRCLike

/-! ### Subsection 3.1: Geometric port-Hamiltonian systems and power balance -/

/-- A stationary finite-dimensional geometric port-Hamiltonian system over `𝕜` (`ℝ` or `ℂ`)
with state dimension `n`, resistive dimension `r`, and external port dimension `m`. -/
@[ext]
structure GeometricPHSystem (𝕜 : Type*) [RCLike 𝕜] (n r m : ℕ) where
  /-- The Dirac interconnection subspace `𝒟 ⊆ 𝕜^{n + r + m} × 𝕜^{n + r + m}`. -/
  dirac : Submodule 𝕜
    (EuclideanSpace 𝕜 (Fin (n + r + m)) × EuclideanSpace 𝕜 (Fin (n + r + m)))
  /-- The Lagrange energy-storage subspace `ℒ ⊆ 𝕜^n × 𝕜^n`. -/
  lagrange : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n) × EuclideanSpace 𝕜 (Fin n))
  /-- The maximal resistive subspace `ℛ ⊆ 𝕜^r × 𝕜^r`. -/
  resistive : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin r) × EuclideanSpace 𝕜 (Fin r))
  /-- Skew-self-adjointness `𝒟 = -𝒟*` of `dirac`. -/
  is_dirac : dirac.IsDiracRelation
  /-- Self-adjointness `ℒ = ℒ*` of `lagrange`. -/
  is_lagrange : lagrange.IsLagrangeRelation
  /-- Maximal dissipativity of `resistive`. -/
  is_maximal_resistive : resistive.IsMaximalResistiveRelation

namespace GeometricPHSystem

variable {𝕜 : Type*} [RCLike 𝕜] {n r m : ℕ}

/-- Witnessed solution predicate for a geometric port-Hamiltonian system `sys` on `[0, ∞)`. -/
def IsSolutionWith (sys : GeometricPHSystem 𝕜 n r m)
    (u : ℝ → EuclideanSpace 𝕜 (Fin m)) (x : ℝ → EuclideanSpace 𝕜 (Fin n))
    (y : ℝ → EuclideanSpace 𝕜 (Fin m)) (fR eR : ℝ → EuclideanSpace 𝕜 (Fin r))
    (eL : ℝ → EuclideanSpace 𝕜 (Fin n)) : Prop :=
  ContinuousOn u (Set.Ici 0) ∧ ContDiffOn ℝ 1 x (Set.Ici 0) ∧ ContinuousOn y (Set.Ici 0) ∧
    ContinuousOn fR (Set.Ici 0) ∧ ContinuousOn eR (Set.Ici 0) ∧ ContinuousOn eL (Set.Ici 0) ∧
    ∀ t ∈ Set.Ici (0 : ℝ),
      (euclidAppend₃ (-derivWithin x (Set.Ici 0) t) (fR t) (y t),
        euclidAppend₃ (eL t) (eR t) (u t)) ∈ sys.dirac ∧
      (x t, eL t) ∈ sys.lagrange ∧ (fR t, eR t) ∈ sys.resistive

/-- Definitional unfolding of
`Papers.arxiv_2305_08270.GeometricPHSystem.IsSolutionWith`. -/
theorem isSolutionWith_def (sys : GeometricPHSystem 𝕜 n r m)
    (u : ℝ → EuclideanSpace 𝕜 (Fin m)) (x : ℝ → EuclideanSpace 𝕜 (Fin n))
    (y : ℝ → EuclideanSpace 𝕜 (Fin m)) (fR eR : ℝ → EuclideanSpace 𝕜 (Fin r))
    (eL : ℝ → EuclideanSpace 𝕜 (Fin n)) :
    sys.IsSolutionWith u x y fR eR eL ↔
      ContinuousOn u (Set.Ici 0) ∧ ContDiffOn ℝ 1 x (Set.Ici 0) ∧ ContinuousOn y (Set.Ici 0) ∧
        ContinuousOn fR (Set.Ici 0) ∧ ContinuousOn eR (Set.Ici 0) ∧ ContinuousOn eL (Set.Ici 0) ∧
        ∀ t ∈ Set.Ici (0 : ℝ),
          (euclidAppend₃ (-derivWithin x (Set.Ici 0) t) (fR t) (y t),
            euclidAppend₃ (eL t) (eR t) (u t)) ∈ sys.dirac ∧
          (x t, eL t) ∈ sys.lagrange ∧ (fR t, eR t) ∈ sys.resistive := by rfl

@[grind =] theorem isSolutionWith_iff {sys : GeometricPHSystem 𝕜 n r m}
    {u : ℝ → EuclideanSpace 𝕜 (Fin m)} {x : ℝ → EuclideanSpace 𝕜 (Fin n)}
    {y : ℝ → EuclideanSpace 𝕜 (Fin m)} {fR eR : ℝ → EuclideanSpace 𝕜 (Fin r)}
    {eL : ℝ → EuclideanSpace 𝕜 (Fin n)} :
    sys.IsSolutionWith u x y fR eR eL ↔
      ContinuousOn u (Set.Ici 0) ∧ ContDiffOn ℝ 1 x (Set.Ici 0) ∧ ContinuousOn y (Set.Ici 0) ∧
        ContinuousOn fR (Set.Ici 0) ∧ ContinuousOn eR (Set.Ici 0) ∧ ContinuousOn eL (Set.Ici 0) ∧
        ∀ t ∈ Set.Ici (0 : ℝ),
          (euclidAppend₃ (-derivWithin x (Set.Ici 0) t) (fR t) (y t),
            euclidAppend₃ (eL t) (eR t) (u t)) ∈ sys.dirac ∧
          (x t, eL t) ∈ sys.lagrange ∧ (fR t, eR t) ∈ sys.resistive := by rfl

/-- Trajectory `(u, x, y)` solving `sys` for some auxiliary curves `(fR, eR, eL)`. -/
def IsSolution (sys : GeometricPHSystem 𝕜 n r m)
    (u : ℝ → EuclideanSpace 𝕜 (Fin m)) (x : ℝ → EuclideanSpace 𝕜 (Fin n))
    (y : ℝ → EuclideanSpace 𝕜 (Fin m)) : Prop :=
  ∃ fR eR eL, sys.IsSolutionWith u x y fR eR eL

/-- Definitional unfolding of `Papers.arxiv_2305_08270.GeometricPHSystem.IsSolution`. -/
theorem isSolution_def (sys : GeometricPHSystem 𝕜 n r m)
    (u : ℝ → EuclideanSpace 𝕜 (Fin m)) (x : ℝ → EuclideanSpace 𝕜 (Fin n))
    (y : ℝ → EuclideanSpace 𝕜 (Fin m)) :
    sys.IsSolution u x y ↔ ∃ fR eR eL, sys.IsSolutionWith u x y fR eR eL := by rfl

@[grind =] theorem isSolution_iff {sys : GeometricPHSystem 𝕜 n r m}
    {u : ℝ → EuclideanSpace 𝕜 (Fin m)} {x : ℝ → EuclideanSpace 𝕜 (Fin n)}
    {y : ℝ → EuclideanSpace 𝕜 (Fin m)} :
    sys.IsSolution u x y ↔ ∃ fR eR eL, sys.IsSolutionWith u x y fR eR eL := by rfl

/-- **Geometric power-balance equality** along a witnessed trajectory at `t ≥ 0`. -/
theorem IsSolutionWith.power_balance_eq {sys : GeometricPHSystem 𝕜 n r m}
    {u : ℝ → EuclideanSpace 𝕜 (Fin m)} {x : ℝ → EuclideanSpace 𝕜 (Fin n)}
    {y : ℝ → EuclideanSpace 𝕜 (Fin m)} {fR eR : ℝ → EuclideanSpace 𝕜 (Fin r)}
    {eL : ℝ → EuclideanSpace 𝕜 (Fin n)} (h : sys.IsSolutionWith u x y fR eR eL)
    {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    RCLike.re ⟪eL t, derivWithin x (Set.Ici 0) t⟫_𝕜 =
      RCLike.re ⟪eR t, fR t⟫_𝕜 + RCLike.re ⟪u t, y t⟫_𝕜 := by
  have hzero := sys.is_dirac.re_inner_eq_zero ((isSolutionWith_iff.mp h).2.2.2.2.2.2 t ht).1
  dsimp only at hzero
  rw [inner_euclidAppend₃, inner_neg_right, map_add, map_add, map_neg] at hzero; linarith

/-- **Geometric power-balance inequality** along a witnessed trajectory at `t ≥ 0`. -/
theorem IsSolutionWith.power_balance_le {sys : GeometricPHSystem 𝕜 n r m}
    {u : ℝ → EuclideanSpace 𝕜 (Fin m)} {x : ℝ → EuclideanSpace 𝕜 (Fin n)}
    {y : ℝ → EuclideanSpace 𝕜 (Fin m)} {fR eR : ℝ → EuclideanSpace 𝕜 (Fin r)}
    {eL : ℝ → EuclideanSpace 𝕜 (Fin n)} (h : sys.IsSolutionWith u x y fR eR eL)
    {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    RCLike.re ⟪eL t, derivWithin x (Set.Ici 0) t⟫_𝕜 ≤ RCLike.re ⟪u t, y t⟫_𝕜 := by
  have heq := h.power_balance_eq ht
  have hR := (Submodule.isMaximalResistiveRelation_iff.mp sys.is_maximal_resistive).1
  have hres := (Submodule.isResistiveRelation_iff_re.mp hR).2 (fR t, eR t)
    ((isSolutionWith_iff.mp h).2.2.2.2.2.2 t ht).2.2
  dsimp only at hres; linarith

/-- Every trajectory `(u, x, y)` solving `sys` admits witnesses `(fR, eR, eL)` obeying power
balance for all `t ≥ 0`. -/
theorem IsSolution.exists_power_balance {sys : GeometricPHSystem 𝕜 n r m}
    {u : ℝ → EuclideanSpace 𝕜 (Fin m)} {x : ℝ → EuclideanSpace 𝕜 (Fin n)}
    {y : ℝ → EuclideanSpace 𝕜 (Fin m)} (hs : sys.IsSolution u x y) :
    ∃ (fR eR : ℝ → EuclideanSpace 𝕜 (Fin r)) (eL : ℝ → EuclideanSpace 𝕜 (Fin n)),
      sys.IsSolutionWith u x y fR eR eL ∧
      ∀ t ∈ Set.Ici (0 : ℝ),
        RCLike.re ⟪eL t, derivWithin x (Set.Ici 0) t⟫_𝕜 =
          RCLike.re ⟪eR t, fR t⟫_𝕜 + RCLike.re ⟪u t, y t⟫_𝕜 ∧
        RCLike.re ⟪eL t, derivWithin x (Set.Ici 0) t⟫_𝕜 ≤ RCLike.re ⟪u t, y t⟫_𝕜 := by
  obtain ⟨fR, eR, eL, h⟩ := isSolution_iff.mp hs
  exact ⟨fR, eR, eL, h, fun t ht ↦ ⟨h.power_balance_eq ht, h.power_balance_le ht⟩⟩

end GeometricPHSystem

/-! ### Subsection 3.2: Port-Hamiltonian descriptor systems and Hamiltonian power balance -/

/-- Congruent dissipation block matrix
$\mathrm{diag}(Q^*, I) \begin{bmatrix} R & P \\ P^* & S \end{bmatrix}
\mathrm{diag}(Q, I)$. -/
def dissipationBlock {𝕜 : Type*} [Semiring 𝕜] [StarRing 𝕜] {n m : ℕ}
    (Q R : Matrix (Fin n) (Fin n) 𝕜) (P : Matrix (Fin n) (Fin m) 𝕜)
    (S : Matrix (Fin m) (Fin m) 𝕜) : Matrix (Fin (n + m)) (Fin (n + m)) 𝕜 :=
  fromBlocksFin Qᴴ 0 0 (1 : Matrix (Fin m) (Fin m) 𝕜) *
    fromBlocksFin R P Pᴴ S *
    fromBlocksFin Q 0 0 (1 : Matrix (Fin m) (Fin m) 𝕜)

/-- Definitional unfolding of `Papers.arxiv_2305_08270.dissipationBlock`. -/
theorem dissipationBlock_def {𝕜 : Type*} [Semiring 𝕜] [StarRing 𝕜] {n m : ℕ}
    (Q R : Matrix (Fin n) (Fin n) 𝕜) (P : Matrix (Fin n) (Fin m) 𝕜)
    (S : Matrix (Fin m) (Fin m) 𝕜) :
    dissipationBlock Q R P S =
      fromBlocksFin Qᴴ 0 0 (1 : Matrix (Fin m) (Fin m) 𝕜) *
        fromBlocksFin R P Pᴴ S *
        fromBlocksFin Q 0 0 (1 : Matrix (Fin m) (Fin m) 𝕜) := by rfl

/-- A finite-dimensional linear port-Hamiltonian differential-algebraic descriptor system over `𝕜`
(`ℝ` or `ℂ`) with state dimension `n` and input/output dimension `m`. -/
@[ext]
structure PHDescriptorSystem (𝕜 : Type*) [RCLike 𝕜] (n m : ℕ) where
  /-- Differential-algebraic descriptor matrix `E ∈ 𝕜^{n × n}`. -/
  E : Matrix (Fin n) (Fin n) 𝕜
  /-- Skew-Hermitian internal interconnection matrix `J ∈ 𝕜^{n × n}`. -/
  J : Matrix (Fin n) (Fin n) 𝕜
  /-- Hermitian state-dissipation matrix `R ∈ 𝕜^{n × n}`. -/
  R : Matrix (Fin n) (Fin n) 𝕜
  /-- Effort co-energy matrix `Q ∈ 𝕜^{n × n}`. -/
  Q : Matrix (Fin n) (Fin n) 𝕜
  /-- Skew-symmetric port-interconnection matrix `B ∈ 𝕜^{n × m}`. -/
  B : Matrix (Fin n) (Fin m) 𝕜
  /-- Port-dissipation coupling matrix `P ∈ 𝕜^{n × m}`. -/
  P : Matrix (Fin n) (Fin m) 𝕜
  /-- Hermitian feedthrough dissipation matrix `S ∈ 𝕜^{m × m}`. -/
  S : Matrix (Fin m) (Fin m) 𝕜
  /-- Skew-Hermitian feedthrough interconnection matrix `N ∈ 𝕜^{m × m}`. -/
  N : Matrix (Fin m) (Fin m) 𝕜
  /-- Symmetry `Eᴴ * Q = Qᴴ * E` ensuring `Qᴴ * E` is Hermitian. -/
  conjTranspose_E_mul_Q : Eᴴ * Q = Qᴴ * E
  /-- Skew-Hermitian symmetry `Jᴴ = -J`. -/
  skew_J : Jᴴ = -J
  /-- Skew-Hermitian symmetry `Nᴴ = -N`. -/
  skew_N : Nᴴ = -N
  /-- Hermitian symmetry `R.IsHermitian`. -/
  herm_R : R.IsHermitian
  /-- Hermitian symmetry `S.IsHermitian`. -/
  herm_S : S.IsHermitian
  /-- Positive semi-definiteness of the block dissipation matrix `W`. -/
  posSemidef_W : (dissipationBlock Q R P S).PosSemidef

namespace PHDescriptorSystem

variable {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}

/-- Skew-Hermitian equality `sys.J = -sys.Jᴴ`. -/
theorem skew_J_eq (sys : PHDescriptorSystem 𝕜 n m) : sys.J = -sys.Jᴴ := by
  have h := congrArg Matrix.conjTranspose sys.skew_J
  rwa [Matrix.conjTranspose_neg, Matrix.conjTranspose_conjTranspose] at h

/-- Skew-Hermitian equality `sys.N = -sys.Nᴴ`. -/
theorem skew_N_eq (sys : PHDescriptorSystem 𝕜 n m) : sys.N = -sys.Nᴴ := by
  have h := congrArg Matrix.conjTranspose sys.skew_N
  rwa [Matrix.conjTranspose_neg, Matrix.conjTranspose_conjTranspose] at h

/-- Hermitian equality `sys.R = sys.Rᴴ`. -/
theorem herm_R_eq (sys : PHDescriptorSystem 𝕜 n m) : sys.R = sys.Rᴴ := sys.herm_R.eq.symm

/-- Hermitian equality `sys.S = sys.Sᴴ`. -/
theorem herm_S_eq (sys : PHDescriptorSystem 𝕜 n m) : sys.S = sys.Sᴴ := sys.herm_S.eq.symm

/-- The unscaled `(n + m) × (n + m)` dissipation block matrix `[R, P; Pᴴ, S]`. -/
def rawW (sys : PHDescriptorSystem 𝕜 n m) : Matrix (Fin (n + m)) (Fin (n + m)) 𝕜 :=
  fromBlocksFin sys.R sys.P sys.Pᴴ sys.S
/-- Definitional unfolding of `Papers.arxiv_2305_08270.PHDescriptorSystem.rawW`. -/
theorem rawW_def (sys : PHDescriptorSystem 𝕜 n m) :
    sys.rawW = fromBlocksFin sys.R sys.P sys.Pᴴ sys.S := by rfl

/-- `sys.rawW` is Hermitian. -/
theorem isHermitian_rawW (sys : PHDescriptorSystem 𝕜 n m) : sys.rawW.IsHermitian := by
  change sys.rawWᴴ = sys.rawW
  rw [rawW, conjTranspose_fromBlocksFin, Matrix.conjTranspose_conjTranspose,
    sys.herm_R.eq, sys.herm_S.eq]

/-- The congruent `(n + m) × (n + m)` dissipation matrix `diag(Qᴴ, I) * rawW * diag(Q, I)`. -/
def dissipationW (sys : PHDescriptorSystem 𝕜 n m) : Matrix (Fin (n + m)) (Fin (n + m)) 𝕜 :=
  dissipationBlock sys.Q sys.R sys.P sys.S
/-- Definitional unfolding of `Papers.arxiv_2305_08270.PHDescriptorSystem.dissipationW`. -/
theorem dissipationW_def (sys : PHDescriptorSystem 𝕜 n m) :
    sys.dissipationW =
      fromBlocksFin sys.Qᴴ 0 0 1 * sys.rawW * fromBlocksFin sys.Q 0 0 1 := by rfl

/-- Explicit `2 × 2` block form `[Qᴴ R Q, Qᴴ P; Pᴴ Q, S]` of `sys.dissipationW`. -/
theorem dissipationW_eq_fromBlocksFin (sys : PHDescriptorSystem 𝕜 n m) :
    sys.dissipationW =
      fromBlocksFin (sys.Qᴴ * sys.R * sys.Q) (sys.Qᴴ * sys.P) (sys.Pᴴ * sys.Q) sys.S := by
  simp [dissipationW, dissipationBlock]

/-- Positive semi-definiteness of `sys.dissipationW`. -/
theorem posSemidef_dissipationW (sys : PHDescriptorSystem 𝕜 n m) : sys.dissipationW.PosSemidef :=
  sys.posSemidef_W
/-- `sys.dissipationW` is Hermitian. -/
theorem isHermitian_dissipationW (sys : PHDescriptorSystem 𝕜 n m) : sys.dissipationW.IsHermitian :=
  sys.posSemidef_dissipationW.isHermitian

/-- The unscaled Hamiltonian quadratic form `H(z) = ⟪Q z, E z⟫_𝕜 = z* Q* E z`. -/
noncomputable def hamiltonian (sys : PHDescriptorSystem 𝕜 n m)
    (z : EuclideanSpace 𝕜 (Fin n)) : 𝕜 :=
  ⟪Matrix.toEuclideanLin sys.Q z, Matrix.toEuclideanLin sys.E z⟫_𝕜
/-- Definitional unfolding of `Papers.arxiv_2305_08270.PHDescriptorSystem.hamiltonian`. -/
theorem hamiltonian_def (sys : PHDescriptorSystem 𝕜 n m) (z : EuclideanSpace 𝕜 (Fin n)) :
    sys.hamiltonian z = ⟪Matrix.toEuclideanLin sys.Q z, Matrix.toEuclideanLin sys.E z⟫_𝕜 := by rfl

/-- Matrix-vector `dotProduct` formula `H(z) = star z ⬝ᵥ ((Qᴴ * E) *ᵥ z)`. -/
theorem hamiltonian_eq_dotProduct (sys : PHDescriptorSystem 𝕜 n m)
    (z : EuclideanSpace 𝕜 (Fin n)) :
    sys.hamiltonian z = star z.ofLp ⬝ᵥ ((sys.Qᴴ * sys.E) *ᵥ z.ofLp) := by
  rw [hamiltonian, inner_toEuclideanLin_left, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
    inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, Matrix.toLin'_apply]

/-- Because `Eᴴ * Q = Qᴴ * E`, `sys.hamiltonian z` has zero imaginary part. -/
@[simp] theorem im_hamiltonian (sys : PHDescriptorSystem 𝕜 n m) (z : EuclideanSpace 𝕜 (Fin n)) :
    RCLike.im (sys.hamiltonian z) = 0 := by
  have hsym : starRingEnd 𝕜 (sys.hamiltonian z) = sys.hamiltonian z := by
    rw [hamiltonian, inner_conj_symm, inner_toEuclideanLin_left, ← LinearMap.comp_apply,
      ← Matrix.toLpLin_mul_same, sys.conjTranspose_E_mul_Q, Matrix.toLpLin_mul_same,
      LinearMap.comp_apply, ← inner_toEuclideanLin_left]
  have him := congrArg RCLike.im hsym; rw [RCLike.conj_im] at him; linarith

/-- Coercion of `RCLike.re (sys.hamiltonian z)` back to `𝕜`. -/
theorem ofReal_re_hamiltonian (sys : PHDescriptorSystem 𝕜 n m) (z : EuclideanSpace 𝕜 (Fin n)) :
    (RCLike.re (sys.hamiltonian z) : 𝕜) = sys.hamiltonian z := by
  apply RCLike.ext <;> simp [sys.im_hamiltonian z]

/-- The half-scaled Hamiltonian quadratic form `H_{1/2}(z) = 2⁻¹ * H(z) = (1/2) z* Q* E z`. -/
noncomputable def halfHamiltonian (sys : PHDescriptorSystem 𝕜 n m)
    (z : EuclideanSpace 𝕜 (Fin n)) : 𝕜 := (2 : 𝕜)⁻¹ * sys.hamiltonian z
/-- Definitional unfolding of `Papers.arxiv_2305_08270.PHDescriptorSystem.halfHamiltonian`. -/
theorem halfHamiltonian_def (sys : PHDescriptorSystem 𝕜 n m) (z : EuclideanSpace 𝕜 (Fin n)) :
    sys.halfHamiltonian z = (2 : 𝕜)⁻¹ * sys.hamiltonian z := by rfl

/-- `sys.halfHamiltonian z` has zero imaginary part. -/
@[simp] theorem im_halfHamiltonian (sys : PHDescriptorSystem 𝕜 n m)
    (z : EuclideanSpace 𝕜 (Fin n)) : RCLike.im (sys.halfHamiltonian z) = 0 := by
  rw [halfHamiltonian, ← sys.ofReal_re_hamiltonian z, ← RCLike.ofReal_ofNat 2, ← RCLike.ofReal_inv,
    ← RCLike.ofReal_mul, RCLike.ofReal_im]

/-- Real part of `sys.halfHamiltonian z` in terms of `sys.hamiltonian z`. -/
theorem re_halfHamiltonian (sys : PHDescriptorSystem 𝕜 n m) (z : EuclideanSpace 𝕜 (Fin n)) :
    RCLike.re (sys.halfHamiltonian z) = 2⁻¹ * RCLike.re (sys.hamiltonian z) := by
  conv_lhs => rw [halfHamiltonian, ← sys.ofReal_re_hamiltonian z, ← RCLike.ofReal_ofNat 2,
    ← RCLike.ofReal_inv, ← RCLike.ofReal_mul]
  exact RCLike.ofReal_re _

/-- Coercion of `RCLike.re (sys.halfHamiltonian z)` back to `𝕜`. -/
theorem ofReal_re_halfHamiltonian (sys : PHDescriptorSystem 𝕜 n m)
    (z : EuclideanSpace 𝕜 (Fin n)) :
    (RCLike.re (sys.halfHamiltonian z) : 𝕜) = sys.halfHamiltonian z := by
  apply RCLike.ext <;> simp [sys.im_halfHamiltonian z]

/-- Solution predicate for a port-Hamiltonian descriptor system `sys` on `[0, ∞)`. -/
def IsSolution (sys : PHDescriptorSystem 𝕜 n m)
    (u : ℝ → EuclideanSpace 𝕜 (Fin m)) (z : ℝ → EuclideanSpace 𝕜 (Fin n))
    (y : ℝ → EuclideanSpace 𝕜 (Fin m)) : Prop :=
  ContinuousOn u (Set.Ici 0) ∧ ContinuousOn z (Set.Ici 0) ∧ ContinuousOn y (Set.Ici 0) ∧
    ContDiffOn ℝ 1 (fun t ↦ Matrix.toEuclideanLin sys.E (z t)) (Set.Ici 0) ∧
    ∀ t ∈ Set.Ici (0 : ℝ),
      derivWithin (fun s ↦ Matrix.toEuclideanLin sys.E (z s)) (Set.Ici 0) t =
        Matrix.toEuclideanLin (sys.J - sys.R) (Matrix.toEuclideanLin sys.Q (z t)) +
          Matrix.toEuclideanLin (sys.B - sys.P) (u t) ∧
      y t = Matrix.toEuclideanLin (sys.B + sys.P)ᴴ (Matrix.toEuclideanLin sys.Q (z t)) +
          Matrix.toEuclideanLin (sys.S + sys.N) (u t)

/-- Definitional unfolding of `Papers.arxiv_2305_08270.PHDescriptorSystem.IsSolution`. -/
theorem isSolution_def (sys : PHDescriptorSystem 𝕜 n m)
    (u : ℝ → EuclideanSpace 𝕜 (Fin m)) (z : ℝ → EuclideanSpace 𝕜 (Fin n))
    (y : ℝ → EuclideanSpace 𝕜 (Fin m)) :
    sys.IsSolution u z y ↔
      ContinuousOn u (Set.Ici 0) ∧ ContinuousOn z (Set.Ici 0) ∧ ContinuousOn y (Set.Ici 0) ∧
        ContDiffOn ℝ 1 (fun t ↦ Matrix.toEuclideanLin sys.E (z t)) (Set.Ici 0) ∧
        ∀ t ∈ Set.Ici (0 : ℝ),
          derivWithin (fun s ↦ Matrix.toEuclideanLin sys.E (z s)) (Set.Ici 0) t =
            Matrix.toEuclideanLin (sys.J - sys.R) (Matrix.toEuclideanLin sys.Q (z t)) +
              Matrix.toEuclideanLin (sys.B - sys.P) (u t) ∧
          y t = Matrix.toEuclideanLin (sys.B + sys.P)ᴴ (Matrix.toEuclideanLin sys.Q (z t)) +
              Matrix.toEuclideanLin (sys.S + sys.N) (u t) := by rfl

@[grind =] theorem isSolution_iff {sys : PHDescriptorSystem 𝕜 n m}
    {u : ℝ → EuclideanSpace 𝕜 (Fin m)} {z : ℝ → EuclideanSpace 𝕜 (Fin n)}
    {y : ℝ → EuclideanSpace 𝕜 (Fin m)} :
    sys.IsSolution u z y ↔
      ContinuousOn u (Set.Ici 0) ∧ ContinuousOn z (Set.Ici 0) ∧ ContinuousOn y (Set.Ici 0) ∧
        ContDiffOn ℝ 1 (fun t ↦ Matrix.toEuclideanLin sys.E (z t)) (Set.Ici 0) ∧
        ∀ t ∈ Set.Ici (0 : ℝ),
          derivWithin (fun s ↦ Matrix.toEuclideanLin sys.E (z s)) (Set.Ici 0) t =
            Matrix.toEuclideanLin (sys.J - sys.R) (Matrix.toEuclideanLin sys.Q (z t)) +
              Matrix.toEuclideanLin (sys.B - sys.P) (u t) ∧
          y t = Matrix.toEuclideanLin (sys.B + sys.P)ᴴ (Matrix.toEuclideanLin sys.Q (z t)) +
              Matrix.toEuclideanLin (sys.S + sys.N) (u t) := by rfl

/-- Block-matrix reformulation of
`Papers.arxiv_2305_08270.PHDescriptorSystem.IsSolution`. -/
theorem isSolution_iff_block {sys : PHDescriptorSystem 𝕜 n m}
    {u : ℝ → EuclideanSpace 𝕜 (Fin m)} {z : ℝ → EuclideanSpace 𝕜 (Fin n)}
    {y : ℝ → EuclideanSpace 𝕜 (Fin m)} :
    sys.IsSolution u z y ↔
      ContinuousOn u (Set.Ici 0) ∧ ContinuousOn z (Set.Ici 0) ∧ ContinuousOn y (Set.Ici 0) ∧
        ContDiffOn ℝ 1 (fun t ↦ Matrix.toEuclideanLin sys.E (z t)) (Set.Ici 0) ∧
        ∀ t ∈ Set.Ici (0 : ℝ),
          euclidAppend₂ (derivWithin (fun s ↦ Matrix.toEuclideanLin sys.E (z s)) (Set.Ici 0) t)
              (y t) =
            Matrix.toEuclideanLin
              (fromBlocksFin (sys.J - sys.R) (sys.B - sys.P)
                (sys.B + sys.P)ᴴ (sys.S + sys.N))
              (euclidAppend₂ (Matrix.toEuclideanLin sys.Q (z t)) (u t)) := by
  simp only [isSolution_iff, toEuclideanLin_fromBlocksFin_euclidAppend₂, euclidAppend₂_inj]

/-- **Moore–Penrose regularity equivalence**: `t ↦ E z(t)` is `C^1` on `[0, ∞)` iff
`t ↦ (E† E) z(t)` is `C^1` on `[0, ∞)`. -/
theorem contDiffOn_mul_E_iff_pinv_mul_E (sys : PHDescriptorSystem 𝕜 n m)
    (z : ℝ → EuclideanSpace 𝕜 (Fin n)) :
    ContDiffOn ℝ 1 (fun t ↦ Matrix.toEuclideanLin sys.E (z t)) (Set.Ici 0) ↔
      ContDiffOn ℝ 1 (fun t ↦ Matrix.toEuclideanLin (sys.E.pinv * sys.E) (z t)) (Set.Ici 0) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have heq : (fun t ↦ Matrix.toEuclideanLin (sys.E.pinv * sys.E) (z t)) =
        fun t ↦ Matrix.toEuclideanLin sys.E.pinv (Matrix.toEuclideanLin sys.E (z t)) := by
      ext t; simp [Matrix.toLpLin_mul_same]
    rw [heq]; exact contDiffOn_toEuclideanLin sys.E.pinv h
  · have heq : (fun t ↦ Matrix.toEuclideanLin sys.E (z t)) =
        fun t ↦ Matrix.toEuclideanLin sys.E (Matrix.toEuclideanLin (sys.E.pinv * sys.E) (z t)) := by
      ext t; rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, ← Matrix.mul_assoc,
        Matrix.mul_pinv_mul_self]
    rw [heq]; exact contDiffOn_toEuclideanLin sys.E h

/-- Squared Euclidean norm of `CFC.sqrt sys.dissipationW` applied to `v ∈ 𝕜^{n + m}`. -/
theorem norm_sq_sqrt_dissipationW (sys : PHDescriptorSystem 𝕜 n m)
    (v : EuclideanSpace 𝕜 (Fin (n + m))) :
    ‖Matrix.toEuclideanLin (CFC.sqrt sys.dissipationW) v‖ ^ 2 =
      RCLike.re (star v.ofLp ⬝ᵥ (sys.dissipationW *ᵥ v.ofLp)) := by
  have hS_herm : (CFC.sqrt sys.dissipationW).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg sys.dissipationW)).isHermitian
  have hS_sq : CFC.sqrt sys.dissipationW * CFC.sqrt sys.dissipationW = sys.dissipationW :=
    CFC.sqrt_mul_sqrt_self sys.dissipationW sys.posSemidef_dissipationW.nonneg
  let u := Matrix.toEuclideanLin (CFC.sqrt sys.dissipationW) v
  have hnorm : (‖u‖ ^ 2 : ℝ) = RCLike.re ⟪u, u⟫_𝕜 := by
    rw [inner_self_eq_norm_sq_to_K, RCLike.re_ofReal_pow]
  have hinner : ⟪u, u⟫_𝕜 = star v.ofLp ⬝ᵥ (sys.dissipationW *ᵥ v.ofLp) := by
    rw [inner_toEuclideanLin_left, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      hS_herm.eq, hS_sq, inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, Matrix.toLin'_apply]
  rw [hnorm, hinner]

private lemma conjTranspose_Q_pinv_E_mul_E (sys : PHDescriptorSystem 𝕜 n m) :
    (sys.Q * sys.E.pinv * sys.E)ᴴ * sys.E = sys.Qᴴ * sys.E := by
  have hPE : (sys.E.pinv * sys.E)ᴴ = sys.E.pinv * sys.E := (Matrix.isHermitian_pinv_mul sys.E).eq
  calc (sys.Q * sys.E.pinv * sys.E)ᴴ * sys.E
      = (sys.E.pinv * sys.E)ᴴ * sys.Qᴴ * sys.E := by rw [Matrix.mul_assoc, Matrix.conjTranspose_mul]
    _ = (sys.E.pinv * sys.E) * (sys.Qᴴ * sys.E) := by rw [hPE, Matrix.mul_assoc]
    _ = (sys.E.pinv * sys.E)ᴴ * (sys.Eᴴ * sys.Q) :=
        congrArg₂ HMul.hMul hPE.symm sys.conjTranspose_E_mul_Q.symm
    _ = (sys.E * (sys.E.pinv * sys.E))ᴴ * sys.Q := by
        rw [← Matrix.mul_assoc, ← Matrix.conjTranspose_mul sys.E (sys.E.pinv * sys.E)]
    _ = sys.Eᴴ * sys.Q := by rw [← Matrix.mul_assoc, Matrix.mul_pinv_mul_self]
    _ = sys.Qᴴ * sys.E := sys.conjTranspose_E_mul_Q

private lemma inner_Q_pinv_E_apply (sys : PHDescriptorSystem 𝕜 n m)
    (z₁ z₂ : EuclideanSpace 𝕜 (Fin n)) :
    ⟪Matrix.toEuclideanLin (sys.Q * sys.E.pinv) (Matrix.toEuclideanLin sys.E z₁),
      Matrix.toEuclideanLin sys.E z₂⟫_𝕜 =
      ⟪Matrix.toEuclideanLin sys.Q z₁, Matrix.toEuclideanLin sys.E z₂⟫_𝕜 := by
  rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, inner_toEuclideanLin_left,
    ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, sys.conjTranspose_Q_pinv_E_mul_E,
    Matrix.toLpLin_mul_same, LinearMap.comp_apply, ← inner_toEuclideanLin_left]

private lemma inner_Q_pinv_E_apply_swap (sys : PHDescriptorSystem 𝕜 n m)
    (z₁ z₂ : EuclideanSpace 𝕜 (Fin n)) :
    ⟪Matrix.toEuclideanLin (sys.Q * sys.E.pinv) (Matrix.toEuclideanLin sys.E z₁),
      Matrix.toEuclideanLin sys.E z₂⟫_𝕜 =
      ⟪Matrix.toEuclideanLin sys.E z₁, Matrix.toEuclideanLin sys.Q z₂⟫_𝕜 := by
  rw [sys.inner_Q_pinv_E_apply, inner_toEuclideanLin_left, ← LinearMap.comp_apply,
    ← Matrix.toLpLin_mul_same, sys.conjTranspose_E_mul_Q.symm, Matrix.toLpLin_mul_same,
    LinearMap.comp_apply, ← inner_toEuclideanLin_left]

private lemma re_inner_skew_eq_zero {k : ℕ} {M : Matrix (Fin k) (Fin k) 𝕜} (hM : Mᴴ = -M)
    (v : EuclideanSpace 𝕜 (Fin k)) : RCLike.re ⟪Matrix.toEuclideanLin M v, v⟫_𝕜 = 0 := by
  have hskew : ⟪Matrix.toEuclideanLin M v, v⟫_𝕜 = -⟪v, Matrix.toEuclideanLin M v⟫_𝕜 := by
    rw [inner_toEuclideanLin_left, hM, map_neg, LinearMap.neg_apply, inner_neg_right]
  have hre := congrArg RCLike.re hskew
  rw [map_neg, inner_re_symm v (Matrix.toEuclideanLin M v)] at hre; linarith

namespace IsSolution

variable {sys : PHDescriptorSystem 𝕜 n m}
  {u : ℝ → EuclideanSpace 𝕜 (Fin m)} {z : ℝ → EuclideanSpace 𝕜 (Fin n)}
  {y : ℝ → EuclideanSpace 𝕜 (Fin m)}

/-- **Hamiltonian `C^1` regularity**: along any solution `(u, z, y)` of `sys`,
`t ↦ sys.hamiltonian (z t)` is `C^1` on `[0, ∞)`. -/
theorem contDiffOn_hamiltonian (hsol : sys.IsSolution u z y) :
    ContDiffOn ℝ 1 (fun t ↦ sys.hamiltonian (z t)) (Set.Ici 0) := by
  have heq : (fun t ↦ sys.hamiltonian (z t)) =
      fun t ↦ ⟪Matrix.toEuclideanLin (sys.Q * sys.E.pinv) (Matrix.toEuclideanLin sys.E (z t)),
        Matrix.toEuclideanLin sys.E (z t)⟫_𝕜 :=
    funext fun t ↦ (sys.inner_Q_pinv_E_apply (z t) (z t)).symm
  rw [heq]; exact ContDiffOn.inner 𝕜
    (contDiffOn_toEuclideanLin (sys.Q * sys.E.pinv) hsol.2.2.2.1) hsol.2.2.2.1

/-- `C^1` regularity of `t ↦ sys.halfHamiltonian (z t)` on `[0, ∞)`. -/
theorem contDiffOn_halfHamiltonian (hsol : sys.IsSolution u z y) :
    ContDiffOn ℝ 1 (fun t ↦ sys.halfHamiltonian (z t)) (Set.Ici 0) :=
  contDiffOn_const.mul hsol.contDiffOn_hamiltonian

/-- `C^1` regularity of `t ↦ RCLike.re (sys.hamiltonian (z t))` on `[0, ∞)`. -/
theorem contDiffOn_re_hamiltonian (hsol : sys.IsSolution u z y) :
    ContDiffOn ℝ 1 (fun t ↦ RCLike.re (sys.hamiltonian (z t))) (Set.Ici 0) :=
  (RCLike.reCLM (K := 𝕜)).contDiff.comp_contDiffOn hsol.contDiffOn_hamiltonian

/-- `C^1` regularity of `t ↦ RCLike.re (sys.halfHamiltonian (z t))` on `[0, ∞)`. -/
theorem contDiffOn_re_halfHamiltonian (hsol : sys.IsSolution u z y) :
    ContDiffOn ℝ 1 (fun t ↦ RCLike.re (sys.halfHamiltonian (z t))) (Set.Ici 0) :=
  (RCLike.reCLM (K := 𝕜)).contDiff.comp_contDiffOn hsol.contDiffOn_halfHamiltonian

private lemma hasDerivWithinAt_hamiltonian_raw (hsol : sys.IsSolution u z y)
    {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    HasDerivWithinAt (fun s ↦ sys.hamiltonian (z s))
      (⟪Matrix.toEuclideanLin sys.Q (z t),
          derivWithin (fun s ↦ Matrix.toEuclideanLin sys.E (z s)) (Set.Ici 0) t⟫_𝕜 +
        ⟪derivWithin (fun s ↦ Matrix.toEuclideanLin sys.E (z s)) (Set.Ici 0) t,
          Matrix.toEuclideanLin sys.Q (z t)⟫_𝕜) (Set.Ici 0) t := by
  let f : ℝ → EuclideanSpace 𝕜 (Fin n) := fun s ↦ Matrix.toEuclideanLin sys.E (z s)
  let f' : EuclideanSpace 𝕜 (Fin n) := derivWithin f (Set.Ici 0) t
  have hf_diff : DifferentiableWithinAt ℝ f (Set.Ici 0) t :=
    hsol.2.2.2.1.differentiableOn one_ne_zero t ht
  have hf : HasDerivWithinAt f f' (Set.Ici 0) t := hf_diff.hasDerivWithinAt
  have hg := hasDerivWithinAt_of_linearMap (Matrix.toEuclideanLin (sys.Q * sys.E.pinv)) hf
  have hproj_fun : (fun s ↦ Matrix.toEuclideanLin (sys.E * sys.E.pinv) (f s)) = f :=
    funext fun s ↦ by
      change Matrix.toEuclideanLin (sys.E * sys.E.pinv) (Matrix.toEuclideanLin sys.E (z s)) = _
      rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, Matrix.mul_pinv_mul_self]
  have hf'_proj : f' = Matrix.toEuclideanLin sys.E (Matrix.toEuclideanLin sys.E.pinv f') := by
    have hd := derivWithin_toEuclideanLin (sys.E * sys.E.pinv) ht hf_diff
    rw [hproj_fun] at hd; exact hd.trans (by rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply])
  have hH_eq : (fun s ↦ sys.hamiltonian (z s)) =
      fun s ↦ ⟪Matrix.toEuclideanLin (sys.Q * sys.E.pinv) (f s), f s⟫_𝕜 :=
    funext fun s ↦ (sys.inner_Q_pinv_E_apply (z s) (z s)).symm
  have hinner := hg.inner 𝕜 hf; rw [← hH_eq] at hinner; convert hinner using 1
  have h₁ : ⟪Matrix.toEuclideanLin (sys.Q * sys.E.pinv) (f t), f'⟫_𝕜 =
      ⟪Matrix.toEuclideanLin sys.Q (z t), f'⟫_𝕜 := by
    rw [hf'_proj]; exact sys.inner_Q_pinv_E_apply (z t) (Matrix.toEuclideanLin sys.E.pinv f')
  have h₂ : ⟪Matrix.toEuclideanLin (sys.Q * sys.E.pinv) f', f t⟫_𝕜 =
      ⟪f', Matrix.toEuclideanLin sys.Q (z t)⟫_𝕜 := by
    conv_lhs => rw [hf'_proj]
    exact (sys.inner_Q_pinv_E_apply_swap (Matrix.toEuclideanLin sys.E.pinv f') (z t)).trans
      (by rw [← hf'_proj])
  rw [h₁, h₂]

private lemma re_inner_derivWithin_mul_E_eq (hsol : sys.IsSolution u z y)
    {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    RCLike.re ⟪derivWithin (fun s ↦ Matrix.toEuclideanLin sys.E (z s)) (Set.Ici 0) t,
        Matrix.toEuclideanLin sys.Q (z t)⟫_𝕜 =
      RCLike.re (star (u t).ofLp ⬝ᵥ (y t).ofLp) -
        ‖Matrix.toEuclideanLin (CFC.sqrt sys.dissipationW) (euclidAppend₂ (z t) (u t))‖ ^ 2 := by
  have hJ : RCLike.re ⟪Matrix.toEuclideanLin sys.J (Matrix.toEuclideanLin sys.Q (z t)),
      Matrix.toEuclideanLin sys.Q (z t)⟫_𝕜 = 0 :=
    re_inner_skew_eq_zero sys.skew_J (Matrix.toEuclideanLin sys.Q (z t))
  have hN : RCLike.re ⟪u t, Matrix.toEuclideanLin sys.N (u t)⟫_𝕜 = 0 := by
    rw [inner_re_symm]; exact re_inner_skew_eq_zero sys.skew_N (u t)
  have hstate : RCLike.re ⟪derivWithin (fun s ↦ Matrix.toEuclideanLin sys.E (z s)) (Set.Ici 0) t,
      Matrix.toEuclideanLin sys.Q (z t)⟫_𝕜 =
        -RCLike.re ⟪Matrix.toEuclideanLin sys.R (Matrix.toEuclideanLin sys.Q (z t)),
          Matrix.toEuclideanLin sys.Q (z t)⟫_𝕜 +
        RCLike.re ⟪Matrix.toEuclideanLin sys.B (u t), Matrix.toEuclideanLin sys.Q (z t)⟫_𝕜 -
        RCLike.re ⟪Matrix.toEuclideanLin sys.P (u t), Matrix.toEuclideanLin sys.Q (z t)⟫_𝕜 := by
    rw [(hsol.2.2.2.2 t ht).1]
    simp only [map_sub, LinearMap.sub_apply, inner_add_left, inner_sub_left, map_add, hJ, zero_sub]
    ring
  have hout : RCLike.re (star (u t).ofLp ⬝ᵥ (y t).ofLp) =
      RCLike.re ⟪Matrix.toEuclideanLin sys.B (u t), Matrix.toEuclideanLin sys.Q (z t)⟫_𝕜 +
        RCLike.re ⟪Matrix.toEuclideanLin sys.P (u t), Matrix.toEuclideanLin sys.Q (z t)⟫_𝕜 +
        RCLike.re ⟪u t, Matrix.toEuclideanLin sys.S (u t)⟫_𝕜 := by
    rw [← inner_eq_star_dotProduct, (hsol.2.2.2.2 t ht).2, Matrix.conjTranspose_add]
    simp only [map_add, LinearMap.add_apply, inner_add_right, hN, add_zero]
    rw [inner_toEuclideanLin_right sys.Bᴴ, inner_toEuclideanLin_right sys.Pᴴ,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose]
  have hdiss : ‖Matrix.toEuclideanLin (CFC.sqrt sys.dissipationW) (euclidAppend₂ (z t) (u t))‖ ^ 2 =
      RCLike.re ⟪Matrix.toEuclideanLin sys.R (Matrix.toEuclideanLin sys.Q (z t)),
          Matrix.toEuclideanLin sys.Q (z t)⟫_𝕜 +
        2 * RCLike.re ⟪Matrix.toEuclideanLin sys.P (u t), Matrix.toEuclideanLin sys.Q (z t)⟫_𝕜 +
        RCLike.re ⟪u t, Matrix.toEuclideanLin sys.S (u t)⟫_𝕜 := by
    rw [sys.norm_sq_sqrt_dissipationW]
    have hdot : star (euclidAppend₂ (z t) (u t)).ofLp ⬝ᵥ
          (sys.dissipationW *ᵥ (euclidAppend₂ (z t) (u t)).ofLp) =
        ⟪euclidAppend₂ (z t) (u t),
          Matrix.toEuclideanLin sys.dissipationW (euclidAppend₂ (z t) (u t))⟫_𝕜 := by
      rw [inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, Matrix.toLin'_apply]
    rw [hdot, sys.dissipationW_eq_fromBlocksFin, toEuclideanLin_fromBlocksFin_euclidAppend₂,
      inner_euclidAppend₂, inner_add_right, inner_add_right]
    have hRqq : ⟪z t, Matrix.toEuclideanLin (sys.Qᴴ * sys.R * sys.Q) (z t)⟫_𝕜 =
        ⟪Matrix.toEuclideanLin sys.R (Matrix.toEuclideanLin sys.Q (z t)),
          Matrix.toEuclideanLin sys.Q (z t)⟫_𝕜 := by
      rw [Matrix.mul_assoc, Matrix.toLpLin_mul_same, LinearMap.comp_apply, Matrix.toLpLin_mul_same,
        LinearMap.comp_apply, ← inner_toEuclideanLin_left, inner_toEuclideanLin_right,
        sys.herm_R.eq]
    have hQP : ⟪z t, Matrix.toEuclideanLin (sys.Qᴴ * sys.P) (u t)⟫_𝕜 =
        ⟪Matrix.toEuclideanLin sys.Q (z t), Matrix.toEuclideanLin sys.P (u t)⟫_𝕜 := by
      rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply, ← inner_toEuclideanLin_left]
    have hPQ : ⟪u t, Matrix.toEuclideanLin (sys.Pᴴ * sys.Q) (z t)⟫_𝕜 =
        ⟪Matrix.toEuclideanLin sys.P (u t), Matrix.toEuclideanLin sys.Q (z t)⟫_𝕜 := by
      rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply, ← inner_toEuclideanLin_left]
    rw [hRqq, hQP, hPQ, map_add, map_add, map_add,
      inner_re_symm (Matrix.toEuclideanLin sys.Q (z t)) (Matrix.toEuclideanLin sys.P (u t))]; ring
  linarith

private lemma hasDerivWithinAt_re_hamiltonian (hsol : sys.IsSolution u z y)
    {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    HasDerivWithinAt (fun s ↦ RCLike.re (sys.hamiltonian (z s)))
      (2 * RCLike.re ⟪derivWithin (fun s ↦ Matrix.toEuclideanLin sys.E (z s)) (Set.Ici 0) t,
        Matrix.toEuclideanLin sys.Q (z t)⟫_𝕜) (Set.Ici 0) t := by
  let d := derivWithin (fun s ↦ Matrix.toEuclideanLin sys.E (z s)) (Set.Ici 0) t
  let q := Matrix.toEuclideanLin sys.Q (z t)
  have h : HasDerivWithinAt ((RCLike.reCLM (K := 𝕜)) ∘ fun s ↦ sys.hamiltonian (z s))
      ((RCLike.reCLM (K := 𝕜)) (⟪q, d⟫_𝕜 + ⟪d, q⟫_𝕜)) (Set.Ici 0) t :=
    (RCLike.reCLM (K := 𝕜)).hasFDerivAt.comp_hasDerivWithinAt t
      (hsol.hasDerivWithinAt_hamiltonian_raw ht)
  have hval : (RCLike.reCLM (K := 𝕜)) (⟪q, d⟫_𝕜 + ⟪d, q⟫_𝕜) = 2 * RCLike.re ⟪d, q⟫_𝕜 := by
    rw [map_add, RCLike.reCLM_apply, inner_re_symm q d]; ring
  rwa [hval] at h

/-- **Power balance for the half-scaled Hamiltonian** along any solution at `t ≥ 0`. -/
theorem derivWithin_halfHamiltonian (hsol : sys.IsSolution u z y)
    {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    derivWithin (fun s ↦ RCLike.re (sys.halfHamiltonian (z s))) (Set.Ici 0) t =
      RCLike.re (star (u t).ofLp ⬝ᵥ (y t).ofLp) -
        ‖Matrix.toEuclideanLin (CFC.sqrt sys.dissipationW) (euclidAppend₂ (z t) (u t))‖ ^ 2 := by
  have hhalf_fun : (fun s ↦ RCLike.re (sys.halfHamiltonian (z s))) =
      fun s ↦ (2 : ℝ)⁻¹ * RCLike.re (sys.hamiltonian (z s)) :=
    funext fun s ↦ sys.re_halfHamiltonian (z s)
  have hhalf := (hsol.hasDerivWithinAt_re_hamiltonian ht).const_mul (2 : ℝ)⁻¹
  rw [← hhalf_fun] at hhalf
  rw [hhalf.derivWithin (uniqueDiffOn_Ici 0 t ht), inv_mul_cancel_left₀ two_ne_zero,
    hsol.re_inner_derivWithin_mul_E_eq ht]

/-- **Power balance for the unscaled Hamiltonian `H(z) = z* Q* E z`** at `t ≥ 0`. -/
theorem derivWithin_hamiltonian (hsol : sys.IsSolution u z y)
    {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    derivWithin (fun s ↦ RCLike.re (sys.hamiltonian (z s))) (Set.Ici 0) t =
      2 * (RCLike.re (star (u t).ofLp ⬝ᵥ (y t).ofLp) -
        ‖Matrix.toEuclideanLin (CFC.sqrt sys.dissipationW) (euclidAppend₂ (z t) (u t))‖ ^ 2) := by
  rw [(hsol.hasDerivWithinAt_re_hamiltonian ht).derivWithin (uniqueDiffOn_Ici 0 t ht),
    hsol.re_inner_derivWithin_mul_E_eq ht]

/-- Scalar `𝕜`-valued form of the half-scaled Hamiltonian power balance on `[0, ∞)`. -/
theorem derivWithin_halfHamiltonian_scalar (hsol : sys.IsSolution u z y)
    {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    derivWithin (fun s ↦ sys.halfHamiltonian (z s)) (Set.Ici 0) t =
      ((RCLike.re (star (u t).ofLp ⬝ᵥ (y t).ofLp) -
        ‖Matrix.toEuclideanLin (CFC.sqrt sys.dissipationW) (euclidAppend₂ (z t) (u t))‖ ^ 2 : ℝ) :
        𝕜) := by
  have heq : (fun s ↦ sys.halfHamiltonian (z s)) =
      (RCLike.ofRealCLM (K := 𝕜)) ∘ fun s ↦ RCLike.re (sys.halfHamiltonian (z s)) :=
    funext fun s ↦ (sys.ofReal_re_halfHamiltonian (z s)).symm
  have hd := (hsol.contDiffOn_re_halfHamiltonian.differentiableOn one_ne_zero t ht).hasDerivWithinAt
  have hc := (RCLike.ofRealCLM (K := 𝕜)).hasFDerivAt.comp_hasDerivWithinAt t hd
  rw [heq, hc.derivWithin (uniqueDiffOn_Ici 0 t ht), RCLike.ofRealCLM_apply,
    hsol.derivWithin_halfHamiltonian ht]

/-- Scalar `𝕜`-valued form of the unscaled Hamiltonian power balance on `[0, ∞)`. -/
theorem derivWithin_hamiltonian_scalar (hsol : sys.IsSolution u z y)
    {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    derivWithin (fun s ↦ sys.hamiltonian (z s)) (Set.Ici 0) t =
      ((2 * (RCLike.re (star (u t).ofLp ⬝ᵥ (y t).ofLp) -
        ‖Matrix.toEuclideanLin (CFC.sqrt sys.dissipationW) (euclidAppend₂ (z t) (u t))‖ ^ 2) : ℝ) :
        𝕜) := by
  have heq : (fun s ↦ sys.hamiltonian (z s)) =
      (RCLike.ofRealCLM (K := 𝕜)) ∘ fun s ↦ RCLike.re (sys.hamiltonian (z s)) :=
    funext fun s ↦ (sys.ofReal_re_hamiltonian (z s)).symm
  have hd := (hsol.contDiffOn_re_hamiltonian.differentiableOn one_ne_zero t ht).hasDerivWithinAt
  have hc := (RCLike.ofRealCLM (K := 𝕜)).hasFDerivAt.comp_hasDerivWithinAt t hd
  rw [heq, hc.derivWithin (uniqueDiffOn_Ici 0 t ht), RCLike.ofRealCLM_apply,
    hsol.derivWithin_hamiltonian ht]

end IsSolution

end PHDescriptorSystem

/-! ### Normalization separation witness and concrete `2 × 2` harmonic oscillator systems -/

/-- Concrete scalar lossless integrator (`E = Q = B = 1`, `J = R = P = S = N = 0`) with trajectory
`u(t) = 1`, `z(t) = t`, `y(t) = t` illustrating that the unscaled quadratic form
`H(z) = z* Q* E z` satisfies `d/dt H(z(t)) = 2 u(t)* y(t)` rather than `u(t)* y(t)` at `t = 1`
when the factor `1/2` in `H_{1/2}(z) = (1/2) z* Q* E z` is omitted. -/
theorem exists_unscaled_hamiltonian_power_balance_counterexample :
    ∃ (sys : PHDescriptorSystem ℝ 1 1)
      (u z y : ℝ → EuclideanSpace ℝ (Fin 1)),
      sys.E ≠ 0 ∧ sys.Q ≠ 0 ∧ sys.B ≠ 0 ∧ sys.IsSolution u z y ∧
      (1 : ℝ) ∈ Set.Ici (0 : ℝ) ∧
      derivWithin (fun s ↦ RCLike.re (sys.hamiltonian (z s))) (Set.Ici 0) 1 ≠
        RCLike.re (star (u 1).ofLp ⬝ᵥ (y 1).ofLp) -
          ‖Matrix.toEuclideanLin (CFC.sqrt sys.dissipationW) (euclidAppend₂ (z 1) (u 1))‖ ^ 2 := by
  let sys : PHDescriptorSystem ℝ 1 1 :=
    { E := 1, J := 0, R := 0, Q := 1, B := 1, P := 0, S := 0, N := 0
      conjTranspose_E_mul_Q := by simp
      skew_J := by simp, skew_N := by simp, herm_R := by simp, herm_S := by simp
      posSemidef_W := by
        simpa [dissipationBlock] using
          (Matrix.PosSemidef.zero : (0 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef) }
  let u₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
  let u : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ u₀
  let z : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ t • u₀
  have hz_cd : ContDiffOn ℝ 1 z (Set.Ici 0) := contDiffOn_id.smul contDiffOn_const
  have hz_deriv : ∀ t ∈ Set.Ici (0 : ℝ), derivWithin z (Set.Ici 0) t = u t := fun t ht ↦ by
    have hhas : HasDerivWithinAt z ((1 : ℝ) • u₀) (Set.Ici 0) t :=
      (hasDerivWithinAt_id t (Set.Ici (0 : ℝ))).smul_const u₀
    rw [one_smul] at hhas; exact hhas.derivWithin (uniqueDiffOn_Ici 0 t ht)
  have hsol : sys.IsSolution u z z := by
    refine ⟨continuousOn_const, hz_cd.continuousOn, hz_cd.continuousOn, ?_, fun t ht ↦ ⟨?_, ?_⟩⟩
    · simpa [sys] using hz_cd
    · simp [sys, hz_deriv t ht]
    · simp [sys]
  have ht1 : (1 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr zero_le_one
  have hne10 : (1 : Matrix (Fin 1) (Fin 1) ℝ) ≠ 0 := by
    intro h; have h0 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) h; simp at h0
  refine ⟨sys, u, z, z, hne10, hne10, hne10, hsol, ht1, ?_⟩
  rw [hsol.derivWithin_hamiltonian ht1]
  have hW0 : sys.dissipationW = 0 := by
    simp [PHDescriptorSystem.dissipationW, dissipationBlock, sys]
  have hdot : RCLike.re (star (u 1).ofLp ⬝ᵥ (z 1).ofLp) = 1 := by simp [u, z, u₀, dotProduct]
  rw [hW0, CFC.sqrt_zero, map_zero, LinearMap.zero_apply, norm_zero, hdot]; norm_num

private lemma finrank_graph_eq {K E : Type*} [DivisionRing K] [AddCommGroup E] [Module K E]
    (f : E →ₗ[K] E) : Module.finrank K f.graph = Module.finrank K E := by
  let φ : E →ₗ[K] E × E := LinearMap.prod LinearMap.id f
  have hφ_inj : Function.Injective φ := fun x y hxy ↦ congrArg Prod.fst hxy
  have hφ_ran : LinearMap.range φ = f.graph := by ext ⟨a, b⟩; simp [φ, eq_comm]
  rw [← hφ_ran]; exact LinearMap.finrank_range_of_inj hφ_inj

section HarmonicOscillatorWitnesses

variable (𝕜 : Type*) [RCLike 𝕜]

private def sympJ2 : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![0, 1], ![-1, 0]]
private def dampR2 : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![0, 0], ![0, 1]]

private lemma skew_sympJ2 : (sympJ2 𝕜)ᴴ = -sympJ2 𝕜 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sympJ2]
private lemma herm_dampR2 : (dampR2 𝕜).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dampR2]

private lemma posSemidef_dampR2_block :
    (dissipationBlock (1 : Matrix (Fin 2) (Fin 2) 𝕜) (dampR2 𝕜)
      (0 : Matrix (Fin 2) (Fin 2) 𝕜) (1 : Matrix (Fin 2) (Fin 2) 𝕜)).PosSemidef := by
  let M : Matrix (Fin (2 + 2)) (Fin (2 + 2)) 𝕜 :=
    fromBlocksFin (dampR2 𝕜) 0 0 (1 : Matrix (Fin 2) (Fin 2) 𝕜)
  have hR_idem : dampR2 𝕜 * dampR2 𝕜 = dampR2 𝕜 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [dampR2, Matrix.mul_apply]
  have heq : dissipationBlock (1 : Matrix (Fin 2) (Fin 2) 𝕜) (dampR2 𝕜)
      (0 : Matrix (Fin 2) (Fin 2) 𝕜) (1 : Matrix (Fin 2) (Fin 2) 𝕜) = Mᴴ * M := by
    dsimp only [dissipationBlock, M]
    simp only [Matrix.conjTranspose_one, Matrix.conjTranspose_zero, fromBlocksFin_one,
      Matrix.one_mul, Matrix.mul_one]
    rw [conjTranspose_fromBlocksFin, (herm_dampR2 𝕜).eq, fromBlocksFin_mul_fromBlocksFin]
    simp [hR_idem]
  rw [heq]; exact Matrix.posSemidef_conjTranspose_mul_self M

/-- Concrete non-degenerate `2 × 2` damped driven harmonic oscillator as a
`PHDescriptorSystem 𝕜 2 2`. -/
def dampedOscillatorDescriptor : PHDescriptorSystem 𝕜 2 2 :=
  { E := 1, J := sympJ2 𝕜, R := dampR2 𝕜, Q := 1, B := 1, P := 0, S := 1, N := sympJ2 𝕜
    conjTranspose_E_mul_Q := by simp
    skew_J := skew_sympJ2 𝕜, skew_N := skew_sympJ2 𝕜, herm_R := herm_dampR2 𝕜
    herm_S := Matrix.isHermitian_one
    posSemidef_W := posSemidef_dampR2_block 𝕜 }

/-- Non-degeneracy and explicit nonzero steady-state trajectory `(u, z, y)` for
`Papers.arxiv_2305_08270.dampedOscillatorDescriptor`. -/
theorem exists_isSolution_dampedOscillatorDescriptor :
    (dampedOscillatorDescriptor 𝕜).J ≠ 0 ∧ (dampedOscillatorDescriptor 𝕜).R ≠ 0 ∧
      ∃ (u z y : ℝ → EuclideanSpace 𝕜 (Fin 2)),
        z 0 ≠ 0 ∧ u 0 ≠ 0 ∧ (dampedOscillatorDescriptor 𝕜).IsSolution u z y := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) 𝕜 ↦ M 0 1) h
    simp [dampedOscillatorDescriptor, sympJ2] at h0
  · intro h; have h1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) 𝕜 ↦ M 1 1) h
    simp [dampedOscillatorDescriptor, dampR2] at h1
  · let u : ℝ → EuclideanSpace 𝕜 (Fin 2) := fun _ ↦ WithLp.toLp 2 ![0, 1]
    let z : ℝ → EuclideanSpace 𝕜 (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, 0]
    let y : ℝ → EuclideanSpace 𝕜 (Fin 2) := fun _ ↦ WithLp.toLp 2 ![2, 1]
    refine ⟨u, z, y, ?_, ?_, continuousOn_const, continuousOn_const, continuousOn_const, ?_,
      fun t ht ↦ ⟨?_, ?_⟩⟩
    · intro h; have h0 := congrArg (fun v : EuclideanSpace 𝕜 (Fin 2) ↦ v.ofLp 0) h; simp [z] at h0
    · intro h; have h1 := congrArg (fun v : EuclideanSpace 𝕜 (Fin 2) ↦ v.ofLp 1) h; simp [u] at h1
    · simpa [dampedOscillatorDescriptor] using
        (contDiffOn_const (c := WithLp.toLp 2 (![1, 0] : Fin 2 → 𝕜)))
    · have hconst : (fun s ↦ Matrix.toEuclideanLin (dampedOscillatorDescriptor 𝕜).E (z s)) =
          fun _ ↦ z 0 := by ext s i; simp [dampedOscillatorDescriptor, z]
      rw [hconst, (hasDerivWithinAt_const t (Set.Ici (0 : ℝ)) (z 0)).derivWithin
        (uniqueDiffOn_Ici 0 t ht)]
      ext i; fin_cases i <;>
        simp [dampedOscillatorDescriptor, sympJ2, dampR2, u, z, Matrix.toLpLin_apply]
    · ext i; fin_cases i
      · simp [dampedOscillatorDescriptor, sympJ2, u, z, y, Matrix.toLpLin_apply]; norm_num
      · simp [dampedOscillatorDescriptor, sympJ2, u, z, y, Matrix.toLpLin_apply]

omit [RCLike 𝕜] in
private def oscPortCoupling : Matrix (Fin (2 + 2)) (Fin 2) 𝕜 :=
  fun i j ↦ if (i : ℕ) = (j : ℕ) then -1 else 0

private def oscDiracMatrix : Matrix (Fin (2 + 2 + 2)) (Fin (2 + 2 + 2)) 𝕜 :=
  fromBlocksFin
    (fromBlocksFin (-sympJ2 𝕜) (1 : Matrix (Fin 2) (Fin 2) 𝕜) (-1) 0)
    (oscPortCoupling 𝕜) (-(oscPortCoupling 𝕜)ᴴ) (sympJ2 𝕜)

private lemma skew_oscDiracMatrix : oscDiracMatrix 𝕜 = -(oscDiracMatrix 𝕜)ᴴ := by
  have hJ : (-sympJ2 𝕜)ᴴ = sympJ2 𝕜 := by rw [Matrix.conjTranspose_neg, skew_sympJ2 𝕜, neg_neg]
  rw [oscDiracMatrix, conjTranspose_fromBlocksFin, conjTranspose_fromBlocksFin,
    fromBlocksFin_neg, fromBlocksFin_neg]
  simp [hJ, skew_sympJ2 𝕜]

/-- Concrete non-degenerate `2 × 2` damped driven harmonic oscillator as a
`GeometricPHSystem 𝕜 2 2 2`. -/
noncomputable def dampedOscillatorGeometric : GeometricPHSystem 𝕜 2 2 2 where
  dirac := (Matrix.toEuclideanLin (oscDiracMatrix 𝕜)).graph.relInv
  lagrange := (Matrix.toEuclideanLin (Matrix.of ![![(1 : 𝕜), 0], ![0, 2]])).graph
  resistive := (Matrix.toEuclideanLin (-dampR2 𝕜)).graph
  is_dirac := by
    rw [Submodule.isDiracRelation_relInv_iff, Submodule.isDiracRelation_iff,
      Submodule.relAdj_graph, Submodule.relNeg_graph,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← map_neg]
    exact congrArg (fun M ↦ (Matrix.toEuclideanLin M).graph) (skew_oscDiracMatrix 𝕜)
  is_lagrange := by
    rw [Submodule.isLagrangeRelation_iff, Submodule.relAdj_graph,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    refine congrArg (fun M ↦ (Matrix.toEuclideanLin M).graph) ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp
  is_maximal_resistive := by
    rw [Submodule.isMaximalResistiveRelation_iff_finrank, Submodule.isResistiveRelation_iff]
    refine ⟨⟨?_, fun p hp ↦ ?_⟩, finrank_graph_eq _⟩
    · rw [Submodule.relAdj_graph, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        Matrix.conjTranspose_neg, (herm_dampR2 𝕜).eq]
    · have hp' : p.2 = Matrix.toEuclideanLin (-dampR2 𝕜) p.1 := by simpa [eq_comm] using hp
      rw [hp', inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, Matrix.toLin'_apply]
      have hdot : star (Matrix.mulVec (-dampR2 𝕜) p.1.ofLp) ⬝ᵥ p.1.ofLp =
          -(star (p.1.ofLp 1) * p.1.ofLp 1) := by simp [dampR2, dotProduct]
      rw [hdot, neg_nonpos]; exact star_mul_self_nonneg (p.1.ofLp 1)

/-- Non-degeneracy and explicit nonzero steady-state trajectory `(u, x, y)` for
`Papers.arxiv_2305_08270.dampedOscillatorGeometric`. -/
theorem exists_isSolution_dampedOscillatorGeometric :
    (dampedOscillatorGeometric 𝕜).dirac ≠ ⊥ ∧
      (dampedOscillatorGeometric 𝕜).lagrange ≠ ⊥ ∧
      (dampedOscillatorGeometric 𝕜).resistive ≠ ⊥ ∧
      ∃ (u x y : ℝ → EuclideanSpace 𝕜 (Fin 2)),
        x 0 ≠ 0 ∧ u 0 ≠ 0 ∧ (dampedOscillatorGeometric 𝕜).IsSolution u x y := by
  have hfin2 : Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin 2)) = 2 := by simp
  have hfin6 : Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin (2 + 2 + 2))) = 6 := by simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hbot; have hd := (dampedOscillatorGeometric 𝕜).is_dirac.finrank_eq
    rw [hbot] at hd; simp [hfin6] at hd
  · intro hbot; have hl := (dampedOscillatorGeometric 𝕜).is_lagrange.finrank_eq
    rw [hbot] at hl; simp [hfin2] at hl
  · intro hbot; have hr := (dampedOscillatorGeometric 𝕜).is_maximal_resistive.finrank_eq
    rw [hbot] at hr; simp [hfin2] at hr
  · let u : ℝ → EuclideanSpace 𝕜 (Fin 2) := fun _ ↦ WithLp.toLp 2 ![0, 1]
    let x : ℝ → EuclideanSpace 𝕜 (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, 0]
    let y : ℝ → EuclideanSpace 𝕜 (Fin 2) := fun _ ↦ WithLp.toLp 2 ![2, 0]
    let fR : ℝ → EuclideanSpace 𝕜 (Fin 2) := fun _ ↦ WithLp.toLp 2 ![-1, 0]
    let eR : ℝ → EuclideanSpace 𝕜 (Fin 2) := fun _ ↦ 0
    let eL : ℝ → EuclideanSpace 𝕜 (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, 0]
    refine ⟨u, x, y, ?_, ?_, fR, eR, eL,
      continuousOn_const, contDiffOn_const, continuousOn_const,
      continuousOn_const, continuousOn_const, continuousOn_const, fun t ht ↦ ⟨?_, ?_, ?_⟩⟩
    · intro h; have h0 := congrArg (fun v : EuclideanSpace 𝕜 (Fin 2) ↦ v.ofLp 0) h; simp [x] at h0
    · intro h; have h1 := congrArg (fun v : EuclideanSpace 𝕜 (Fin 2) ↦ v.ofLp 1) h; simp [u] at h1
    · rw [dampedOscillatorGeometric, Submodule.mem_relInv, LinearMap.mem_graph_iff]
      have hx' : derivWithin x (Set.Ici 0) t = 0 :=
        (hasDerivWithinAt_const t (Set.Ici (0 : ℝ)) _).derivWithin (uniqueDiffOn_Ici 0 t ht)
      have hpc : Matrix.toEuclideanLin (oscPortCoupling 𝕜) (u t) = euclidAppend₂ (-u t) 0 := by
        ext i; fin_cases i <;>
          simp [oscPortCoupling, u, euclidAppend₂, Fin.addCases, Matrix.toLpLin_apply,
            Matrix.mulVec, dotProduct]
      have hpcT : Matrix.toEuclideanLin (-(oscPortCoupling 𝕜)ᴴ) (euclidAppend₂ (eL t) (eR t)) =
          eL t := by
        ext j; fin_cases j <;>
          simp [oscPortCoupling, eL, eR, euclidAppend₂, Fin.addCases, Matrix.toLpLin_apply,
            Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      dsimp only
      rw [hx', neg_zero, oscDiracMatrix, euclidAppend₃_def, euclidAppend₃_def,
        toEuclideanLin_fromBlocksFin_euclidAppend₂, toEuclideanLin_fromBlocksFin_euclidAppend₂,
        hpc, hpcT, ← euclidAppend₂_add]
      refine euclidAppend₂_inj.mpr ⟨euclidAppend₂_inj.mpr ⟨?_, ?_⟩, ?_⟩
      · ext i; fin_cases i <;> simp [sympJ2, u, eL, eR, Matrix.toLpLin_apply]
      · ext i; fin_cases i <;> simp [fR, eL, eR]
      · ext i; fin_cases i
        · simp [sympJ2, u, y, eL, Matrix.toLpLin_apply]; norm_num
        · simp [sympJ2, u, y, eL, Matrix.toLpLin_apply]
    · rw [dampedOscillatorGeometric, LinearMap.mem_graph_iff]
      ext i; fin_cases i <;> simp [x, eL, Matrix.toLpLin_apply]
    · rw [dampedOscillatorGeometric, LinearMap.mem_graph_iff]
      ext i; fin_cases i <;> simp [dampR2, fR, eR, Matrix.toLpLin_apply]

end HarmonicOscillatorWitnesses

end Papers.arxiv_2305_08270
