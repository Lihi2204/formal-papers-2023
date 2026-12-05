module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Brearley, Sylvain Laizet, "Quantum
   Algorithm for Solving the Advection Equation using Hamiltonian Simulation", arXiv:2312.09784,
   https://arxiv.org/abs/2312.09784, DOI: https://doi.org/10.1103/PhysRevA.110.012430. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Bipartite
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Circulant

import Mathlib.Tactic.Ring

/-!
# Core Definitions for Quantum Advection via Hamiltonian Simulation

This module defines the discrete finite-difference operators, block-encoded Hamiltonian embedding,
unitary time-step evolution, ancilla-postselected quantum states, error matrices, and laminar
channel-flow analytical profiles for Peter Brearley and Sylvain Laizet,
*"Quantum Algorithm for Solving the Advection Equation using Hamiltonian Simulation"*
(`arXiv:2312.09784`, Phys. Rev. A 110, 012430 (2024)).

## Main definitions

* `centralDiffOperator`: 1D periodic second-order central finite-difference operator `M`
  (Eq. (2), `main.tex:104-107`).
* `advectionMatrix`: 1D periodic forward-time central-space advection matrix `A`
  (Eqs. (3)-(5), `main.tex:122-140`).
* `heatMatrix`: 1D periodic forward-time central-space heat-equation matrix
  (Section III.D, `main.tex:307`).
* `matrixSparsity`: maximum number of nonzero entries in any row or column of a matrix
  (`main.tex:142, 357`).
* `hamiltonianEmbedding` and `omegaOperator`: Gingrich-Williams block-encoded Hamiltonian `H` and
  unitary evolution operator `Ω = exp(-i H θ)` (Eqs. (6)-(7), `main.tex:153-169`).
* `approxA`, `approxI`, `approxILeft`: blocks `Ã = Ω₀₁`, `Ĩ = Ω₁₁`, and `Ω₀₀` of `Ω`
  (Eqs. (8)-(9), `main.tex:171-193`).
* `evolveState`, `stepSuccessProb`, `minSuccessProb`: bipartite ancilla-solution state
  `Ω |1⟩|φ⟩`, single-step postselection probability `‖Ã |φ⟩‖²`, and worst-case probability
  `P_min = 1 - ‖Ĩ‖²` (Eqs. (9), (16), `main.tex:184-200, 260-268`).
* `advectionErrorMatrixA`, `advectionErrorMatrixI`, `advectionOverallErrorPerTime`: 4x4
  advection error matrices `E_A`, `E_I` and overall error bound `ε / T`
  (Eqs. (11)-(17), `main.tex:218-297`).
* `heatErrorMatrixA`, `heatErrorMatrixI`, `heatOverallErrorPerTime`: 4x4 heat-equation error
  matrices and overall error bound `ε / T` (Eq. (19), `main.tex:307-325`).
* `poiseuilleCFL`, `channelInitial`, `channelAnalytical`: plane Poiseuille CFL profile and
  normalized analytical solution for 2D laminar channel flow (Eqs. (22)-(24), `main.tex:377-406`).
-/

public section

namespace Papers.arxiv_2312_09784

open scoped Matrix

section FiniteDifferenceOperators

/-- Generating vector for the 1D periodic second-order central finite-difference operator `M`
with velocity `u` and grid spacing `dx`: `(M φ)_m = -u (φ_{m+1} - φ_{m-1}) / (2 dx)`. -/
noncomputable def centralDiffRow (N : ℕ) [NeZero N] (u dx : ℝ) : Fin N → ℂ :=
  (Pi.single (-1 : Fin N) (-((u / (2 * dx) : ℝ) : ℂ)) : Fin N → ℂ) +
    (Pi.single (1 : Fin N) (((u / (2 * dx) : ℝ) : ℂ)) : Fin N → ℂ)

/-- The `N × N` 1D periodic second-order central finite-difference operator `M` from Eq. (2)
(`main.tex:104-107`). -/
noncomputable def centralDiffOperator (N : ℕ) [NeZero N] (u dx : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.circulant (centralDiffRow N u dx)

/-- Generating vector for the 1D periodic forward-time central-space advection matrix `A`
with CFL number `r = u Δt / Δx` from Eq. (5) (`main.tex:132-140`). -/
noncomputable def advectionRow (N : ℕ) [NeZero N] (r : ℝ) : Fin N → ℂ :=
  (Pi.single (0 : Fin N) (1 : ℂ) : Fin N → ℂ) +
    (Pi.single (-1 : Fin N) (-((r / 2 : ℝ) : ℂ)) : Fin N → ℂ) +
    (Pi.single (1 : Fin N) (((r / 2 : ℝ) : ℂ)) : Fin N → ℂ)

/-- The `N × N` 1D periodic forward-time central-space advection time-marching matrix `A`
from Eq. (5) (`main.tex:132-140`). -/
noncomputable def advectionMatrix (N : ℕ) [NeZero N] (r : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.circulant (advectionRow N r)

/-- Generating vector for the 1D periodic forward-time central-space heat-equation matrix
with `[d_{-1}, d_0, d_1] = [r_h, 1 - 2 r_h, r_h]` from Section III.D (`main.tex:307`). -/
noncomputable def heatRow (N : ℕ) [NeZero N] (rh : ℝ) : Fin N → ℂ :=
  (Pi.single (0 : Fin N) (((1 - 2 * rh : ℝ) : ℂ)) : Fin N → ℂ) +
    (Pi.single (-1 : Fin N) ((rh : ℂ)) : Fin N → ℂ) +
    (Pi.single (1 : Fin N) ((rh : ℂ)) : Fin N → ℂ)

/-- The `N × N` 1D periodic explicit heat-equation time-marching matrix from Section III.D
(`main.tex:307`). -/
noncomputable def heatMatrix (N : ℕ) [NeZero N] (rh : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.circulant (heatRow N rh)

/-- Row sparsity of a matrix: the maximum number of nonzero entries in any row. -/
noncomputable def matrixRowSparsity {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) : ℕ := by
  classical
  exact Finset.univ.sup fun i ↦ (Finset.univ.filter fun j ↦ A i j ≠ 0).card

/-- Matrix sparsity (maximum number of nonzero entries in any row or column), as used in
Sections II and IV (`main.tex:142, 353-357`). -/
noncomputable def matrixSparsity {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) : ℕ :=
  max (matrixRowSparsity A) (matrixRowSparsity Aᵀ)

/-- Evaluation of `centralDiffRow` at index `i`. -/
theorem centralDiffRow_apply (N : ℕ) [NeZero N] (u dx : ℝ) (i : Fin N) :
    centralDiffRow N u dx i =
      (if i = -1 then -((u / (2 * dx) : ℝ) : ℂ) else 0) +
        (if i = 1 then ((u / (2 * dx) : ℝ) : ℂ) else 0) := by
  simp [centralDiffRow, Pi.single_apply]

/-- `centralDiffOperator` is the circulant matrix of `centralDiffRow`. -/
theorem centralDiffOperator_eq_circulant (N : ℕ) [NeZero N] (u dx : ℝ) :
    centralDiffOperator N u dx = Matrix.circulant (centralDiffRow N u dx) := by rfl

/-- Evaluation of `advectionRow` at index `i`. -/
theorem advectionRow_apply (N : ℕ) [NeZero N] (r : ℝ) (i : Fin N) :
    advectionRow N r i =
      (if i = 0 then (1 : ℂ) else 0) +
        (if i = -1 then -((r / 2 : ℝ) : ℂ) else 0) +
        (if i = 1 then ((r / 2 : ℝ) : ℂ) else 0) := by
  simp [advectionRow, Pi.single_apply]

/-- `advectionMatrix` is the circulant matrix of `advectionRow`. -/
theorem advectionMatrix_eq_circulant (N : ℕ) [NeZero N] (r : ℝ) :
    advectionMatrix N r = Matrix.circulant (advectionRow N r) := by rfl

/-- Evaluation of `heatRow` at index `i`. -/
theorem heatRow_apply (N : ℕ) [NeZero N] (rh : ℝ) (i : Fin N) :
    heatRow N rh i =
      (if i = 0 then ((1 - 2 * rh : ℝ) : ℂ) else 0) +
        (if i = -1 then (rh : ℂ) else 0) +
        (if i = 1 then (rh : ℂ) else 0) := by
  simp [heatRow, Pi.single_apply]

/-- `heatMatrix` is the circulant matrix of `heatRow`. -/
theorem heatMatrix_eq_circulant (N : ℕ) [NeZero N] (rh : ℝ) :
    heatMatrix N rh = Matrix.circulant (heatRow N rh) := by rfl

/-- `matrixSparsity` is the maximum of row sparsity and column (transpose row) sparsity. -/
theorem matrixSparsity_eq_max {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    matrixSparsity A = max (matrixRowSparsity A) (matrixRowSparsity Aᵀ) := by rfl

/-- Characterization of `matrixRowSparsity` via `Finset.univ.sup`. -/
theorem matrixRowSparsity_eq_sup {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ)
    [∀ i j, Decidable (A i j ≠ 0)] :
    matrixRowSparsity A =
      Finset.univ.sup fun i ↦ (Finset.univ.filter fun j ↦ A i j ≠ 0).card := by
  classical
  simp only [matrixRowSparsity]
  congr 1; ext i; congr 1; ext j; simp

/-- The `N × N` advection matrix satisfies `A(u Δt / Δx) = I + Δt M` (Eqs. (3)-(5)). -/
theorem advectionMatrix_eq_one_add_smul_centralDiff (N : ℕ) [NeZero N] (u dt dx : ℝ) :
    advectionMatrix N (u * dt / dx) =
      (1 : Matrix (Fin N) (Fin N) ℂ) + (dt : ℂ) • centralDiffOperator N u dx := by
  rw [advectionMatrix, centralDiffOperator, ← Matrix.circulant_single_one ℂ (Fin N),
    ← Matrix.circulant_smul, ← Matrix.circulant_add]
  congr 1
  ext i
  simp only [advectionRow, centralDiffRow, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Pi.single_apply, add_assoc]
  congr 1
  split_ifs <;> push_cast <;> ring

/-- Entrywise action of the 1D periodic forward-time central-space advection matrix `A`
recovers Eq. (3) (`main.tex:122-128`): `(A φ)_m = φ_m - (r/2)(φ_{m+1} - φ_{m-1})`. -/
theorem advectionMatrix_mulVec_apply (N : ℕ) [NeZero N] (r : ℝ) (φ : Fin N → ℂ) (m : Fin N) :
    (advectionMatrix N r *ᵥ φ) m =
      φ m - ((r / 2 : ℝ) : ℂ) * (φ (m + 1) - φ (m - 1)) := by
  simp only [advectionMatrix, Matrix.mulVec, dotProduct, Matrix.circulant_apply, advectionRow,
    Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have h0 : ∑ x : Fin N, (Pi.single (0 : Fin N) (1 : ℂ) : Fin N → ℂ) (m - x) * φ x = φ m := by
    rw [Finset.sum_eq_single m]
    · simp
    · intro b _ hbm
      have hne : m - b ≠ 0 := sub_ne_zero.mpr hbm.symm
      simp [Pi.single_eq_of_ne hne]
    · intro hm; exact absurd (Finset.mem_univ m) hm
  have hneg : ∑ x : Fin N,
      (Pi.single (-1 : Fin N) (-((r / 2 : ℝ) : ℂ)) : Fin N → ℂ) (m - x) * φ x =
      -((r / 2 : ℝ) : ℂ) * φ (m + 1) := by
    rw [Finset.sum_eq_single (m + 1)]
    · simp
    · intro b _ hbm
      have hne : m - b ≠ -1 := by
        intro h
        apply hbm
        calc b = m - (m - b) := by abel
          _ = m - (-1) := by rw [h]
          _ = m + 1 := by abel
      simp [Pi.single_eq_of_ne hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hpos : ∑ x : Fin N,
      (Pi.single (1 : Fin N) (((r / 2 : ℝ) : ℂ)) : Fin N → ℂ) (m - x) * φ x =
      ((r / 2 : ℝ) : ℂ) * φ (m - 1) := by
    rw [Finset.sum_eq_single (m - 1)]
    · simp
    · intro b _ hbm
      have hne : m - b ≠ 1 := by
        intro h
        apply hbm
        calc b = m - (m - b) := by abel
          _ = m - 1 := by rw [h]
      simp [Pi.single_eq_of_ne hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [h0, hneg, hpos]
  ring

/-- Entrywise action of the 1D periodic heat-equation matrix `A_heat`
(Section III.D, `main.tex:307`): `(A_heat φ)_m = (1 - 2 r_h) φ_m + r_h (φ_{m+1} + φ_{m-1})`. -/
theorem heatMatrix_mulVec_apply (N : ℕ) [NeZero N] (rh : ℝ) (φ : Fin N → ℂ) (m : Fin N) :
    (heatMatrix N rh *ᵥ φ) m =
      ((1 - 2 * rh : ℝ) : ℂ) * φ m + (rh : ℂ) * (φ (m + 1) + φ (m - 1)) := by
  simp only [heatMatrix, Matrix.mulVec, dotProduct, Matrix.circulant_apply, heatRow,
    Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have h0 : ∑ x : Fin N,
      (Pi.single (0 : Fin N) (((1 - 2 * rh : ℝ) : ℂ)) : Fin N → ℂ) (m - x) * φ x =
      ((1 - 2 * rh : ℝ) : ℂ) * φ m := by
    rw [Finset.sum_eq_single m]
    · simp
    · intro b _ hbm
      have hne : m - b ≠ 0 := sub_ne_zero.mpr hbm.symm
      simp [Pi.single_eq_of_ne hne]
    · intro hm; exact absurd (Finset.mem_univ m) hm
  have hneg : ∑ x : Fin N,
      (Pi.single (-1 : Fin N) (rh : ℂ) : Fin N → ℂ) (m - x) * φ x =
      (rh : ℂ) * φ (m + 1) := by
    rw [Finset.sum_eq_single (m + 1)]
    · simp
    · intro b _ hbm
      have hne : m - b ≠ -1 := by
        intro h
        apply hbm
        calc b = m - (m - b) := by abel
          _ = m - (-1) := by rw [h]
          _ = m + 1 := by abel
      simp [Pi.single_eq_of_ne hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hpos : ∑ x : Fin N,
      (Pi.single (1 : Fin N) (rh : ℂ) : Fin N → ℂ) (m - x) * φ x =
      (rh : ℂ) * φ (m - 1) := by
    rw [Finset.sum_eq_single (m - 1)]
    · simp
    · intro b _ hbm
      have hne : m - b ≠ 1 := by
        intro h
        apply hbm
        calc b = m - (m - b) := by abel
          _ = m - 1 := by rw [h]
      simp [Pi.single_eq_of_ne hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [h0, hneg, hpos]
  ring

end FiniteDifferenceOperators

section BasicBlockDefs

variable {n : Type*}

/-- The block-encoded Hermitian Hamiltonian `H = [[0, i A], [-i A†, 0]]` from Eq. (6)
(`main.tex:153-159`), following Gingrich and Williams (2004). -/
def hamiltonianEmbedding (A : Matrix n n ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  Matrix.fromBlocks 0 (Complex.I • A) ((-Complex.I) • Aᴴ) 0

/-- Block-matrix expansion of `hamiltonianEmbedding A`. -/
theorem hamiltonianEmbedding_eq_fromBlocks (A : Matrix n n ℂ) :
    hamiltonianEmbedding A = Matrix.fromBlocks 0 (Complex.I • A) ((-Complex.I) • Aᴴ) 0 := by rfl

/-- Top-left block of `hamiltonianEmbedding A` is `0`. -/
@[simp]
theorem hamiltonianEmbedding_toBlocks₁₁ (A : Matrix n n ℂ) :
    (hamiltonianEmbedding A).toBlocks₁₁ = 0 := by
  exact Matrix.toBlocks_fromBlocks₁₁ _ _ _ _

/-- Top-right block of `hamiltonianEmbedding A` is `i • A`. -/
@[simp]
theorem hamiltonianEmbedding_toBlocks₁₂ (A : Matrix n n ℂ) :
    (hamiltonianEmbedding A).toBlocks₁₂ = Complex.I • A := by
  exact Matrix.toBlocks_fromBlocks₁₂ _ _ _ _

/-- Bottom-left block of `hamiltonianEmbedding A` is `(-i) • Aᴴ`. -/
@[simp]
theorem hamiltonianEmbedding_toBlocks₂₁ (A : Matrix n n ℂ) :
    (hamiltonianEmbedding A).toBlocks₂₁ = (-Complex.I) • Aᴴ := by
  exact Matrix.toBlocks_fromBlocks₂₁ _ _ _ _

/-- Bottom-right block of `hamiltonianEmbedding A` is `0`. -/
@[simp]
theorem hamiltonianEmbedding_toBlocks₂₂ (A : Matrix n n ℂ) :
    (hamiltonianEmbedding A).toBlocks₂₂ = 0 := by
  exact Matrix.toBlocks_fromBlocks₂₂ _ _ _ _

/-- Canonical equivalence identifying the ancilla-plus-solution basis `Fin 2 × n` with `n ⊕ n`,
mapping `(0, i) ↦ inl i` (ancilla `|0⟩`) and `(1, i) ↦ inr i` (ancilla `|1⟩`). -/
def ancillaEquiv (n : Type*) : Fin 2 × n ≃ n ⊕ n where
  toFun p := if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2
  invFun
    | Sum.inl i => (0, i)
    | Sum.inr i => (1, i)
  left_inv p := by
    rcases p with ⟨k, i⟩
    fin_cases k <;> rfl
  right_inv s := by
    cases s <;> rfl

/-- Evaluation of `ancillaEquiv` on `(0, i)`. -/
@[simp]
theorem ancillaEquiv_zero (i : n) : ancillaEquiv n (0, i) = Sum.inl i := by rfl

/-- Evaluation of `ancillaEquiv` on `(1, i)`. -/
@[simp]
theorem ancillaEquiv_one (i : n) : ancillaEquiv n (1, i) = Sum.inr i := by rfl

/-- Evaluation of `(ancillaEquiv n).symm` on `Sum.inl i`. -/
@[simp]
theorem ancillaEquiv_symm_inl (i : n) : (ancillaEquiv n).symm (Sum.inl i) = (0, i) := by rfl

/-- Evaluation of `(ancillaEquiv n).symm` on `Sum.inr i`. -/
@[simp]
theorem ancillaEquiv_symm_inr (i : n) : (ancillaEquiv n).symm (Sum.inr i) = (1, i) := by rfl

end BasicBlockDefs

section HamiltonianEmbeddingDefs

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The unitary evolution operator `Ω = exp(-i H θ)` from Eq. (7) (`main.tex:162-169`). -/
noncomputable def omegaOperator (A : Matrix n n ℂ) (θ : ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  NormedSpace.exp ((-Complex.I * (θ : ℂ)) • hamiltonianEmbedding A)

/-- Exponential formula for `omegaOperator`. -/
theorem omegaOperator_eq_exp (A : Matrix n n ℂ) (θ : ℝ) :
    omegaOperator A θ = NormedSpace.exp ((-Complex.I * (θ : ℂ)) • hamiltonianEmbedding A) := by
  rfl

/-- The top-right block `Ã = Ω₀₁` of `Ω = exp(-i H θ)` (Eq. (8), `main.tex:178-182`). -/
noncomputable def approxA (A : Matrix n n ℂ) (θ : ℝ) : Matrix n n ℂ :=
  (omegaOperator A θ).toBlocks₁₂

/-- `approxA A θ` is the top-right block of `omegaOperator A θ`. -/
theorem approxA_eq_toBlocks₁₂ (A : Matrix n n ℂ) (θ : ℝ) :
    approxA A θ = (omegaOperator A θ).toBlocks₁₂ := by rfl

/-- The top-left block `Ω₀₀ = cos(θ √(A A†))` of `Ω = exp(-i H θ)` (Eq. (8), `main.tex:178-182`). -/
noncomputable def approxILeft (A : Matrix n n ℂ) (θ : ℝ) : Matrix n n ℂ :=
  (omegaOperator A θ).toBlocks₁₁

/-- `approxILeft A θ` is the top-left block of `omegaOperator A θ`. -/
theorem approxILeft_eq_toBlocks₁₁ (A : Matrix n n ℂ) (θ : ℝ) :
    approxILeft A θ = (omegaOperator A θ).toBlocks₁₁ := by rfl

/-- The bottom-right block `Ĩ = Ω₁₁ = cos(θ √(A† A))` of `Ω = exp(-i H θ)`, which acts on the
solution register upon postselection failure in Eq. (9) (`main.tex:184-193`) and coincides with
`approxILeft A θ` whenever `A` is normal. -/
noncomputable def approxI (A : Matrix n n ℂ) (θ : ℝ) : Matrix n n ℂ :=
  (omegaOperator A θ).toBlocks₂₂

/-- `approxI A θ` is the bottom-right block of `omegaOperator A θ`. -/
theorem approxI_eq_toBlocks₂₂ (A : Matrix n n ℂ) (θ : ℝ) :
    approxI A θ = (omegaOperator A θ).toBlocks₂₂ := by rfl

/-- The unitary operator `Ω = exp(-i H θ)` reindexed to the bipartite register `Fin 2 × n`. -/
noncomputable def omegaBipartite (A : Matrix n n ℂ) (θ : ℝ) :
    Matrix (Fin 2 × n) (Fin 2 × n) ℂ :=
  (omegaOperator A θ).reindex (ancillaEquiv n).symm (ancillaEquiv n).symm

/-- Reindexing formula for `omegaBipartite`. -/
theorem omegaBipartite_eq_reindex (A : Matrix n n ℂ) (θ : ℝ) :
    omegaBipartite A θ =
      (omegaOperator A θ).reindex (ancillaEquiv n).symm (ancillaEquiv n).symm := by rfl

/-- Single-step quantum state evolution `Ω (|1⟩ ⊗ |φ⟩)` on the bipartite ancilla-solution
Hilbert space `EuclideanSpace ℂ (Fin 2 × n)` from Eq. (9) (`main.tex:184-193`). -/
noncomputable def evolveState (A : Matrix n n ℂ) (θ : ℝ) (φ : EuclideanSpace ℂ n) :
    EuclideanSpace ℂ (Fin 2 × n) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (omegaBipartite A θ)
    (Cslib.Quantum.prodState (Cslib.Quantum.ket 1) φ)

/-- Action formula for `evolveState`. -/
theorem evolveState_eq_toEuclideanCLM (A : Matrix n n ℂ) (θ : ℝ) (φ : EuclideanSpace ℂ n) :
    evolveState A θ φ =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (omegaBipartite A θ)
        (Cslib.Quantum.prodState (Cslib.Quantum.ket 1) φ) := by rfl

/-- Single-step postselection success probability `P(φ) = ‖Ã |φ⟩‖²` (Section III.B,
`main.tex:260`). -/
noncomputable def stepSuccessProb (A : Matrix n n ℂ) (θ : ℝ) (φ : EuclideanSpace ℂ n) : ℝ :=
  ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (approxA A θ) φ‖ ^ 2

/-- Norm-squared formula for `stepSuccessProb`. -/
theorem stepSuccessProb_eq_norm_sq (A : Matrix n n ℂ) (θ : ℝ) (φ : EuclideanSpace ℂ n) :
    stepSuccessProb A θ φ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (approxA A θ) φ‖ ^ 2 := by rfl

/-- Worst-case single-step postselection success probability `P_min = 1 - ‖Ĩ‖₂²` (Section III.B,
`main.tex:260`). -/
noncomputable def minSuccessProb (A : Matrix n n ℂ) (θ : ℝ) : ℝ :=
  1 - ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (approxI A θ)‖ ^ 2

/-- Operator-norm formula for `minSuccessProb`. -/
theorem minSuccessProb_eq_one_sub_norm_sq (A : Matrix n n ℂ) (θ : ℝ) :
    minSuccessProb A θ = 1 - ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (approxI A θ)‖ ^ 2 := by rfl

end HamiltonianEmbeddingDefs

section ErrorAnalysisDefs

/-- The 4x4 advection error matrix `E_A = (Ã)_{0,0} A - Ã` quantifying relative error of `Ã`
against `A` scaled to match the main diagonal (Eq. (11), `main.tex:217-223`). -/
noncomputable def advectionErrorMatrixA (r θ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (approxA (advectionMatrix 4 r) θ 0 0) • advectionMatrix 4 r - approxA (advectionMatrix 4 r) θ

/-- Matrix-difference formula for `advectionErrorMatrixA`. -/
theorem advectionErrorMatrixA_eq_sub (r θ : ℝ) :
    advectionErrorMatrixA r θ =
      (approxA (advectionMatrix 4 r) θ 0 0) • advectionMatrix 4 r -
        approxA (advectionMatrix 4 r) θ := by rfl

/-- The 4x4 advection failed-step error matrix `E_I = (Ĩ)_{0,0} I - Ĩ` quantifying relative error
of `Ĩ` against the identity matrix (Eq. (14), `main.tex:236-242`). -/
noncomputable def advectionErrorMatrixI (r θ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (approxI (advectionMatrix 4 r) θ 0 0) • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
    approxI (advectionMatrix 4 r) θ

/-- Matrix-difference formula for `advectionErrorMatrixI`. -/
theorem advectionErrorMatrixI_eq_sub (r θ : ℝ) :
    advectionErrorMatrixI r θ =
      (approxI (advectionMatrix 4 r) θ 0 0) • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
        approxI (advectionMatrix 4 r) θ := by rfl

/-- Expected overall error bound per unit non-dimensional simulation time `ε / T` for the 4x4
advection algorithm: `(‖E_A‖₂ + ((1 - P_min) / P_min) ‖E_I‖₂) / r` (Eq. (17),
`main.tex:281-297`). -/
noncomputable def advectionOverallErrorPerTime (r θ : ℝ) : ℝ :=
  let P := minSuccessProb (advectionMatrix 4 r) θ
  (‖Matrix.toEuclideanCLM (𝕜 := ℂ) (advectionErrorMatrixA r θ)‖ +
      ((1 - P) / P) * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (advectionErrorMatrixI r θ)‖) / r

/-- Formula for `advectionOverallErrorPerTime`. -/
theorem advectionOverallErrorPerTime_eq_div (r θ : ℝ) :
    advectionOverallErrorPerTime r θ =
      (‖Matrix.toEuclideanCLM (𝕜 := ℂ) (advectionErrorMatrixA r θ)‖ +
          ((1 - minSuccessProb (advectionMatrix 4 r) θ) /
              minSuccessProb (advectionMatrix 4 r) θ) *
            ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (advectionErrorMatrixI r θ)‖) / r := by rfl

/-- The 4x4 heat-equation error matrix
`E_{A,heat} = ((Ã_heat)_{0,0} / (1 - 2 r_h)) A_heat - Ã_heat` matching the main diagonal of
`A_heat` (Section III.D, `main.tex:307-324`). -/
noncomputable def heatErrorMatrixA (rh θ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (approxA (heatMatrix 4 rh) θ 0 0 / ((1 - 2 * rh : ℝ) : ℂ)) • heatMatrix 4 rh -
    approxA (heatMatrix 4 rh) θ

/-- Matrix-difference formula for `heatErrorMatrixA`. -/
theorem heatErrorMatrixA_eq_sub (rh θ : ℝ) :
    heatErrorMatrixA rh θ =
      (approxA (heatMatrix 4 rh) θ 0 0 / ((1 - 2 * rh : ℝ) : ℂ)) • heatMatrix 4 rh -
        approxA (heatMatrix 4 rh) θ := by rfl

/-- The 4x4 heat-equation failed-step error matrix `E_{I,heat} = (Ĩ_heat)_{0,0} I - Ĩ_heat`
(Section III.D, `main.tex:307-324`). -/
noncomputable def heatErrorMatrixI (rh θ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (approxI (heatMatrix 4 rh) θ 0 0) • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
    approxI (heatMatrix 4 rh) θ

/-- Matrix-difference formula for `heatErrorMatrixI`. -/
theorem heatErrorMatrixI_eq_sub (rh θ : ℝ) :
    heatErrorMatrixI rh θ =
      (approxI (heatMatrix 4 rh) θ 0 0) • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
        approxI (heatMatrix 4 rh) θ := by rfl

/-- Expected overall error bound per unit non-dimensional simulation time `ε / T` for the 4x4
heat-equation algorithm: `(‖E_{A,heat}‖₂ + ((1 - P_min) / P_min) ‖E_{I,heat}‖₂) / r_h`
(Eq. (19), `main.tex:307-325`). -/
noncomputable def heatOverallErrorPerTime (rh θ : ℝ) : ℝ :=
  let P := minSuccessProb (heatMatrix 4 rh) θ
  (‖Matrix.toEuclideanCLM (𝕜 := ℂ) (heatErrorMatrixA rh θ)‖ +
      ((1 - P) / P) * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (heatErrorMatrixI rh θ)‖) / rh

/-- Formula for `heatOverallErrorPerTime`. -/
theorem heatOverallErrorPerTime_eq_div (rh θ : ℝ) :
    heatOverallErrorPerTime rh θ =
      (‖Matrix.toEuclideanCLM (𝕜 := ℂ) (heatErrorMatrixA rh θ)‖ +
          ((1 - minSuccessProb (heatMatrix 4 rh) θ) /
              minSuccessProb (heatMatrix 4 rh) θ) *
            ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (heatErrorMatrixI rh θ)‖) / rh := by rfl

end ErrorAnalysisDefs

section ChannelFlowDefs

/-- Parabolic plane Poiseuille CFL profile `r(y) = r_max (4 y (1 - y))` for laminar channel flow
on `0 ≤ y ≤ 1` (Eqs. (22)-(23), `main.tex:377-379`). -/
noncomputable def poiseuilleCFL (rmax y : ℝ) : ℝ :=
  rmax * (4 * y * (1 - y))

/-- Evaluation of `poiseuilleCFL`. -/
theorem poiseuilleCFL_eq (rmax y : ℝ) : poiseuilleCFL rmax y = rmax * (4 * y * (1 - y)) := by rfl

/-- Initial horizontal scalar profile `φ₀(x) = sin(2π x) + 1` for laminar channel flow
(Eq. (24), `main.tex:382-384`). -/
noncomputable def channelInitial (x : ℝ) : ℝ :=
  Real.sin (2 * Real.pi * x) + 1

/-- Evaluation of `channelInitial`. -/
theorem channelInitial_eq (x : ℝ) : channelInitial x = Real.sin (2 * Real.pi * x) + 1 := by rfl

/-- Normalized analytical solution `φ(x, y, t) = (sin(2π(x - u(y)t)) + 1) / √(3/2)` for the
2D laminar channel-flow advection problem (Eq. (25), `main.tex:404-406`). -/
noncomputable def channelAnalytical (u : ℝ → ℝ) (x y t : ℝ) : ℝ :=
  (Real.sin (2 * Real.pi * (x - u y * t)) + 1) / Real.sqrt (3 / 2)

/-- Evaluation of `channelAnalytical`. -/
theorem channelAnalytical_eq (u : ℝ → ℝ) (x y t : ℝ) :
    channelAnalytical u x y t =
      (Real.sin (2 * Real.pi * (x - u y * t)) + 1) / Real.sqrt (3 / 2) := by rfl

end ChannelFlowDefs

end Papers.arxiv_2312_09784
