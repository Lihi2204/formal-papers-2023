module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yutian Tao, Eftychios Sifakis, "A Symmetric
   Multigrid-Preconditioned Krylov Subspace Solver for Stokes Equations", arXiv:2312.10615,
   https://arxiv.org/abs/2312.10615, DOI: https://doi.org/10.1016/j.camwa.2024.08.018. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_10615.StationaryIteration
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# Symmetric Distributive Gauss-Seidel Smoother for Stokes Saddle-Point Systems

This module formalizes the Stokes saddle-point and penalty block matrices, the right- and
left-preconditioned distributive transformations, the point-wise distributive Gauss-Seidel (DGS)
sweep and its triangular forward-substitution equivalence, and the symmetry theorem for the
symmetric distributive Gauss-Seidel (sDGS) smoother of Tao and Sifakis (`arXiv:2312.10615`), proved
under standard Lean axioms.

## Main declarations

- `stokesSaddleMatrix`, `isSymm_stokesSaddleMatrix`: discrete Stokes saddle-point block matrix
  `Matrix.fromBlocks A Bᵀ B 0` and its symmetry when `A` is symmetric.
- `penaltyStokesMatrix`, `isSymm_penaltyStokesMatrix`: penalty-regularized Stokes preconditioner
  matrix `Matrix.fromBlocks A Bᵀ B (-γ • 1)` and its symmetry.
- `distributiveMatrix`, `stokesSaddleMatrix_mul_distributiveMatrix`,
  `stokesSaddleMatrix_mul_distributiveMatrix_of_comm`, `distributiveMatrix_transpose_mul_symm`:
  right-distributive transformation `Matrix.fromBlocks 1 (-Bᵀ) 0 (η • (B * Bᵀ))`, the transformed
  product `L * M`, its block lower-triangular simplification under discrete `Δ`-`∇` commutativity,
  and the left-distributive transpose identity `Mᵀ * L = (L * M)ᵀ`.
- `dgsDiag`, `dgsPointUpdate`, `dgsSweep`, `dgsForwardSub`,
  `dgsSweep_eq_add_mulVec_dgsForwardSub`, `mulVec_dgsForwardSub_eq_residual`,
  `dgsSweep_eq_residualStep`: point-wise DGS relaxation sweep and equivalence with triangular
  forward substitution `x + (M * Gtilde⁻¹) *ᵥ (b - L *ᵥ x)`.
- `dgsRightStep`, `dgsLeftStep`, `symDgsStep`, `symDgsSingleStepOp`, `symDgsPrecondOp`,
  `symDgsIter`, `symDgsStep_eq_residualStep`, `isSymm_symDgsSingleStepOp`, `symDgsIter_zero_init`,
  `isSymm_symDgsPrecondOp`, `symDgs_symmetric`: forward-and-reverse sDGS smoother and symmetry of
  the resulting `n`-step preconditioner operator from zero initial state.

## Source correspondence

- `MGPSQMR.tex` (`arXiv:2312.10615`):
  - Eq. at line 206: `stokesSaddleMatrix`, `isSymm_stokesSaddleMatrix`.
  - `\label{eq:dist}` (line 308): `distributiveMatrix`.
  - `\label{eq:disc}` (line 327): `stokesSaddleMatrix_mul_distributiveMatrix` and
    `stokesSaddleMatrix_mul_distributiveMatrix_of_comm`.
  - `\label{alg:DGS}` (line 384): `dgsDiag`, `dgsPointUpdate`, `dgsSweep`, `dgsForwardSub`,
    `dgsSweep_eq_add_mulVec_dgsForwardSub`, `mulVec_dgsForwardSub_eq_residual`, and
    `dgsSweep_eq_residualStep`.
  - `\label{eq:ldist}` (line 390): `distributiveMatrix_transpose_mul_symm`.
  - Eq. at line 456: `penaltyStokesMatrix` and `isSymm_penaltyStokesMatrix`.
  - `\label{sec:pDGS}` and `\label{eq:SDGS}` (lines 696, 723): `dgsRightStep`, `dgsLeftStep`,
    `symDgsStep`, `symDgsSingleStepOp`, `symDgsPrecondOp`, `symDgsIter`,
    `symDgsStep_eq_residualStep`, `isSymm_symDgsSingleStepOp`, and `symDgsIter_zero_init`.
  - `\label{theorem1}` (line 706): `isSymm_symDgsPrecondOp` and `symDgs_symmetric`.

## Formalization Notes

Three minor typographical slips appear in `MGPSQMR.tex` (`arXiv:2312.10615`) and are corrected in
the formal statements here:
1. In Section 3.1 (lines 361–363), the prose describes `L * M` as block upper triangular and
   `Gtilde` as its upper triangular part, whereas Eq. (6) has `0` in the
   top-right block and `B` in the bottom-left block (block lower triangular), matching Appendix A
   (`\label{sec:pDGS}`, line 713), which defines `Gtilde` as the lower triangular part of `L * M`.
2. In `\label{theorem1}` (line 705), the statement prints `x^{(n)} = C x^{(0)}` where
   `x^{(0)} = 0`; as shown in lines 731–733, the linear action is `x^{(n)} = C b`.
3. In `\label{sec:pDGS}` (line 731), the binomial sum prints `(-P L)^i P` instead of `(-P L)^j P`.
-/

public section

namespace Papers.arxiv_2312_10615

open scoped Matrix

section StokesBlockMatrices

variable {U P R : Type*} [CommRing R]

/-- Discrete Stokes saddle-point block matrix `Matrix.fromBlocks A Bᵀ B 0`
(`MGPSQMR.tex`, Eq. at line 206). -/
@[expose] def stokesSaddleMatrix (A : Matrix U U R) (B : Matrix P U R) :
    Matrix (U ⊕ P) (U ⊕ P) R :=
  Matrix.fromBlocks A Bᵀ B 0

/-- Unapplied definitional equation for `stokesSaddleMatrix`. -/
theorem stokesSaddleMatrix_def :
    (stokesSaddleMatrix (U := U) (P := P) (R := R)) = fun A B ↦ Matrix.fromBlocks A Bᵀ B 0 :=
  rfl

/-- Applied evaluation of `stokesSaddleMatrix`. -/
@[simp, grind =]
theorem stokesSaddleMatrix_apply (A : Matrix U U R) (B : Matrix P U R) :
    stokesSaddleMatrix A B = Matrix.fromBlocks A Bᵀ B 0 :=
  rfl

/-- Symmetry of `stokesSaddleMatrix A B` whenever the velocity block `A` is symmetric. -/
theorem isSymm_stokesSaddleMatrix {A : Matrix U U R} (hA : A.IsSymm) (B : Matrix P U R) :
    (stokesSaddleMatrix A B).IsSymm := by
  change (stokesSaddleMatrix A B)ᵀ = stokesSaddleMatrix A B
  rw [stokesSaddleMatrix_apply, Matrix.fromBlocks_transpose, hA.eq, Matrix.transpose_transpose,
    Matrix.transpose_zero]

/-- Penalty-regularized Stokes block matrix `Matrix.fromBlocks A Bᵀ B (-γ • 1)` used inside the
multigrid V-cycle preconditioner (`MGPSQMR.tex`, Eq. at line 456). -/
@[expose] def penaltyStokesMatrix [DecidableEq P] (A : Matrix U U R) (B : Matrix P U R) (γ : R) :
    Matrix (U ⊕ P) (U ⊕ P) R :=
  Matrix.fromBlocks A Bᵀ B (-γ • 1)

/-- Unapplied definitional equation for `penaltyStokesMatrix`. -/
theorem penaltyStokesMatrix_def [DecidableEq P] :
    (penaltyStokesMatrix (U := U) (P := P) (R := R)) =
      fun A B γ ↦ Matrix.fromBlocks A Bᵀ B (-γ • 1) :=
  rfl

/-- Applied evaluation of `penaltyStokesMatrix`. -/
@[simp, grind =]
theorem penaltyStokesMatrix_apply [DecidableEq P] (A : Matrix U U R) (B : Matrix P U R) (γ : R) :
    penaltyStokesMatrix A B γ = Matrix.fromBlocks A Bᵀ B (-γ • 1) :=
  rfl

/-- Symmetry of `penaltyStokesMatrix A B γ` whenever `A` is symmetric. -/
theorem isSymm_penaltyStokesMatrix [DecidableEq P] {A : Matrix U U R} (hA : A.IsSymm)
    (B : Matrix P U R) (γ : R) :
    (penaltyStokesMatrix A B γ).IsSymm := by
  change (penaltyStokesMatrix A B γ)ᵀ = penaltyStokesMatrix A B γ
  rw [penaltyStokesMatrix_apply, Matrix.fromBlocks_transpose, hA.eq, Matrix.transpose_transpose,
    Matrix.transpose_smul, Matrix.transpose_one]

/-- Right-distributive preconditioning matrix `Matrix.fromBlocks 1 (-Bᵀ) 0 (η • (B * Bᵀ))`. -/
@[expose] def distributiveMatrix [Fintype U] [DecidableEq U] (B : Matrix P U R) (η : R) :
    Matrix (U ⊕ P) (U ⊕ P) R :=
  Matrix.fromBlocks 1 (-Bᵀ) 0 (η • (B * Bᵀ))

/-- Unapplied definitional equation for `distributiveMatrix`. -/
theorem distributiveMatrix_def [Fintype U] [DecidableEq U] :
    (distributiveMatrix (U := U) (P := P) (R := R)) =
      fun B η ↦ Matrix.fromBlocks 1 (-Bᵀ) 0 (η • (B * Bᵀ)) :=
  rfl

/-- Applied evaluation of `distributiveMatrix`. -/
@[simp, grind =]
theorem distributiveMatrix_apply [Fintype U] [DecidableEq U] (B : Matrix P U R) (η : R) :
    distributiveMatrix B η = Matrix.fromBlocks 1 (-Bᵀ) 0 (η • (B * Bᵀ)) :=
  rfl

/-- Block product `stokesSaddleMatrix A B * distributiveMatrix B η` before applying discrete
Laplacian-gradient commutativity. -/
theorem stokesSaddleMatrix_mul_distributiveMatrix [Fintype U] [DecidableEq U] [Fintype P]
    (A : Matrix U U R) (B : Matrix P U R) (η : R) :
    stokesSaddleMatrix A B * distributiveMatrix B η =
      Matrix.fromBlocks A (η • (Bᵀ * (B * Bᵀ)) - A * Bᵀ) B (-(B * Bᵀ)) := by
  rw [stokesSaddleMatrix_apply, distributiveMatrix_apply, Matrix.fromBlocks_multiply]
  simp [Matrix.mul_smul, sub_eq_add_neg, add_comm]

/-- Under the discrete commutativity identity `η • (Bᵀ * (B * Bᵀ)) = A * Bᵀ`, the distributed
Stokes operator `stokesSaddleMatrix A B * distributiveMatrix B η` reduces to block lower
triangular form. -/
theorem stokesSaddleMatrix_mul_distributiveMatrix_of_comm [Fintype U] [DecidableEq U] [Fintype P]
    {A : Matrix U U R} {B : Matrix P U R} {η : R} (hcomm : η • (Bᵀ * (B * Bᵀ)) = A * Bᵀ) :
    stokesSaddleMatrix A B * distributiveMatrix B η = Matrix.fromBlocks A 0 B (-(B * Bᵀ)) := by
  rw [stokesSaddleMatrix_mul_distributiveMatrix, hcomm, sub_self]

/-- Left-distributive transpose identity `Mᵀ * L = (L * M)ᵀ` for any symmetric block matrix `L`. -/
theorem distributiveMatrix_transpose_mul_symm [Fintype U] [DecidableEq U] [Fintype P]
    {L : Matrix (U ⊕ P) (U ⊕ P) R} (hL : L.IsSymm) (B : Matrix P U R) (η : R) :
    (distributiveMatrix B η)ᵀ * L = (L * distributiveMatrix B η)ᵀ := by
  rw [Matrix.transpose_mul, hL.eq]

end StokesBlockMatrices

section DistributiveGaussSeidelAlgorithm

variable {N : ℕ} {R : Type*} [Field R]

/-- Diagonal entry `(L * M) j j` of the distributed system matrix used in Algorithm 2. -/
@[expose] def dgsDiag (L M : Matrix (Fin N) (Fin N) R) (j : Fin N) : R :=
  (L * M) j j

/-- Unapplied definitional equation for `dgsDiag`. -/
theorem dgsDiag_def :
    (dgsDiag (N := N) (R := R)) = fun L M j ↦ (L * M) j j :=
  rfl

/-- Applied evaluation of `dgsDiag`. -/
@[simp, grind =]
theorem dgsDiag_apply (L M : Matrix (Fin N) (Fin N) R) (j : Fin N) :
    dgsDiag L M j = (L * M) j j :=
  rfl

/-- Single coordinate update `x ↦ x + ((b j - (L *ᵥ x) j) / d j) * M _, j` of Algorithm 2. -/
@[expose] def dgsPointUpdate (L M : Matrix (Fin N) (Fin N) R) (d b : Fin N → R) (j : Fin N)
    (x : Fin N → R) : Fin N → R :=
  fun i ↦ x i + ((b j - (L *ᵥ x) j) / d j) * M i j

/-- Unapplied definitional equation for `dgsPointUpdate`. -/
theorem dgsPointUpdate_def :
    (dgsPointUpdate (N := N) (R := R)) =
      fun L M d b j x i ↦ x i + ((b j - (L *ᵥ x) j) / d j) * M i j :=
  rfl

/-- Applied evaluation of `dgsPointUpdate`. -/
@[simp, grind =]
theorem dgsPointUpdate_apply (L M : Matrix (Fin N) (Fin N) R) (d b : Fin N → R) (j : Fin N)
    (x : Fin N → R) (i : Fin N) :
    dgsPointUpdate L M d b j x i = x i + ((b j - (L *ᵥ x) j) / d j) * M i j :=
  rfl

/-- Full forward sweep of distributive Gauss-Seidel relaxation. -/
@[expose] def dgsSweep (L M : Matrix (Fin N) (Fin N) R) (d b x : Fin N → R) : Fin N → R :=
  (List.finRange N).foldl (fun acc j ↦ dgsPointUpdate L M d b j acc) x

/-- Unapplied definitional equation for `dgsSweep`. -/
theorem dgsSweep_def :
    (dgsSweep (N := N) (R := R)) =
      fun L M d b x ↦ (List.finRange N).foldl (fun acc j ↦ dgsPointUpdate L M d b j acc) x :=
  rfl

/-- Applied evaluation of `dgsSweep`. -/
theorem dgsSweep_apply (L M : Matrix (Fin N) (Fin N) R) (d b x : Fin N → R) :
    dgsSweep L M d b x = (List.finRange N).foldl (fun acc j ↦ dgsPointUpdate L M d b j acc) x :=
  rfl

/-- Forward-substitution solution `δy` to the lower-triangular system with matrix `LM` and diagonal
vector `d` on right-hand side `r₀`. -/
@[expose] noncomputable def dgsForwardSub (LM : Matrix (Fin N) (Fin N) R) (d r₀ : Fin N → R) :
    Fin N → R :=
  fun j ↦
    Nat.strongRecOn (motive := fun k ↦ ∀ _hk : k < N, R) j.1
      (fun k ih _hk ↦
        (r₀ ⟨k, ‹k < N›⟩ -
          ∑ i ∈ (Finset.univ.filter (fun i : Fin N ↦ i < ⟨k, ‹k < N›⟩)).attach,
            LM ⟨k, ‹k < N›⟩ i.1 * ih i.1.1 (Finset.mem_filter.mp i.2).2 i.1.2) / d ⟨k, ‹k < N›⟩)
      j.2

/-- Unapplied definitional equation for `dgsForwardSub`. -/
theorem dgsForwardSub_def :
    (dgsForwardSub (N := N) (R := R)) = fun LM d r₀ j ↦
      Nat.strongRecOn (motive := fun k ↦ ∀ _hk : k < N, R) j.1
        (fun k ih _hk ↦
          (r₀ ⟨k, ‹k < N›⟩ -
            ∑ i ∈ (Finset.univ.filter (fun i : Fin N ↦ i < ⟨k, ‹k < N›⟩)).attach,
              LM ⟨k, ‹k < N›⟩ i.1 * ih i.1.1 (Finset.mem_filter.mp i.2).2 i.1.2) / d ⟨k, ‹k < N›⟩)
        j.2 :=
  rfl

/-- Recurrence equation satisfied by `dgsForwardSub` at index `j : Fin N`. -/
theorem dgsForwardSub_apply (LM : Matrix (Fin N) (Fin N) R) (d r₀ : Fin N → R) (j : Fin N) :
    dgsForwardSub LM d r₀ j =
      (r₀ j - ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i < j),
        LM j i * dgsForwardSub LM d r₀ i) / d j := by
  dsimp only [dgsForwardSub]
  rw [Nat.strongRecOn, WellFounded.fix_eq]
  congr 2
  exact Finset.sum_attach (Finset.univ.filter (fun i : Fin N ↦ i < ⟨j.1, j.2⟩))
    (fun i ↦ LM ⟨j.1, j.2⟩ i *
      WellFounded.fix (C := fun k ↦ ∀ _hk : k < N, R) Nat.lt_wfRel.wf
        (fun k ih _hk ↦
          (r₀ ⟨k, ‹k < N›⟩ -
            ∑ m ∈ (Finset.univ.filter (fun m : Fin N ↦ m < ⟨k, ‹k < N›⟩)).attach,
              LM ⟨k, ‹k < N›⟩ m.1 * ih m.1.1 (Finset.mem_filter.mp m.2).2 m.1.2) / d ⟨k, ‹k < N›⟩)
        i.1 i.2)

private theorem dgsSweep_take_eq (L M : Matrix (Fin N) (Fin N) R) (d b x : Fin N → R) (k : ℕ)
    (hk : k ≤ N) :
    (List.take k (List.finRange N)).foldl (fun acc j ↦ dgsPointUpdate L M d b j acc) x =
      x + M *ᵥ fun i : Fin N ↦ if i.1 < k then dgsForwardSub (L * M) d (b - L *ᵥ x) i else 0 := by
  induction k with
  | zero =>
    have hzero :
        (fun i : Fin N ↦ if i.1 < 0 then dgsForwardSub (L * M) d (b - L *ᵥ x) i else 0) = 0 := by
      ext i
      simp
    rw [hzero, Matrix.mulVec_zero, add_zero, List.take_zero, List.foldl_nil]
  | succ k ih =>
    have hk' : k < N := Nat.lt_of_succ_le hk
    let j₀ : Fin N := ⟨k, hk'⟩
    have htake : List.take (k + 1) (List.finRange N) =
        List.take k (List.finRange N) ++ [j₀] := by
      have hlen : k < (List.finRange N).length := by simpa using hk'
      rw [List.take_add_one, List.getElem?_eq_getElem hlen, List.getElem_finRange]
      rfl
    rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (Nat.le_of_succ_le hk)]
    set δy : Fin N → R := dgsForwardSub (L * M) d (b - L *ᵥ x)
    set trunc : Fin N → R := fun i : Fin N ↦ if i.1 < k then δy i else 0
    have hres : b j₀ - (L *ᵥ (x + M *ᵥ trunc)) j₀ =
        (b - L *ᵥ x) j₀ -
          ∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ m < j₀), (L * M) j₀ m * δy m := by
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Pi.add_apply, Pi.sub_apply, sub_sub]
      congr 2
      change ∑ m : Fin N, (L * M) j₀ m * trunc m =
        ∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ m < j₀), (L * M) j₀ m * δy m
      have hite : ∀ m : Fin N, (L * M) j₀ m * trunc m =
          if m < j₀ then (L * M) j₀ m * δy m else 0 := by
        intro m
        by_cases hm : m < j₀
        · have hmk : m.1 < k := hm
          simp [trunc, hm, hmk]
        · have hmk : ¬m.1 < k := hm
          simp [trunc, hm, hmk]
      simp_rw [hite, Finset.sum_filter]
    have hcoeff : (b j₀ - (L *ᵥ (x + M *ᵥ trunc)) j₀) / d j₀ = δy j₀ := by
      rw [hres, ← dgsForwardSub_apply]
    ext i
    rw [dgsPointUpdate_apply, hcoeff, Pi.add_apply, Pi.add_apply, add_assoc]
    congr 1
    change (M *ᵥ trunc) i + δy j₀ * M i j₀ =
      (M *ᵥ fun m : Fin N ↦ if m.1 < k + 1 then δy m else 0) i
    rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
    have hj₀_lhs : M i j₀ * trunc j₀ = 0 := by simp [trunc, j₀]
    have hj₀_rhs : M i j₀ * (if j₀.1 < k + 1 then δy j₀ else 0) = δy j₀ * M i j₀ := by
      have hlt : j₀.1 < k + 1 := Nat.lt_succ_self k
      simp [j₀, hlt, mul_comm]
    rw [hj₀_lhs, zero_add, hj₀_rhs, add_comm (δy j₀ * M i j₀)]
    congr 1
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hne : m ≠ j₀ := (Finset.mem_erase.mp hm).1
    have hne' : m.1 ≠ k := fun h ↦ hne (Fin.ext h)
    have hiff : m.1 < k + 1 ↔ m.1 < k := by
      omega
    simp [trunc, hiff]

/-- Equivalence of the point-wise DGS sweep with the distributed
forward-substitution update `x + M *ᵥ dgsForwardSub (L * M) d (b - L *ᵥ x)`. -/
theorem dgsSweep_eq_add_mulVec_dgsForwardSub (L M : Matrix (Fin N) (Fin N) R) (d b x : Fin N → R) :
    dgsSweep L M d b x = x + M *ᵥ dgsForwardSub (L * M) d (b - L *ᵥ x) := by
  have h := dgsSweep_take_eq L M d b x N (le_refl N)
  have htakeN : List.take N (List.finRange N) = List.finRange N := by
    simp
  rw [htakeN] at h
  rw [dgsSweep_apply, h]
  congr 2
  ext i
  simp [i.2]

/-- If `Gtilde` is the lower-triangular part of `L * M` with non-zero diagonal entries `d`, then
`dgsForwardSub (L * M) d (b - L *ᵥ x)` solves `Gtilde *ᵥ δy = b - L *ᵥ x`. -/
theorem mulVec_dgsForwardSub_eq_residual {L M Gtilde : Matrix (Fin N) (Fin N) R} {d : Fin N → R}
    (hupper : ∀ i j : Fin N, i < j → Gtilde i j = 0)
    (hlower : ∀ i j : Fin N, j ≤ i → Gtilde i j = (L * M) i j)
    (hdiag : ∀ j : Fin N, d j = Gtilde j j ∧ Gtilde j j ≠ 0)
    (b x : Fin N → R) :
    Gtilde *ᵥ dgsForwardSub (L * M) d (b - L *ᵥ x) = b - L *ᵥ x := by
  ext j
  set δy : Fin N → R := dgsForwardSub (L * M) d (b - L *ᵥ x)
  rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
  have htail : ∑ i ∈ Finset.univ.erase j, Gtilde j i * δy i =
      ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i < j), (L * M) j i * δy i := by
    rw [← Finset.sum_subset (s₁ := Finset.univ.filter (fun i : Fin N ↦ i < j))
      (s₂ := Finset.univ.erase j)]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hij : i < j := (Finset.mem_filter.mp hi).2
      rw [hlower j i (le_of_lt hij)]
    · intro i hi
      have hij : i < j := (Finset.mem_filter.mp hi).2
      exact Finset.mem_erase.mpr ⟨ne_of_lt hij, Finset.mem_univ i⟩
    · intro i hi hnot
      have hne : i ≠ j := (Finset.mem_erase.mp hi).1
      have hnotlt : ¬i < j := fun hlt ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
      have hjlt : j < i := lt_of_le_of_ne (not_lt.mp hnotlt) hne.symm
      rw [hupper j i hjlt, zero_mul]
  rw [htail]
  dsimp only [δy]
  rw [dgsForwardSub_apply]
  obtain ⟨hd_eq, hd_ne⟩ := hdiag j
  have hdj_ne : d j ≠ 0 := hd_eq ▸ hd_ne
  rw [← hd_eq, mul_div_cancel₀ _ hdj_ne, sub_add_cancel]

/-- When `Gtilde` is invertible and equals the lower-triangular part of `L * M` with diagonal `d`,
the point-wise DGS sweep coincides with the residual-correction step
`residualStep L (M * Gtilde⁻¹) b x`. -/
theorem dgsSweep_eq_residualStep {L M Gtilde : Matrix (Fin N) (Fin N) R} {d : Fin N → R}
    (hG : IsUnit Gtilde)
    (hupper : ∀ i j : Fin N, i < j → Gtilde i j = 0)
    (hlower : ∀ i j : Fin N, j ≤ i → Gtilde i j = (L * M) i j)
    (hdiag : ∀ j : Fin N, d j = Gtilde j j ∧ Gtilde j j ≠ 0)
    (b x : Fin N → R) :
    dgsSweep L M d b x = residualStep L (M * Gtilde⁻¹) b x := by
  have hsol := mulVec_dgsForwardSub_eq_residual hupper hlower hdiag b x
  have hdet : IsUnit Gtilde.det := (Matrix.isUnit_iff_isUnit_det Gtilde).mp hG
  have hδy : dgsForwardSub (L * M) d (b - L *ᵥ x) = Gtilde⁻¹ *ᵥ (b - L *ᵥ x) := by
    conv_rhs => rw [← hsol]
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Gtilde hdet, Matrix.one_mulVec]
  rw [dgsSweep_eq_add_mulVec_dgsForwardSub, hδy, residualStep_apply, Matrix.mulVec_mulVec]

end DistributiveGaussSeidelAlgorithm

section SymmetricDistributiveSmoother

variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]

/-- Forward right-preconditioned DGS relaxation sweep `x + (M * Gtilde⁻¹) *ᵥ (b - L *ᵥ x)`
(`\label{eq:SDGS}`, first half-step). -/
@[expose] noncomputable def dgsRightStep (L M Gtilde : Matrix I I R) (b x : I → R) : I → R :=
  residualStep L (M * Gtilde⁻¹) b x

/-- Unapplied definitional equation for `dgsRightStep`. -/
theorem dgsRightStep_def :
    (dgsRightStep (I := I) (R := R)) = fun L M Gtilde b x ↦ residualStep L (M * Gtilde⁻¹) b x :=
  rfl

/-- Applied evaluation of `dgsRightStep`. -/
@[simp, grind =]
theorem dgsRightStep_apply (L M Gtilde : Matrix I I R) (b x : I → R) :
    dgsRightStep L M Gtilde b x = residualStep L (M * Gtilde⁻¹) b x :=
  rfl

/-- Reverse left-preconditioned DGS relaxation sweep `x + (Gtilde⁻¹ᵀ * Mᵀ) *ᵥ (b - L *ᵥ x)`
(`\label{eq:SDGS}`, second half-step). -/
@[expose] noncomputable def dgsLeftStep (L M Gtilde : Matrix I I R) (b x : I → R) : I → R :=
  residualStep L (Gtilde⁻¹ᵀ * Mᵀ) b x

/-- Unapplied definitional equation for `dgsLeftStep`. -/
theorem dgsLeftStep_def :
    (dgsLeftStep (I := I) (R := R)) =
      fun L M Gtilde b x ↦ residualStep L (Gtilde⁻¹ᵀ * Mᵀ) b x :=
  rfl

/-- Applied evaluation of `dgsLeftStep`. -/
@[simp, grind =]
theorem dgsLeftStep_apply (L M Gtilde : Matrix I I R) (b x : I → R) :
    dgsLeftStep L M Gtilde b x = residualStep L (Gtilde⁻¹ᵀ * Mᵀ) b x :=
  rfl

/-- Composite symmetric distributive Gauss-Seidel (sDGS) relaxation step. -/
@[expose] noncomputable def symDgsStep (L M Gtilde : Matrix I I R) (b x : I → R) : I → R :=
  dgsLeftStep L M Gtilde b (dgsRightStep L M Gtilde b x)

/-- Unapplied definitional equation for `symDgsStep`. -/
theorem symDgsStep_def :
    (symDgsStep (I := I) (R := R)) =
      fun L M Gtilde b x ↦ dgsLeftStep L M Gtilde b (dgsRightStep L M Gtilde b x) :=
  rfl

/-- Applied evaluation of `symDgsStep`. -/
@[simp, grind =]
theorem symDgsStep_apply (L M Gtilde : Matrix I I R) (b x : I → R) :
    symDgsStep L M Gtilde b x = dgsLeftStep L M Gtilde b (dgsRightStep L M Gtilde b x) :=
  rfl

/-- Effective single-step preconditioner operator `P` of the symmetric DGS smoother
(`\label{sec:pDGS}`, Eq. at line 725). -/
@[expose] noncomputable def symDgsSingleStepOp (L M Gtilde : Matrix I I R) : Matrix I I R :=
  symmetrizedOperator L (M * Gtilde⁻¹) (Gtilde⁻¹ᵀ * Mᵀ)

/-- Unapplied definitional equation for `symDgsSingleStepOp`. -/
theorem symDgsSingleStepOp_def :
    (symDgsSingleStepOp (I := I) (R := R)) =
      fun L M Gtilde ↦ symmetrizedOperator L (M * Gtilde⁻¹) (Gtilde⁻¹ᵀ * Mᵀ) :=
  rfl

/-- Applied evaluation of `symDgsSingleStepOp`. -/
@[simp, grind =]
theorem symDgsSingleStepOp_apply (L M Gtilde : Matrix I I R) :
    symDgsSingleStepOp L M Gtilde = symmetrizedOperator L (M * Gtilde⁻¹) (Gtilde⁻¹ᵀ * Mᵀ) :=
  rfl

/-- Accumulated `n`-step sDGS preconditioner operator `C` (`\label{sec:pDGS}`, Eq. at line 731). -/
@[expose] noncomputable def symDgsPrecondOp (L M Gtilde : Matrix I I R) (n : ℕ) : Matrix I I R :=
  neumannPrecondOp (symDgsSingleStepOp L M Gtilde) L n

/-- Unapplied definitional equation for `symDgsPrecondOp`. -/
theorem symDgsPrecondOp_def :
    (symDgsPrecondOp (I := I) (R := R)) =
      fun L M Gtilde n ↦ neumannPrecondOp (symDgsSingleStepOp L M Gtilde) L n :=
  rfl

/-- Applied evaluation of `symDgsPrecondOp`. -/
@[simp, grind =]
theorem symDgsPrecondOp_apply (L M Gtilde : Matrix I I R) (n : ℕ) :
    symDgsPrecondOp L M Gtilde n = neumannPrecondOp (symDgsSingleStepOp L M Gtilde) L n :=
  rfl

/-- `n` iterations of the symmetric distributive Gauss-Seidel smoother starting from `x`. -/
@[expose] noncomputable def symDgsIter (L M Gtilde : Matrix I I R) (n : ℕ) (b x : I → R) :
    I → R :=
  Nat.iterate (symDgsStep L M Gtilde b) n x

/-- Unapplied definitional equation for `symDgsIter`. -/
theorem symDgsIter_def :
    (symDgsIter (I := I) (R := R)) =
      fun L M Gtilde n b x ↦ Nat.iterate (symDgsStep L M Gtilde b) n x :=
  rfl

/-- Zero-step evaluation of `symDgsIter`. -/
@[simp, grind =]
theorem symDgsIter_zero (L M Gtilde : Matrix I I R) (b x : I → R) :
    symDgsIter L M Gtilde 0 b x = x :=
  rfl

/-- Successor step evaluation of `symDgsIter`. -/
@[simp, grind =]
theorem symDgsIter_succ (L M Gtilde : Matrix I I R) (n : ℕ) (b x : I → R) :
    symDgsIter L M Gtilde (n + 1) b x = symDgsStep L M Gtilde b (symDgsIter L M Gtilde n b x) :=
  Function.iterate_succ_apply' (symDgsStep L M Gtilde b) n x

/-- A single sDGS sweep equals a residual-correction sweep with `symDgsSingleStepOp L M Gtilde`
(`\label{sec:pDGS}`, Eq. at line 727). -/
theorem symDgsStep_eq_residualStep (L M Gtilde : Matrix I I R) (b x : I → R) :
    symDgsStep L M Gtilde b x = residualStep L (symDgsSingleStepOp L M Gtilde) b x := by
  rw [symDgsStep_apply, dgsLeftStep_apply, dgsRightStep_apply, symDgsSingleStepOp_apply,
    residualStep_comp]

/-- Symmetry of the single-step sDGS operator `symDgsSingleStepOp L M Gtilde` when `L` is
symmetric. -/
theorem isSymm_symDgsSingleStepOp {L M Gtilde : Matrix I I R} (hL : L.IsSymm) :
    (symDgsSingleStepOp L M Gtilde).IsSymm := by
  have htrans : (M * Gtilde⁻¹)ᵀ = Gtilde⁻¹ᵀ * Mᵀ := Matrix.transpose_mul M Gtilde⁻¹
  rw [symDgsSingleStepOp_apply, ← htrans]
  exact isSymm_symmetrizedOperator hL

private theorem symDgsIter_eq_affineIter (L M Gtilde : Matrix I I R) (b x : I → R) (n : ℕ) :
    symDgsIter L M Gtilde n b x =
      affineIter (1 - symDgsSingleStepOp L M Gtilde * L)
        (symDgsSingleStepOp L M Gtilde *ᵥ b) x n := by
  induction n with
  | zero =>
    rfl
  | succ n ih =>
    rw [symDgsIter_succ, symDgsStep_eq_residualStep, residualStep_eq_affineIter_one, ih,
      affineIter_succ]

/-- Starting from `0`, `n` iterations of the sDGS smoother evaluate to the linear action
`symDgsPrecondOp L M Gtilde n *ᵥ b` (`\label{sec:pDGS}`, Eq. at line 731). -/
theorem symDgsIter_zero_init (L M Gtilde : Matrix I I R) (b : I → R) (n : ℕ) :
    symDgsIter L M Gtilde n b 0 = symDgsPrecondOp L M Gtilde n *ᵥ b := by
  rw [symDgsIter_eq_affineIter, affineIter_residualStep_zero_init, symDgsPrecondOp_apply]

/-- Symmetry of the `n`-step sDGS preconditioner matrix `symDgsPrecondOp L M Gtilde n` when `L` is
symmetric. -/
theorem isSymm_symDgsPrecondOp {L M Gtilde : Matrix I I R} (hL : L.IsSymm) (n : ℕ) :
    (symDgsPrecondOp L M Gtilde n).IsSymm := by
  rw [symDgsPrecondOp_apply]
  exact isSymm_neumannPrecondOp (isSymm_symDgsSingleStepOp hL) hL n

/-- Theorem 1: When `L` is symmetric and the sDGS smoother starts from zero
initial guess, `n` sweeps act linearly via `symDgsPrecondOp L M Gtilde n *ᵥ b` and the resulting
preconditioner operator `symDgsPrecondOp L M Gtilde n` is symmetric. -/
theorem symDgs_symmetric {L M Gtilde : Matrix I I R} (hL : L.IsSymm) (b : I → R) (n : ℕ) :
    symDgsIter L M Gtilde n b 0 = symDgsPrecondOp L M Gtilde n *ᵥ b ∧
      (symDgsPrecondOp L M Gtilde n).IsSymm :=
  ⟨symDgsIter_zero_init L M Gtilde b n, isSymm_symDgsPrecondOp hL n⟩

end SymmetricDistributiveSmoother

end Papers.arxiv_2312_10615
