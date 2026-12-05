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
public import PaperLib.NumericalAnalysis.LinearAlgebra.AdditiveSchwarz
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# Symmetric Vanka Smoothers and Integrated Boundary–Interior Smoothing

This module formalizes the local Vanka subdomain operators, the additive Vanka smoother, the
forward/backward multiplicative and symmetric multiplicative Vanka smoothers, and the integrated
three-stage boundary–interior smoother of Tao and Sifakis (`arXiv:2312.10615`), proved under
standard Lean axioms.

## Main declarations

- **Additive Vanka smoother**:
  `vankaSubdomainOp`, `isSymm_vankaSubdomainOp`, `additiveVankaOp`,
  `additiveVankaOp_eq_additiveSchwarzPrecondInv`, `isSymm_additiveVankaOp`,
  `additiveVankaPrecondOp`, `additiveVankaIter`, and `additiveVanka_symmetric`.
- **Multiplicative and symmetric multiplicative Vanka smoothers**:
  `multVankaSweepStep`, `multVankaErrorProd`, `multVankaSweepOp`,
  `multVankaSweepStep_eq_residualStep`, `one_sub_multVankaSweepOp_mul`,
  `multVankaSweepOp_eq_one_sub_prod_mul_inv`, `transpose_multVankaSweepOp`,
  `symMultVankaSingleStepOp`, `isSymm_symMultVankaSingleStepOp`, `symMultVankaPrecondOp`,
  `symMultVankaStep`, `symMultVankaIter`, `isSymm_symMultVankaPrecondOp`,
  `symMultVanka_symmetric`, and `symMultVanka_subdomain_symmetric`.
- **Integrated Vanka–distributive smoother**:
  `blockSmooth1`, `blockSmooth2`, `integratedSmoothStep`, `integratedSmoothOp`,
  `integratedSmoothIter`, `integratedSmoothStep_eq_residualStep`,
  `integratedSmoothStep_zero_init`, `isSymm_integratedSmoothOp`, and `integratedSmooth_symmetric`.

## Source correspondence

- `MGPSQMR.tex` (`arXiv:2312.10615`):
  - `\label{eq:mv}`: `multVankaSweepOp`, `multVankaErrorProd`, `one_sub_multVankaSweepOp_mul`, and
    `multVankaSweepOp_eq_one_sub_prod_mul_inv`.
  - `\label{eq:av}`: `vankaSubdomainOp`, `additiveVankaOp`, and
    `additiveVankaOp_eq_additiveSchwarzPrecondInv`.
  - `\label{alg:smoothing}`: `blockSmooth1`, `blockSmooth2`, and `integratedSmoothStep`.
  - `\label{sec:pAV}` and `\label{theorem2}`: `isSymm_vankaSubdomainOp`, `isSymm_additiveVankaOp`,
    `additiveVankaPrecondOp`, `additiveVankaIter`, and `additiveVanka_symmetric`.
  - `\label{sec:pMV}`, and `\label{C4}`:
    `multVankaSweepStep_eq_residualStep`, `transpose_multVankaSweepOp`,
    `symMultVankaSingleStepOp`, `symMultVankaPrecondOp`, `symMultVankaStep`, `symMultVankaIter`,
    `isSymm_symMultVankaPrecondOp`, `symMultVanka_symmetric`, and
    `symMultVanka_subdomain_symmetric`.
  - `\label{sec:pVDV}` and `\label{theorem4}`: `integratedSmoothOp`,
    `integratedSmoothStep_eq_residualStep`, `integratedSmoothStep_zero_init`,
    `isSymm_integratedSmoothOp`, and `integratedSmooth_symmetric`.

## Formalization Notes

Four minor typographical slips appear in the compiled appendices of `MGPSQMR.tex`
(`arXiv:2312.10615`) and are corrected in the formal statements here:
1. In `\label{theorem2}`–`\label{theorem4}`, the theorem statements print `x^{(n)} = C x^{(0)}`
   where `x^{(0)} = 0`; as shown in the derivations immediately following each theorem, the
   linear action on the right-hand side is `x^{(n)} = C b`.
2. In `\label{sec:pAV}`–`\label{sec:pVDV}`, the binomial expansion of `(I - P L)^i P` prints the
   inner summand with exponent `(-P L)^i P` instead of `(-P L)^j P`.
3. In `\label{eq:SMV}`, the second half-step equation prints
   `x^{(k+1)} = (I - S_{MV}^{(2)} L) x^{(k)} + S_{MV}^{(2)} b` with `x^{(k)}` instead of the
   intermediate iterate `x^{(k+1/2)}`; the composition
   `P = S_{MV}^{(1)} + S_{MV}^{(2)} - S_{MV}^{(2)} L S_{MV}^{(1)}` immediately following uses
   `x^{(k+1/2)}`.
4. In `\label{sec:pVDV}`, the intermediate block vector after the second sweep is printed as
   `[x_2, x_2]^T = [C_1 b_1, C_2 (b_2 - L_{21} C_1 b_1)]^T` instead of `[x_1, x_2]^T`.
-/

public section

namespace Papers.arxiv_2312_10615

open scoped Matrix

section AdditiveVankaBasic

variable {I R : Type*} [Fintype I] [CommRing R]

/-- Local Vanka subdomain relaxation operator `C_iᵀ * (C_i * L * C_iᵀ)⁻¹ * C_i` for selection
matrix `C_i`. -/
@[expose] noncomputable def vankaSubdomainOp {J : Type*} [Fintype J] [DecidableEq J]
    (L : Matrix I I R) (C_i : Matrix J I R) : Matrix I I R :=
  C_iᵀ * (C_i * L * C_iᵀ)⁻¹ * C_i

/-- Unapplied definitional equation for `vankaSubdomainOp`. -/
theorem vankaSubdomainOp_def {J : Type*} [Fintype J] [DecidableEq J] :
    (vankaSubdomainOp (I := I) (J := J) (R := R)) =
      fun L C_i ↦ C_iᵀ * (C_i * L * C_iᵀ)⁻¹ * C_i :=
  rfl

/-- Applied evaluation of `vankaSubdomainOp`. -/
@[simp, grind =]
theorem vankaSubdomainOp_apply {J : Type*} [Fintype J] [DecidableEq J]
    (L : Matrix I I R) (C_i : Matrix J I R) :
    vankaSubdomainOp L C_i = C_iᵀ * (C_i * L * C_iᵀ)⁻¹ * C_i :=
  rfl

/-- Symmetry of each local Vanka subdomain operator `vankaSubdomainOp L C_i` when `L` is
symmetric. -/
theorem isSymm_vankaSubdomainOp {J : Type*} [Fintype J] [DecidableEq J]
    {L : Matrix I I R} (hL : L.IsSymm) (C_i : Matrix J I R) :
    (vankaSubdomainOp L C_i).IsSymm := by
  have hlocal : (C_i * L * C_iᵀ).IsSymm := by
    change (C_i * L * C_iᵀ)ᵀ = C_i * L * C_iᵀ
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hL.eq,
      ← Matrix.mul_assoc]
  change (vankaSubdomainOp L C_i)ᵀ = vankaSubdomainOp L C_i
  rw [vankaSubdomainOp_apply, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, hlocal.eq, ← Matrix.mul_assoc]

/-- Additive Vanka smoother operator `S_AV = ∑ i, C_iᵀ * (C_i * L * C_iᵀ)⁻¹ * C_i`. -/
@[expose] noncomputable def additiveVankaOp {ι : Type*} [Fintype ι] {J : ι → Type*}
    [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (L : Matrix I I R) (C : ∀ i, Matrix (J i) I R) : Matrix I I R :=
  ∑ i, vankaSubdomainOp L (C i)

/-- Unapplied definitional equation for `additiveVankaOp`. -/
theorem additiveVankaOp_def {ι : Type*} [Fintype ι] {J : ι → Type*}
    [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] :
    (additiveVankaOp (I := I) (R := R) (ι := ι) (J := J)) =
      fun L C ↦ ∑ i, vankaSubdomainOp L (C i) :=
  rfl

/-- Applied evaluation of `additiveVankaOp`. -/
@[simp, grind =]
theorem additiveVankaOp_apply {ι : Type*} [Fintype ι] {J : ι → Type*}
    [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (L : Matrix I I R) (C : ∀ i, Matrix (J i) I R) :
    additiveVankaOp L C = ∑ i, vankaSubdomainOp L (C i) :=
  rfl

/-- Identification of `additiveVankaOp` with the Galerkin matrix additive Schwarz preconditioner
inverse `Matrix.additiveSchwarzPrecondInv`. -/
theorem additiveVankaOp_eq_additiveSchwarzPrecondInv {ι : Type*} [Fintype ι]
    {J : ι → Type*} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (L : Matrix I I R) (C : ∀ i, Matrix (J i) I R) :
    additiveVankaOp L C =
      Matrix.additiveSchwarzPrecondInv C (fun i ↦ C i * L * (C i)ᵀ) := by
  rw [additiveVankaOp_apply, Matrix.additiveSchwarzPrecondInv_def]
  rfl

/-- Symmetry of the additive Vanka operator `additiveVankaOp L C` when `L` is symmetric. -/
theorem isSymm_additiveVankaOp {ι : Type*} [Fintype ι] {J : ι → Type*}
    [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    {L : Matrix I I R} (hL : L.IsSymm) (C : ∀ i, Matrix (J i) I R) :
    (additiveVankaOp L C).IsSymm := by
  rw [additiveVankaOp_eq_additiveSchwarzPrecondInv]
  refine Matrix.isSymm_additiveSchwarzPrecondInv fun i ↦ ?_
  change (C i * L * (C i)ᵀ)ᵀ = C i * L * (C i)ᵀ
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hL.eq,
    ← Matrix.mul_assoc]

end AdditiveVankaBasic

section AdditiveVankaIter

variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]

/-- Effective `n`-step preconditioner operator `neumannPrecondOp (additiveVankaOp L C) L n` for
additive Vanka relaxation. -/
@[expose] noncomputable def additiveVankaPrecondOp {ι : Type*} [Fintype ι] {J : ι → Type*}
    [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (L : Matrix I I R) (C : ∀ i, Matrix (J i) I R) (n : ℕ) : Matrix I I R :=
  neumannPrecondOp (additiveVankaOp L C) L n

/-- Unapplied definitional equation for `additiveVankaPrecondOp`. -/
theorem additiveVankaPrecondOp_def {ι : Type*} [Fintype ι] {J : ι → Type*}
    [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] :
    (additiveVankaPrecondOp (I := I) (R := R) (ι := ι) (J := J)) =
      fun L C n ↦ neumannPrecondOp (additiveVankaOp L C) L n :=
  rfl

/-- Applied evaluation of `additiveVankaPrecondOp`. -/
@[simp, grind =]
theorem additiveVankaPrecondOp_apply {ι : Type*} [Fintype ι] {J : ι → Type*}
    [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (L : Matrix I I R) (C : ∀ i, Matrix (J i) I R) (n : ℕ) :
    additiveVankaPrecondOp L C n = neumannPrecondOp (additiveVankaOp L C) L n :=
  rfl

/-- `n`-step additive Vanka iteration starting from `x`. -/
@[expose] noncomputable def additiveVankaIter {ι : Type*} [Fintype ι] {J : ι → Type*}
    [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (L : Matrix I I R) (C : ∀ i, Matrix (J i) I R) (n : ℕ) (b x : I → R) : I → R :=
  affineIter (1 - additiveVankaOp L C * L) (additiveVankaOp L C *ᵥ b) x n

/-- Unapplied definitional equation for `additiveVankaIter`. -/
theorem additiveVankaIter_def {ι : Type*} [Fintype ι] {J : ι → Type*}
    [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] :
    (additiveVankaIter (I := I) (R := R) (ι := ι) (J := J)) =
      fun L C n b x ↦ affineIter (1 - additiveVankaOp L C * L) (additiveVankaOp L C *ᵥ b) x n :=
  rfl

/-- Applied evaluation of `additiveVankaIter`. -/
@[simp, grind =]
theorem additiveVankaIter_apply {ι : Type*} [Fintype ι] {J : ι → Type*}
    [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (L : Matrix I I R) (C : ∀ i, Matrix (J i) I R) (n : ℕ) (b x : I → R) :
    additiveVankaIter L C n b x =
      affineIter (1 - additiveVankaOp L C * L) (additiveVankaOp L C *ᵥ b) x n :=
  rfl

/-- Symmetry of the `n`-step additive Vanka smoother from zero initial guess. -/
theorem additiveVanka_symmetric {ι : Type*} [Fintype ι] {J : ι → Type*}
    [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    {L : Matrix I I R} (hL : L.IsSymm) (C : ∀ i, Matrix (J i) I R)
    (b : I → R) (n : ℕ) :
    additiveVankaIter L C n b 0 = additiveVankaPrecondOp L C n *ᵥ b ∧
      (additiveVankaPrecondOp L C n).IsSymm :=
  ⟨affineIter_residualStep_zero_init L (additiveVankaOp L C) b n,
   isSymm_neumannPrecondOp (isSymm_additiveVankaOp hL C) hL n⟩

end AdditiveVankaIter

section MultiplicativeVankaBasic

variable {I R : Type*} [Fintype I] [CommRing R]

private theorem symmetrizedOperator_assoc (L X Y Z : Matrix I I R) :
    symmetrizedOperator L X (symmetrizedOperator L Y Z) =
      symmetrizedOperator L (symmetrizedOperator L X Y) Z := by
  simp only [symmetrizedOperator_apply]
  noncomm_ring

/-- Sequential residual-correction sweep through a list `ops` of local subdomain operators. -/
@[expose] def multVankaSweepStep (L : Matrix I I R) (ops : List (Matrix I I R)) (b x : I → R) :
    I → R :=
  ops.foldl (fun acc K ↦ residualStep L K b acc) x

/-- Unapplied definitional equation for `multVankaSweepStep`. -/
theorem multVankaSweepStep_def :
    (multVankaSweepStep (I := I) (R := R)) =
      fun L ops b x ↦ ops.foldl (fun acc K ↦ residualStep L K b acc) x :=
  rfl

/-- Applied evaluation of `multVankaSweepStep`. -/
@[simp, grind =]
theorem multVankaSweepStep_apply (L : Matrix I I R) (ops : List (Matrix I I R)) (b x : I → R) :
    multVankaSweepStep L ops b x = ops.foldl (fun acc K ↦ residualStep L K b acc) x :=
  rfl

/-- Effective single-sweep multiplicative Vanka operator `S_MV` defined recursively along `ops`. -/
@[expose] def multVankaSweepOp (L : Matrix I I R) : List (Matrix I I R) → Matrix I I R
  | [] => 0
  | K :: ks => symmetrizedOperator L K (multVankaSweepOp L ks)

/-- Empty-list evaluation of `multVankaSweepOp`. -/
@[simp, grind =]
theorem multVankaSweepOp_nil (L : Matrix I I R) :
    multVankaSweepOp L [] = 0 :=
  rfl

/-- Cons-step evaluation of `multVankaSweepOp`. -/
@[simp, grind =]
theorem multVankaSweepOp_cons (L : Matrix I I R) (K : Matrix I I R) (ks : List (Matrix I I R)) :
    multVankaSweepOp L (K :: ks) = symmetrizedOperator L K (multVankaSweepOp L ks) :=
  rfl

/-- Concatenation law for `multVankaSweepOp`. -/
theorem multVankaSweepOp_append (L : Matrix I I R) (as bs : List (Matrix I I R)) :
    multVankaSweepOp L (as ++ bs) =
      symmetrizedOperator L (multVankaSweepOp L as) (multVankaSweepOp L bs) := by
  induction as with
  | nil =>
    simp [symmetrizedOperator_apply]
  | cons A as ih =>
    simp only [List.cons_append, multVankaSweepOp_cons, ih]
    exact symmetrizedOperator_assoc L A (multVankaSweepOp L as) (multVankaSweepOp L bs)

/-- A sequential sweep `multVankaSweepStep L ops b x` equals a single residual-correction step
with effective operator `multVankaSweepOp L ops`. -/
theorem multVankaSweepStep_eq_residualStep (L : Matrix I I R) (ops : List (Matrix I I R))
    (b x : I → R) :
    multVankaSweepStep L ops b x = residualStep L (multVankaSweepOp L ops) b x := by
  induction ops generalizing x with
  | nil =>
    simp [residualStep_apply]
  | cons K ks ih =>
    rw [multVankaSweepStep_apply, List.foldl_cons, ← multVankaSweepStep_apply, ih,
      residualStep_comp, multVankaSweepOp_cons]

/-- Reversing the subdomain sweep order transposes the multiplicative Vanka operator when `L`
and all local subdomain operators in `ops` are symmetric. -/
theorem transpose_multVankaSweepOp {L : Matrix I I R} (hL : L.IsSymm)
    {ops : List (Matrix I I R)} (hops : ∀ K ∈ ops, K.IsSymm) :
    (multVankaSweepOp L ops)ᵀ = multVankaSweepOp L ops.reverse := by
  induction ops with
  | nil =>
    simp
  | cons K ks ih =>
    have hK : Kᵀ = K := hops K (List.mem_cons_self ..)
    have hks : (multVankaSweepOp L ks)ᵀ = multVankaSweepOp L ks.reverse :=
      ih fun M hM ↦ hops M (List.mem_cons_of_mem K hM)
    rw [multVankaSweepOp_cons, List.reverse_cons, multVankaSweepOp_append,
      symmetrizedOperator_apply, Matrix.transpose_sub, Matrix.transpose_add,
      Matrix.transpose_mul, Matrix.transpose_mul, hK, hL.eq, hks, ← mul_assoc, add_comm K]
    simp [symmetrizedOperator_apply]

/-- Single forward–backward symmetric multiplicative Vanka operator
`symmetrizedOperator L (multVankaSweepOp L ops) (multVankaSweepOp L ops.reverse)`. -/
@[expose] def symMultVankaSingleStepOp (L : Matrix I I R) (ops : List (Matrix I I R)) :
    Matrix I I R :=
  symmetrizedOperator L (multVankaSweepOp L ops) (multVankaSweepOp L ops.reverse)

/-- Unapplied definitional equation for `symMultVankaSingleStepOp`. -/
theorem symMultVankaSingleStepOp_def :
    (symMultVankaSingleStepOp (I := I) (R := R)) =
      fun L ops ↦ symmetrizedOperator L (multVankaSweepOp L ops) (multVankaSweepOp L ops.reverse) :=
  rfl

/-- Applied evaluation of `symMultVankaSingleStepOp`. -/
@[simp, grind =]
theorem symMultVankaSingleStepOp_apply (L : Matrix I I R) (ops : List (Matrix I I R)) :
    symMultVankaSingleStepOp L ops =
      symmetrizedOperator L (multVankaSweepOp L ops) (multVankaSweepOp L ops.reverse) :=
  rfl

/-- Symmetry of the single forward–backward symmetric multiplicative Vanka operator
`symMultVankaSingleStepOp L ops`. -/
theorem isSymm_symMultVankaSingleStepOp {L : Matrix I I R} (hL : L.IsSymm)
    {ops : List (Matrix I I R)} (hops : ∀ K ∈ ops, K.IsSymm) :
    (symMultVankaSingleStepOp L ops).IsSymm := by
  rw [symMultVankaSingleStepOp_apply, ← transpose_multVankaSweepOp hL hops]
  exact isSymm_symmetrizedOperator hL

/-- One forward–backward symmetric multiplicative Vanka sweep. -/
@[expose] def symMultVankaStep (L : Matrix I I R) (ops : List (Matrix I I R))
    (b x : I → R) : I → R :=
  multVankaSweepStep L ops.reverse b (multVankaSweepStep L ops b x)

/-- Unapplied definitional equation for `symMultVankaStep`. -/
theorem symMultVankaStep_def :
    (symMultVankaStep (I := I) (R := R)) =
      fun L ops b x ↦ multVankaSweepStep L ops.reverse b (multVankaSweepStep L ops b x) :=
  rfl

/-- Applied evaluation of `symMultVankaStep`. -/
@[simp, grind =]
theorem symMultVankaStep_apply (L : Matrix I I R) (ops : List (Matrix I I R)) (b x : I → R) :
    symMultVankaStep L ops b x =
      multVankaSweepStep L ops.reverse b (multVankaSweepStep L ops b x) :=
  rfl

/-- `n` iterations of the forward–backward symmetric multiplicative Vanka smoother starting
from `x`. -/
@[expose] def symMultVankaIter (L : Matrix I I R) (ops : List (Matrix I I R)) (n : ℕ)
    (b x : I → R) : I → R :=
  Nat.iterate (symMultVankaStep L ops b) n x

/-- Unapplied definitional equation for `symMultVankaIter`. -/
theorem symMultVankaIter_def :
    (symMultVankaIter (I := I) (R := R)) =
      fun L ops n b x ↦ Nat.iterate (symMultVankaStep L ops b) n x :=
  rfl

/-- Applied evaluation of `symMultVankaIter`. -/
@[simp, grind =]
theorem symMultVankaIter_apply (L : Matrix I I R) (ops : List (Matrix I I R)) (n : ℕ)
    (b x : I → R) :
    symMultVankaIter L ops n b x = Nat.iterate (symMultVankaStep L ops b) n x :=
  rfl

/-- Reduction of `symMultVankaStep` to a single residual-correction step with
`symMultVankaSingleStepOp L ops`. -/
theorem symMultVankaStep_eq_residualStep (L : Matrix I I R) (ops : List (Matrix I I R))
    (b x : I → R) :
    symMultVankaStep L ops b x = residualStep L (symMultVankaSingleStepOp L ops) b x := by
  rw [symMultVankaStep_apply, multVankaSweepStep_eq_residualStep,
    multVankaSweepStep_eq_residualStep, residualStep_comp, symMultVankaSingleStepOp_apply]

end MultiplicativeVankaBasic

section MultiplicativeVankaUnital

variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]

/-- Reverse-ordered error propagation product `∏_{i=m}^{1} (1 - K_i * L)` along `ops`. -/
@[expose] def multVankaErrorProd (L : Matrix I I R) (ops : List (Matrix I I R)) : Matrix I I R :=
  (ops.map (fun K ↦ 1 - K * L)).reverse.prod

/-- Unapplied definitional equation for `multVankaErrorProd`. -/
theorem multVankaErrorProd_def :
    (multVankaErrorProd (I := I) (R := R)) =
      fun L ops ↦ (ops.map (fun K ↦ 1 - K * L)).reverse.prod :=
  rfl

/-- Applied evaluation of `multVankaErrorProd`. -/
@[simp, grind =]
theorem multVankaErrorProd_apply (L : Matrix I I R) (ops : List (Matrix I I R)) :
    multVankaErrorProd L ops = (ops.map (fun K ↦ 1 - K * L)).reverse.prod :=
  rfl

/-- Error propagation identity `1 - multVankaSweepOp L ops * L = multVankaErrorProd L ops`. -/
theorem one_sub_multVankaSweepOp_mul (L : Matrix I I R) (ops : List (Matrix I I R)) :
    1 - multVankaSweepOp L ops * L = multVankaErrorProd L ops := by
  induction ops with
  | nil =>
    simp
  | cons K ks ih =>
    have hstep :
        1 - symmetrizedOperator L K (multVankaSweepOp L ks) * L =
          (1 - multVankaSweepOp L ks * L) * (1 - K * L) := by
      simp only [symmetrizedOperator_apply]
      noncomm_ring
    rw [multVankaSweepOp_cons, hstep, ih, multVankaErrorProd_apply, multVankaErrorProd_apply,
      List.map_cons, List.reverse_cons, List.prod_append, List.prod_cons, List.prod_nil, mul_one]

/-- Closed-form multiplicative Vanka operator
`S_MV = (I - ∏_{i=m}^{1} (I - K_i L)) L⁻¹` for invertible `L`. -/
theorem multVankaSweepOp_eq_one_sub_prod_mul_inv {L : Matrix I I R} (hL : IsUnit L)
    (ops : List (Matrix I I R)) :
    multVankaSweepOp L ops = (1 - multVankaErrorProd L ops) * L⁻¹ := by
  have hdet : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det L).mp hL
  have hmul : multVankaSweepOp L ops * L = 1 - multVankaErrorProd L ops := by
    rw [← one_sub_multVankaSweepOp_mul L ops, sub_sub_cancel]
  rw [← hmul, Matrix.mul_assoc, Matrix.mul_nonsing_inv L hdet, Matrix.mul_one]

/-- Effective `n`-step preconditioner operator for symmetric multiplicative Vanka relaxation. -/
@[expose] def symMultVankaPrecondOp (L : Matrix I I R) (ops : List (Matrix I I R)) (n : ℕ) :
    Matrix I I R :=
  neumannPrecondOp (symMultVankaSingleStepOp L ops) L n

/-- Unapplied definitional equation for `symMultVankaPrecondOp`. -/
theorem symMultVankaPrecondOp_def :
    (symMultVankaPrecondOp (I := I) (R := R)) =
      fun L ops n ↦ neumannPrecondOp (symMultVankaSingleStepOp L ops) L n :=
  rfl

/-- Applied evaluation of `symMultVankaPrecondOp`. -/
@[simp, grind =]
theorem symMultVankaPrecondOp_apply (L : Matrix I I R) (ops : List (Matrix I I R)) (n : ℕ) :
    symMultVankaPrecondOp L ops n = neumannPrecondOp (symMultVankaSingleStepOp L ops) L n :=
  rfl

/-- Identification of `symMultVankaIter` with `affineIter`. -/
theorem symMultVankaIter_eq_affineIter (L : Matrix I I R) (ops : List (Matrix I I R)) (n : ℕ)
    (b x : I → R) :
    symMultVankaIter L ops n b x =
      affineIter (1 - symMultVankaSingleStepOp L ops * L)
        (symMultVankaSingleStepOp L ops *ᵥ b) x n := by
  induction n with
  | zero =>
    rfl
  | succ n ih =>
    rw [symMultVankaIter_apply, Function.iterate_succ_apply', ← symMultVankaIter_apply, ih,
      symMultVankaStep_eq_residualStep, residualStep_eq_affineIter_one, affineIter_succ]

/-- Symmetry of the `n`-step symmetric multiplicative Vanka preconditioner
`symMultVankaPrecondOp L ops n`. -/
theorem isSymm_symMultVankaPrecondOp {L : Matrix I I R} (hL : L.IsSymm)
    {ops : List (Matrix I I R)} (hops : ∀ K ∈ ops, K.IsSymm) (n : ℕ) :
    (symMultVankaPrecondOp L ops n).IsSymm :=
  isSymm_neumannPrecondOp (isSymm_symMultVankaSingleStepOp hL hops) hL n

/-- Symmetry of the `n`-step symmetric multiplicative Vanka smoother from zero initial guess. -/
theorem symMultVanka_symmetric {L : Matrix I I R} (hL : L.IsSymm)
    {ops : List (Matrix I I R)} (hops : ∀ K ∈ ops, K.IsSymm) (b : I → R) (n : ℕ) :
    symMultVankaIter L ops n b 0 = symMultVankaPrecondOp L ops n *ᵥ b ∧
      (symMultVankaPrecondOp L ops n).IsSymm :=
  ⟨by rw [symMultVankaIter_eq_affineIter, affineIter_residualStep_zero_init,
        symMultVankaPrecondOp_apply],
   isSymm_symMultVankaPrecondOp hL hops n⟩

/-- Specialization of `symMultVanka_symmetric` to an indexed family of Vanka subdomain selection
matrices `C : ∀ i : Fin m, Matrix (J i) I R`. -/
theorem symMultVanka_subdomain_symmetric {m : ℕ} {J : Fin m → Type*}
    [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    {L : Matrix I I R} (hL : L.IsSymm) (C : ∀ i, Matrix (J i) I R)
    (b : I → R) (n : ℕ) :
    let ops := (List.finRange m).map (fun i ↦ vankaSubdomainOp L (C i))
    symMultVankaIter L ops n b 0 = symMultVankaPrecondOp L ops n *ᵥ b ∧
      (symMultVankaPrecondOp L ops n).IsSymm := by
  intro ops
  refine symMultVanka_symmetric hL ?_ b n
  intro K hK
  rcases List.mem_map.mp hK with ⟨i, _, rfl⟩
  exact isSymm_vankaSubdomainOp hL (C i)

end MultiplicativeVankaUnital

section BlockSmooth1

variable {I₁ I₂ R : Type*} [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [CommRing R]

/-- First-block (`V₁` boundary) relaxation sweep of `n₁` steps holding the second block fixed. -/
@[expose] def blockSmooth1 (L₁₁ : Matrix I₁ I₁ R) (L₁₂ : Matrix I₁ I₂ R) (P₁ : Matrix I₁ I₁ R)
    (n₁ : ℕ) (b : I₁ ⊕ I₂ → R) (x : I₁ ⊕ I₂ → R) : I₁ ⊕ I₂ → R :=
  Sum.elim
    (affineIter (1 - P₁ * L₁₁) (P₁ *ᵥ (b ∘ Sum.inl - L₁₂ *ᵥ (x ∘ Sum.inr))) (x ∘ Sum.inl) n₁)
    (x ∘ Sum.inr)

/-- Unapplied definitional equation for `blockSmooth1`. -/
theorem blockSmooth1_def :
    (blockSmooth1 (I₁ := I₁) (I₂ := I₂) (R := R)) =
      fun L₁₁ L₁₂ P₁ n₁ b x ↦
        Sum.elim
          (affineIter (1 - P₁ * L₁₁) (P₁ *ᵥ (b ∘ Sum.inl - L₁₂ *ᵥ (x ∘ Sum.inr)))
            (x ∘ Sum.inl) n₁)
          (x ∘ Sum.inr) :=
  rfl

/-- Applied evaluation of `blockSmooth1`. -/
@[simp, grind =]
theorem blockSmooth1_apply (L₁₁ : Matrix I₁ I₁ R) (L₁₂ : Matrix I₁ I₂ R) (P₁ : Matrix I₁ I₁ R)
    (n₁ : ℕ) (b : I₁ ⊕ I₂ → R) (x : I₁ ⊕ I₂ → R) :
    blockSmooth1 L₁₁ L₁₂ P₁ n₁ b x =
      Sum.elim
        (affineIter (1 - P₁ * L₁₁) (P₁ *ᵥ (b ∘ Sum.inl - L₁₂ *ᵥ (x ∘ Sum.inr))) (x ∘ Sum.inl) n₁)
        (x ∘ Sum.inr) :=
  rfl

end BlockSmooth1

section BlockSmooth2

variable {I₁ I₂ R : Type*} [Fintype I₁] [Fintype I₂] [DecidableEq I₂] [CommRing R]

/-- Second-block (`V₂` interior) relaxation sweep of `n₂` steps holding the first block fixed. -/
@[expose] def blockSmooth2 (L₂₁ : Matrix I₂ I₁ R) (L₂₂ : Matrix I₂ I₂ R) (P₂ : Matrix I₂ I₂ R)
    (n₂ : ℕ) (b : I₁ ⊕ I₂ → R) (x : I₁ ⊕ I₂ → R) : I₁ ⊕ I₂ → R :=
  Sum.elim
    (x ∘ Sum.inl)
    (affineIter (1 - P₂ * L₂₂) (P₂ *ᵥ (b ∘ Sum.inr - L₂₁ *ᵥ (x ∘ Sum.inl))) (x ∘ Sum.inr) n₂)

/-- Unapplied definitional equation for `blockSmooth2`. -/
theorem blockSmooth2_def :
    (blockSmooth2 (I₁ := I₁) (I₂ := I₂) (R := R)) =
      fun L₂₁ L₂₂ P₂ n₂ b x ↦
        Sum.elim
          (x ∘ Sum.inl)
          (affineIter (1 - P₂ * L₂₂) (P₂ *ᵥ (b ∘ Sum.inr - L₂₁ *ᵥ (x ∘ Sum.inl)))
            (x ∘ Sum.inr) n₂) :=
  rfl

/-- Applied evaluation of `blockSmooth2`. -/
@[simp, grind =]
theorem blockSmooth2_apply (L₂₁ : Matrix I₂ I₁ R) (L₂₂ : Matrix I₂ I₂ R) (P₂ : Matrix I₂ I₂ R)
    (n₂ : ℕ) (b : I₁ ⊕ I₂ → R) (x : I₁ ⊕ I₂ → R) :
    blockSmooth2 L₂₁ L₂₂ P₂ n₂ b x =
      Sum.elim
        (x ∘ Sum.inl)
        (affineIter (1 - P₂ * L₂₂) (P₂ *ᵥ (b ∘ Sum.inr - L₂₁ *ᵥ (x ∘ Sum.inl))) (x ∘ Sum.inr) n₂) :=
  rfl

end BlockSmooth2

section IntegratedSmoother

variable {I₁ I₂ R : Type*} [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂] [CommRing R]

private theorem one_sub_neumannPrecondOp_mul {I : Type*} [Fintype I] [DecidableEq I]
    (P L : Matrix I I R) (n : ℕ) :
    1 - neumannPrecondOp P L n * L = (1 - P * L) ^ n := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [neumannPrecondOp_succ, add_mul, ← sub_sub, ih, pow_succ, mul_assoc]
    noncomm_ring

/-- Symmetric three-stage integrated boundary–interior smoothing step (`V₁` then `V₂` then `V₁`)
of Algorithm 3. -/
@[expose] def integratedSmoothStep (L₁₁ : Matrix I₁ I₁ R) (L₁₂ : Matrix I₁ I₂ R)
    (L₂₁ : Matrix I₂ I₁ R) (L₂₂ : Matrix I₂ I₂ R)
    (P₁ : Matrix I₁ I₁ R) (n₁ : ℕ) (P₂ : Matrix I₂ I₂ R) (n₂ : ℕ)
    (b x : I₁ ⊕ I₂ → R) : I₁ ⊕ I₂ → R :=
  blockSmooth1 L₁₁ L₁₂ P₁ n₁ b (blockSmooth2 L₂₁ L₂₂ P₂ n₂ b (blockSmooth1 L₁₁ L₁₂ P₁ n₁ b x))

/-- Unapplied definitional equation for `integratedSmoothStep`. -/
theorem integratedSmoothStep_def :
    (integratedSmoothStep (I₁ := I₁) (I₂ := I₂) (R := R)) =
      fun L₁₁ L₁₂ L₂₁ L₂₂ P₁ n₁ P₂ n₂ b x ↦
        blockSmooth1 L₁₁ L₁₂ P₁ n₁ b
          (blockSmooth2 L₂₁ L₂₂ P₂ n₂ b (blockSmooth1 L₁₁ L₁₂ P₁ n₁ b x)) :=
  rfl

/-- Applied evaluation of `integratedSmoothStep`. -/
@[simp, grind =]
theorem integratedSmoothStep_apply (L₁₁ : Matrix I₁ I₁ R) (L₁₂ : Matrix I₁ I₂ R)
    (L₂₁ : Matrix I₂ I₁ R) (L₂₂ : Matrix I₂ I₂ R)
    (P₁ : Matrix I₁ I₁ R) (n₁ : ℕ) (P₂ : Matrix I₂ I₂ R) (n₂ : ℕ)
    (b x : I₁ ⊕ I₂ → R) :
    integratedSmoothStep L₁₁ L₁₂ L₂₁ L₂₂ P₁ n₁ P₂ n₂ b x =
      blockSmooth1 L₁₁ L₁₂ P₁ n₁ b
        (blockSmooth2 L₂₁ L₂₂ P₂ n₂ b (blockSmooth1 L₁₁ L₁₂ P₁ n₁ b x)) :=
  rfl

/-- Effective block operator `C` of the integrated boundary–interior smoother. -/
@[expose] def integratedSmoothOp (L₁₁ : Matrix I₁ I₁ R) (L₁₂ : Matrix I₁ I₂ R)
    (L₂₁ : Matrix I₂ I₁ R) (L₂₂ : Matrix I₂ I₂ R)
    (P₁ : Matrix I₁ I₁ R) (n₁ : ℕ) (P₂ : Matrix I₂ I₂ R) (n₂ : ℕ) :
    Matrix (I₁ ⊕ I₂) (I₁ ⊕ I₂) R :=
  let C₁ := neumannPrecondOp P₁ L₁₁ n₁
  let C₂ := neumannPrecondOp P₂ L₂₂ n₂
  Matrix.fromBlocks
    (C₁ + C₁ * L₁₂ * C₂ * L₂₁ * C₁ + (1 - P₁ * L₁₁) ^ n₁ * C₁)
    (-(C₁ * L₁₂ * C₂))
    (-(C₂ * L₂₁ * C₁))
    C₂

/-- Unapplied definitional equation for `integratedSmoothOp`. -/
theorem integratedSmoothOp_def :
    (integratedSmoothOp (I₁ := I₁) (I₂ := I₂) (R := R)) =
      fun L₁₁ L₁₂ L₂₁ L₂₂ P₁ n₁ P₂ n₂ ↦
        let C₁ := neumannPrecondOp P₁ L₁₁ n₁
        let C₂ := neumannPrecondOp P₂ L₂₂ n₂
        Matrix.fromBlocks
          (C₁ + C₁ * L₁₂ * C₂ * L₂₁ * C₁ + (1 - P₁ * L₁₁) ^ n₁ * C₁)
          (-(C₁ * L₁₂ * C₂))
          (-(C₂ * L₂₁ * C₁))
          C₂ :=
  rfl

/-- Applied evaluation of `integratedSmoothOp`. -/
@[simp, grind =]
theorem integratedSmoothOp_apply (L₁₁ : Matrix I₁ I₁ R) (L₁₂ : Matrix I₁ I₂ R)
    (L₂₁ : Matrix I₂ I₁ R) (L₂₂ : Matrix I₂ I₂ R)
    (P₁ : Matrix I₁ I₁ R) (n₁ : ℕ) (P₂ : Matrix I₂ I₂ R) (n₂ : ℕ) :
    integratedSmoothOp L₁₁ L₁₂ L₂₁ L₂₂ P₁ n₁ P₂ n₂ =
      let C₁ := neumannPrecondOp P₁ L₁₁ n₁
      let C₂ := neumannPrecondOp P₂ L₂₂ n₂
      Matrix.fromBlocks
        (C₁ + C₁ * L₁₂ * C₂ * L₂₁ * C₁ + (1 - P₁ * L₁₁) ^ n₁ * C₁)
        (-(C₁ * L₁₂ * C₂))
        (-(C₂ * L₂₁ * C₁))
        C₂ :=
  rfl

/-- `n` outer iterations of the integrated boundary–interior smoother starting from `x`. -/
@[expose] def integratedSmoothIter (L₁₁ : Matrix I₁ I₁ R) (L₁₂ : Matrix I₁ I₂ R)
    (L₂₁ : Matrix I₂ I₁ R) (L₂₂ : Matrix I₂ I₂ R)
    (P₁ : Matrix I₁ I₁ R) (n₁ : ℕ) (P₂ : Matrix I₂ I₂ R) (n₂ : ℕ)
    (n : ℕ) (b x : I₁ ⊕ I₂ → R) : I₁ ⊕ I₂ → R :=
  Nat.iterate (integratedSmoothStep L₁₁ L₁₂ L₂₁ L₂₂ P₁ n₁ P₂ n₂ b) n x

/-- Unapplied definitional equation for `integratedSmoothIter`. -/
theorem integratedSmoothIter_def :
    (integratedSmoothIter (I₁ := I₁) (I₂ := I₂) (R := R)) =
      fun L₁₁ L₁₂ L₂₁ L₂₂ P₁ n₁ P₂ n₂ n b x ↦
        Nat.iterate (integratedSmoothStep L₁₁ L₁₂ L₂₁ L₂₂ P₁ n₁ P₂ n₂ b) n x :=
  rfl

/-- Applied evaluation of `integratedSmoothIter`. -/
@[simp, grind =]
theorem integratedSmoothIter_apply (L₁₁ : Matrix I₁ I₁ R) (L₁₂ : Matrix I₁ I₂ R)
    (L₂₁ : Matrix I₂ I₁ R) (L₂₂ : Matrix I₂ I₂ R)
    (P₁ : Matrix I₁ I₁ R) (n₁ : ℕ) (P₂ : Matrix I₂ I₂ R) (n₂ : ℕ)
    (n : ℕ) (b x : I₁ ⊕ I₂ → R) :
    integratedSmoothIter L₁₁ L₁₂ L₂₁ L₂₂ P₁ n₁ P₂ n₂ n b x =
      Nat.iterate (integratedSmoothStep L₁₁ L₁₂ L₂₁ L₂₂ P₁ n₁ P₂ n₂ b) n x :=
  rfl

/-- Residual-correction representation of `integratedSmoothStep` for arbitrary initial state `x`. -/
theorem integratedSmoothStep_eq_residualStep (L₁₁ : Matrix I₁ I₁ R) (L₁₂ : Matrix I₁ I₂ R)
    (L₂₁ : Matrix I₂ I₁ R) (L₂₂ : Matrix I₂ I₂ R)
    (P₁ : Matrix I₁ I₁ R) (n₁ : ℕ) (P₂ : Matrix I₂ I₂ R) (n₂ : ℕ)
    (b x : I₁ ⊕ I₂ → R) :
    integratedSmoothStep L₁₁ L₁₂ L₂₁ L₂₂ P₁ n₁ P₂ n₂ b x =
      residualStep (Matrix.fromBlocks L₁₁ L₁₂ L₂₁ L₂₂)
        (integratedSmoothOp L₁₁ L₁₂ L₂₁ L₂₂ P₁ n₁ P₂ n₂) b x := by
  set C₁ := neumannPrecondOp P₁ L₁₁ n₁
  set C₂ := neumannPrecondOp P₂ L₂₂ n₂
  set x₁ := x ∘ Sum.inl
  set x₂ := x ∘ Sum.inr
  set b₁ := b ∘ Sum.inl
  set b₂ := b ∘ Sum.inr
  set r₁ := b₁ - (L₁₁ *ᵥ x₁ + L₁₂ *ᵥ x₂)
  set r₂ := b₂ - (L₂₁ *ᵥ x₁ + L₂₂ *ᵥ x₂)
  have h1 : affineIter (1 - P₁ * L₁₁) (P₁ *ᵥ (b₁ - L₁₂ *ᵥ x₂)) x₁ n₁ = x₁ + C₁ *ᵥ r₁ := by
    rw [affineIter_residualStep_eq, ← one_sub_neumannPrecondOp_mul P₁ L₁₁ n₁,
      Matrix.sub_mulVec, Matrix.one_mulVec]
    change x₁ - (C₁ * L₁₁) *ᵥ x₁ + C₁ *ᵥ (b₁ - L₁₂ *ᵥ x₂) = x₁ + C₁ *ᵥ r₁
    have hr1 : b₁ - L₁₂ *ᵥ x₂ - L₁₁ *ᵥ x₁ = r₁ := by
      simp only [r₁]
      abel
    rw [← Matrix.mulVec_mulVec, ← hr1]
    simp only [Matrix.mulVec_sub]
    abel
  have h2 :
      affineIter (1 - P₂ * L₂₂) (P₂ *ᵥ (b₂ - L₂₁ *ᵥ (x₁ + C₁ *ᵥ r₁))) x₂ n₂ =
        x₂ + C₂ *ᵥ (r₂ - L₂₁ *ᵥ (C₁ *ᵥ r₁)) := by
    rw [affineIter_residualStep_eq, ← one_sub_neumannPrecondOp_mul P₂ L₂₂ n₂,
      Matrix.sub_mulVec, Matrix.one_mulVec]
    change x₂ - (C₂ * L₂₂) *ᵥ x₂ + C₂ *ᵥ (b₂ - L₂₁ *ᵥ (x₁ + C₁ *ᵥ r₁)) =
      x₂ + C₂ *ᵥ (r₂ - L₂₁ *ᵥ (C₁ *ᵥ r₁))
    have hr2 : b₂ - L₂₁ *ᵥ (x₁ + C₁ *ᵥ r₁) - L₂₂ *ᵥ x₂ = r₂ - L₂₁ *ᵥ (C₁ *ᵥ r₁) := by
      rw [Matrix.mulVec_add]
      simp only [r₂]
      abel
    rw [← Matrix.mulVec_mulVec, ← hr2]
    simp only [Matrix.mulVec_sub]
    abel
  have h3 :
      affineIter (1 - P₁ * L₁₁)
        (P₁ *ᵥ (b₁ - L₁₂ *ᵥ (x₂ + C₂ *ᵥ (r₂ - L₂₁ *ᵥ (C₁ *ᵥ r₁))))) (x₁ + C₁ *ᵥ r₁) n₁ =
        x₁ + (C₁ + C₁ * L₁₂ * C₂ * L₂₁ * C₁ + (1 - P₁ * L₁₁) ^ n₁ * C₁) *ᵥ r₁ +
          (-(C₁ * L₁₂ * C₂)) *ᵥ r₂ := by
    have hsplit :
        affineIter (1 - P₁ * L₁₁)
          (P₁ *ᵥ (b₁ - L₁₂ *ᵥ (x₂ + C₂ *ᵥ (r₂ - L₂₁ *ᵥ (C₁ *ᵥ r₁))))) (x₁ + C₁ *ᵥ r₁) n₁ =
          ((1 - P₁ * L₁₁) ^ n₁ *ᵥ x₁ + C₁ *ᵥ (b₁ - L₁₂ *ᵥ x₂)) +
            ((1 - P₁ * L₁₁) ^ n₁ * C₁) *ᵥ r₁ + (-(C₁ * L₁₂ * C₂)) *ᵥ r₂ +
            (C₁ * L₁₂ * C₂ * L₂₁ * C₁) *ᵥ r₁ := by
      rw [affineIter_residualStep_eq]
      change (1 - P₁ * L₁₁) ^ n₁ *ᵥ (x₁ + C₁ *ᵥ r₁) +
        C₁ *ᵥ (b₁ - L₁₂ *ᵥ (x₂ + C₂ *ᵥ (r₂ - L₂₁ *ᵥ (C₁ *ᵥ r₁)))) = _
      simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.neg_mulVec,
        Matrix.mul_assoc]
      abel
    rw [hsplit, ← affineIter_residualStep_eq, h1,
      Matrix.add_mulVec, Matrix.add_mulVec]
    abel
  have hres₁ : (b - Matrix.fromBlocks L₁₁ L₁₂ L₂₁ L₂₂ *ᵥ x) ∘ Sum.inl = r₁ := by
    ext k
    simp [Matrix.fromBlocks_mulVec, r₁, b₁, x₁, x₂]
  have hres₂ : (b - Matrix.fromBlocks L₁₁ L₁₂ L₂₁ L₂₂ *ᵥ x) ∘ Sum.inr = r₂ := by
    ext k
    simp [Matrix.fromBlocks_mulVec, r₂, b₂, x₁, x₂]
  rw [integratedSmoothStep_apply, residualStep_apply, integratedSmoothOp_apply,
    Matrix.fromBlocks_mulVec, hres₁, hres₂]
  ext (i | j)
  · simp only [blockSmooth1_apply, blockSmooth2_apply, Sum.elim_comp_inl, Sum.elim_comp_inr,
      Sum.elim_inl, Pi.add_apply]
    change (affineIter (1 - P₁ * L₁₁)
      (P₁ *ᵥ (b₁ - L₁₂ *ᵥ (affineIter (1 - P₂ * L₂₂)
        (P₂ *ᵥ (b₂ - L₂₁ *ᵥ (affineIter (1 - P₁ * L₁₁)
          (P₁ *ᵥ (b₁ - L₁₂ *ᵥ x₂)) x₁ n₁))) x₂ n₂)))
      (affineIter (1 - P₁ * L₁₁) (P₁ *ᵥ (b₁ - L₁₂ *ᵥ x₂)) x₁ n₁) n₁) i =
      x₁ i + (((C₁ + C₁ * L₁₂ * C₂ * L₂₁ * C₁ + (1 - P₁ * L₁₁) ^ n₁ * C₁) *ᵥ r₁) i +
        ((-(C₁ * L₁₂ * C₂)) *ᵥ r₂) i)
    rw [h1, h2, h3]
    simp [add_assoc]
  · simp only [blockSmooth1_apply, blockSmooth2_apply, Sum.elim_comp_inl, Sum.elim_comp_inr,
      Sum.elim_inr, Pi.add_apply]
    change (affineIter (1 - P₂ * L₂₂)
      (P₂ *ᵥ (b₂ - L₂₁ *ᵥ (affineIter (1 - P₁ * L₁₁)
        (P₁ *ᵥ (b₁ - L₁₂ *ᵥ x₂)) x₁ n₁))) x₂ n₂) j =
      x₂ j + (((-(C₂ * L₂₁ * C₁)) *ᵥ r₁) j + (C₂ *ᵥ r₂) j)
    rw [h1, h2, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.neg_mulVec]
    simp [sub_eq_add_neg, add_comm]

/-- Action of `integratedSmoothStep` from zero initial state equals multiplication by
`integratedSmoothOp`. -/
theorem integratedSmoothStep_zero_init (L₁₁ : Matrix I₁ I₁ R) (L₁₂ : Matrix I₁ I₂ R)
    (L₂₁ : Matrix I₂ I₁ R) (L₂₂ : Matrix I₂ I₂ R)
    (P₁ : Matrix I₁ I₁ R) (n₁ : ℕ) (P₂ : Matrix I₂ I₂ R) (n₂ : ℕ)
    (b : I₁ ⊕ I₂ → R) :
    integratedSmoothStep L₁₁ L₁₂ L₂₁ L₂₂ P₁ n₁ P₂ n₂ b 0 =
      integratedSmoothOp L₁₁ L₁₂ L₂₁ L₂₂ P₁ n₁ P₂ n₂ *ᵥ b := by
  rw [integratedSmoothStep_eq_residualStep, residualStep_apply, Matrix.mulVec_zero, sub_zero,
    zero_add]

/-- Symmetry of the integrated boundary–interior smoother operator `integratedSmoothOp` when the
block matrix `L` and both local smoother operators `P₁`, `P₂` are symmetric. -/
theorem isSymm_integratedSmoothOp {L₁₁ : Matrix I₁ I₁ R} {L₁₂ : Matrix I₁ I₂ R}
    {L₂₁ : Matrix I₂ I₁ R} {L₂₂ : Matrix I₂ I₂ R}
    (hL : (Matrix.fromBlocks L₁₁ L₁₂ L₂₁ L₂₂).IsSymm)
    {P₁ : Matrix I₁ I₁ R} (hP₁ : P₁.IsSymm) (n₁ : ℕ)
    {P₂ : Matrix I₂ I₂ R} (hP₂ : P₂.IsSymm) (n₂ : ℕ) :
    (integratedSmoothOp L₁₁ L₁₂ L₂₁ L₂₂ P₁ n₁ P₂ n₂).IsSymm := by
  have hLblocks :
      Matrix.fromBlocks L₁₁ᵀ L₂₁ᵀ L₁₂ᵀ L₂₂ᵀ = Matrix.fromBlocks L₁₁ L₁₂ L₂₁ L₂₂ := by
    rw [← Matrix.fromBlocks_transpose]
    exact hL.eq
  rcases Matrix.fromBlocks_inj.mp hLblocks with ⟨hL₁₁, hL₂₁, hL₁₂, hL₂₂⟩
  set C₁ := neumannPrecondOp P₁ L₁₁ n₁
  set C₂ := neumannPrecondOp P₂ L₂₂ n₂
  have hC₁ : C₁ᵀ = C₁ := (isSymm_neumannPrecondOp hP₁ hL₁₁ n₁).eq
  have hC₂ : C₂ᵀ = C₂ := (isSymm_neumannPrecondOp hP₂ hL₂₂ n₂).eq
  have hcoupled : ((1 - P₁ * L₁₁) ^ n₁ * C₁)ᵀ = (1 - P₁ * L₁₁) ^ n₁ * C₁ :=
    (one_sub_mul_pow_mul_neumannPrecondOp_comm hP₁ hL₁₁ n₁).eq
  change (integratedSmoothOp L₁₁ L₁₂ L₂₁ L₂₂ P₁ n₁ P₂ n₂)ᵀ =
    integratedSmoothOp L₁₁ L₁₂ L₂₁ L₂₂ P₁ n₁ P₂ n₂
  rw [integratedSmoothOp_apply, Matrix.fromBlocks_transpose, Matrix.fromBlocks_inj]
  refine ⟨?_, ?_, ?_, hC₂⟩
  · rw [Matrix.transpose_add, Matrix.transpose_add, hC₁, hcoupled,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
      hC₁, hC₂, hL₁₂, hL₂₁]
    simp only [Matrix.mul_assoc]
    rfl
  · rw [Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_mul,
      hC₁, hC₂, hL₂₁, ← Matrix.mul_assoc]
  · rw [Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_mul,
      hC₁, hC₂, hL₁₂, ← Matrix.mul_assoc]

/-- Combined action and symmetry theorem for Algorithm 3. -/
theorem integratedSmooth_symmetric {L₁₁ : Matrix I₁ I₁ R} {L₁₂ : Matrix I₁ I₂ R}
    {L₂₁ : Matrix I₂ I₁ R} {L₂₂ : Matrix I₂ I₂ R}
    (hL : (Matrix.fromBlocks L₁₁ L₁₂ L₂₁ L₂₂).IsSymm)
    {P₁ : Matrix I₁ I₁ R} (hP₁ : P₁.IsSymm) (n₁ : ℕ)
    {P₂ : Matrix I₂ I₂ R} (hP₂ : P₂.IsSymm) (n₂ : ℕ)
    (b : I₁ ⊕ I₂ → R) :
    integratedSmoothStep L₁₁ L₁₂ L₂₁ L₂₂ P₁ n₁ P₂ n₂ b 0 =
        integratedSmoothOp L₁₁ L₁₂ L₂₁ L₂₂ P₁ n₁ P₂ n₂ *ᵥ b ∧
      (integratedSmoothOp L₁₁ L₁₂ L₂₁ L₂₂ P₁ n₁ P₂ n₂).IsSymm :=
  ⟨integratedSmoothStep_zero_init L₁₁ L₁₂ L₂₁ L₂₂ P₁ n₁ P₂ n₂ b,
   isSymm_integratedSmoothOp hL hP₁ n₁ hP₂ n₂⟩

end IntegratedSmoother

end Papers.arxiv_2312_10615
