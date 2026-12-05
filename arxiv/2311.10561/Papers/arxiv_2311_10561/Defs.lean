module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Shanpu Shen, Hongyu Li,
   Marco Di Renzo, Bruno Clerckx, "A Universal Framework for Multiport Network Analysis of
   Reconfigurable Intelligent Surfaces", arXiv:2311.10561 (v2),
   https://arxiv.org/abs/2311.10561. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Block
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.Analysis.Matrix.Cayley

/-!
# Multiport Network Analysis Foundations for RIS-Aided Systems

This module formalizes the 3-block port decomposition (`T`, `I`, `R`) and the multiport network
equations in impedance (`Z`), admittance (`Y`), and scattering (`S`) parameters from Section II of
*A Universal Framework for Multiport Network Analysis of Reconfigurable Intelligent Surfaces*
(`arXiv:2311.10561v2`).

## Main declarations

- `PortIdx`: 3-way disjoint union `(ιT ⊕ ιI) ⊕ ιR` indexing transmitter, RIS, and receiver ports.
- `block3Mat`, `blkTT`..`blkRR`, `blockDiag3`, `vec3`, `vecT`, `vecI`, `vecR`: 3x3 block matrix
  and 3-block vector constructors and projections with full `@[simp]` evaluation API.
- `block3Mat_transpose`, `blkTT_transpose`..`blkRR_transpose`, `transpose_eq_self_iff_blocks`:
  transpose identities and block characterization of reciprocal `3 × 3` port matrices
  (`main.tex:210`).
- `SatisfiesImpedanceModel`, `SatisfiesAdmittanceModel`, `SatisfiesScatteringModel`: terminal
  voltage, current, and wave equations (`eq:vZi`–`eq:GammaR`).
- `impedanceToScattering`, `scatteringToImpedance`: Cayley transforms between `Z`- and
  `S`-parameters (`eq:S`, `eq:GammaT`, `eq:Theta`, `eq:GammaR`, `eq:Z`).
- `impedanceToScattering_transpose`, `impedanceToScattering_transpose_eq_self`: transpose
  equivariance and reciprocity preservation of `impedanceToScattering`.
- `impedance_iff_admittance_model`, `impedance_iff_scattering_model`: equivalence of the three
  multiport network descriptions and source transformations (`eq:is`, `eq:bs`).

## Source correspondence

- `main.tex`, Section II (`sec:analysis`, lines 170–326), equations `eq:vZi`–`eq:GammaR`, and
  Section III-E source relations (`eq:is`, `eq:bs`, lines 604–609).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_10561

open Matrix

/-- Three-way disjoint port index type for transmitter (`ιT`), RIS (`ιI`), and receiver (`ιR`). -/
abbrev PortIdx (ιT ιI ιR : Type*) := (ιT ⊕ ιI) ⊕ ιR

/-- Embed a transmitter index into `PortIdx`. -/
def idxT {ιT ιI ιR : Type*} (i : ιT) : PortIdx ιT ιI ιR := Sum.inl (Sum.inl i)

/-- Embed an RIS index into `PortIdx`. -/
def idxI {ιT ιI ιR : Type*} (i : ιI) : PortIdx ιT ιI ιR := Sum.inl (Sum.inr i)

/-- Embed a receiver index into `PortIdx`. -/
def idxR {ιT ιI ιR : Type*} (i : ιR) : PortIdx ιT ιI ιR := Sum.inr i

/-- Construct a 3-block column vector `[vT; vI; vR]` on `PortIdx ιT ιI ιR`. -/
def vec3 {ιT ιI ιR α : Type*} (vT : ιT → α) (vI : ιI → α) (vR : ιR → α) :
    PortIdx ιT ιI ιR → α :=
  Sum.elim (Sum.elim vT vI) vR

/-- Extract the transmitter block of a 3-block vector. -/
def vecT {ιT ιI ιR α : Type*} (v : PortIdx ιT ιI ιR → α) : ιT → α := fun i ↦ v (idxT i)

/-- Extract the RIS block of a 3-block vector. -/
def vecI {ιT ιI ιR α : Type*} (v : PortIdx ιT ιI ιR → α) : ιI → α := fun i ↦ v (idxI i)

/-- Extract the receiver block of a 3-block vector. -/
def vecR {ιT ιI ιR α : Type*} (v : PortIdx ιT ιI ιR → α) : ιR → α := fun i ↦ v (idxR i)

@[simp] theorem vec3_apply_T {ιT ιI ιR α : Type*} (vT : ιT → α) (vI : ιI → α) (vR : ιR → α)
    (i : ιT) : vec3 vT vI vR (idxT i) = vT i := by rfl

@[simp] theorem vec3_apply_I {ιT ιI ιR α : Type*} (vT : ιT → α) (vI : ιI → α) (vR : ιR → α)
    (i : ιI) : vec3 vT vI vR (idxI i) = vI i := by rfl

@[simp] theorem vec3_apply_R {ιT ιI ιR α : Type*} (vT : ιT → α) (vI : ιI → α) (vR : ιR → α)
    (i : ιR) : vec3 vT vI vR (idxR i) = vR i := by rfl

@[simp] theorem vecT_vec3 {ιT ιI ιR α : Type*} (vT : ιT → α) (vI : ιI → α) (vR : ιR → α) :
    vecT (vec3 vT vI vR) = vT := by rfl

@[simp] theorem vecI_vec3 {ιT ιI ιR α : Type*} (vT : ιT → α) (vI : ιI → α) (vR : ιR → α) :
    vecI (vec3 vT vI vR) = vI := by rfl

@[simp] theorem vecR_vec3 {ιT ιI ιR α : Type*} (vT : ιT → α) (vI : ιI → α) (vR : ιR → α) :
    vecR (vec3 vT vI vR) = vR := by rfl

@[simp] theorem vec3_decomp {ιT ιI ιR α : Type*} (v : PortIdx ιT ιI ιR → α) :
    vec3 (vecT v) (vecI v) (vecR v) = v := by
  ext x
  rcases x with (i | i) | i <;> rfl

theorem vec3_ext {ιT ιI ιR α : Type*} {u v : PortIdx ιT ιI ιR → α}
    (hT : vecT u = vecT v) (hI : vecI u = vecI v) (hR : vecR u = vecR v) : u = v := by
  rw [← vec3_decomp u, ← vec3_decomp v, hT, hI, hR]

@[simp] theorem vecT_add {ιT ιI ιR α : Type*} [Add α] (u v : PortIdx ιT ιI ιR → α) :
    vecT (u + v) = vecT u + vecT v := by rfl

@[simp] theorem vecI_add {ιT ιI ιR α : Type*} [Add α] (u v : PortIdx ιT ιI ιR → α) :
    vecI (u + v) = vecI u + vecI v := by rfl

@[simp] theorem vecR_add {ιT ιI ιR α : Type*} [Add α] (u v : PortIdx ιT ιI ιR → α) :
    vecR (u + v) = vecR u + vecR v := by rfl

@[simp] theorem vecT_sub {ιT ιI ιR α : Type*} [Sub α] (u v : PortIdx ιT ιI ιR → α) :
    vecT (u - v) = vecT u - vecT v := by rfl

@[simp] theorem vecI_sub {ιT ιI ιR α : Type*} [Sub α] (u v : PortIdx ιT ιI ιR → α) :
    vecI (u - v) = vecI u - vecI v := by rfl

@[simp] theorem vecR_sub {ιT ιI ιR α : Type*} [Sub α] (u v : PortIdx ιT ιI ιR → α) :
    vecR (u - v) = vecR u - vecR v := by rfl

@[simp] theorem vecT_smul {ιT ιI ιR α β : Type*} [SMul α β] (c : α) (v : PortIdx ιT ιI ιR → β) :
    vecT (c • v) = c • vecT v := by rfl

@[simp] theorem vecI_smul {ιT ιI ιR α β : Type*} [SMul α β] (c : α) (v : PortIdx ιT ιI ιR → β) :
    vecI (c • v) = c • vecI v := by rfl

@[simp] theorem vecR_smul {ιT ιI ιR α β : Type*} [SMul α β] (c : α) (v : PortIdx ιT ιI ιR → β) :
    vecR (c • v) = c • vecR v := by rfl

@[simp] theorem vecT_zero {ιT ιI ιR α : Type*} [Zero α] :
    vecT (0 : PortIdx ιT ιI ιR → α) = 0 := by rfl

@[simp] theorem vecI_zero {ιT ιI ιR α : Type*} [Zero α] :
    vecI (0 : PortIdx ιT ιI ιR → α) = 0 := by rfl

@[simp] theorem vecR_zero {ιT ιI ιR α : Type*} [Zero α] :
    vecR (0 : PortIdx ιT ιI ιR → α) = 0 := by rfl

/-- Construct a `3 × 3` block matrix from nine submatrices. -/
def block3Mat {ιT ιI ιR κT κI κR α : Type*}
    (MTT : Matrix ιT κT α) (MTI : Matrix ιT κI α) (MTR : Matrix ιT κR α)
    (MIT : Matrix ιI κT α) (MII : Matrix ιI κI α) (MIR : Matrix ιI κR α)
    (MRT : Matrix ιR κT α) (MRI : Matrix ιR κI α) (MRR : Matrix ιR κR α) :
    Matrix (PortIdx ιT ιI ιR) (PortIdx κT κI κR) α :=
  Matrix.of fun x y ↦ match x, y with
    | Sum.inl (Sum.inl i), Sum.inl (Sum.inl j) => MTT i j
    | Sum.inl (Sum.inl i), Sum.inl (Sum.inr j) => MTI i j
    | Sum.inl (Sum.inl i), Sum.inr j => MTR i j
    | Sum.inl (Sum.inr i), Sum.inl (Sum.inl j) => MIT i j
    | Sum.inl (Sum.inr i), Sum.inl (Sum.inr j) => MII i j
    | Sum.inl (Sum.inr i), Sum.inr j => MIR i j
    | Sum.inr i, Sum.inl (Sum.inl j) => MRT i j
    | Sum.inr i, Sum.inl (Sum.inr j) => MRI i j
    | Sum.inr i, Sum.inr j => MRR i j

/-- Extract the `(T, T)` block of a `3 × 3` block matrix. -/
def blkTT {ιT ιI ιR κT κI κR α : Type*}
    (M : Matrix (PortIdx ιT ιI ιR) (PortIdx κT κI κR) α) : Matrix ιT κT α :=
  Matrix.of fun i j ↦ M (idxT i) (idxT j)

/-- Extract the `(T, I)` block of a `3 × 3` block matrix. -/
def blkTI {ιT ιI ιR κT κI κR α : Type*}
    (M : Matrix (PortIdx ιT ιI ιR) (PortIdx κT κI κR) α) : Matrix ιT κI α :=
  Matrix.of fun i j ↦ M (idxT i) (idxI j)

/-- Extract the `(T, R)` block of a `3 × 3` block matrix. -/
def blkTR {ιT ιI ιR κT κI κR α : Type*}
    (M : Matrix (PortIdx ιT ιI ιR) (PortIdx κT κI κR) α) : Matrix ιT κR α :=
  Matrix.of fun i j ↦ M (idxT i) (idxR j)

/-- Extract the `(I, T)` block of a `3 × 3` block matrix. -/
def blkIT {ιT ιI ιR κT κI κR α : Type*}
    (M : Matrix (PortIdx ιT ιI ιR) (PortIdx κT κI κR) α) : Matrix ιI κT α :=
  Matrix.of fun i j ↦ M (idxI i) (idxT j)

/-- Extract the `(I, I)` block of a `3 × 3` block matrix. -/
def blkII {ιT ιI ιR κT κI κR α : Type*}
    (M : Matrix (PortIdx ιT ιI ιR) (PortIdx κT κI κR) α) : Matrix ιI κI α :=
  Matrix.of fun i j ↦ M (idxI i) (idxI j)

/-- Extract the `(I, R)` block of a `3 × 3` block matrix. -/
def blkIR {ιT ιI ιR κT κI κR α : Type*}
    (M : Matrix (PortIdx ιT ιI ιR) (PortIdx κT κI κR) α) : Matrix ιI κR α :=
  Matrix.of fun i j ↦ M (idxI i) (idxR j)

/-- Extract the `(R, T)` block of a `3 × 3` block matrix. -/
def blkRT {ιT ιI ιR κT κI κR α : Type*}
    (M : Matrix (PortIdx ιT ιI ιR) (PortIdx κT κI κR) α) : Matrix ιR κT α :=
  Matrix.of fun i j ↦ M (idxR i) (idxT j)

/-- Extract the `(R, I)` block of a `3 × 3` block matrix. -/
def blkRI {ιT ιI ιR κT κI κR α : Type*}
    (M : Matrix (PortIdx ιT ιI ιR) (PortIdx κT κI κR) α) : Matrix ιR κI α :=
  Matrix.of fun i j ↦ M (idxR i) (idxI j)

/-- Extract the `(R, R)` block of a `3 × 3` block matrix. -/
def blkRR {ιT ιI ιR κT κI κR α : Type*}
    (M : Matrix (PortIdx ιT ιI ιR) (PortIdx κT κI κR) α) : Matrix ιR κR α :=
  Matrix.of fun i j ↦ M (idxR i) (idxR j)

section Block3Simp

variable {ιT ιI ιR κT κI κR α : Type*}
  (MTT : Matrix ιT κT α) (MTI : Matrix ιT κI α) (MTR : Matrix ιT κR α)
  (MIT : Matrix ιI κT α) (MII : Matrix ιI κI α) (MIR : Matrix ιI κR α)
  (MRT : Matrix ιR κT α) (MRI : Matrix ιR κI α) (MRR : Matrix ιR κR α)

@[simp] theorem block3Mat_apply_TT (i : ιT) (j : κT) :
    block3Mat MTT MTI MTR MIT MII MIR MRT MRI MRR (idxT i) (idxT j) = MTT i j := by rfl

@[simp] theorem block3Mat_apply_TI (i : ιT) (j : κI) :
    block3Mat MTT MTI MTR MIT MII MIR MRT MRI MRR (idxT i) (idxI j) = MTI i j := by rfl

@[simp] theorem block3Mat_apply_TR (i : ιT) (j : κR) :
    block3Mat MTT MTI MTR MIT MII MIR MRT MRI MRR (idxT i) (idxR j) = MTR i j := by rfl

@[simp] theorem block3Mat_apply_IT (i : ιI) (j : κT) :
    block3Mat MTT MTI MTR MIT MII MIR MRT MRI MRR (idxI i) (idxT j) = MIT i j := by rfl

@[simp] theorem block3Mat_apply_II (i : ιI) (j : κI) :
    block3Mat MTT MTI MTR MIT MII MIR MRT MRI MRR (idxI i) (idxI j) = MII i j := by rfl

@[simp] theorem block3Mat_apply_IR (i : ιI) (j : κR) :
    block3Mat MTT MTI MTR MIT MII MIR MRT MRI MRR (idxI i) (idxR j) = MIR i j := by rfl

@[simp] theorem block3Mat_apply_RT (i : ιR) (j : κT) :
    block3Mat MTT MTI MTR MIT MII MIR MRT MRI MRR (idxR i) (idxT j) = MRT i j := by rfl

@[simp] theorem block3Mat_apply_RI (i : ιR) (j : κI) :
    block3Mat MTT MTI MTR MIT MII MIR MRT MRI MRR (idxR i) (idxI j) = MRI i j := by rfl

@[simp] theorem block3Mat_apply_RR (i : ιR) (j : κR) :
    block3Mat MTT MTI MTR MIT MII MIR MRT MRI MRR (idxR i) (idxR j) = MRR i j := by rfl

@[simp] theorem blkTT_block3Mat :
    blkTT (block3Mat MTT MTI MTR MIT MII MIR MRT MRI MRR) = MTT := by rfl

@[simp] theorem blkTI_block3Mat :
    blkTI (block3Mat MTT MTI MTR MIT MII MIR MRT MRI MRR) = MTI := by rfl

@[simp] theorem blkTR_block3Mat :
    blkTR (block3Mat MTT MTI MTR MIT MII MIR MRT MRI MRR) = MTR := by rfl

@[simp] theorem blkIT_block3Mat :
    blkIT (block3Mat MTT MTI MTR MIT MII MIR MRT MRI MRR) = MIT := by rfl

@[simp] theorem blkII_block3Mat :
    blkII (block3Mat MTT MTI MTR MIT MII MIR MRT MRI MRR) = MII := by rfl

@[simp] theorem blkIR_block3Mat :
    blkIR (block3Mat MTT MTI MTR MIT MII MIR MRT MRI MRR) = MIR := by rfl

@[simp] theorem blkRT_block3Mat :
    blkRT (block3Mat MTT MTI MTR MIT MII MIR MRT MRI MRR) = MRT := by rfl

@[simp] theorem blkRI_block3Mat :
    blkRI (block3Mat MTT MTI MTR MIT MII MIR MRT MRI MRR) = MRI := by rfl

@[simp] theorem blkRR_block3Mat :
    blkRR (block3Mat MTT MTI MTR MIT MII MIR MRT MRI MRR) = MRR := by rfl

end Block3Simp

@[simp] theorem block3Mat_decomp {ιT ιI ιR κT κI κR α : Type*}
    (M : Matrix (PortIdx ιT ιI ιR) (PortIdx κT κI κR) α) :
    block3Mat (blkTT M) (blkTI M) (blkTR M)
      (blkIT M) (blkII M) (blkIR M)
      (blkRT M) (blkRI M) (blkRR M) = M := by
  ext x y
  rcases x with (i | i) | i <;> rcases y with (j | j) | j <;> rfl

theorem block3Mat_ext {ιT ιI ιR κT κI κR α : Type*}
    {M N : Matrix (PortIdx ιT ιI ιR) (PortIdx κT κI κR) α}
    (hTT : blkTT M = blkTT N) (hTI : blkTI M = blkTI N) (hTR : blkTR M = blkTR N)
    (hIT : blkIT M = blkIT N) (hII : blkII M = blkII N) (hIR : blkIR M = blkIR N)
    (hRT : blkRT M = blkRT N) (hRI : blkRI M = blkRI N) (hRR : blkRR M = blkRR N) :
    M = N := by
  rw [← block3Mat_decomp M, ← block3Mat_decomp N,
    hTT, hTI, hTR, hIT, hII, hIR, hRT, hRI, hRR]

theorem block3Mat_eq_fromBlocks {ιT ιI ιR κT κI κR α : Type*}
    (MTT : Matrix ιT κT α) (MTI : Matrix ιT κI α) (MTR : Matrix ιT κR α)
    (MIT : Matrix ιI κT α) (MII : Matrix ιI κI α) (MIR : Matrix ιI κR α)
    (MRT : Matrix ιR κT α) (MRI : Matrix ιR κI α) (MRR : Matrix ιR κR α) :
    block3Mat MTT MTI MTR MIT MII MIR MRT MRI MRR =
      Matrix.fromBlocks
        (Matrix.fromBlocks MTT MTI MIT MII)
        (Matrix.of (Sum.elim MTR MIR))
        (Matrix.of (fun i ↦ Sum.elim (MRT i) (MRI i)))
        MRR := by
  ext x y
  rcases x with (i | i) | i <;> rcases y with (j | j) | j <;> rfl

/-- Block-diagonal `3 × 3` matrix `diag(D₁, D₂, D₃)`. -/
def blockDiag3 {ιT ιI ιR α : Type*} [Zero α]
    (D₁ : Matrix ιT ιT α) (D₂ : Matrix ιI ιI α) (D₃ : Matrix ιR ιR α) :
    Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) α :=
  block3Mat D₁ 0 0 0 D₂ 0 0 0 D₃

@[simp] theorem blkTT_blockDiag3 {ιT ιI ιR α : Type*} [Zero α]
    (D₁ : Matrix ιT ιT α) (D₂ : Matrix ιI ιI α) (D₃ : Matrix ιR ιR α) :
    blkTT (blockDiag3 D₁ D₂ D₃) = D₁ := by rfl

@[simp] theorem blkII_blockDiag3 {ιT ιI ιR α : Type*} [Zero α]
    (D₁ : Matrix ιT ιT α) (D₂ : Matrix ιI ιI α) (D₃ : Matrix ιR ιR α) :
    blkII (blockDiag3 D₁ D₂ D₃) = D₂ := by rfl

@[simp] theorem blkRR_blockDiag3 {ιT ιI ιR α : Type*} [Zero α]
    (D₁ : Matrix ιT ιT α) (D₂ : Matrix ιI ιI α) (D₃ : Matrix ιR ιR α) :
    blkRR (blockDiag3 D₁ D₂ D₃) = D₃ := by rfl

@[simp] theorem blkTI_blockDiag3 {ιT ιI ιR α : Type*} [Zero α]
    (D₁ : Matrix ιT ιT α) (D₂ : Matrix ιI ιI α) (D₃ : Matrix ιR ιR α) :
    blkTI (blockDiag3 D₁ D₂ D₃) = 0 := by rfl

@[simp] theorem blkTR_blockDiag3 {ιT ιI ιR α : Type*} [Zero α]
    (D₁ : Matrix ιT ιT α) (D₂ : Matrix ιI ιI α) (D₃ : Matrix ιR ιR α) :
    blkTR (blockDiag3 D₁ D₂ D₃) = 0 := by rfl

@[simp] theorem blkIT_blockDiag3 {ιT ιI ιR α : Type*} [Zero α]
    (D₁ : Matrix ιT ιT α) (D₂ : Matrix ιI ιI α) (D₃ : Matrix ιR ιR α) :
    blkIT (blockDiag3 D₁ D₂ D₃) = 0 := by rfl

@[simp] theorem blkIR_blockDiag3 {ιT ιI ιR α : Type*} [Zero α]
    (D₁ : Matrix ιT ιT α) (D₂ : Matrix ιI ιI α) (D₃ : Matrix ιR ιR α) :
    blkIR (blockDiag3 D₁ D₂ D₃) = 0 := by rfl

@[simp] theorem blkRT_blockDiag3 {ιT ιI ιR α : Type*} [Zero α]
    (D₁ : Matrix ιT ιT α) (D₂ : Matrix ιI ιI α) (D₃ : Matrix ιR ιR α) :
    blkRT (blockDiag3 D₁ D₂ D₃) = 0 := by rfl

@[simp] theorem blkRI_blockDiag3 {ιT ιI ιR α : Type*} [Zero α]
    (D₁ : Matrix ιT ιT α) (D₂ : Matrix ιI ιI α) (D₃ : Matrix ιR ιR α) :
    blkRI (blockDiag3 D₁ D₂ D₃) = 0 := by rfl

theorem blockDiag3_one {ιT ιI ιR α : Type*} [Zero α] [One α]
    [DecidableEq ιT] [DecidableEq ιI] [DecidableEq ιR] :
    blockDiag3 (1 : Matrix ιT ιT α) (1 : Matrix ιI ιI α) (1 : Matrix ιR ιR α) = 1 := by
  ext x y
  rcases x with (i | i) | i <;> rcases y with (j | j) | j <;>
    simp [blockDiag3, block3Mat, Matrix.one_apply]

theorem blockDiag3_mul {ιT ιI ιR α : Type*} [Fintype ιT] [Fintype ιI] [Fintype ιR]
    [NonUnitalNonAssocSemiring α]
    (A₁ B₁ : Matrix ιT ιT α) (A₂ B₂ : Matrix ιI ιI α) (A₃ B₃ : Matrix ιR ιR α) :
    blockDiag3 A₁ A₂ A₃ * blockDiag3 B₁ B₂ B₃ = blockDiag3 (A₁ * B₁) (A₂ * B₂) (A₃ * B₃) := by
  ext x y
  rcases x with (i | i) | i <;> rcases y with (j | j) | j <;>
    simp [blockDiag3, block3Mat, Matrix.mul_apply, Fintype.sum_sum_type]

theorem blockDiag3_mul_inv_eq_one {ιT ιI ιR α : Type*} [Fintype ιT] [Fintype ιI] [Fintype ιR]
    [DecidableEq ιT] [DecidableEq ιI] [DecidableEq ιR] [CommRing α]
    {D₁ : Matrix ιT ιT α} {D₂ : Matrix ιI ιI α} {D₃ : Matrix ιR ιR α}
    (h₁ : IsUnit D₁.det) (h₂ : IsUnit D₂.det) (h₃ : IsUnit D₃.det) :
    blockDiag3 D₁ D₂ D₃ * blockDiag3 D₁⁻¹ D₂⁻¹ D₃⁻¹ = 1 := by
  rw [blockDiag3_mul, mul_nonsing_inv _ h₁, mul_nonsing_inv _ h₂, mul_nonsing_inv _ h₃,
    blockDiag3_one]

theorem inv_mul_blockDiag3_eq_one {ιT ιI ιR α : Type*} [Fintype ιT] [Fintype ιI] [Fintype ιR]
    [DecidableEq ιT] [DecidableEq ιI] [DecidableEq ιR] [CommRing α]
    {D₁ : Matrix ιT ιT α} {D₂ : Matrix ιI ιI α} {D₃ : Matrix ιR ιR α}
    (h₁ : IsUnit D₁.det) (h₂ : IsUnit D₂.det) (h₃ : IsUnit D₃.det) :
    blockDiag3 D₁⁻¹ D₂⁻¹ D₃⁻¹ * blockDiag3 D₁ D₂ D₃ = 1 := by
  rw [blockDiag3_mul, nonsing_inv_mul _ h₁, nonsing_inv_mul _ h₂, nonsing_inv_mul _ h₃,
    blockDiag3_one]

theorem blockDiag3_inv {ιT ιI ιR α : Type*} [Fintype ιT] [Fintype ιI] [Fintype ιR]
    [DecidableEq ιT] [DecidableEq ιI] [DecidableEq ιR] [CommRing α]
    {D₁ : Matrix ιT ιT α} {D₂ : Matrix ιI ιI α} {D₃ : Matrix ιR ιR α}
    (h₁ : IsUnit D₁.det) (h₂ : IsUnit D₂.det) (h₃ : IsUnit D₃.det) :
    (blockDiag3 D₁ D₂ D₃)⁻¹ = blockDiag3 D₁⁻¹ D₂⁻¹ D₃⁻¹ :=
  inv_eq_right_inv (blockDiag3_mul_inv_eq_one h₁ h₂ h₃)

theorem isUnit_det_blockDiag3 {ιT ιI ιR α : Type*} [Fintype ιT] [Fintype ιI] [Fintype ιR]
    [DecidableEq ιT] [DecidableEq ιI] [DecidableEq ιR] [CommRing α]
    {D₁ : Matrix ιT ιT α} {D₂ : Matrix ιI ιI α} {D₃ : Matrix ιR ιR α}
    (h₁ : IsUnit D₁.det) (h₂ : IsUnit D₂.det) (h₃ : IsUnit D₃.det) :
    IsUnit (blockDiag3 D₁ D₂ D₃).det :=
  isUnit_det_of_right_inverse (blockDiag3_mul_inv_eq_one h₁ h₂ h₃)

theorem block3Mat_mul {ιT ιI ιR κT κI κR μT μI μR α : Type*}
    [Fintype κT] [Fintype κI] [Fintype κR] [NonUnitalNonAssocSemiring α]
    (ATT : Matrix ιT κT α) (ATI : Matrix ιT κI α) (ATR : Matrix ιT κR α)
    (AIT : Matrix ιI κT α) (AII : Matrix ιI κI α) (AIR : Matrix ιI κR α)
    (ART : Matrix ιR κT α) (ARI : Matrix ιR κI α) (ARR : Matrix ιR κR α)
    (BTT : Matrix κT μT α) (BTI : Matrix κT μI α) (BTR : Matrix κT μR α)
    (BIT : Matrix κI μT α) (BII : Matrix κI μI α) (BIR : Matrix κI μR α)
    (BRT : Matrix κR μT α) (BRI : Matrix κR μI α) (BRR : Matrix κR μR α) :
    block3Mat ATT ATI ATR AIT AII AIR ART ARI ARR *
      block3Mat BTT BTI BTR BIT BII BIR BRT BRI BRR =
    block3Mat
      (ATT * BTT + ATI * BIT + ATR * BRT)
      (ATT * BTI + ATI * BII + ATR * BRI)
      (ATT * BTR + ATI * BIR + ATR * BRR)
      (AIT * BTT + AII * BIT + AIR * BRT)
      (AIT * BTI + AII * BII + AIR * BRI)
      (AIT * BTR + AII * BIR + AIR * BRR)
      (ART * BTT + ARI * BIT + ARR * BRT)
      (ART * BTI + ARI * BII + ARR * BRI)
      (ART * BTR + ARI * BIR + ARR * BRR) := by
  ext x y
  rcases x with (i | i) | i <;> rcases y with (j | j) | j <;>
    simp [block3Mat, Matrix.mul_apply, Fintype.sum_sum_type, add_assoc]

theorem block3Mat_mul_vec3 {ιT ιI ιR κT κI κR α : Type*}
    [Fintype κT] [Fintype κI] [Fintype κR] [NonUnitalNonAssocSemiring α]
    (ATT : Matrix ιT κT α) (ATI : Matrix ιT κI α) (ATR : Matrix ιT κR α)
    (AIT : Matrix ιI κT α) (AII : Matrix ιI κI α) (AIR : Matrix ιI κR α)
    (ART : Matrix ιR κT α) (ARI : Matrix ιR κI α) (ARR : Matrix ιR κR α)
    (xT : κT → α) (xI : κI → α) (xR : κR → α) :
    block3Mat ATT ATI ATR AIT AII AIR ART ARI ARR *ᵥ vec3 xT xI xR =
      vec3
        (ATT *ᵥ xT + ATI *ᵥ xI + ATR *ᵥ xR)
        (AIT *ᵥ xT + AII *ᵥ xI + AIR *ᵥ xR)
        (ART *ᵥ xT + ARI *ᵥ xI + ARR *ᵥ xR) := by
  ext x
  rcases x with (i | i) | i <;>
    simp [block3Mat, vec3, mulVec, dotProduct, Fintype.sum_sum_type, add_assoc]

theorem block3Mat_add {ιT ιI ιR κT κI κR α : Type*} [Add α]
    (ATT BTT : Matrix ιT κT α) (ATI BTI : Matrix ιT κI α) (ATR BTR : Matrix ιT κR α)
    (AIT BIT : Matrix ιI κT α) (AII BII : Matrix ιI κI α) (AIR BIR : Matrix ιI κR α)
    (ART BRT : Matrix ιR κT α) (ARI BRI : Matrix ιR κI α) (ARR BRR : Matrix ιR κR α) :
    block3Mat ATT ATI ATR AIT AII AIR ART ARI ARR +
      block3Mat BTT BTI BTR BIT BII BIR BRT BRI BRR =
    block3Mat (ATT + BTT) (ATI + BTI) (ATR + BTR)
      (AIT + BIT) (AII + BII) (AIR + BIR)
      (ART + BRT) (ARI + BRI) (ARR + BRR) := by
  ext x y
  rcases x with (i | i) | i <;> rcases y with (j | j) | j <;> rfl

theorem block3Mat_sub {ιT ιI ιR κT κI κR α : Type*} [Sub α]
    (ATT BTT : Matrix ιT κT α) (ATI BTI : Matrix ιT κI α) (ATR BTR : Matrix ιT κR α)
    (AIT BIT : Matrix ιI κT α) (AII BII : Matrix ιI κI α) (AIR BIR : Matrix ιI κR α)
    (ART BRT : Matrix ιR κT α) (ARI BRI : Matrix ιR κI α) (ARR BRR : Matrix ιR κR α) :
    block3Mat ATT ATI ATR AIT AII AIR ART ARI ARR -
      block3Mat BTT BTI BTR BIT BII BIR BRT BRI BRR =
    block3Mat (ATT - BTT) (ATI - BTI) (ATR - BTR)
      (AIT - BIT) (AII - BII) (AIR - BIR)
      (ART - BRT) (ARI - BRI) (ARR - BRR) := by
  ext x y
  rcases x with (i | i) | i <;> rcases y with (j | j) | j <;> rfl

theorem block3Mat_smul {ιT ιI ιR κT κI κR α β : Type*} [SMul α β] (c : α)
    (MTT : Matrix ιT κT β) (MTI : Matrix ιT κI β) (MTR : Matrix ιT κR β)
    (MIT : Matrix ιI κT β) (MII : Matrix ιI κI β) (MIR : Matrix ιI κR β)
    (MRT : Matrix ιR κT β) (MRI : Matrix ιR κI β) (MRR : Matrix ιR κR β) :
    c • block3Mat MTT MTI MTR MIT MII MIR MRT MRI MRR =
      block3Mat (c • MTT) (c • MTI) (c • MTR)
        (c • MIT) (c • MII) (c • MIR)
        (c • MRT) (c • MRI) (c • MRR) := by
  ext x y
  rcases x with (i | i) | i <;> rcases y with (j | j) | j <;> rfl

theorem block3Mat_one {ιT ιI ιR α : Type*} [Zero α] [One α]
    [DecidableEq ιT] [DecidableEq ιI] [DecidableEq ιR] :
    block3Mat (1 : Matrix ιT ιT α) 0 0 0 (1 : Matrix ιI ιI α) 0 0 0 (1 : Matrix ιR ιR α) = 1 :=
  blockDiag3_one

theorem idxT_def {ιT ιI ιR : Type*} (i : ιT) :
    (idxT i : PortIdx ιT ιI ιR) = Sum.inl (Sum.inl i) := by rfl

theorem idxI_def {ιT ιI ιR : Type*} (i : ιI) :
    (idxI i : PortIdx ιT ιI ιR) = Sum.inl (Sum.inr i) := by rfl

theorem idxR_def {ιT ιI ιR : Type*} (i : ιR) :
    (idxR i : PortIdx ιT ιI ιR) = Sum.inr i := by rfl

@[simp] theorem vecT_apply {ιT ιI ιR α : Type*} (v : PortIdx ιT ιI ιR → α) (i : ιT) :
    vecT v i = v (idxT i) := by rfl

@[simp] theorem vecI_apply {ιT ιI ιR α : Type*} (v : PortIdx ιT ιI ιR → α) (i : ιI) :
    vecI v i = v (idxI i) := by rfl

@[simp] theorem vecR_apply {ιT ιI ιR α : Type*} (v : PortIdx ιT ιI ιR → α) (i : ιR) :
    vecR v i = v (idxR i) := by rfl

@[simp] theorem vecT_neg {ιT ιI ιR α : Type*} [Neg α] (v : PortIdx ιT ιI ιR → α) :
    vecT (-v) = -vecT v := by rfl

@[simp] theorem vecI_neg {ιT ιI ιR α : Type*} [Neg α] (v : PortIdx ιT ιI ιR → α) :
    vecI (-v) = -vecI v := by rfl

@[simp] theorem vecR_neg {ιT ιI ιR α : Type*} [Neg α] (v : PortIdx ιT ιI ιR → α) :
    vecR (-v) = -vecR v := by rfl

@[simp] theorem blkTT_apply {ιT ιI ιR κT κI κR α : Type*}
    (M : Matrix (PortIdx ιT ιI ιR) (PortIdx κT κI κR) α) (i : ιT) (j : κT) :
    blkTT M i j = M (idxT i) (idxT j) := by rfl

@[simp] theorem blkTI_apply {ιT ιI ιR κT κI κR α : Type*}
    (M : Matrix (PortIdx ιT ιI ιR) (PortIdx κT κI κR) α) (i : ιT) (j : κI) :
    blkTI M i j = M (idxT i) (idxI j) := by rfl

@[simp] theorem blkTR_apply {ιT ιI ιR κT κI κR α : Type*}
    (M : Matrix (PortIdx ιT ιI ιR) (PortIdx κT κI κR) α) (i : ιT) (j : κR) :
    blkTR M i j = M (idxT i) (idxR j) := by rfl

@[simp] theorem blkIT_apply {ιT ιI ιR κT κI κR α : Type*}
    (M : Matrix (PortIdx ιT ιI ιR) (PortIdx κT κI κR) α) (i : ιI) (j : κT) :
    blkIT M i j = M (idxI i) (idxT j) := by rfl

@[simp] theorem blkII_apply {ιT ιI ιR κT κI κR α : Type*}
    (M : Matrix (PortIdx ιT ιI ιR) (PortIdx κT κI κR) α) (i : ιI) (j : κI) :
    blkII M i j = M (idxI i) (idxI j) := by rfl

@[simp] theorem blkIR_apply {ιT ιI ιR κT κI κR α : Type*}
    (M : Matrix (PortIdx ιT ιI ιR) (PortIdx κT κI κR) α) (i : ιI) (j : κR) :
    blkIR M i j = M (idxI i) (idxR j) := by rfl

@[simp] theorem blkRT_apply {ιT ιI ιR κT κI κR α : Type*}
    (M : Matrix (PortIdx ιT ιI ιR) (PortIdx κT κI κR) α) (i : ιR) (j : κT) :
    blkRT M i j = M (idxR i) (idxT j) := by rfl

@[simp] theorem blkRI_apply {ιT ιI ιR κT κI κR α : Type*}
    (M : Matrix (PortIdx ιT ιI ιR) (PortIdx κT κI κR) α) (i : ιR) (j : κI) :
    blkRI M i j = M (idxR i) (idxI j) := by rfl

@[simp] theorem blkRR_apply {ιT ιI ιR κT κI κR α : Type*}
    (M : Matrix (PortIdx ιT ιI ιR) (PortIdx κT κI κR) α) (i : ιR) (j : κR) :
    blkRR M i j = M (idxR i) (idxR j) := by rfl

theorem blockDiag3_def {ιT ιI ιR α : Type*} [Zero α]
    (D₁ : Matrix ιT ιT α) (D₂ : Matrix ιI ιI α) (D₃ : Matrix ιR ιR α) :
    blockDiag3 D₁ D₂ D₃ = block3Mat D₁ 0 0 0 D₂ 0 0 0 D₃ := by rfl

theorem block3Mat_zero {ιT ιI ιR κT κI κR α : Type*} [Zero α] :
    (block3Mat 0 0 0 0 0 0 0 0 0 : Matrix (PortIdx ιT ιI ιR) (PortIdx κT κI κR) α) = 0 := by
  ext x y
  rcases x with (i | i) | i <;> rcases y with (j | j) | j <;> rfl

theorem block3Mat_neg {ιT ιI ιR κT κI κR α : Type*} [Neg α]
    (MTT : Matrix ιT κT α) (MTI : Matrix ιT κI α) (MTR : Matrix ιT κR α)
    (MIT : Matrix ιI κT α) (MII : Matrix ιI κI α) (MIR : Matrix ιI κR α)
    (MRT : Matrix ιR κT α) (MRI : Matrix ιR κI α) (MRR : Matrix ιR κR α) :
    -block3Mat MTT MTI MTR MIT MII MIR MRT MRI MRR =
      block3Mat (-MTT) (-MTI) (-MTR) (-MIT) (-MII) (-MIR) (-MRT) (-MRI) (-MRR) := by
  ext x y
  rcases x with (i | i) | i <;> rcases y with (j | j) | j <;> rfl

theorem blockDiag3_zero {ιT ιI ιR α : Type*} [Zero α] :
    (blockDiag3 0 0 0 : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) α) = 0 :=
  block3Mat_zero

theorem blockDiag3_neg {ιT ιI ιR α : Type*} [NegZeroClass α]
    (D₁ : Matrix ιT ιT α) (D₂ : Matrix ιI ιI α) (D₃ : Matrix ιR ιR α) :
    -blockDiag3 D₁ D₂ D₃ = blockDiag3 (-D₁) (-D₂) (-D₃) := by
  ext x y
  rcases x with (i | i) | i <;> rcases y with (j | j) | j <;> simp [blockDiag3, block3Mat]

theorem blockDiag3_add {ιT ιI ιR α : Type*} [AddZeroClass α]
    (A₁ B₁ : Matrix ιT ιT α) (A₂ B₂ : Matrix ιI ιI α) (A₃ B₃ : Matrix ιR ιR α) :
    blockDiag3 A₁ A₂ A₃ + blockDiag3 B₁ B₂ B₃ = blockDiag3 (A₁ + B₁) (A₂ + B₂) (A₃ + B₃) := by
  rw [blockDiag3_def, blockDiag3_def, block3Mat_add, blockDiag3_def]
  simp only [add_zero]

theorem blockDiag3_sub {ιT ιI ιR α : Type*} [AddGroup α]
    (A₁ B₁ : Matrix ιT ιT α) (A₂ B₂ : Matrix ιI ιI α) (A₃ B₃ : Matrix ιR ιR α) :
    blockDiag3 A₁ A₂ A₃ - blockDiag3 B₁ B₂ B₃ = blockDiag3 (A₁ - B₁) (A₂ - B₂) (A₃ - B₃) := by
  rw [blockDiag3_def, blockDiag3_def, block3Mat_sub, blockDiag3_def]
  simp only [sub_zero]

theorem blockDiag3_smul {ιT ιI ιR α β : Type*} [Zero β] [SMulZeroClass α β] (c : α)
    (D₁ : Matrix ιT ιT β) (D₂ : Matrix ιI ιI β) (D₃ : Matrix ιR ιR β) :
    c • blockDiag3 D₁ D₂ D₃ = blockDiag3 (c • D₁) (c • D₂) (c • D₃) := by
  ext x y
  rcases x with (i | i) | i <;> rcases y with (j | j) | j <;> simp [blockDiag3, block3Mat]

theorem blockDiag3_mulVec {ιT ιI ιR α : Type*} [Fintype ιT] [Fintype ιI] [Fintype ιR]
    [NonUnitalNonAssocSemiring α]
    (D₁ : Matrix ιT ιT α) (D₂ : Matrix ιI ιI α) (D₃ : Matrix ιR ιR α)
    (x : PortIdx ιT ιI ιR → α) :
    blockDiag3 D₁ D₂ D₃ *ᵥ x = vec3 (D₁ *ᵥ vecT x) (D₂ *ᵥ vecI x) (D₃ *ᵥ vecR x) := by
  conv_lhs => rw [← vec3_decomp x, blockDiag3_def]
  rw [block3Mat_mul_vec3]
  simp only [zero_mulVec, add_zero, zero_add]

theorem vecT_mulVec {ιT ιI ιR κT κI κR α : Type*}
    [Fintype κT] [Fintype κI] [Fintype κR] [NonUnitalNonAssocSemiring α]
    (M : Matrix (PortIdx ιT ιI ιR) (PortIdx κT κI κR) α) (x : PortIdx κT κI κR → α) :
    vecT (M *ᵥ x) = blkTT M *ᵥ vecT x + blkTI M *ᵥ vecI x + blkTR M *ᵥ vecR x := by
  conv_lhs => rw [← block3Mat_decomp M, ← vec3_decomp x, block3Mat_mul_vec3, vecT_vec3]

theorem vecI_mulVec {ιT ιI ιR κT κI κR α : Type*}
    [Fintype κT] [Fintype κI] [Fintype κR] [NonUnitalNonAssocSemiring α]
    (M : Matrix (PortIdx ιT ιI ιR) (PortIdx κT κI κR) α) (x : PortIdx κT κI κR → α) :
    vecI (M *ᵥ x) = blkIT M *ᵥ vecT x + blkII M *ᵥ vecI x + blkIR M *ᵥ vecR x := by
  conv_lhs => rw [← block3Mat_decomp M, ← vec3_decomp x, block3Mat_mul_vec3, vecI_vec3]

theorem vecR_mulVec {ιT ιI ιR κT κI κR α : Type*}
    [Fintype κT] [Fintype κI] [Fintype κR] [NonUnitalNonAssocSemiring α]
    (M : Matrix (PortIdx ιT ιI ιR) (PortIdx κT κI κR) α) (x : PortIdx κT κI κR → α) :
    vecR (M *ᵥ x) = blkRT M *ᵥ vecT x + blkRI M *ᵥ vecI x + blkRR M *ᵥ vecR x := by
  conv_lhs => rw [← block3Mat_decomp M, ← vec3_decomp x, block3Mat_mul_vec3, vecR_vec3]

theorem block3Mat_mul_vec3_first {ιT ιI ιR κT κI κR α : Type*}
    [Fintype κT] [Fintype κI] [Fintype κR] [NonUnitalNonAssocSemiring α]
    (M : Matrix (PortIdx ιT ιI ιR) (PortIdx κT κI κR) α) (c₁ : κT → α) :
    M *ᵥ vec3 c₁ 0 0 = vec3 (blkTT M *ᵥ c₁) (blkIT M *ᵥ c₁) (blkRT M *ᵥ c₁) := by
  conv_lhs => rw [← block3Mat_decomp M, block3Mat_mul_vec3]
  simp only [mulVec_zero, add_zero]

/-! ### Multiport Network Equations (Section II) -/

/-- Impedance-parameter multiport network relations (`eq:vZi`, `eq:TX-z`, `eq:RIS-z`, `eq:RX-z`):
`v = Z *ᵥ i`, `v_T = v_{s,T} - Z_T *ᵥ i_T`, `v_I = -Z_I *ᵥ i_I`, and `v_R = -Z_R *ᵥ i_R`. -/
def SatisfiesImpedanceModel {ιT ιI ιR : Type*}
    [Fintype ιT] [Fintype ιI] [Fintype ιR]
    (Z : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ)
    (Z_T : Matrix ιT ιT ℂ) (Z_I : Matrix ιI ιI ℂ) (Z_R : Matrix ιR ιR ℂ)
    (v_sT : ιT → ℂ) (v i : PortIdx ιT ιI ιR → ℂ) : Prop :=
  v = Z *ᵥ i ∧
  vecT v = v_sT - Z_T *ᵥ vecT i ∧
  vecI v = -(Z_I *ᵥ vecI i) ∧
  vecR v = -(Z_R *ᵥ vecR i)

theorem satisfiesImpedanceModel_def {ιT ιI ιR : Type*}
    [Fintype ιT] [Fintype ιI] [Fintype ιR]
    (Z : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ)
    (Z_T : Matrix ιT ιT ℂ) (Z_I : Matrix ιI ιI ℂ) (Z_R : Matrix ιR ιR ℂ)
    (v_sT : ιT → ℂ) (v i : PortIdx ιT ιI ιR → ℂ) :
    SatisfiesImpedanceModel Z Z_T Z_I Z_R v_sT v i ↔
      v = Z *ᵥ i ∧
      vecT v = v_sT - Z_T *ᵥ vecT i ∧
      vecI v = -(Z_I *ᵥ vecI i) ∧
      vecR v = -(Z_R *ᵥ vecR i) := by rfl

/-- Admittance-parameter multiport network relations (`eq:iYv`, `eq:TX-y`, `eq:RIS-y`, `eq:RX-y`):
`i = Y *ᵥ v`, `i_T = i_{s,T} - Y_T *ᵥ v_T`, `i_I = -Y_I *ᵥ v_I`, and `i_R = -Y_R *ᵥ v_R`. -/
def SatisfiesAdmittanceModel {ιT ιI ιR : Type*}
    [Fintype ιT] [Fintype ιI] [Fintype ιR]
    (Y : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ)
    (Y_T : Matrix ιT ιT ℂ) (Y_I : Matrix ιI ιI ℂ) (Y_R : Matrix ιR ιR ℂ)
    (i_sT : ιT → ℂ) (v i : PortIdx ιT ιI ιR → ℂ) : Prop :=
  i = Y *ᵥ v ∧
  vecT i = i_sT - Y_T *ᵥ vecT v ∧
  vecI i = -(Y_I *ᵥ vecI v) ∧
  vecR i = -(Y_R *ᵥ vecR v)

theorem satisfiesAdmittanceModel_def {ιT ιI ιR : Type*}
    [Fintype ιT] [Fintype ιI] [Fintype ιR]
    (Y : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ)
    (Y_T : Matrix ιT ιT ℂ) (Y_I : Matrix ιI ιI ℂ) (Y_R : Matrix ιR ιR ℂ)
    (i_sT : ιT → ℂ) (v i : PortIdx ιT ιI ιR → ℂ) :
    SatisfiesAdmittanceModel Y Y_T Y_I Y_R i_sT v i ↔
      i = Y *ᵥ v ∧
      vecT i = i_sT - Y_T *ᵥ vecT v ∧
      vecI i = -(Y_I *ᵥ vecI v) ∧
      vecR i = -(Y_R *ᵥ vecR v) := by rfl

/-- Scattering-parameter multiport network relations (`eq:bSa`, `eq:TX-s`, `eq:RIS-s`, `eq:RX-s`):
`b = S *ᵥ a`, `a_T = b_{s,T} + Γ_T *ᵥ b_T`, `a_I = Θ *ᵥ b_I`, and `a_R = Γ_R *ᵥ b_R`. -/
def SatisfiesScatteringModel {ιT ιI ιR : Type*}
    [Fintype ιT] [Fintype ιI] [Fintype ιR]
    (S : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ)
    (Γ_T : Matrix ιT ιT ℂ) (Θ : Matrix ιI ιI ℂ) (Γ_R : Matrix ιR ιR ℂ)
    (b_sT : ιT → ℂ) (a b : PortIdx ιT ιI ιR → ℂ) : Prop :=
  b = S *ᵥ a ∧
  vecT a = b_sT + Γ_T *ᵥ vecT b ∧
  vecI a = Θ *ᵥ vecI b ∧
  vecR a = Γ_R *ᵥ vecR b

theorem satisfiesScatteringModel_def {ιT ιI ιR : Type*}
    [Fintype ιT] [Fintype ιI] [Fintype ιR]
    (S : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ)
    (Γ_T : Matrix ιT ιT ℂ) (Θ : Matrix ιI ιI ℂ) (Γ_R : Matrix ιR ιR ℂ)
    (b_sT : ιT → ℂ) (a b : PortIdx ιT ιI ιR → ℂ) :
    SatisfiesScatteringModel S Γ_T Θ Γ_R b_sT a b ↔
      b = S *ᵥ a ∧
      vecT a = b_sT + Γ_T *ᵥ vecT b ∧
      vecI a = Θ *ᵥ vecI b ∧
      vecR a = Γ_R *ᵥ vecR b := by rfl

/-- Port voltage `v = a + b` from incident and reflected waves (`eq:viab`). -/
def voltageOfWaves {ι : Type*} (a b : ι → ℂ) : ι → ℂ := a + b

/-- Port current `i = (a - b) / Z₀` from incident and reflected waves (`eq:viab`). -/
def currentOfWaves {ι : Type*} (Z₀ : ℂ) (a b : ι → ℂ) : ι → ℂ := Z₀⁻¹ • (a - b)

/-- Incident wave `a = (v + Z₀ i) / 2` from voltage and current (`eq:viab`). -/
def incidentWaveOfVI {ι : Type*} (Z₀ : ℂ) (v i : ι → ℂ) : ι → ℂ := (2 : ℂ)⁻¹ • (v + Z₀ • i)

/-- Reflected wave `b = (v - Z₀ i) / 2` from voltage and current (`eq:viab`). -/
def reflectedWaveOfVI {ι : Type*} (Z₀ : ℂ) (v i : ι → ℂ) : ι → ℂ := (2 : ℂ)⁻¹ • (v - Z₀ • i)

theorem voltageOfWaves_def {ι : Type*} (a b : ι → ℂ) : voltageOfWaves a b = a + b := by rfl

theorem currentOfWaves_def {ι : Type*} (Z₀ : ℂ) (a b : ι → ℂ) :
    currentOfWaves Z₀ a b = Z₀⁻¹ • (a - b) := by rfl

theorem incidentWaveOfVI_def {ι : Type*} (Z₀ : ℂ) (v i : ι → ℂ) :
    incidentWaveOfVI Z₀ v i = (2 : ℂ)⁻¹ • (v + Z₀ • i) := by rfl

theorem reflectedWaveOfVI_def {ι : Type*} (Z₀ : ℂ) (v i : ι → ℂ) :
    reflectedWaveOfVI Z₀ v i = (2 : ℂ)⁻¹ • (v - Z₀ • i) := by rfl

theorem voltageOfWaves_wavesOfVI {ι : Type*} (Z₀ : ℂ) (v i : ι → ℂ) :
    voltageOfWaves (incidentWaveOfVI Z₀ v i) (reflectedWaveOfVI Z₀ v i) = v := by
  ext k
  simp [voltageOfWaves, incidentWaveOfVI, reflectedWaveOfVI]
  ring

theorem currentOfWaves_wavesOfVI {ι : Type*} {Z₀ : ℂ} (hZ₀ : Z₀ ≠ 0) (v i : ι → ℂ) :
    currentOfWaves Z₀ (incidentWaveOfVI Z₀ v i) (reflectedWaveOfVI Z₀ v i) = i := by
  ext k
  simp [currentOfWaves, incidentWaveOfVI, reflectedWaveOfVI]
  field_simp [hZ₀]
  ring

theorem incidentWaveOfVI_ofWaves {ι : Type*} {Z₀ : ℂ} (hZ₀ : Z₀ ≠ 0) (a b : ι → ℂ) :
    incidentWaveOfVI Z₀ (voltageOfWaves a b) (currentOfWaves Z₀ a b) = a := by
  ext k
  simp [voltageOfWaves, currentOfWaves, incidentWaveOfVI]
  field_simp [hZ₀]
  ring

theorem reflectedWaveOfVI_ofWaves {ι : Type*} {Z₀ : ℂ} (hZ₀ : Z₀ ≠ 0) (a b : ι → ℂ) :
    reflectedWaveOfVI Z₀ (voltageOfWaves a b) (currentOfWaves Z₀ a b) = b := by
  ext k
  simp [voltageOfWaves, currentOfWaves, reflectedWaveOfVI]
  field_simp [hZ₀]
  ring

/-- Cayley conversion from an impedance matrix `Z` to a scattering matrix
`S = (Z + Z₀ I)⁻¹ (Z - Z₀ I)` (`eq:S`, `eq:GammaT`, `eq:Theta`, `eq:GammaR`). -/
def impedanceToScattering {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Z₀ : ℂ) (Z : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (Z + Z₀ • 1)⁻¹ * (Z - Z₀ • 1)

theorem impedanceToScattering_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Z₀ : ℂ) (Z : Matrix ι ι ℂ) :
    impedanceToScattering Z₀ Z = (Z + Z₀ • 1)⁻¹ * (Z - Z₀ • 1) := by rfl

/-- Inverse Cayley conversion from a scattering matrix `S` to an impedance matrix
`Z = Z₀ (I + S) (I - S)⁻¹` (`eq:Z` / Section III-E). -/
def scatteringToImpedance {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Z₀ : ℂ) (S : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Z₀ • ((1 + S) * (1 - S)⁻¹)

theorem scatteringToImpedance_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Z₀ : ℂ) (S : Matrix ι ι ℂ) :
    scatteringToImpedance Z₀ S = Z₀ • ((1 + S) * (1 - S)⁻¹) := by rfl

private theorem matrix_inv_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c : ℂ} (hc : c ≠ 0) (A : Matrix ι ι ℂ) :
    (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  by_cases hA : IsUnit A.det
  · apply inv_eq_right_inv
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ hc, one_smul,
      mul_nonsing_inv _ hA]
  · have hcA : ¬IsUnit (c • A).det := by
      rw [det_smul, IsUnit.mul_iff, not_and]
      intro _
      exact hA
    rw [nonsing_inv_apply_not_isUnit _ hcA, nonsing_inv_apply_not_isUnit _ hA, smul_zero]

/-- Commutativity of `(Z + Z₀ • 1)` and `(Z - Z₀ • 1)`. -/
theorem commute_add_smul_one_sub_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Z₀ : ℂ) (Z : Matrix ι ι ℂ) :
    Commute (Z + Z₀ • (1 : Matrix ι ι ℂ)) (Z - Z₀ • (1 : Matrix ι ι ℂ)) := by
  rw [Commute, SemiconjBy]
  calc
    (Z + Z₀ • (1 : Matrix ι ι ℂ)) * (Z - Z₀ • (1 : Matrix ι ι ℂ))
      = Z * Z - (Z₀ • (1 : Matrix ι ι ℂ)) * (Z₀ • (1 : Matrix ι ι ℂ)) := by
        simp only [add_mul, mul_sub, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, Matrix.one_mul]
        abel
    _ = (Z - Z₀ • (1 : Matrix ι ι ℂ)) * (Z + Z₀ • (1 : Matrix ι ι ℂ)) := by
        simp only [sub_mul, mul_add, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, Matrix.one_mul]
        abel

/-- Right-inverse form `impedanceToScattering Z₀ Z = (Z - Z₀ • 1) * (Z + Z₀ • 1)⁻¹`. -/
theorem impedanceToScattering_eq_mul_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Z₀ : ℂ} {Z : Matrix ι ι ℂ} (h : IsUnit (Z + Z₀ • 1).det) :
    impedanceToScattering Z₀ Z = (Z - Z₀ • 1) * (Z + Z₀ • 1)⁻¹ := by
  rw [impedanceToScattering_def]
  calc
    (Z + Z₀ • 1)⁻¹ * (Z - Z₀ • 1)
      = (Z + Z₀ • 1)⁻¹ * (Z - Z₀ • 1) * ((Z + Z₀ • 1) * (Z + Z₀ • 1)⁻¹) := by
        rw [mul_nonsing_inv _ h, Matrix.mul_one]
    _ = (Z + Z₀ • 1)⁻¹ * ((Z - Z₀ • 1) * (Z + Z₀ • 1)) * (Z + Z₀ • 1)⁻¹ := by
        simp only [Matrix.mul_assoc]
    _ = (Z + Z₀ • 1)⁻¹ * ((Z + Z₀ • 1) * (Z - Z₀ • 1)) * (Z + Z₀ • 1)⁻¹ := by
        rw [(commute_add_smul_one_sub_smul_one Z₀ Z).eq]
    _ = (Z - Z₀ • 1) * (Z + Z₀ • 1)⁻¹ := by
        rw [← Matrix.mul_assoc (Z + Z₀ • 1)⁻¹, nonsing_inv_mul _ h, Matrix.one_mul]

/-- Commutativity of `(1 + S)` and `(1 - S)`. -/
theorem commute_one_add_one_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℂ) :
    Commute (1 + S) (1 - S) := by
  simp [Commute, SemiconjBy, mul_add, add_mul, mul_sub, sub_mul]
  abel

/-- Left-inverse form `scatteringToImpedance Z₀ S = Z₀ • ((1 - S)⁻¹ * (1 + S))`. -/
theorem scatteringToImpedance_eq_inv_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Z₀ : ℂ} {S : Matrix ι ι ℂ} (h : IsUnit (1 - S).det) :
    scatteringToImpedance Z₀ S = Z₀ • ((1 - S)⁻¹ * (1 + S)) := by
  rw [scatteringToImpedance_def]
  congr 1
  calc
    (1 + S) * (1 - S)⁻¹
      = ((1 - S)⁻¹ * (1 - S)) * ((1 + S) * (1 - S)⁻¹) := by
        rw [nonsing_inv_mul _ h, Matrix.one_mul]
    _ = (1 - S)⁻¹ * ((1 - S) * (1 + S)) * (1 - S)⁻¹ := by
        simp only [Matrix.mul_assoc]
    _ = (1 - S)⁻¹ * ((1 + S) * (1 - S)) * (1 - S)⁻¹ := by
        rw [(commute_one_add_one_sub S).eq]
    _ = (1 - S)⁻¹ * (1 + S) := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ h, Matrix.mul_one]

/-- Express `Z` in `eq:Z` as `2 Z₀ (I - S)⁻¹ - Z₀ I`. -/
theorem scatteringToImpedance_eq_two_mul_inv_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Z₀ : ℂ} {S : Matrix ι ι ℂ} (h : IsUnit (1 - S).det) :
    scatteringToImpedance Z₀ S = (2 * Z₀) • (1 - S)⁻¹ - Z₀ • 1 := by
  rw [scatteringToImpedance_def]
  have h1S : (1 + S : Matrix ι ι ℂ) = (2 : ℂ) • 1 - (1 - S) := by
    ext i j
    simp [Matrix.one_apply]
    split_ifs <;> ring
  rw [h1S, sub_mul, smul_mul_assoc, one_mul, mul_nonsing_inv _ h, smul_sub, smul_smul,
    mul_comm Z₀ 2]

/-- Relationship between `Matrix.cayley` from `TauCeti.Analysis.Matrix.Cayley` and
`impedanceToScattering` (`S = -cayley (I • Z₀⁻¹ • Z)`). -/
theorem impedanceToScattering_eq_neg_cayley {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Z₀ : ℂ} (hZ₀ : Z₀ ≠ 0) (Z : Matrix ι ι ℂ) :
    impedanceToScattering Z₀ Z = -Matrix.cayley (Complex.I • (Z₀⁻¹ • Z)) := by
  rw [impedanceToScattering_def, Matrix.cayley_eq_inv_mul]
  have hZ₀' : Z₀ * Z₀⁻¹ = 1 := mul_inv_cancel₀ hZ₀
  have h1 : 1 - Complex.I • (Complex.I • (Z₀⁻¹ • Z)) = Z₀⁻¹ • (Z + Z₀ • 1) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.add_apply]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    split_ifs
    · rw [← mul_assoc, ← mul_assoc, hI2]
      field_simp [hZ₀]
      ring
    · rw [← mul_assoc, ← mul_assoc, hI2]
      ring
  have h2 : 1 + Complex.I • (Complex.I • (Z₀⁻¹ • Z)) = -(Z₀⁻¹ • (Z - Z₀ • 1)) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.neg_apply, Matrix.sub_apply]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    split_ifs
    · rw [← mul_assoc, ← mul_assoc, hI2]
      field_simp [hZ₀]
      ring
    · rw [← mul_assoc, ← mul_assoc, hI2]
      ring
  rw [h1, h2, matrix_inv_smul (inv_ne_zero hZ₀), inv_inv, Matrix.mul_neg,
    smul_mul_assoc, mul_smul_comm, smul_smul, hZ₀', one_smul, neg_neg]

theorem one_sub_impedanceToScattering {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Z₀ : ℂ} {Z : Matrix ι ι ℂ} (h : IsUnit (Z + Z₀ • 1).det) :
    1 - impedanceToScattering Z₀ Z = (2 * Z₀) • (Z + Z₀ • 1)⁻¹ := by
  rw [impedanceToScattering_def]
  have h1 : (1 : Matrix ι ι ℂ) = (Z + Z₀ • 1)⁻¹ * (Z + Z₀ • 1) :=
    (nonsing_inv_mul _ h).symm
  calc
    1 - (Z + Z₀ • 1)⁻¹ * (Z - Z₀ • 1)
      = (Z + Z₀ • 1)⁻¹ * (Z + Z₀ • 1) - (Z + Z₀ • 1)⁻¹ * (Z - Z₀ • 1) := by rw [← h1]
    _ = (Z + Z₀ • 1)⁻¹ * ((Z + Z₀ • 1) - (Z - Z₀ • 1)) := by rw [← mul_sub]
    _ = (Z + Z₀ • 1)⁻¹ * ((2 * Z₀) • (1 : Matrix ι ι ℂ)) := by
        congr 1
        ext i j
        simp [Matrix.one_apply]
        split_ifs <;> ring
    _ = (2 * Z₀) • (Z + Z₀ • 1)⁻¹ := by rw [mul_smul_comm, mul_one]

theorem one_add_impedanceToScattering {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Z₀ : ℂ} {Z : Matrix ι ι ℂ} (h : IsUnit (Z + Z₀ • 1).det) :
    1 + impedanceToScattering Z₀ Z = (2 : ℂ) • ((Z + Z₀ • 1)⁻¹ * Z) := by
  rw [impedanceToScattering_def]
  have h1 : (1 : Matrix ι ι ℂ) = (Z + Z₀ • 1)⁻¹ * (Z + Z₀ • 1) :=
    (nonsing_inv_mul _ h).symm
  calc
    1 + (Z + Z₀ • 1)⁻¹ * (Z - Z₀ • 1)
      = (Z + Z₀ • 1)⁻¹ * (Z + Z₀ • 1) + (Z + Z₀ • 1)⁻¹ * (Z - Z₀ • 1) := by rw [← h1]
    _ = (Z + Z₀ • 1)⁻¹ * ((Z + Z₀ • 1) + (Z - Z₀ • 1)) := by rw [← mul_add]
    _ = (Z + Z₀ • 1)⁻¹ * ((2 : ℂ) • Z) := by
        congr 1
        ext i j
        simp
        ring
    _ = (2 : ℂ) • ((Z + Z₀ • 1)⁻¹ * Z) := by rw [mul_smul_comm]

theorem scatteringToImpedance_impedanceToScattering {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Z₀ : ℂ} (hZ₀ : Z₀ ≠ 0) {Z : Matrix ι ι ℂ} (h : IsUnit (Z + Z₀ • 1).det) :
    scatteringToImpedance Z₀ (impedanceToScattering Z₀ Z) = Z := by
  rw [scatteringToImpedance_def, one_add_impedanceToScattering h, one_sub_impedanceToScattering h]
  have h2Z₀ : (2 * Z₀) ≠ 0 := mul_ne_zero two_ne_zero hZ₀
  have hcomm : Z * (Z + Z₀ • 1) = (Z + Z₀ • 1) * Z := by
    simp [mul_add, add_mul]
  rw [matrix_inv_smul h2Z₀, nonsing_inv_nonsing_inv _ h,
    smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul,
    Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, nonsing_inv_mul _ h, Matrix.one_mul]
  have hc : Z₀ * 2 * (2 * Z₀)⁻¹ = 1 := by
    field_simp [hZ₀]
  rw [hc, one_smul]

theorem impedanceToScattering_scatteringToImpedance {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Z₀ : ℂ} (hZ₀ : Z₀ ≠ 0) {S : Matrix ι ι ℂ} (h : IsUnit (1 - S).det) :
    impedanceToScattering Z₀ (scatteringToImpedance Z₀ S) = S := by
  rw [impedanceToScattering_def, scatteringToImpedance_def]
  have h1 : (1 : Matrix ι ι ℂ) = (1 - S) * (1 - S)⁻¹ := (mul_nonsing_inv _ h).symm
  have hplus : Z₀ • ((1 + S) * (1 - S)⁻¹) + Z₀ • 1 = (2 * Z₀) • (1 - S)⁻¹ := by
    calc
      Z₀ • ((1 + S) * (1 - S)⁻¹) + Z₀ • 1
        = Z₀ • ((1 + S) * (1 - S)⁻¹ + (1 - S) * (1 - S)⁻¹) := by rw [← h1, smul_add]
      _ = Z₀ • (((1 + S) + (1 - S)) * (1 - S)⁻¹) := by rw [← add_mul]
      _ = Z₀ • (((2 : ℂ) • (1 : Matrix ι ι ℂ)) * (1 - S)⁻¹) := by
          congr 2
          ext i j
          simp [Matrix.one_apply]
          split_ifs <;> ring
      _ = (2 * Z₀) • (1 - S)⁻¹ := by rw [smul_mul_assoc, one_mul, smul_smul, mul_comm Z₀ 2]
  have hminus : Z₀ • ((1 + S) * (1 - S)⁻¹) - Z₀ • 1 = (2 * Z₀) • (S * (1 - S)⁻¹) := by
    calc
      Z₀ • ((1 + S) * (1 - S)⁻¹) - Z₀ • 1
        = Z₀ • ((1 + S) * (1 - S)⁻¹ - (1 - S) * (1 - S)⁻¹) := by rw [← h1, smul_sub]
      _ = Z₀ • (((1 + S) - (1 - S)) * (1 - S)⁻¹) := by rw [← sub_mul]
      _ = Z₀ • (((2 : ℂ) • S) * (1 - S)⁻¹) := by
          congr 2
          ext i j
          simp
          ring
      _ = (2 * Z₀) • (S * (1 - S)⁻¹) := by rw [smul_mul_assoc, smul_smul, mul_comm Z₀ 2]
  have h2Z₀ : (2 * Z₀) ≠ 0 := mul_ne_zero two_ne_zero hZ₀
  have hcomm : (1 - S) * S = S * (1 - S) := by simp [sub_mul, mul_sub]
  rw [hplus, hminus, matrix_inv_smul h2Z₀, nonsing_inv_nonsing_inv _ h,
    smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀ h2Z₀, one_smul,
    ← Matrix.mul_assoc, hcomm, Matrix.mul_assoc, mul_nonsing_inv _ h, Matrix.mul_one]

/-- Invertibility of a diagonal matrix with nonzero entries. -/
theorem isUnit_det_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℂ} (hd : ∀ i, d i ≠ 0) :
    IsUnit (diagonal d).det := by
  rw [det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  exact fun i _ ↦ hd i

/-- Inverse of an invertible diagonal matrix. -/
theorem diagonal_inv_of_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℂ} (hd : ∀ i, d i ≠ 0) :
    (diagonal d)⁻¹ = diagonal (fun i ↦ (d i)⁻¹) := by
  apply inv_eq_right_inv
  rw [diagonal_mul_diagonal]
  convert diagonal_one with i
  exact mul_inv_cancel₀ (hd i)

/-- Scattering matrix of a diagonal impedance matrix (`Γ_T`, `Γ_R`, single-connected `Θ`). -/
theorem impedanceToScattering_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Z₀ : ℂ} {d : ι → ℂ} (hd : ∀ i, d i + Z₀ ≠ 0) :
    impedanceToScattering Z₀ (diagonal d) = diagonal (fun i ↦ (d i - Z₀) / (d i + Z₀)) := by
  rw [impedanceToScattering_def]
  have hadd : diagonal d + Z₀ • (1 : Matrix ι ι ℂ) = diagonal (fun i ↦ d i + Z₀) := by
    ext i j
    simp [diagonal_apply, Matrix.one_apply]
    split_ifs <;> simp
  have hsub : diagonal d - Z₀ • (1 : Matrix ι ι ℂ) = diagonal (fun i ↦ d i - Z₀) := by
    ext i j
    simp [diagonal_apply, Matrix.one_apply]
    split_ifs <;> simp
  rw [hadd, hsub, diagonal_inv_of_ne_zero hd, diagonal_mul_diagonal]
  congr 1
  ext i
  rw [inv_mul_eq_div]

/-- Determinant invertibility for `Z⁻¹ + Z₀⁻¹ • 1`. -/
theorem isUnit_det_inv_add_inv_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Z₀ : ℂ} (hZ₀ : Z₀ ≠ 0) {Z : Matrix ι ι ℂ}
    (hZ : IsUnit Z.det) (hZZ₀ : IsUnit (Z + Z₀ • 1).det) :
    IsUnit (Z⁻¹ + Z₀⁻¹ • 1).det := by
  have hfac : Z⁻¹ + Z₀⁻¹ • (1 : Matrix ι ι ℂ) = Z₀⁻¹ • (Z⁻¹ * (Z + Z₀ • 1)) := by
    rw [Matrix.mul_add, nonsing_inv_mul _ hZ, mul_smul_comm, Matrix.mul_one,
      smul_add, smul_smul, inv_mul_cancel₀ hZ₀, one_smul, add_comm]
  rw [hfac, det_smul, det_mul, det_nonsing_inv]
  refine IsUnit.mul ?_ (IsUnit.mul hZ.ringInverse hZZ₀)
  exact (isUnit_iff_ne_zero.mpr (inv_ne_zero hZ₀)).pow _

/-- Admittance-to-scattering duality: `S(Z₀⁻¹, Z⁻¹) = -S(Z₀, Z)`. -/
theorem impedanceToScattering_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Z₀ : ℂ} (hZ₀ : Z₀ ≠ 0) {Z : Matrix ι ι ℂ}
    (hZ : IsUnit Z.det) (hZZ₀ : IsUnit (Z + Z₀ • 1).det) :
    impedanceToScattering Z₀⁻¹ Z⁻¹ = -impedanceToScattering Z₀ Z := by
  rw [impedanceToScattering_def, impedanceToScattering_def]
  have hadd : Z⁻¹ + Z₀⁻¹ • (1 : Matrix ι ι ℂ) = Z₀⁻¹ • (Z⁻¹ * (Z + Z₀ • 1)) := by
    rw [Matrix.mul_add, nonsing_inv_mul _ hZ, mul_smul_comm, Matrix.mul_one,
      smul_add, smul_smul, inv_mul_cancel₀ hZ₀, one_smul, add_comm]
  have hsub : Z⁻¹ - Z₀⁻¹ • (1 : Matrix ι ι ℂ) = -(Z₀⁻¹ • (Z⁻¹ * (Z - Z₀ • 1))) := by
    rw [Matrix.mul_sub, nonsing_inv_mul _ hZ, mul_smul_comm, Matrix.mul_one,
      smul_sub, smul_smul, inv_mul_cancel₀ hZ₀, one_smul, neg_sub]
  have hprod_inv : (Z⁻¹ * (Z + Z₀ • 1))⁻¹ = (Z + Z₀ • 1)⁻¹ * Z := by
    apply inv_eq_right_inv
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Z + Z₀ • 1), mul_nonsing_inv _ hZZ₀,
      Matrix.one_mul, nonsing_inv_mul _ hZ]
  rw [hadd, hsub, matrix_inv_smul (inv_ne_zero hZ₀), inv_inv, hprod_inv, Matrix.mul_neg,
    smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ hZ₀, one_smul,
    Matrix.mul_assoc, ← Matrix.mul_assoc Z, mul_nonsing_inv _ hZ, Matrix.one_mul]

/-- Determinant invertibility of `blockDiag3 D₁ D₂ D₃ + Z₀ • 1`. -/
theorem isUnit_det_blockDiag3_add_smul_one {ιT ιI ιR : Type*}
    [Fintype ιT] [Fintype ιI] [Fintype ιR]
    [DecidableEq ιT] [DecidableEq ιI] [DecidableEq ιR]
    (Z₀ : ℂ) {D₁ : Matrix ιT ιT ℂ} {D₂ : Matrix ιI ιI ℂ} {D₃ : Matrix ιR ιR ℂ}
    (h₁ : IsUnit (D₁ + Z₀ • 1).det) (h₂ : IsUnit (D₂ + Z₀ • 1).det)
    (h₃ : IsUnit (D₃ + Z₀ • 1).det) :
    IsUnit (blockDiag3 D₁ D₂ D₃ + Z₀ • 1).det := by
  have hadd : blockDiag3 D₁ D₂ D₃ + Z₀ • (1 : Matrix (PortIdx ιT ιI ιR) _ ℂ) =
      blockDiag3 (D₁ + Z₀ • 1) (D₂ + Z₀ • 1) (D₃ + Z₀ • 1) := by
    rw [← blockDiag3_one]
    ext x y
    rcases x with (i | i) | i <;> rcases y with (j | j) | j <;>
      simp [blockDiag3, block3Mat]
  rw [hadd]
  exact isUnit_det_blockDiag3 h₁ h₂ h₃

/-- Cayley transform distributes over `blockDiag3`. -/
theorem impedanceToScattering_blockDiag3 {ιT ιI ιR : Type*}
    [Fintype ιT] [Fintype ιI] [Fintype ιR]
    [DecidableEq ιT] [DecidableEq ιI] [DecidableEq ιR]
    (Z₀ : ℂ) {D₁ : Matrix ιT ιT ℂ} {D₂ : Matrix ιI ιI ℂ} {D₃ : Matrix ιR ιR ℂ}
    (h₁ : IsUnit (D₁ + Z₀ • 1).det) (h₂ : IsUnit (D₂ + Z₀ • 1).det)
    (h₃ : IsUnit (D₃ + Z₀ • 1).det) :
    impedanceToScattering Z₀ (blockDiag3 D₁ D₂ D₃) =
      blockDiag3 (impedanceToScattering Z₀ D₁)
        (impedanceToScattering Z₀ D₂) (impedanceToScattering Z₀ D₃) := by
  rw [impedanceToScattering_def]
  have hadd : blockDiag3 D₁ D₂ D₃ + Z₀ • (1 : Matrix (PortIdx ιT ιI ιR) _ ℂ) =
      blockDiag3 (D₁ + Z₀ • 1) (D₂ + Z₀ • 1) (D₃ + Z₀ • 1) := by
    rw [← blockDiag3_one]
    ext x y
    rcases x with (i | i) | i <;> rcases y with (j | j) | j <;>
      simp [blockDiag3, block3Mat]
  have hsub : blockDiag3 D₁ D₂ D₃ - Z₀ • (1 : Matrix (PortIdx ιT ιI ιR) _ ℂ) =
      blockDiag3 (D₁ - Z₀ • 1) (D₂ - Z₀ • 1) (D₃ - Z₀ • 1) := by
    rw [← blockDiag3_one]
    ext x y
    rcases x with (i | i) | i <;> rcases y with (j | j) | j <;>
      simp [blockDiag3, block3Mat]
  rw [hadd, hsub, blockDiag3_inv h₁ h₂ h₃, blockDiag3_mul]
  rfl

/-- A purely imaginary Hermitian-reactance impedance `Z = j X` with real `Z₀ ≠ 0` has
invertible `Z + Z₀ I`. -/
theorem isUnit_det_I_smul_add_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Z₀ : ℝ} (hZ₀ : Z₀ ≠ 0) {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    IsUnit (Complex.I • X + (Z₀ : ℂ) • 1).det := by
  have hHerm : ((-(Z₀⁻¹ : ℝ) : ℂ) • X).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hX.eq]
    congr 1
    simp
  have hunit := hHerm.isUnit_det_one_sub_I_smul
  have hfac : Complex.I • X + (Z₀ : ℂ) • (1 : Matrix ι ι ℂ) =
      (Z₀ : ℂ) • (1 - Complex.I • ((-(Z₀⁻¹ : ℝ) : ℂ) • X)) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.one_apply]
    split_ifs
    · push_cast
      field_simp [hZ₀]
      ring_nf
    · push_cast
      field_simp [hZ₀]
      ring_nf
  rw [hfac, det_smul, IsUnit.mul_iff]
  refine ⟨?_, hunit⟩
  exact (isUnit_iff_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hZ₀)).pow _

/-- A purely imaginary Hermitian-reactance impedance `Z = j X` maps under `impedanceToScattering`
to a unitary scattering matrix when `Z₀ ∈ ℝ \ {0}`. -/
theorem impedanceToScattering_I_smul_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Z₀ : ℝ} (hZ₀ : Z₀ ≠ 0) {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    impedanceToScattering (Z₀ : ℂ) (Complex.I • X) ∈ unitaryGroup ι ℂ := by
  have hZ₀c : (Z₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ₀
  have hHerm : ((-(Z₀⁻¹ : ℝ) : ℂ) • X).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hX.eq]
    congr 1
    simp
  have hU : Matrix.cayley ((-(Z₀⁻¹ : ℝ) : ℂ) • X) ∈ unitaryGroup ι ℂ :=
    hHerm.cayley_mem_unitaryGroup
  have hEq : impedanceToScattering (Z₀ : ℂ) (Complex.I • X) =
      -Matrix.cayley ((-(Z₀⁻¹ : ℝ) : ℂ) • X) := by
    rw [impedanceToScattering_eq_neg_cayley hZ₀c]
    congr 2
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul]
    push_cast
    rw [← mul_assoc, ← mul_assoc]
    congr 1
    calc
      Complex.I * (Z₀ : ℂ)⁻¹ * Complex.I = (Complex.I * Complex.I) * (Z₀ : ℂ)⁻¹ := by ring
      _ = -1 * (Z₀ : ℂ)⁻¹ := by rw [Complex.I_mul_I]
      _ = -(Z₀ : ℂ)⁻¹ := by ring
  rw [hEq, Matrix.mem_unitaryGroup_iff]
  have hU' := Matrix.mem_unitaryGroup_iff.mp hU
  simpa [Matrix.conjTranspose_neg, neg_mul, mul_neg, neg_neg] using hU'

/-- Equivalence between the impedance and admittance multiport models
(`eq:is`: `i_{s,T} = Y_T v_{s,T}`) when `Z`, `Z_T`, `Z_I`, and `Z_R` are invertible. -/
theorem impedance_iff_admittance_model {ιT ιI ιR : Type*}
    [Fintype ιT] [Fintype ιI] [Fintype ιR]
    [DecidableEq ιT] [DecidableEq ιI] [DecidableEq ιR]
    {Z : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ}
    {Z_T : Matrix ιT ιT ℂ} {Z_I : Matrix ιI ιI ℂ} {Z_R : Matrix ιR ιR ℂ}
    (hZ : IsUnit Z.det) (hZT : IsUnit Z_T.det) (hZI : IsUnit Z_I.det) (hZR : IsUnit Z_R.det)
    (v_sT : ιT → ℂ) (v i : PortIdx ιT ιI ιR → ℂ) :
    SatisfiesImpedanceModel Z Z_T Z_I Z_R v_sT v i ↔
      SatisfiesAdmittanceModel Z⁻¹ Z_T⁻¹ Z_I⁻¹ Z_R⁻¹ (Z_T⁻¹ *ᵥ v_sT) v i := by
  rw [satisfiesImpedanceModel_def, satisfiesAdmittanceModel_def]
  have hv_iff : v = Z *ᵥ i ↔ i = Z⁻¹ *ᵥ v := by
    constructor
    · rintro rfl
      rw [mulVec_mulVec, nonsing_inv_mul _ hZ, one_mulVec]
    · rintro rfl
      rw [mulVec_mulVec, mul_nonsing_inv _ hZ, one_mulVec]
  have hT_iff : vecT v = v_sT - Z_T *ᵥ vecT i ↔ vecT i = Z_T⁻¹ *ᵥ v_sT - Z_T⁻¹ *ᵥ vecT v := by
    constructor
    · intro h
      have h1 : Z_T *ᵥ vecT i = v_sT - vecT v := by rw [h]; abel
      calc
        vecT i = (Z_T⁻¹ * Z_T) *ᵥ vecT i := by rw [nonsing_inv_mul _ hZT, one_mulVec]
        _ = Z_T⁻¹ *ᵥ (Z_T *ᵥ vecT i) := by rw [mulVec_mulVec]
        _ = Z_T⁻¹ *ᵥ (v_sT - vecT v) := by rw [h1]
        _ = Z_T⁻¹ *ᵥ v_sT - Z_T⁻¹ *ᵥ vecT v := mulVec_sub _ _ _
    · intro h
      have h1 : Z_T⁻¹ *ᵥ vecT v = Z_T⁻¹ *ᵥ v_sT - vecT i := by rw [h]; abel
      calc
        vecT v = (Z_T * Z_T⁻¹) *ᵥ vecT v := by rw [mul_nonsing_inv _ hZT, one_mulVec]
        _ = Z_T *ᵥ (Z_T⁻¹ *ᵥ vecT v) := by rw [mulVec_mulVec]
        _ = Z_T *ᵥ (Z_T⁻¹ *ᵥ v_sT - vecT i) := by rw [h1]
        _ = Z_T *ᵥ (Z_T⁻¹ *ᵥ v_sT) - Z_T *ᵥ vecT i := mulVec_sub _ _ _
        _ = v_sT - Z_T *ᵥ vecT i := by
          rw [mulVec_mulVec, mul_nonsing_inv _ hZT, one_mulVec]
  have hI_iff : vecI v = -(Z_I *ᵥ vecI i) ↔ vecI i = -(Z_I⁻¹ *ᵥ vecI v) := by
    constructor
    · intro h
      rw [h, mulVec_neg, mulVec_mulVec, nonsing_inv_mul _ hZI, one_mulVec, neg_neg]
    · intro h
      rw [h, mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ hZI, one_mulVec, neg_neg]
  have hR_iff : vecR v = -(Z_R *ᵥ vecR i) ↔ vecR i = -(Z_R⁻¹ *ᵥ vecR v) := by
    constructor
    · intro h
      rw [h, mulVec_neg, mulVec_mulVec, nonsing_inv_mul _ hZR, one_mulVec, neg_neg]
    · intro h
      rw [h, mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ hZR, one_mulVec, neg_neg]
  exact and_congr hv_iff (and_congr hT_iff (and_congr hI_iff hR_iff))

private theorem wave_relation_pos_iff {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Z₀ : ℂ} (hZ₀ : Z₀ ≠ 0) (M : Matrix κ κ ℂ) (hM : IsUnit (M + Z₀ • 1).det)
    (x y : κ → ℂ) :
    x + y = M *ᵥ (Z₀⁻¹ • (x - y)) ↔ y = impedanceToScattering Z₀ M *ᵥ x := by
  rw [impedanceToScattering_def]
  have hmul : (M + Z₀ • 1) *ᵥ y = (M - Z₀ • 1) *ᵥ x ↔
      x + y = M *ᵥ (Z₀⁻¹ • (x - y)) := by
    have hscale : (M + Z₀ • 1) *ᵥ y = (M - Z₀ • 1) *ᵥ x ↔
        Z₀ • (x + y) = M *ᵥ (x - y) := by
      constructor
      · intro h
        ext k
        have hk := congr_fun h k
        simp only [add_mulVec, sub_mulVec, smul_mulVec, mulVec_sub, Pi.add_apply, Pi.sub_apply,
          Pi.smul_apply, one_mulVec, smul_eq_mul] at hk ⊢
        linear_combination hk
      · intro h
        ext k
        have hk := congr_fun h k
        simp only [add_mulVec, sub_mulVec, smul_mulVec, mulVec_sub, Pi.add_apply, Pi.sub_apply,
          Pi.smul_apply, one_mulVec, smul_eq_mul] at hk ⊢
        linear_combination hk
    rw [hscale, mulVec_smul]
    constructor
    · intro h
      calc
        x + y = Z₀⁻¹ • (Z₀ • (x + y)) := by rw [smul_smul, inv_mul_cancel₀ hZ₀, one_smul]
        _ = Z₀⁻¹ • (M *ᵥ (x - y)) := by rw [h]
    · intro h
      calc
        Z₀ • (x + y) = Z₀ • (Z₀⁻¹ • (M *ᵥ (x - y))) := by rw [h]
        _ = M *ᵥ (x - y) := by rw [smul_smul, mul_inv_cancel₀ hZ₀, one_smul]
  rw [← hmul]
  constructor
  · intro h
    calc
      y = ((M + Z₀ • 1)⁻¹ * (M + Z₀ • 1)) *ᵥ y := by rw [nonsing_inv_mul _ hM, one_mulVec]
      _ = (M + Z₀ • 1)⁻¹ *ᵥ ((M + Z₀ • 1) *ᵥ y) := by rw [mulVec_mulVec]
      _ = (M + Z₀ • 1)⁻¹ *ᵥ ((M - Z₀ • 1) *ᵥ x) := by rw [h]
      _ = ((M + Z₀ • 1)⁻¹ * (M - Z₀ • 1)) *ᵥ x := by rw [mulVec_mulVec]
  · intro h
    calc
      (M + Z₀ • 1) *ᵥ y
        = (M + Z₀ • 1) *ᵥ (((M + Z₀ • 1)⁻¹ * (M - Z₀ • 1)) *ᵥ x) := by rw [h]
      _ = ((M + Z₀ • 1) * ((M + Z₀ • 1)⁻¹ * (M - Z₀ • 1))) *ᵥ x := by rw [mulVec_mulVec]
      _ = (((M + Z₀ • 1) * (M + Z₀ • 1)⁻¹) * (M - Z₀ • 1)) *ᵥ x := by rw [Matrix.mul_assoc]
      _ = (M - Z₀ • 1) *ᵥ x := by rw [mul_nonsing_inv _ hM, Matrix.one_mul]

private theorem wave_relation_neg_iff {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Z₀ : ℂ} (hZ₀ : Z₀ ≠ 0) (M : Matrix κ κ ℂ) (hM : IsUnit (M + Z₀ • 1).det)
    (x y : κ → ℂ) :
    x + y = -(M *ᵥ (Z₀⁻¹ • (x - y))) ↔ x = impedanceToScattering Z₀ M *ᵥ y := by
  have hneg : -(M *ᵥ (Z₀⁻¹ • (x - y))) = M *ᵥ (Z₀⁻¹ • (y - x)) := by
    rw [← mulVec_neg, ← smul_neg, neg_sub]
  rw [add_comm x y, hneg]
  exact wave_relation_pos_iff hZ₀ M hM y x

/-- Equivalence between the impedance and scattering multiport models (`eq:bs`:
`b_{s,T} = ((I - Γ_T) / 2) *ᵥ v_{s,T}`) under the wave transform `v = a + b`, `i = (a - b) / Z₀`. -/
theorem impedance_iff_scattering_model {ιT ιI ιR : Type*}
    [Fintype ιT] [Fintype ιI] [Fintype ιR]
    [DecidableEq ιT] [DecidableEq ιI] [DecidableEq ιR]
    {Z₀ : ℂ} (hZ₀ : Z₀ ≠ 0)
    {Z : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ}
    {Z_T : Matrix ιT ιT ℂ} {Z_I : Matrix ιI ιI ℂ} {Z_R : Matrix ιR ιR ℂ}
    (hZ : IsUnit (Z + Z₀ • 1).det) (hZT : IsUnit (Z_T + Z₀ • 1).det)
    (hZI : IsUnit (Z_I + Z₀ • 1).det) (hZR : IsUnit (Z_R + Z₀ • 1).det)
    (v_sT : ιT → ℂ) (a b : PortIdx ιT ιI ιR → ℂ) :
    SatisfiesImpedanceModel Z Z_T Z_I Z_R v_sT (voltageOfWaves a b) (currentOfWaves Z₀ a b) ↔
      SatisfiesScatteringModel
        (impedanceToScattering Z₀ Z)
        (impedanceToScattering Z₀ Z_T)
        (impedanceToScattering Z₀ Z_I)
        (impedanceToScattering Z₀ Z_R)
        (((2 : ℂ)⁻¹ • ((1 : Matrix ιT ιT ℂ) - impedanceToScattering Z₀ Z_T)) *ᵥ v_sT)
        a b := by
  rw [satisfiesImpedanceModel_def, satisfiesScatteringModel_def]
  have hT_bs : ((2 : ℂ)⁻¹ • ((1 : Matrix ιT ιT ℂ) - impedanceToScattering Z₀ Z_T)) *ᵥ v_sT =
      (Z₀ • (Z_T + Z₀ • 1)⁻¹) *ᵥ v_sT := by
    rw [one_sub_impedanceToScattering hZT, smul_smul]
    congr 1
    field_simp [hZ₀]
  have hT_iff :
      vecT (voltageOfWaves a b) = v_sT - Z_T *ᵥ vecT (currentOfWaves Z₀ a b) ↔
      vecT a = ((2 : ℂ)⁻¹ • ((1 : Matrix ιT ιT ℂ) - impedanceToScattering Z₀ Z_T)) *ᵥ v_sT +
        impedanceToScattering Z₀ Z_T *ᵥ vecT b := by
    rw [hT_bs]
    have hstep :
        vecT a + vecT b = v_sT - Z_T *ᵥ (Z₀⁻¹ • (vecT a - vecT b)) ↔
        (Z_T + Z₀ • 1) *ᵥ vecT a = Z₀ • v_sT + (Z_T - Z₀ • 1) *ᵥ vecT b := by
      constructor
      · intro h
        ext k
        have hk := congr_fun h k
        simp only [add_mulVec, sub_mulVec, smul_mulVec, mulVec_smul, mulVec_sub, Pi.add_apply,
          Pi.sub_apply, Pi.smul_apply, one_mulVec, smul_eq_mul] at hk ⊢
        have hk' := congr_arg (fun z : ℂ ↦ Z₀ * z) hk
        have hZ₀_inv : Z₀ * (Z₀⁻¹ * ((Z_T *ᵥ vecT a) k - (Z_T *ᵥ vecT b) k)) =
            (Z_T *ᵥ vecT a) k - (Z_T *ᵥ vecT b) k := by
          rw [← mul_assoc, mul_inv_cancel₀ hZ₀, one_mul]
        rw [mul_sub, hZ₀_inv] at hk'
        linear_combination hk'
      · intro h
        ext k
        have hk := congr_fun h k
        simp only [add_mulVec, sub_mulVec, smul_mulVec, mulVec_smul, mulVec_sub, Pi.add_apply,
          Pi.sub_apply, Pi.smul_apply, one_mulVec, smul_eq_mul] at hk ⊢
        apply mul_left_cancel₀ hZ₀
        have hZ₀_inv : Z₀ * (Z₀⁻¹ * ((Z_T *ᵥ vecT a) k - (Z_T *ᵥ vecT b) k)) =
            (Z_T *ᵥ vecT a) k - (Z_T *ᵥ vecT b) k := by
          rw [← mul_assoc, mul_inv_cancel₀ hZ₀, one_mul]
        rw [mul_sub, hZ₀_inv]
        linear_combination hk
    have hvT : vecT (voltageOfWaves a b) = vecT a + vecT b := by rfl
    have hiT : vecT (currentOfWaves Z₀ a b) = Z₀⁻¹ • (vecT a - vecT b) := by rfl
    rw [hvT, hiT, hstep, impedanceToScattering_def]
    constructor
    · intro h
      calc
        vecT a = ((Z_T + Z₀ • 1)⁻¹ * (Z_T + Z₀ • 1)) *ᵥ vecT a := by
          rw [nonsing_inv_mul _ hZT, one_mulVec]
        _ = (Z_T + Z₀ • 1)⁻¹ *ᵥ ((Z_T + Z₀ • 1) *ᵥ vecT a) := by rw [mulVec_mulVec]
        _ = (Z_T + Z₀ • 1)⁻¹ *ᵥ (Z₀ • v_sT + (Z_T - Z₀ • 1) *ᵥ vecT b) := by rw [h]
        _ = (Z_T + Z₀ • 1)⁻¹ *ᵥ (Z₀ • v_sT) +
              (Z_T + Z₀ • 1)⁻¹ *ᵥ ((Z_T - Z₀ • 1) *ᵥ vecT b) := mulVec_add _ _ _
        _ = (Z₀ • (Z_T + Z₀ • 1)⁻¹) *ᵥ v_sT +
              ((Z_T + Z₀ • 1)⁻¹ * (Z_T - Z₀ • 1)) *ᵥ vecT b := by
            rw [mulVec_smul, smul_mulVec, mulVec_mulVec]
    · intro h
      calc
        (Z_T + Z₀ • 1) *ᵥ vecT a
          = (Z_T + Z₀ • 1) *ᵥ ((Z₀ • (Z_T + Z₀ • 1)⁻¹) *ᵥ v_sT +
              ((Z_T + Z₀ • 1)⁻¹ * (Z_T - Z₀ • 1)) *ᵥ vecT b) := by rw [h]
        _ = (Z_T + Z₀ • 1) *ᵥ ((Z₀ • (Z_T + Z₀ • 1)⁻¹) *ᵥ v_sT) +
              (Z_T + Z₀ • 1) *ᵥ (((Z_T + Z₀ • 1)⁻¹ * (Z_T - Z₀ • 1)) *ᵥ vecT b) :=
            mulVec_add _ _ _
        _ = Z₀ • v_sT + (Z_T - Z₀ • 1) *ᵥ vecT b := by
            congr 1
            · rw [smul_mulVec, mulVec_smul, mulVec_mulVec, mul_nonsing_inv _ hZT, one_mulVec]
            · rw [mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv _ hZT, Matrix.one_mul]
  exact and_congr (wave_relation_pos_iff hZ₀ Z hZ a b)
    (and_congr hT_iff
      (and_congr (wave_relation_neg_iff hZ₀ Z_I hZI (vecI a) (vecI b))
        (wave_relation_neg_iff hZ₀ Z_R hZR (vecR a) (vecR b))))

/-! ### Reciprocity and Block Transpose Identities -/

/-- Transpose of a `3 × 3` block matrix. -/
theorem block3Mat_transpose {ιT ιI ιR κT κI κR α : Type*}
    (MTT : Matrix ιT κT α) (MTI : Matrix ιT κI α) (MTR : Matrix ιT κR α)
    (MIT : Matrix ιI κT α) (MII : Matrix ιI κI α) (MIR : Matrix ιI κR α)
    (MRT : Matrix ιR κT α) (MRI : Matrix ιR κI α) (MRR : Matrix ιR κR α) :
    (block3Mat MTT MTI MTR MIT MII MIR MRT MRI MRR)ᵀ =
      block3Mat MTTᵀ MITᵀ MRTᵀ MTIᵀ MIIᵀ MRIᵀ MTRᵀ MIRᵀ MRRᵀ := by
  ext x y
  rcases x with (i | i) | i <;> rcases y with (j | j) | j <;> rfl

@[simp] theorem blkTT_transpose {ιT ιI ιR κT κI κR α : Type*}
    (M : Matrix (PortIdx ιT ιI ιR) (PortIdx κT κI κR) α) :
    blkTT Mᵀ = (blkTT M)ᵀ := by rfl

@[simp] theorem blkTI_transpose {ιT ιI ιR κT κI κR α : Type*}
    (M : Matrix (PortIdx ιT ιI ιR) (PortIdx κT κI κR) α) :
    blkTI Mᵀ = (blkIT M)ᵀ := by rfl

@[simp] theorem blkTR_transpose {ιT ιI ιR κT κI κR α : Type*}
    (M : Matrix (PortIdx ιT ιI ιR) (PortIdx κT κI κR) α) :
    blkTR Mᵀ = (blkRT M)ᵀ := by rfl

@[simp] theorem blkIT_transpose {ιT ιI ιR κT κI κR α : Type*}
    (M : Matrix (PortIdx ιT ιI ιR) (PortIdx κT κI κR) α) :
    blkIT Mᵀ = (blkTI M)ᵀ := by rfl

@[simp] theorem blkII_transpose {ιT ιI ιR κT κI κR α : Type*}
    (M : Matrix (PortIdx ιT ιI ιR) (PortIdx κT κI κR) α) :
    blkII Mᵀ = (blkII M)ᵀ := by rfl

@[simp] theorem blkIR_transpose {ιT ιI ιR κT κI κR α : Type*}
    (M : Matrix (PortIdx ιT ιI ιR) (PortIdx κT κI κR) α) :
    blkIR Mᵀ = (blkRI M)ᵀ := by rfl

@[simp] theorem blkRT_transpose {ιT ιI ιR κT κI κR α : Type*}
    (M : Matrix (PortIdx ιT ιI ιR) (PortIdx κT κI κR) α) :
    blkRT Mᵀ = (blkTR M)ᵀ := by rfl

@[simp] theorem blkRI_transpose {ιT ιI ιR κT κI κR α : Type*}
    (M : Matrix (PortIdx ιT ιI ιR) (PortIdx κT κI κR) α) :
    blkRI Mᵀ = (blkIR M)ᵀ := by rfl

@[simp] theorem blkRR_transpose {ιT ιI ιR κT κI κR α : Type*}
    (M : Matrix (PortIdx ιT ιI ιR) (PortIdx κT κI κR) α) :
    blkRR Mᵀ = (blkRR M)ᵀ := by rfl

/-- Block characterization of wireless-channel reciprocity (`Mᵀ = M`): the diagonal blocks are
symmetric and the off-diagonal blocks satisfy `M_{TR} = M_{RT}ᵀ`, `M_{TI} = M_{IT}ᵀ`, and
`M_{IR} = M_{RI}ᵀ`. -/
theorem transpose_eq_self_iff_blocks {ιT ιI ιR α : Type*}
    (M : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) α) :
    Mᵀ = M ↔
      (blkTT M)ᵀ = blkTT M ∧ (blkII M)ᵀ = blkII M ∧ (blkRR M)ᵀ = blkRR M ∧
      blkTR M = (blkRT M)ᵀ ∧ blkTI M = (blkIT M)ᵀ ∧ blkIR M = (blkRI M)ᵀ := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← blkTT_transpose, h]
    · rw [← blkII_transpose, h]
    · rw [← blkRR_transpose, h]
    · rw [← blkTR_transpose, h]
    · rw [← blkTI_transpose, h]
    · rw [← blkIR_transpose, h]
  · rintro ⟨hTT, hII, hRR, hTR, hTI, hIR⟩
    refine block3Mat_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [blkTT_transpose, hTT]
    · rw [blkTI_transpose, ← hTI]
    · rw [blkTR_transpose, ← hTR]
    · rw [blkIT_transpose, hTI, Matrix.transpose_transpose]
    · rw [blkII_transpose, hII]
    · rw [blkIR_transpose, ← hIR]
    · rw [blkRT_transpose, hTR, Matrix.transpose_transpose]
    · rw [blkRI_transpose, hIR, Matrix.transpose_transpose]
    · rw [blkRR_transpose, hRR]

/-- Transpose equivariance of `impedanceToScattering`. -/
theorem impedanceToScattering_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Z₀ : ℂ) (Z : Matrix ι ι ℂ) :
    (impedanceToScattering Z₀ Z)ᵀ = impedanceToScattering Z₀ Zᵀ := by
  rw [impedanceToScattering_def, Matrix.transpose_mul, Matrix.transpose_nonsing_inv,
    Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one]
  by_cases h : IsUnit (Zᵀ + Z₀ • (1 : Matrix ι ι ℂ)).det
  · exact (impedanceToScattering_eq_mul_inv h).symm
  · rw [impedanceToScattering_def, Matrix.nonsing_inv_apply_not_isUnit _ h,
      mul_zero, zero_mul]

/-- A reciprocal impedance matrix (`Zᵀ = Z`) induces a reciprocal scattering matrix
(`Sᵀ = S`). -/
theorem impedanceToScattering_transpose_eq_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Z₀ : ℂ) {Z : Matrix ι ι ℂ} (hZ : Zᵀ = Z) :
    (impedanceToScattering Z₀ Z)ᵀ = impedanceToScattering Z₀ Z := by
  rw [impedanceToScattering_transpose, hZ]

end Papers.arxiv_2311_10561
