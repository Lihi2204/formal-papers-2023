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

public import Papers.arxiv_2311_10561.Defs
public import Papers.arxiv_2311_10561.GeneralModel

/-!
# Unilateral RIS-Aided Communication Models and Parameter Mappings

Formalizes Section IV (`sec:model-simplified1`, lines 661–843) and Table II (`tab:summary`,
row A1, lines 808–815) of *A Universal Framework for Multiport Network Analysis of Reconfigurable
Intelligent Surfaces* (`arXiv:2311.10561v2`), all proved under standard Lean axioms.

## Main declarations

- `IsUnilateralBlock`: block-lower-triangular matrix predicate (`blkTI = 0`, `blkTR = 0`,
  `blkIR = 0`, `eq:A-uni`, Table II row A1) with algebraic closure lemmas.
- `inv_eq_block3Mat_of_isUnilateralBlock`, `isUnilateralBlock_impedanceToScattering`,
  `isUnilateralBlock_scatteringToImpedance`,
  `blk{RI,IT,RT}_impedanceToScattering_of_isUnilateralBlock`:
  direct unilateral `Z`-to-`Y` inversion (`eq:YRI-YIT-uni`, `eq:YRT-uni`) and unilateral Cayley
  transforms (`eq:SRI-uni`, `eq:SIT-uni`, `eq:SRT-uni`).
- `blk{TT,IT,RT}_aTilde_of_isUnilateralBlock`, `blkRT_aTilde_of_isUnilateralBlock_inv`,
  `satisfiesUniversalFramework_unilateral_sol`: unilateral universal framework resolvent blocks and
  explicit solutions (`sec:simplified-universal`).
- `hUniZ`, `hUniY`, `hUniS`, `hGen{Z,Y,S}_eq_hUni{Z,Y,S}`, `hUniY_eq_hUniZ`, `hUniS_eq_hUniZ`,
  `hUniS_eq_hUniY`, `unilateralModel_nonvacuity_witness`: unilateral `Z`-, `Y`-, and `S`-parameter
  channel models (`eq:Huni-z`, `eq:Huni-y`, `eq:Huni-s`), reductions, direct equivalences, and
  non-vacuity witness.

## Source correspondence

- `main.tex`, Section IV (`sec:model-simplified1`, lines 661–843), `eq:A-uni`,
  `sec:simplified-universal`, `eq:Huni-z` (lines 716–719), `eq:Huni-y` (line 738),
  `eq:Huni-s` (lines 757–761), `eq:YRI-YIT-uni`–`eq:SRT-uni` (lines 776–795),
  and Table II (`tab:summary`, row A1, lines 808–815).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_10561

open Matrix

/-! ### Private Matrix Algebra Helpers -/

private theorem mulVec_eq_iff_inv_uni {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : IsUnit M.det) (x y : ι → ℂ) : M *ᵥ x = y ↔ x = M⁻¹ *ᵥ y :=
  ⟨fun h ↦ by rw [← h, mulVec_mulVec, nonsing_inv_mul _ hM, one_mulVec],
   fun h ↦ by rw [h, mulVec_mulVec, mul_nonsing_inv _ hM, one_mulVec]⟩

private theorem matrix_inv_smul_uni {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c : ℂ} (hc : c ≠ 0) (A : Matrix ι ι ℂ) : (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  by_cases hA : IsUnit A.det
  · exact inv_eq_right_inv (by rw [smul_mul_assoc, mul_smul_comm, smul_smul,
      mul_inv_cancel₀ hc, one_smul, mul_nonsing_inv _ hA])
  · have hcA : ¬IsUnit (c • A).det := by rw [det_smul, IsUnit.mul_iff, not_and]; exact fun _ ↦ hA
    rw [nonsing_inv_apply_not_isUnit _ hcA, nonsing_inv_apply_not_isUnit _ hA, smul_zero]

private theorem isUnit_det_one_sub_mul_comm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (h : IsUnit (1 - A * B).det) : IsUnit (1 - B * A).det := by
  refine isUnit_det_of_right_inverse (B := 1 + B * (1 - A * B)⁻¹ * A) ?_
  have hfac : (1 - B * A) * B = B * (1 - A * B) := by
    rw [sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
  rw [mul_add, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (1 - B * A) B, hfac, Matrix.mul_assoc,
    ← Matrix.mul_assoc (1 - A * B), mul_nonsing_inv _ h, Matrix.one_mul, sub_add_cancel]

private theorem one_add_mul_inv_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hB : IsUnit B.det) (hAB : IsUnit (A + B).det) :
    (1 + A * B⁻¹)⁻¹ = B * (A + B)⁻¹ := by
  apply inv_eq_right_inv
  rw [add_mul, Matrix.one_mul, Matrix.mul_assoc, ← Matrix.mul_assoc B⁻¹,
    nonsing_inv_mul _ hB, Matrix.one_mul, ← add_mul, add_comm B A, mul_nonsing_inv _ hAB]

private theorem isUnit_det_one_add_mul_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hB : IsUnit B.det) (hAB : IsUnit (A + B).det) :
    IsUnit (1 + A * B⁻¹).det := by
  rw [show 1 + A * B⁻¹ = (A + B) * B⁻¹ by rw [add_mul, mul_nonsing_inv _ hB, add_comm],
    det_mul, det_nonsing_inv]
  exact hAB.mul hB.ringInverse

private theorem one_sub_mul_inv_eq_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : IsUnit A.det) (hAB : IsUnit (1 - A * B).det) :
    (1 - A * B)⁻¹ * A = (A⁻¹ - B)⁻¹ := by
  symm; apply inv_eq_right_inv
  have hfac : A⁻¹ - B = A⁻¹ * (1 - A * B) := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, nonsing_inv_mul _ hA, Matrix.one_mul]
  rw [hfac, Matrix.mul_assoc, ← Matrix.mul_assoc (1 - A * B), mul_nonsing_inv _ hAB,
    Matrix.one_mul, nonsing_inv_mul _ hA]

private theorem mul_add_inv_mul_comm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hAB : IsUnit (A + B).det) :
    B * (A + B)⁻¹ * A = A * (A + B)⁻¹ * B := by
  have hB : B = (A + B) - A := (add_sub_cancel_left A B).symm
  have h1 : B * (A + B)⁻¹ * A = A - A * (A + B)⁻¹ * A := by
    conv_lhs => arg 1; arg 1; rw [hB]
    rw [sub_mul, mul_nonsing_inv _ hAB, sub_mul, Matrix.one_mul]
  have h2 : A * (A + B)⁻¹ * B = A - A * (A + B)⁻¹ * A := by
    conv_lhs => arg 2; rw [hB]
    rw [Matrix.mul_sub, Matrix.mul_assoc A, nonsing_inv_mul _ hAB, Matrix.mul_one]
  exact h1.trans h2.symm

private theorem impedanceToScattering_eq_one_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Z₀ : ℂ} {Z : Matrix ι ι ℂ} (h : IsUnit (Z + Z₀ • 1).det) :
    impedanceToScattering Z₀ Z = 1 - (2 * Z₀) • (Z + Z₀ • 1)⁻¹ := by
  rw [← sub_sub_cancel 1 (impedanceToScattering Z₀ Z), one_sub_impedanceToScattering h]

/-! ### 1. Unilateral Block-Lower-Triangular Structure (`eq:A-uni`, Table II row A1) -/

section UnilateralBlock

/-- Block-lower-triangular structure predicate (`eq:A-uni`, Table II row A1):
`blkTI M = 0`, `blkTR M = 0`, and `blkIR M = 0`. -/
def IsUnilateralBlock {ιT ιI ιR κT κI κR α : Type*} [Zero α]
    (M : Matrix (PortIdx ιT ιI ιR) (PortIdx κT κI κR) α) : Prop :=
  blkTI M = 0 ∧ blkTR M = 0 ∧ blkIR M = 0

theorem isUnilateralBlock_def {ιT ιI ιR κT κI κR α : Type*} [Zero α]
    (M : Matrix (PortIdx ιT ιI ιR) (PortIdx κT κI κR) α) :
    IsUnilateralBlock M ↔ blkTI M = 0 ∧ blkTR M = 0 ∧ blkIR M = 0 := Iff.rfl

theorem isUnilateralBlock_iff {ιT ιI ιR κT κI κR α : Type*} [Zero α]
    (M : Matrix (PortIdx ιT ιI ιR) (PortIdx κT κI κR) α) :
    IsUnilateralBlock M ↔
      M = block3Mat (blkTT M) 0 0 (blkIT M) (blkII M) 0 (blkRT M) (blkRI M) (blkRR M) := by
  rw [isUnilateralBlock_def]
  refine ⟨fun ⟨hTI, hTR, hIR⟩ ↦ ?_, fun h ↦ ⟨?_, ?_, ?_⟩⟩
  · conv_lhs => rw [← block3Mat_decomp M, hTI, hTR, hIR]
  · rw [h, blkTI_block3Mat]
  · rw [h, blkTR_block3Mat]
  · rw [h, blkIR_block3Mat]

@[simp] theorem isUnilateralBlock_block3Mat {ιT ιI ιR κT κI κR α : Type*} [Zero α]
    (MTT : Matrix ιT κT α) (MIT : Matrix ιI κT α) (MII : Matrix ιI κI α)
    (MRT : Matrix ιR κT α) (MRI : Matrix ιR κI α) (MRR : Matrix ιR κR α) :
    IsUnilateralBlock (block3Mat MTT 0 0 MIT MII 0 MRT MRI MRR) := by
  rw [isUnilateralBlock_def]; exact ⟨blkTI_block3Mat .., blkTR_block3Mat .., blkIR_block3Mat ..⟩

@[simp] theorem isUnilateralBlock_blockDiag3 {ιT ιI ιR α : Type*} [Zero α]
    (D₁ : Matrix ιT ιT α) (D₂ : Matrix ιI ιI α) (D₃ : Matrix ιR ιR α) :
    IsUnilateralBlock (blockDiag3 D₁ D₂ D₃) := by
  rw [blockDiag3_def]; exact isUnilateralBlock_block3Mat ..

@[simp] theorem isUnilateralBlock_zero {ιT ιI ιR κT κI κR α : Type*} [Zero α] :
    IsUnilateralBlock (0 : Matrix (PortIdx ιT ιI ιR) (PortIdx κT κI κR) α) := by
  rw [← block3Mat_zero]; exact isUnilateralBlock_block3Mat ..

@[simp] theorem isUnilateralBlock_one {ιT ιI ιR α : Type*} [Zero α] [One α]
    [DecidableEq ιT] [DecidableEq ιI] [DecidableEq ιR] :
    IsUnilateralBlock (1 : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) α) := by
  rw [← block3Mat_one]; exact isUnilateralBlock_block3Mat ..

theorem isUnilateralBlock_smul {ιT ιI ιR κT κI κR α β : Type*} [Zero β] [SMulZeroClass α β]
    (c : α) {M : Matrix (PortIdx ιT ιI ιR) (PortIdx κT κI κR) β} (hM : IsUnilateralBlock M) :
    IsUnilateralBlock (c • M) := by
  obtain ⟨hTI, hTR, hIR⟩ := (isUnilateralBlock_def M).mp hM
  refine ⟨?_, ?_, ?_⟩ <;> ext i j
  · simpa [blkTI_apply] using congr_arg (c • ·) (congr_fun (congr_fun hTI i) j)
  · simpa [blkTR_apply] using congr_arg (c • ·) (congr_fun (congr_fun hTR i) j)
  · simpa [blkIR_apply] using congr_arg (c • ·) (congr_fun (congr_fun hIR i) j)

theorem isUnilateralBlock_neg {ιT ιI ιR κT κI κR α : Type*} [NegZeroClass α]
    {M : Matrix (PortIdx ιT ιI ιR) (PortIdx κT κI κR) α} (hM : IsUnilateralBlock M) :
    IsUnilateralBlock (-M) := by
  obtain ⟨hTI, hTR, hIR⟩ := (isUnilateralBlock_def M).mp hM
  refine ⟨?_, ?_, ?_⟩ <;> ext i j
  · simpa [blkTI_apply] using congr_arg (- ·) (congr_fun (congr_fun hTI i) j)
  · simpa [blkTR_apply] using congr_arg (- ·) (congr_fun (congr_fun hTR i) j)
  · simpa [blkIR_apply] using congr_arg (- ·) (congr_fun (congr_fun hIR i) j)

theorem isUnilateralBlock_add {ιT ιI ιR κT κI κR α : Type*} [AddZeroClass α]
    {M N : Matrix (PortIdx ιT ιI ιR) (PortIdx κT κI κR) α}
    (hM : IsUnilateralBlock M) (hN : IsUnilateralBlock N) : IsUnilateralBlock (M + N) := by
  rw [(isUnilateralBlock_iff M).mp hM, (isUnilateralBlock_iff N).mp hN, block3Mat_add]
  simp only [add_zero]; exact isUnilateralBlock_block3Mat ..

theorem isUnilateralBlock_sub {ιT ιI ιR κT κI κR α : Type*} [AddGroup α]
    {M N : Matrix (PortIdx ιT ιI ιR) (PortIdx κT κI κR) α}
    (hM : IsUnilateralBlock M) (hN : IsUnilateralBlock N) : IsUnilateralBlock (M - N) := by
  rw [(isUnilateralBlock_iff M).mp hM, (isUnilateralBlock_iff N).mp hN, block3Mat_sub]
  simp only [sub_zero]; exact isUnilateralBlock_block3Mat ..

theorem isUnilateralBlock_mul {ιT ιI ιR κT κI κR μT μI μR α : Type*}
    [Fintype κT] [Fintype κI] [Fintype κR] [NonUnitalNonAssocSemiring α]
    {M : Matrix (PortIdx ιT ιI ιR) (PortIdx κT κI κR) α}
    {N : Matrix (PortIdx κT κI κR) (PortIdx μT μI μR) α}
    (hM : IsUnilateralBlock M) (hN : IsUnilateralBlock N) : IsUnilateralBlock (M * N) := by
  rw [(isUnilateralBlock_iff M).mp hM, (isUnilateralBlock_iff N).mp hN, block3Mat_mul]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero]; exact isUnilateralBlock_block3Mat ..

end UnilateralBlock

/-! ### 2. Direct Block-Lower-Triangular Inversion (`eq:YRI-YIT-uni`, `eq:YRT-uni`) -/

section UnilateralInversion

variable {ιT ιI ιR α : Type*} [Fintype ιT] [Fintype ιI] [Fintype ιR]
  [DecidableEq ιT] [DecidableEq ιI] [DecidableEq ιR] [CommRing α]
  {Z : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) α}
  (hZ : IsUnilateralBlock Z) (hTT : IsUnit (blkTT Z).det)
  (hII : IsUnit (blkII Z).det) (hRR : IsUnit (blkRR Z).det)
include hZ hTT hII hRR

private theorem unilateral_right_inv :
    Z * block3Mat (blkTT Z)⁻¹ 0 0
      (-((blkII Z)⁻¹ * blkIT Z * (blkTT Z)⁻¹)) (blkII Z)⁻¹ 0
      ((blkRR Z)⁻¹ * (-blkRT Z + blkRI Z * (blkII Z)⁻¹ * blkIT Z) * (blkTT Z)⁻¹)
      (-((blkRR Z)⁻¹ * blkRI Z * (blkII Z)⁻¹)) (blkRR Z)⁻¹ = 1 := by
  conv_lhs => rw [(isUnilateralBlock_iff Z).mp hZ]
  rw [block3Mat_mul, ← block3Mat_one]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  apply block3Mat_ext <;>
    simp only [blkTT_block3Mat, blkTI_block3Mat, blkTR_block3Mat, blkIT_block3Mat,
      blkII_block3Mat, blkIR_block3Mat, blkRT_block3Mat, blkRI_block3Mat, blkRR_block3Mat]
  · exact mul_nonsing_inv _ hTT
  · rw [Matrix.mul_neg, ← Matrix.mul_assoc (blkII Z), ← Matrix.mul_assoc (blkII Z),
      mul_nonsing_inv _ hII, Matrix.one_mul, add_neg_cancel]
  · exact mul_nonsing_inv _ hII
  · simp only [Matrix.mul_neg, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (blkRR Z), mul_nonsing_inv _ hRR, Matrix.one_mul,
      Matrix.add_mul, Matrix.neg_mul, Matrix.mul_assoc (blkRI Z), Matrix.mul_assoc (blkII Z)⁻¹]
    abel
  · rw [Matrix.mul_neg, ← Matrix.mul_assoc (blkRR Z), ← Matrix.mul_assoc (blkRR Z),
      mul_nonsing_inv _ hRR, Matrix.one_mul, add_neg_cancel]
  · exact mul_nonsing_inv _ hRR

/-- Determinant invertibility for a block-lower-triangular matrix with invertible diagonal
blocks. -/
theorem isUnit_det_of_isUnilateralBlock : IsUnit Z.det :=
  isUnit_det_of_right_inverse (unilateral_right_inv hZ hTT hII hRR)

/-- Explicit block decomposition of `Z⁻¹` for unilateral `Z` (`eq:YRI-YIT-uni`, `eq:YRT-uni`). -/
theorem inv_eq_block3Mat_of_isUnilateralBlock :
    Z⁻¹ = block3Mat (blkTT Z)⁻¹ 0 0
      (-((blkII Z)⁻¹ * blkIT Z * (blkTT Z)⁻¹)) (blkII Z)⁻¹ 0
      ((blkRR Z)⁻¹ * (-blkRT Z + blkRI Z * (blkII Z)⁻¹ * blkIT Z) * (blkTT Z)⁻¹)
      (-((blkRR Z)⁻¹ * blkRI Z * (blkII Z)⁻¹)) (blkRR Z)⁻¹ :=
  inv_eq_right_inv (unilateral_right_inv hZ hTT hII hRR)

/-- The inverse of an invertible unilateral matrix is unilateral (Table II row A1). -/
theorem isUnilateralBlock_inv : IsUnilateralBlock Z⁻¹ := by
  rw [inv_eq_block3Mat_of_isUnilateralBlock hZ hTT hII hRR]; exact isUnilateralBlock_block3Mat ..

theorem blkTT_inv_of_isUnilateralBlock : blkTT Z⁻¹ = (blkTT Z)⁻¹ := by
  rw [inv_eq_block3Mat_of_isUnilateralBlock hZ hTT hII hRR, blkTT_block3Mat]

theorem blkII_inv_of_isUnilateralBlock : blkII Z⁻¹ = (blkII Z)⁻¹ := by
  rw [inv_eq_block3Mat_of_isUnilateralBlock hZ hTT hII hRR, blkII_block3Mat]

theorem blkRR_inv_of_isUnilateralBlock : blkRR Z⁻¹ = (blkRR Z)⁻¹ := by
  rw [inv_eq_block3Mat_of_isUnilateralBlock hZ hTT hII hRR, blkRR_block3Mat]

/-- Unilateral `Z`-to-`Y` `(I, T)` block mapping (`eq:YRI-YIT-uni`). -/
theorem blkIT_inv_of_isUnilateralBlock : blkIT Z⁻¹ = -((blkII Z)⁻¹ * blkIT Z * (blkTT Z)⁻¹) := by
  rw [inv_eq_block3Mat_of_isUnilateralBlock hZ hTT hII hRR, blkIT_block3Mat]

/-- Unilateral `Z`-to-`Y` `(R, I)` block mapping (`eq:YRI-YIT-uni`). -/
theorem blkRI_inv_of_isUnilateralBlock : blkRI Z⁻¹ = -((blkRR Z)⁻¹ * blkRI Z * (blkII Z)⁻¹) := by
  rw [inv_eq_block3Mat_of_isUnilateralBlock hZ hTT hII hRR, blkRI_block3Mat]

/-- Unilateral `Z`-to-`Y` `(R, T)` block mapping (`eq:YRT-uni`). -/
theorem blkRT_inv_of_isUnilateralBlock :
    blkRT Z⁻¹ = (blkRR Z)⁻¹ * (-blkRT Z + blkRI Z * (blkII Z)⁻¹ * blkIT Z) * (blkTT Z)⁻¹ := by
  rw [inv_eq_block3Mat_of_isUnilateralBlock hZ hTT hII hRR, blkRT_block3Mat]

end UnilateralInversion

/-! ### 3. Unilateral Cayley Transform (`eq:SRI-uni`, `eq:SIT-uni`, `eq:SRT-uni`) -/

section UnilateralCayley

variable {ιT ιI ιR : Type*} [DecidableEq ιT] [DecidableEq ιI] [DecidableEq ιR]
  (Z₀ : ℂ) {Z : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ}

private theorem unilateral_add_smul (hZ : IsUnilateralBlock Z) :
    IsUnilateralBlock (Z + Z₀ • 1) :=
  isUnilateralBlock_add hZ (isUnilateralBlock_smul Z₀ isUnilateralBlock_one)

private theorem blk_add_smul :
    blkTT (Z + Z₀ • 1) = blkTT Z + Z₀ • 1 ∧ blkII (Z + Z₀ • 1) = blkII Z + Z₀ • 1 ∧
    blkRR (Z + Z₀ • 1) = blkRR Z + Z₀ • 1 ∧ blkIT (Z + Z₀ • 1) = blkIT Z ∧
    blkRI (Z + Z₀ • 1) = blkRI Z ∧ blkRT (Z + Z₀ • 1) = blkRT Z := by
  have h : Z + Z₀ • (1 : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ) =
      block3Mat (blkTT Z + Z₀ • 1) (blkTI Z) (blkTR Z) (blkIT Z) (blkII Z + Z₀ • 1)
        (blkIR Z) (blkRT Z) (blkRI Z) (blkRR Z + Z₀ • 1) := by
    conv_lhs => rw [← block3Mat_decomp Z, ← block3Mat_one, block3Mat_smul, block3Mat_add]
    simp only [smul_zero, add_zero]
  rw [h]; exact ⟨blkTT_block3Mat .., blkII_block3Mat .., blkRR_block3Mat ..,
    blkIT_block3Mat .., blkRI_block3Mat .., blkRT_block3Mat ..⟩

section
variable [Fintype ιT] [Fintype ιI] [Fintype ιR] (hZ : IsUnilateralBlock Z)
  (hTT : IsUnit (blkTT Z + Z₀ • 1).det) (hII : IsUnit (blkII Z + Z₀ • 1).det)
  (hRR : IsUnit (blkRR Z + Z₀ • 1).det)
include hZ hTT hII hRR

/-- Determinant invertibility of `Z + Z₀ I` for unilateral `Z`. -/
theorem isUnit_det_add_smul_of_isUnilateralBlock : IsUnit (Z + Z₀ • 1).det := by
  obtain ⟨eTT, eII, eRR, _, _, _⟩ := blk_add_smul Z₀ (Z := Z)
  exact isUnit_det_of_isUnilateralBlock (unilateral_add_smul Z₀ hZ)
    (by rwa [eTT]) (by rwa [eII]) (by rwa [eRR])

private theorem impedanceToScattering_eq_block3Mat :
    impedanceToScattering Z₀ Z = block3Mat
      (1 - (2 * Z₀) • (blkTT Z + Z₀ • 1)⁻¹) 0 0
      ((2 * Z₀) • ((blkII Z + Z₀ • 1)⁻¹ * blkIT Z * (blkTT Z + Z₀ • 1)⁻¹))
      (1 - (2 * Z₀) • (blkII Z + Z₀ • 1)⁻¹) 0
      ((2 * Z₀) • ((blkRR Z + Z₀ • 1)⁻¹ *
        (blkRT Z - blkRI Z * (blkII Z + Z₀ • 1)⁻¹ * blkIT Z) * (blkTT Z + Z₀ • 1)⁻¹))
      ((2 * Z₀) • ((blkRR Z + Z₀ • 1)⁻¹ * blkRI Z * (blkII Z + Z₀ • 1)⁻¹))
      (1 - (2 * Z₀) • (blkRR Z + Z₀ • 1)⁻¹) := by
  have hdet := isUnit_det_add_smul_of_isUnilateralBlock Z₀ hZ hTT hII hRR
  obtain ⟨eTT, eII, eRR, eIT, eRI, eRT⟩ := blk_add_smul Z₀ (Z := Z)
  have hinv := inv_eq_block3Mat_of_isUnilateralBlock (unilateral_add_smul Z₀ hZ)
    (by rwa [eTT]) (by rwa [eII]) (by rwa [eRR])
  rw [eTT, eII, eRR, eIT, eRI, eRT] at hinv
  rw [impedanceToScattering_eq_one_sub hdet, hinv, ← block3Mat_one, block3Mat_smul, block3Mat_sub]
  simp only [smul_zero, sub_zero, zero_sub, ← smul_neg, neg_neg]
  have hsub :
      -((blkRR Z + Z₀ • 1)⁻¹ * (-blkRT Z + blkRI Z * (blkII Z + Z₀ • 1)⁻¹ * blkIT Z) *
          (blkTT Z + Z₀ • 1)⁻¹) =
        (blkRR Z + Z₀ • 1)⁻¹ * (blkRT Z - blkRI Z * (blkII Z + Z₀ • 1)⁻¹ * blkIT Z) *
          (blkTT Z + Z₀ • 1)⁻¹ := by
    rw [← Matrix.neg_mul, ← Matrix.mul_neg (blkRR Z + Z₀ • 1)⁻¹, neg_add, neg_neg,
      ← sub_eq_add_neg]
  rw [hsub]

/-- The Cayley scattering matrix of a unilateral impedance matrix is unilateral
(Table II row A1). -/
theorem isUnilateralBlock_impedanceToScattering :
    IsUnilateralBlock (impedanceToScattering Z₀ Z) := by
  rw [impedanceToScattering_eq_block3Mat Z₀ hZ hTT hII hRR]; exact isUnilateralBlock_block3Mat ..

/-- Unilateral `(T, T)` scattering block `S_{TT} = impedanceToScattering Z₀ Z_{TT}`. -/
theorem blkTT_impedanceToScattering_of_isUnilateralBlock :
    blkTT (impedanceToScattering Z₀ Z) = impedanceToScattering Z₀ (blkTT Z) := by
  rw [impedanceToScattering_eq_block3Mat Z₀ hZ hTT hII hRR, blkTT_block3Mat,
    impedanceToScattering_eq_one_sub hTT]

/-- Unilateral `(I, I)` scattering block `S_{II} = impedanceToScattering Z₀ Z_{II}`. -/
theorem blkII_impedanceToScattering_of_isUnilateralBlock :
    blkII (impedanceToScattering Z₀ Z) = impedanceToScattering Z₀ (blkII Z) := by
  rw [impedanceToScattering_eq_block3Mat Z₀ hZ hTT hII hRR, blkII_block3Mat,
    impedanceToScattering_eq_one_sub hII]

/-- Unilateral `(R, R)` scattering block `S_{RR} = impedanceToScattering Z₀ Z_{RR}`. -/
theorem blkRR_impedanceToScattering_of_isUnilateralBlock :
    blkRR (impedanceToScattering Z₀ Z) = impedanceToScattering Z₀ (blkRR Z) := by
  rw [impedanceToScattering_eq_block3Mat Z₀ hZ hTT hII hRR, blkRR_block3Mat,
    impedanceToScattering_eq_one_sub hRR]

/-- Unilateral `Z`-to-`S` `(R, I)` block mapping (`eq:SRI-uni`). -/
theorem blkRI_impedanceToScattering_of_isUnilateralBlock :
    blkRI (impedanceToScattering Z₀ Z) =
      (2 * Z₀) • ((blkRR Z + Z₀ • 1)⁻¹ * blkRI Z * (blkII Z + Z₀ • 1)⁻¹) := by
  rw [impedanceToScattering_eq_block3Mat Z₀ hZ hTT hII hRR, blkRI_block3Mat]

/-- Unilateral `Z`-to-`S` `(I, T)` block mapping (`eq:SIT-uni`). -/
theorem blkIT_impedanceToScattering_of_isUnilateralBlock :
    blkIT (impedanceToScattering Z₀ Z) =
      (2 * Z₀) • ((blkII Z + Z₀ • 1)⁻¹ * blkIT Z * (blkTT Z + Z₀ • 1)⁻¹) := by
  rw [impedanceToScattering_eq_block3Mat Z₀ hZ hTT hII hRR, blkIT_block3Mat]

/-- Unilateral `Z`-to-`S` `(R, T)` block mapping (`eq:SRT-uni`). -/
theorem blkRT_impedanceToScattering_of_isUnilateralBlock :
    blkRT (impedanceToScattering Z₀ Z) =
      (2 * Z₀) • ((blkRR Z + Z₀ • 1)⁻¹ *
        (blkRT Z - blkRI Z * (blkII Z + Z₀ • 1)⁻¹ * blkIT Z) * (blkTT Z + Z₀ • 1)⁻¹) := by
  rw [impedanceToScattering_eq_block3Mat Z₀ hZ hTT hII hRR, blkRT_block3Mat]

end

/-- The inverse Cayley impedance matrix of a unilateral scattering matrix is unilateral
(Table II row A1). -/
theorem isUnilateralBlock_scatteringToImpedance [Fintype ιT] [Fintype ιI] [Fintype ιR]
    {S : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ} (hS : IsUnilateralBlock S)
    (hTT : IsUnit (1 - blkTT S).det) (hII : IsUnit (1 - blkII S).det)
    (hRR : IsUnit (1 - blkRR S).det) :
    IsUnilateralBlock (scatteringToImpedance Z₀ S) := by
  have h1sub : 1 - S = block3Mat (1 - blkTT S) 0 0 (-blkIT S) (1 - blkII S) 0
      (-blkRT S) (-blkRI S) (1 - blkRR S) := by
    conv_lhs => rw [← block3Mat_one, (isUnilateralBlock_iff S).mp hS, block3Mat_sub]
    simp only [sub_zero, zero_sub]
  have hinv : IsUnilateralBlock (1 - S)⁻¹ := by
    rw [h1sub]
    exact isUnilateralBlock_inv (isUnilateralBlock_block3Mat ..)
      (by rw [blkTT_block3Mat]; exact hTT)
      (by rw [blkII_block3Mat]; exact hII)
      (by rw [blkRR_block3Mat]; exact hRR)
  rw [scatteringToImpedance_def]
  exact isUnilateralBlock_smul Z₀
    (isUnilateralBlock_mul (isUnilateralBlock_add isUnilateralBlock_one hS) hinv)

end UnilateralCayley

/-! ### 4. Unilateral Universal Framework (`sec:simplified-universal`) -/

section UnilateralUniversal

variable {ιT ιI ιR : Type*} [Fintype ιT] [Fintype ιI] [Fintype ιR]
  [DecidableEq ιT] [DecidableEq ιI] [DecidableEq ιR]
  {A : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ}
  {A₁ : Matrix ιT ιT ℂ} {A₂ : Matrix ιI ιI ℂ} {A₃ : Matrix ιR ιR ℂ}

private theorem one_sub_diag_mul_blocks (hA : IsUnilateralBlock A) :
    1 - blockDiag3 A₁ A₂ A₃ * A = block3Mat
      (1 - A₁ * blkTT A) 0 0 (-(A₂ * blkIT A)) (1 - A₂ * blkII A) 0
      (-(A₃ * blkRT A)) (-(A₃ * blkRI A)) (1 - A₃ * blkRR A) := by
  conv_lhs =>
    rw [blockDiag3_def, (isUnilateralBlock_iff A).mp hA, block3Mat_mul, ← block3Mat_one,
      block3Mat_sub]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, sub_zero, zero_sub]

section
variable (hA : IsUnilateralBlock A) (h1 : IsUnit (1 - A₁ * blkTT A).det)
  (h2 : IsUnit (1 - A₂ * blkII A).det) (h3 : IsUnit (1 - A₃ * blkRR A).det)
include hA h1 h2 h3

/-- Invertibility of `1 - blockDiag3 A₁ A₂ A₃ * A` for unilateral `A`. -/
theorem isUnit_det_one_sub_blockDiag3_mul_of_isUnilateralBlock :
    IsUnit (1 - blockDiag3 A₁ A₂ A₃ * A).det := by
  rw [one_sub_diag_mul_blocks hA]
  exact isUnit_det_of_isUnilateralBlock (isUnilateralBlock_block3Mat ..)
    (by simpa using h1) (by simpa using h2) (by simpa using h3)

/-- The universal resolvent `aTilde A A₁ A₂ A₃` is unilateral when `A` is unilateral. -/
theorem isUnilateralBlock_aTilde_of_isUnilateralBlock :
    IsUnilateralBlock (aTilde A A₁ A₂ A₃) := by
  rw [aTilde_def, one_sub_diag_mul_blocks hA]
  exact isUnilateralBlock_inv (isUnilateralBlock_block3Mat ..)
    (by simpa using h1) (by simpa using h2) (by simpa using h3)

/-- Unilateral universal `(T, T)` block (`sec:simplified-universal`). -/
theorem blkTT_aTilde_of_isUnilateralBlock :
    blkTT (aTilde A A₁ A₂ A₃) = (1 - A₁ * blkTT A)⁻¹ := by
  rw [aTilde_def, one_sub_diag_mul_blocks hA]
  simpa using blkTT_inv_of_isUnilateralBlock (isUnilateralBlock_block3Mat ..)
    (by simpa using h1) (by simpa using h2) (by simpa using h3)

/-- Unilateral universal `(I, T)` block (`sec:simplified-universal`). -/
theorem blkIT_aTilde_of_isUnilateralBlock :
    blkIT (aTilde A A₁ A₂ A₃) = (1 - A₂ * blkII A)⁻¹ * A₂ * blkIT A * (1 - A₁ * blkTT A)⁻¹ := by
  rw [aTilde_def, one_sub_diag_mul_blocks hA,
    blkIT_inv_of_isUnilateralBlock (isUnilateralBlock_block3Mat ..)
      (by simpa using h1) (by simpa using h2) (by simpa using h3)]
  simp [Matrix.mul_assoc]

/-- Unilateral universal `(R, T)` block (without inverting `A₂`, `A₃`). -/
theorem blkRT_aTilde_of_isUnilateralBlock :
    blkRT (aTilde A A₁ A₂ A₃) = (1 - A₃ * blkRR A)⁻¹ * A₃ *
      (blkRT A + blkRI A * (1 - A₂ * blkII A)⁻¹ * A₂ * blkIT A) * (1 - A₁ * blkTT A)⁻¹ := by
  rw [aTilde_def, one_sub_diag_mul_blocks hA,
    blkRT_inv_of_isUnilateralBlock (isUnilateralBlock_block3Mat ..)
      (by simpa using h1) (by simpa using h2) (by simpa using h3)]
  simp only [blkRT_block3Mat, blkRI_block3Mat, blkRR_block3Mat, blkII_block3Mat, blkIT_block3Mat,
    blkTT_block3Mat, neg_neg, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_assoc]

/-- Unilateral universal `(R, T)` block in inverse-load form (`sec:simplified-universal`). -/
theorem blkRT_aTilde_of_isUnilateralBlock_inv (hA₂ : IsUnit A₂.det) (hA₃ : IsUnit A₃.det) :
    blkRT (aTilde A A₁ A₂ A₃) =
      (A₃⁻¹ - blkRR A)⁻¹ * (blkRT A + blkRI A * (A₂⁻¹ - blkII A)⁻¹ * blkIT A) *
        (1 - A₁ * blkTT A)⁻¹ := by
  rw [blkRT_aTilde_of_isUnilateralBlock hA h1 h2 h3, one_sub_mul_inv_eq_inv hA₃ h3,
    Matrix.mul_assoc (blkRI A) _ A₂, one_sub_mul_inv_eq_inv hA₂ h2]

/-- Explicit unilateral universal-framework block solutions (`sec:simplified-universal`). -/
theorem satisfiesUniversalFramework_unilateral_sol (hA₂ : IsUnit A₂.det) (hA₃ : IsUnit A₃.det)
    {c₁ : ιT → ℂ} {x y : PortIdx ιT ιI ιR → ℂ}
    (hsat : SatisfiesUniversalFramework A c₁ A₁ A₂ A₃ x y) :
    vecT x = (1 - A₁ * blkTT A)⁻¹ *ᵥ c₁ ∧
    vecI x = ((1 - A₂ * blkII A)⁻¹ * A₂ * blkIT A * (1 - A₁ * blkTT A)⁻¹) *ᵥ c₁ ∧
    vecR x = ((A₃⁻¹ - blkRR A)⁻¹ * (blkRT A + blkRI A * (A₂⁻¹ - blkII A)⁻¹ * blkIT A) *
      (1 - A₁ * blkTT A)⁻¹) *ᵥ c₁ := by
  have hdet := isUnit_det_one_sub_blockDiag3_mul_of_isUnilateralBlock hA h1 h2 h3
  obtain ⟨hxT, hxI, hxR⟩ := satisfiesUniversalFramework_blocks hdet hsat
  rw [blkTT_aTilde_of_isUnilateralBlock hA h1 h2 h3] at hxT
  rw [blkIT_aTilde_of_isUnilateralBlock hA h1 h2 h3] at hxI
  rw [blkRT_aTilde_of_isUnilateralBlock_inv hA h1 h2 h3 hA₂ hA₃] at hxR
  exact ⟨hxT, hxI, hxR⟩

end
end UnilateralUniversal

/-! ### 5. Unilateral Z, Y, and S Channel Models (`eq:Huni-z`, `eq:Huni-y`, `eq:Huni-s`) -/

section UnilateralChannelModels

variable {ιT ιI ιR : Type*} [Fintype ιT] [Fintype ιI] [Fintype ιR]
  [DecidableEq ιT] [DecidableEq ιI] [DecidableEq ιR]

/-- Unilateral `Z`-parameter channel matrix (`eq:Huni-z`). -/
def hUniZ (Z : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ)
    (_Z_T : Matrix ιT ιT ℂ) (Z_I : Matrix ιI ιI ℂ) (Z_R : Matrix ιR ιR ℂ) : Matrix ιR ιT ℂ :=
  Z_R * (Z_R + blkRR Z)⁻¹ * (blkRT Z - blkRI Z * (Z_I + blkII Z)⁻¹ * blkIT Z) * (blkTT Z)⁻¹

theorem hUniZ_def (Z : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ)
    (Z_T : Matrix ιT ιT ℂ) (Z_I : Matrix ιI ιI ℂ) (Z_R : Matrix ιR ιR ℂ) :
    hUniZ Z Z_T Z_I Z_R =
      Z_R * (Z_R + blkRR Z)⁻¹ * (blkRT Z - blkRI Z * (Z_I + blkII Z)⁻¹ * blkIT Z) *
        (blkTT Z)⁻¹ := by rfl

omit [Fintype ιT] [DecidableEq ιT] in
/-- Unilateral `Y`-parameter channel matrix (`eq:Huni-y`). -/
def hUniY (Y : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ)
    (_Y_T : Matrix ιT ιT ℂ) (Y_I : Matrix ιI ιI ℂ) (Y_R : Matrix ιR ιR ℂ) : Matrix ιR ιT ℂ :=
  (Y_R + blkRR Y)⁻¹ * (-blkRT Y + blkRI Y * (Y_I + blkII Y)⁻¹ * blkIT Y)

omit [Fintype ιT] [DecidableEq ιT] in
theorem hUniY_def (Y : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ)
    (Y_T : Matrix ιT ιT ℂ) (Y_I : Matrix ιI ιI ℂ) (Y_R : Matrix ιR ιR ℂ) :
    hUniY Y Y_T Y_I Y_R =
      (Y_R + blkRR Y)⁻¹ * (-blkRT Y + blkRI Y * (Y_I + blkII Y)⁻¹ * blkIT Y) := by rfl

/-- Unilateral `S`-parameter channel matrix (`eq:Huni-s`). -/
def hUniS (S : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ)
    (_Γ_T : Matrix ιT ιT ℂ) (Θ : Matrix ιI ιI ℂ) (Γ_R : Matrix ιR ιR ℂ) : Matrix ιR ιT ℂ :=
  (Γ_R + 1) * (1 - blkRR S * Γ_R)⁻¹ *
    (blkRT S + blkRI S * (1 - Θ * blkII S)⁻¹ * Θ * blkIT S) * (1 + blkTT S)⁻¹

theorem hUniS_def (S : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ)
    (Γ_T : Matrix ιT ιT ℂ) (Θ : Matrix ιI ιI ℂ) (Γ_R : Matrix ιR ιR ℂ) :
    hUniS S Γ_T Θ Γ_R = (Γ_R + 1) * (1 - blkRR S * Γ_R)⁻¹ *
      (blkRT S + blkRI S * (1 - Θ * blkII S)⁻¹ * Θ * blkIT S) * (1 + blkTT S)⁻¹ := by rfl

private theorem unilateral_add_diag_inv {M : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ}
    {D₁ : Matrix ιT ιT ℂ} {D₂ : Matrix ιI ιI ℂ} {D₃ : Matrix ιR ιR ℂ}
    (hM : IsUnilateralBlock M) (hTT : IsUnit (blkTT M).det) (hII : IsUnit (blkII M).det)
    (hRR : IsUnit (blkRR M).det) (h1 : IsUnit (D₁ + blkTT M).det)
    (h2 : IsUnit (D₂ + blkII M).det) (h3 : IsUnit (D₃ + blkRR M).det) :
    IsUnit (1 + blockDiag3 D₁ D₂ D₃ * M⁻¹).det ∧
      blkTT (aTilde M⁻¹ (-D₁) (-D₂) (-D₃)) = (1 + D₁ * (blkTT M)⁻¹)⁻¹ := by
  have hMinv := isUnilateralBlock_inv hM hTT hII hRR
  have h1T : IsUnit (1 - (-D₁) * blkTT M⁻¹).det := by
    rw [blkTT_inv_of_isUnilateralBlock hM hTT hII hRR, Matrix.neg_mul, sub_neg_eq_add]
    exact isUnit_det_one_add_mul_inv hTT h1
  have h1I : IsUnit (1 - (-D₂) * blkII M⁻¹).det := by
    rw [blkII_inv_of_isUnilateralBlock hM hTT hII hRR, Matrix.neg_mul, sub_neg_eq_add]
    exact isUnit_det_one_add_mul_inv hII h2
  have h1R : IsUnit (1 - (-D₃) * blkRR M⁻¹).det := by
    rw [blkRR_inv_of_isUnilateralBlock hM hTT hII hRR, Matrix.neg_mul, sub_neg_eq_add]
    exact isUnit_det_one_add_mul_inv hRR h3
  refine ⟨?_, ?_⟩
  · simpa [← blockDiag3_neg] using
      isUnit_det_one_sub_blockDiag3_mul_of_isUnilateralBlock hMinv h1T h1I h1R
  · simpa [blkTT_inv_of_isUnilateralBlock hM hTT hII hRR] using
      blkTT_aTilde_of_isUnilateralBlock hMinv h1T h1I h1R

section ImpedanceChannel

variable {Z : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ}
  {Z_T : Matrix ιT ιT ℂ} {Z_I : Matrix ιI ιI ℂ} {Z_R : Matrix ιR ιR ℂ}
  {v_sT : ιT → ℂ} {v i : PortIdx ιT ιI ιR → ℂ}

/-- Direct unilateral `Z`-parameter channel relation `vecR v = hUniZ *ᵥ vecT v` (`eq:Huni-z`). -/
theorem satisfiesImpedanceModel_unilateral_channel (hZ : IsUnilateralBlock Z)
    (hTT : IsUnit (blkTT Z).det) (hZI : IsUnit (Z_I + blkII Z).det)
    (hZR : IsUnit (Z_R + blkRR Z).det) (hsat : SatisfiesImpedanceModel Z Z_T Z_I Z_R v_sT v i) :
    vecR v = hUniZ Z Z_T Z_I Z_R *ᵥ vecT v := by
  obtain ⟨hv, _, hI, hR⟩ := (satisfiesImpedanceModel_def Z Z_T Z_I Z_R v_sT v i).mp hsat
  obtain ⟨hTI, hTR, hIR⟩ := (isUnilateralBlock_def Z).mp hZ
  have hvT : vecT v = blkTT Z *ᵥ vecT i := by
    rw [hv, vecT_mulVec, hTI, hTR, zero_mulVec, zero_mulVec, add_zero, add_zero]
  have hiI : vecI i = -((Z_I + blkII Z)⁻¹ * blkIT Z) *ᵥ vecT i := by
    have hvI : vecI v = blkIT Z *ᵥ vecT i + blkII Z *ᵥ vecI i := by
      rw [hv, vecI_mulVec, hIR, zero_mulVec, add_zero]
    have hsum : (Z_I + blkII Z) *ᵥ vecI i = -(blkIT Z *ᵥ vecT i) := by
      rw [add_mulVec, eq_sub_of_add_eq' hvI.symm, hI]; abel
    rw [(mulVec_eq_iff_inv_uni hZI _ _).mp hsum, mulVec_neg, mulVec_mulVec, ← neg_mulVec]
  have hiR : vecR i =
      -((Z_R + blkRR Z)⁻¹ * (blkRT Z - blkRI Z * (Z_I + blkII Z)⁻¹ * blkIT Z)) *ᵥ vecT i := by
    have hvR : vecR v = blkRT Z *ᵥ vecT i + blkRI Z *ᵥ vecI i + blkRR Z *ᵥ vecR i := by
      rw [hv, vecR_mulVec]
    have hsum : (Z_R + blkRR Z) *ᵥ vecR i =
        -((blkRT Z - blkRI Z * (Z_I + blkII Z)⁻¹ * blkIT Z) *ᵥ vecT i) := by
      rw [add_mulVec, eq_sub_of_add_eq' hvR.symm, hR, hiI, neg_mulVec, mulVec_neg,
        sub_mulVec, mulVec_mulVec, ← Matrix.mul_assoc]; abel
    rw [(mulVec_eq_iff_inv_uni hZR _ _).mp hsum, mulVec_neg, mulVec_mulVec, ← neg_mulVec]
  rw [hR, hiR, (mulVec_eq_iff_inv_uni hTT _ _).mp hvT.symm, hUniZ_def, mulVec_mulVec,
    mulVec_mulVec, Matrix.mul_neg Z_R, Matrix.neg_mul, neg_mulVec, neg_neg]
  simp only [Matrix.mul_assoc]

/-- Unilateral `Z`-parameter transmitter and receiver voltage solutions (`sec:simplified-z`). -/
theorem satisfiesImpedanceModel_unilateral_sol (hZ : IsUnilateralBlock Z)
    (hTT : IsUnit (blkTT Z).det) (hZT : IsUnit (Z_T + blkTT Z).det)
    (hZI : IsUnit (Z_I + blkII Z).det) (hZR : IsUnit (Z_R + blkRR Z).det)
    (hsat : SatisfiesImpedanceModel Z Z_T Z_I Z_R v_sT v i) :
    vecT v = (1 + Z_T * (blkTT Z)⁻¹)⁻¹ *ᵥ v_sT ∧
    vecR v = (Z_R * (Z_R + blkRR Z)⁻¹ * (blkRT Z - blkRI Z * (Z_I + blkII Z)⁻¹ * blkIT Z) *
      (Z_T + blkTT Z)⁻¹) *ᵥ v_sT := by
  obtain ⟨hv, hT, _, _⟩ := (satisfiesImpedanceModel_def Z Z_T Z_I Z_R v_sT v i).mp hsat
  obtain ⟨hTI, hTR, _⟩ := (isUnilateralBlock_def Z).mp hZ
  have hvT_eq : vecT v = blkTT Z *ᵥ vecT i := by
    rw [hv, vecT_mulVec, hTI, hTR, zero_mulVec, zero_mulVec, add_zero, add_zero]
  have hiT_eq : vecT i = (Z_T + blkTT Z)⁻¹ *ᵥ v_sT := by
    apply (mulVec_eq_iff_inv_uni hZT _ _).mp; rw [add_mulVec, ← hvT_eq, hT]; abel
  refine ⟨(mulVec_eq_iff_inv_uni (isUnit_det_one_add_mul_inv hTT hZT) _ _).mp (by
      rw [add_mulVec, one_mulVec, ← mulVec_mulVec, ← (mulVec_eq_iff_inv_uni hTT _ _).mp hvT_eq.symm,
        hT]; abel), ?_⟩
  rw [satisfiesImpedanceModel_unilateral_channel hZ hTT hZI hZR hsat, hUniZ_def, ← mulVec_mulVec,
    ← (mulVec_eq_iff_inv_uni hTT _ _).mp hvT_eq.symm, hiT_eq, mulVec_mulVec]

/-- Exact equality `hGenZ = hUniZ` for unilateral `Z` (`eq:Huni-z`). -/
theorem hGenZ_eq_hUniZ (hZ : IsUnilateralBlock Z)
    (hTT : IsUnit (blkTT Z).det) (hII : IsUnit (blkII Z).det) (hRR : IsUnit (blkRR Z).det)
    (hZT : IsUnit (Z_T + blkTT Z).det) (hZI : IsUnit (Z_I + blkII Z).det)
    (hZR : IsUnit (Z_R + blkRR Z).det) : hGenZ Z Z_T Z_I Z_R = hUniZ Z Z_T Z_I Z_R := by
  have hZdet := isUnit_det_of_isUnilateralBlock hZ hTT hII hRR
  obtain ⟨hdet, hTTa⟩ := unilateral_add_diag_inv hZ hTT hII hRR hZT hZI hZR
  have hTTz : blkTT (zTilde Z Z_T Z_I Z_R) = (1 + Z_T * (blkTT Z)⁻¹)⁻¹ := by
    simpa [aTilde_def, zTilde_def, ← blockDiag3_neg] using hTTa
  have hTTz_det : IsUnit (blkTT (zTilde Z Z_T Z_I Z_R)).det := by
    rw [hTTz, det_nonsing_inv]; exact (isUnit_det_one_add_mul_inv hTT hZT).ringInverse
  have hbasis : ∀ c : ιT → ℂ, hGenZ Z Z_T Z_I Z_R *ᵥ c = hUniZ Z Z_T Z_I Z_R *ᵥ c := by
    intro c
    let c' := (1 + Z_T * (blkTT Z)⁻¹) *ᵥ c
    let vc' := zTilde Z Z_T Z_I Z_R *ᵥ vec3 c' 0 0
    have hsat' : SatisfiesImpedanceModel Z Z_T Z_I Z_R c' vc' (Z⁻¹ *ᵥ vc') :=
      (satisfiesImpedanceModel_iff_universal hZdet Z_T Z_I Z_R c' vc' _).mpr
        ((satisfiesUniversalFramework_iff_inv _ _ _ _ _ _ _
          (by simpa [← blockDiag3_neg] using hdet)).mpr
          ⟨by simp [vc', aTilde_def, ← blockDiag3_neg, zTilde_def], rfl⟩)
    have hvtc' : vecT vc' = c := by
      rw [show vc' = zTilde Z Z_T Z_I Z_R *ᵥ vec3 c' 0 0 from rfl, block3Mat_mul_vec3_first,
        vecT_vec3, hTTz, mulVec_mulVec, nonsing_inv_mul _ (isUnit_det_one_add_mul_inv hTT hZT),
        one_mulVec]
    simpa [hvtc'] using (satisfiesImpedanceModel_channel_eq hZdet hdet hTTz_det hsat').symm.trans
      (satisfiesImpedanceModel_unilateral_channel hZ hTT hZI hZR hsat')
  ext i j; simpa [mulVec_single] using congr_fun (hbasis (Pi.single j 1)) i

end ImpedanceChannel

section AdmittanceChannel

variable {Y : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ}
  {Y_T : Matrix ιT ιT ℂ} {Y_I : Matrix ιI ιI ℂ} {Y_R : Matrix ιR ιR ℂ}
  {i_sT : ιT → ℂ} {v i : PortIdx ιT ιI ιR → ℂ}

omit [DecidableEq ιT] in
/-- Direct unilateral `Y`-parameter channel relation `vecR v = hUniY *ᵥ vecT v` (`eq:Huni-y`). -/
theorem satisfiesAdmittanceModel_unilateral_channel (hY : IsUnilateralBlock Y)
    (hYI : IsUnit (Y_I + blkII Y).det) (hYR : IsUnit (Y_R + blkRR Y).det)
    (hsat : SatisfiesAdmittanceModel Y Y_T Y_I Y_R i_sT v i) :
    vecR v = hUniY Y Y_T Y_I Y_R *ᵥ vecT v := by
  obtain ⟨hi, _, hI, hR⟩ := (satisfiesAdmittanceModel_def Y Y_T Y_I Y_R i_sT v i).mp hsat
  obtain ⟨_, _, hIR⟩ := (isUnilateralBlock_def Y).mp hY
  have hvI : vecI v = -((Y_I + blkII Y)⁻¹ * blkIT Y) *ᵥ vecT v := by
    have hiI : vecI i = blkIT Y *ᵥ vecT v + blkII Y *ᵥ vecI v := by
      rw [hi, vecI_mulVec, hIR, zero_mulVec, add_zero]
    have hsum : (Y_I + blkII Y) *ᵥ vecI v = -(blkIT Y *ᵥ vecT v) := by
      rw [add_mulVec, eq_sub_of_add_eq' hiI.symm, hI]; abel
    rw [(mulVec_eq_iff_inv_uni hYI _ _).mp hsum, mulVec_neg, mulVec_mulVec, ← neg_mulVec]
  have hsumR : (Y_R + blkRR Y) *ᵥ vecR v =
      (-blkRT Y + blkRI Y * (Y_I + blkII Y)⁻¹ * blkIT Y) *ᵥ vecT v := by
    have hiR : vecR i = blkRT Y *ᵥ vecT v + blkRI Y *ᵥ vecI v + blkRR Y *ᵥ vecR v := by
      rw [hi, vecR_mulVec]
    rw [add_mulVec, eq_sub_of_add_eq' hiR.symm, hR, hvI, neg_mulVec, mulVec_neg, add_mulVec,
      neg_mulVec, mulVec_mulVec, ← Matrix.mul_assoc]; abel
  rw [(mulVec_eq_iff_inv_uni hYR _ _).mp hsumR, hUniY_def, mulVec_mulVec]

/-- Unilateral `Y`-parameter transmitter and receiver current solutions (`sec:simplified-y`). -/
theorem satisfiesAdmittanceModel_unilateral_sol (hY : IsUnilateralBlock Y)
    (hTT : IsUnit (blkTT Y).det) (hYT : IsUnit (Y_T + blkTT Y).det)
    (hYI : IsUnit (Y_I + blkII Y).det) (hYR : IsUnit (Y_R + blkRR Y).det)
    (hsat : SatisfiesAdmittanceModel Y Y_T Y_I Y_R i_sT v i) :
    vecT i = (1 + Y_T * (blkTT Y)⁻¹)⁻¹ *ᵥ i_sT ∧
    vecR i = (Y_R * (Y_R + blkRR Y)⁻¹ * (blkRT Y - blkRI Y * (Y_I + blkII Y)⁻¹ * blkIT Y) *
      (Y_T + blkTT Y)⁻¹) *ᵥ i_sT := by
  obtain ⟨hi, hT, _, hR⟩ := (satisfiesAdmittanceModel_def Y Y_T Y_I Y_R i_sT v i).mp hsat
  obtain ⟨hTI, hTR, _⟩ := (isUnilateralBlock_def Y).mp hY
  have hiT_eq : vecT i = blkTT Y *ᵥ vecT v := by
    rw [hi, vecT_mulVec, hTI, hTR, zero_mulVec, zero_mulVec, add_zero, add_zero]
  have hvT_eq : vecT v = (Y_T + blkTT Y)⁻¹ *ᵥ i_sT := by
    apply (mulVec_eq_iff_inv_uni hYT _ _).mp; rw [add_mulVec, ← hiT_eq, hT]; abel
  refine ⟨(mulVec_eq_iff_inv_uni (isUnit_det_one_add_mul_inv hTT hYT) _ _).mp (by
      rw [add_mulVec, one_mulVec, ← mulVec_mulVec, ← (mulVec_eq_iff_inv_uni hTT _ _).mp hiT_eq.symm,
        hT]; abel), ?_⟩
  rw [hR, satisfiesAdmittanceModel_unilateral_channel hY hYI hYR hsat, hvT_eq, hUniY_def,
    mulVec_mulVec, mulVec_mulVec, ← neg_mulVec]
  congr 1
  rw [← Matrix.neg_mul, ← Matrix.mul_neg Y_R, ← Matrix.mul_neg (Y_R + blkRR Y)⁻¹,
    neg_add, neg_neg, ← sub_eq_add_neg, ← Matrix.mul_assoc Y_R]

/-- Exact equality `hGenY = hUniY` for unilateral `Y` (`eq:Huni-y`). -/
theorem hGenY_eq_hUniY (hY : IsUnilateralBlock Y)
    (hYTd : IsUnit Y_T.det) (hYRd : IsUnit Y_R.det)
    (hTT : IsUnit (blkTT Y).det) (hII : IsUnit (blkII Y).det) (hRR : IsUnit (blkRR Y).det)
    (hYT : IsUnit (Y_T + blkTT Y).det) (hYI : IsUnit (Y_I + blkII Y).det)
    (hYR : IsUnit (Y_R + blkRR Y).det) : hGenY Y Y_T Y_I Y_R = hUniY Y Y_T Y_I Y_R := by
  have hYdet := isUnit_det_of_isUnilateralBlock hY hTT hII hRR
  obtain ⟨hdet, hTTa⟩ := unilateral_add_diag_inv hY hTT hII hRR hYT hYI hYR
  have hTTy : blkTT (yTilde Y Y_T Y_I Y_R) = (1 + Y_T * (blkTT Y)⁻¹)⁻¹ := by
    simpa [aTilde_def, yTilde_def, ← blockDiag3_neg] using hTTa
  have hTTy_sub : blkTT (yTilde Y Y_T Y_I Y_R) - 1 = -(Y_T * (Y_T + blkTT Y)⁻¹) := by
    rw [hTTy, one_add_mul_inv_eq hTT hYT]
    calc
      blkTT Y * (Y_T + blkTT Y)⁻¹ - 1
        = blkTT Y * (Y_T + blkTT Y)⁻¹ - (Y_T + blkTT Y) * (Y_T + blkTT Y)⁻¹ := by
          rw [mul_nonsing_inv _ hYT]
      _ = -(Y_T * (Y_T + blkTT Y)⁻¹) := by rw [← sub_mul, ← Matrix.neg_mul]; simp
  have hTTy_det : IsUnit (blkTT (yTilde Y Y_T Y_I Y_R) - 1).det := by
    rw [hTTy_sub, det_neg, det_mul, det_nonsing_inv]
    exact ((isUnit_one (M := ℂ)).neg.pow _).mul (hYTd.mul hYT.ringInverse)
  have hbasis : ∀ c : ιT → ℂ, hGenY Y Y_T Y_I Y_R *ᵥ c = hUniY Y Y_T Y_I Y_R *ᵥ c := by
    intro c
    let c' := (Y_T + blkTT Y) *ᵥ c
    let ic' := yTilde Y Y_T Y_I Y_R *ᵥ vec3 c' 0 0
    have hsat : SatisfiesAdmittanceModel Y Y_T Y_I Y_R c' (Y⁻¹ *ᵥ ic') ic' :=
      (satisfiesAdmittanceModel_iff_universal hYdet Y_T Y_I Y_R c' (Y⁻¹ *ᵥ ic') ic').mpr
        ((satisfiesUniversalFramework_iff_inv _ _ _ _ _ _ _
          (by simpa [← blockDiag3_neg] using hdet)).mpr
          ⟨by simp [ic', aTilde_def, ← blockDiag3_neg, yTilde_def], rfl⟩)
    have hvc' : vecT (Y⁻¹ *ᵥ ic') = c := by
      obtain ⟨_, hT, _, _⟩ := (satisfiesAdmittanceModel_def Y Y_T Y_I Y_R c' _ ic').mp hsat
      obtain ⟨hTI, hTR, _⟩ := (isUnilateralBlock_def Y).mp hY
      have hiT : vecT ic' = blkTT Y *ᵥ vecT (Y⁻¹ *ᵥ ic') := by
        have hYvc : ic' = Y *ᵥ (Y⁻¹ *ᵥ ic') := by
          rw [mulVec_mulVec, mul_nonsing_inv _ hYdet, one_mulVec]
        conv_lhs => rw [hYvc, vecT_mulVec, hTI, hTR, zero_mulVec, zero_mulVec, add_zero, add_zero]
      have hsum : (Y_T + blkTT Y) *ᵥ vecT (Y⁻¹ *ᵥ ic') = (Y_T + blkTT Y) *ᵥ c := by
        rw [add_mulVec, ← hiT, hT]; simp only [c']; abel
      rw [(mulVec_eq_iff_inv_uni hYT _ _).mp hsum, mulVec_mulVec, nonsing_inv_mul _ hYT, one_mulVec]
    simpa [hvc'] using
      (satisfiesAdmittanceModel_channel_eq hYdet hYRd hdet hTTy_det hsat).symm.trans
        (satisfiesAdmittanceModel_unilateral_channel hY hYI hYR hsat)
  ext i j; simpa [mulVec_single] using congr_fun (hbasis (Pi.single j 1)) i

end AdmittanceChannel

section ScatteringChannel

variable {S : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ}
  {Γ_T : Matrix ιT ιT ℂ} {Θ : Matrix ιI ιI ℂ} {Γ_R : Matrix ιR ιR ℂ}
  {b_sT : ιT → ℂ} {a b : PortIdx ιT ιI ιR → ℂ}

omit [DecidableEq ιT] in
private theorem scattering_unilateral_vecI_vecR (hS : IsUnilateralBlock S)
    (hI : IsUnit (1 - Θ * blkII S).det) (hR : IsUnit (1 - blkRR S * Γ_R).det)
    (hsat : SatisfiesScatteringModel S Γ_T Θ Γ_R b_sT a b) :
    vecT b = blkTT S *ᵥ vecT a ∧
    vecR b = ((1 - blkRR S * Γ_R)⁻¹ *
      (blkRT S + blkRI S * (1 - Θ * blkII S)⁻¹ * Θ * blkIT S)) *ᵥ vecT a := by
  obtain ⟨hb, _, haI, haR⟩ := (satisfiesScatteringModel_def S Γ_T Θ Γ_R b_sT a b).mp hsat
  obtain ⟨hTI, hTR, hIR⟩ := (isUnilateralBlock_def S).mp hS
  have hbT : vecT b = blkTT S *ᵥ vecT a := by
    rw [hb, vecT_mulVec, hTI, hTR, zero_mulVec, zero_mulVec, add_zero, add_zero]
  have haI' : vecI a = ((1 - Θ * blkII S)⁻¹ * Θ * blkIT S) *ᵥ vecT a := by
    have hbI : vecI b = blkIT S *ᵥ vecT a + blkII S *ᵥ vecI a := by
      rw [hb, vecI_mulVec, hIR, zero_mulVec, add_zero]
    have hsum : (1 - Θ * blkII S) *ᵥ vecI a = (Θ * blkIT S) *ᵥ vecT a := by
      rw [sub_mulVec, one_mulVec, ← mulVec_mulVec (vecI a) Θ (blkII S),
        eq_sub_of_add_eq' hbI.symm, mulVec_sub, ← haI, mulVec_mulVec (vecT a) Θ]; abel
    rw [(mulVec_eq_iff_inv_uni hI _ _).mp hsum, mulVec_mulVec, ← Matrix.mul_assoc]
  have hbR' : vecR b = ((1 - blkRR S * Γ_R)⁻¹ *
      (blkRT S + blkRI S * (1 - Θ * blkII S)⁻¹ * Θ * blkIT S)) *ᵥ vecT a := by
    have hbR : vecR b = blkRT S *ᵥ vecT a + blkRI S *ᵥ vecI a + blkRR S *ᵥ vecR a := by
      rw [hb, vecR_mulVec]
    have hsum : (1 - blkRR S * Γ_R) *ᵥ vecR b =
        (blkRT S + blkRI S * (1 - Θ * blkII S)⁻¹ * Θ * blkIT S) *ᵥ vecT a := by
      rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, ← haR, sub_eq_iff_eq_add.mpr hbR,
        haI', add_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    rw [(mulVec_eq_iff_inv_uni hR _ _).mp hsum, mulVec_mulVec]
  exact ⟨hbT, hbR'⟩

/-- Direct unilateral `S`-parameter channel relation for `v = voltageOfWaves a b`
(`eq:Huni-s`). -/
theorem satisfiesScatteringModel_unilateral_channel (hS : IsUnilateralBlock S)
    (h1S : IsUnit (1 + blkTT S).det) (hI : IsUnit (1 - Θ * blkII S).det)
    (hR : IsUnit (1 - blkRR S * Γ_R).det)
    (hsat : SatisfiesScatteringModel S Γ_T Θ Γ_R b_sT a b) :
    vecR (voltageOfWaves a b) = hUniS S Γ_T Θ Γ_R *ᵥ vecT (voltageOfWaves a b) := by
  obtain ⟨_, _, _, haR⟩ := (satisfiesScatteringModel_def S Γ_T Θ Γ_R b_sT a b).mp hsat
  obtain ⟨hbT, hbR'⟩ := scattering_unilateral_vecI_vecR hS hI hR hsat
  have hvaT : vecT a = (1 + blkTT S)⁻¹ *ᵥ vecT (voltageOfWaves a b) :=
    (mulVec_eq_iff_inv_uni h1S _ _).mp
      (by rw [voltageOfWaves_def, vecT_add, add_mulVec, one_mulVec, ← hbT])
  have hGR1 : vecR b + Γ_R *ᵥ vecR b = (Γ_R + 1) *ᵥ vecR b := by
    rw [add_mulVec, one_mulVec, add_comm]
  conv_lhs => rw [voltageOfWaves_def, vecR_add]
  rw [haR, add_comm (Γ_R *ᵥ vecR b), hGR1, hbR', hvaT, hUniS_def]
  simp only [mulVec_mulVec, Matrix.mul_assoc]

/-- Unilateral `S`-parameter transmitter and receiver wave solutions (`sec:simplified-s`). -/
theorem satisfiesScatteringModel_unilateral_sol (hS : IsUnilateralBlock S)
    (hT : IsUnit (1 - Γ_T * blkTT S).det) (hI : IsUnit (1 - Θ * blkII S).det)
    (hR : IsUnit (1 - blkRR S * Γ_R).det)
    (hsat : SatisfiesScatteringModel S Γ_T Θ Γ_R b_sT a b) :
    vecT b = (blkTT S * (1 - Γ_T * blkTT S)⁻¹) *ᵥ b_sT ∧
    vecR b = ((1 - blkRR S * Γ_R)⁻¹ *
      (blkRT S + blkRI S * (1 - Θ * blkII S)⁻¹ * Θ * blkIT S) * (1 - Γ_T * blkTT S)⁻¹) *ᵥ b_sT := by
  obtain ⟨_, haT, _, _⟩ := (satisfiesScatteringModel_def S Γ_T Θ Γ_R b_sT a b).mp hsat
  obtain ⟨hbT, hbR'⟩ := scattering_unilateral_vecI_vecR hS hI hR hsat
  have haT' : vecT a = (1 - Γ_T * blkTT S)⁻¹ *ᵥ b_sT :=
    (mulVec_eq_iff_inv_uni hT _ _).mp
      (by rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, ← hbT, haT]; abel)
  exact ⟨by rw [hbT, haT', mulVec_mulVec], by rw [hbR', haT', mulVec_mulVec]⟩

/-- Exact equality `hGenS = hUniS` for unilateral `S` (`eq:Huni-s`). -/
theorem hGenS_eq_hUniS (hS : IsUnilateralBlock S)
    (hT : IsUnit (1 - Γ_T * blkTT S).det) (hI : IsUnit (1 - Θ * blkII S).det)
    (hR : IsUnit (1 - Γ_R * blkRR S).det) (h1S : IsUnit (1 + blkTT S).det) :
    hGenS S Γ_T Θ Γ_R = hUniS S Γ_T Θ Γ_R := by
  have hdet := isUnit_det_one_sub_blockDiag3_mul_of_isUnilateralBlock hS hT hI hR
  have hR' : IsUnit (1 - blkRR S * Γ_R).det := isUnit_det_one_sub_mul_comm hR
  have hTTa := blkTT_aTilde_of_isUnilateralBlock hS hT hI hR
  have hTTs : blkTT (sTilde S Γ_T Θ Γ_R) = blkTT S * (1 - Γ_T * blkTT S)⁻¹ := by
    have hmul : blkTT (S * aTilde S Γ_T Θ Γ_R) = blkTT S * blkTT (aTilde S Γ_T Θ Γ_R) := by
      have hSs := (isUnilateralBlock_iff S).mp hS
      have hSa := (isUnilateralBlock_iff (aTilde S Γ_T Θ Γ_R)).mp
        (isUnilateralBlock_aTilde_of_isUnilateralBlock hS hT hI hR)
      conv_lhs => arg 1; arg 1; rw [hSs]
      conv_lhs => arg 1; arg 2; rw [hSa]
      rw [block3Mat_mul]
      simp only [blkTT_block3Mat, Matrix.zero_mul, add_zero]
    rw [sTilde_def, ← aTilde_def, hmul, hTTa]
  have hM : 1 + Γ_T * blkTT (sTilde S Γ_T Θ Γ_R) + blkTT (sTilde S Γ_T Θ Γ_R) =
      (1 + blkTT S) * (1 - Γ_T * blkTT S)⁻¹ := by
    calc
      1 + Γ_T * blkTT (sTilde S Γ_T Θ Γ_R) + blkTT (sTilde S Γ_T Θ Γ_R)
        = ((1 - Γ_T * blkTT S) + Γ_T * blkTT S + blkTT S) * (1 - Γ_T * blkTT S)⁻¹ := by
            simp only [add_mul, hTTs, mul_nonsing_inv _ hT, Matrix.mul_assoc]
      _ = (1 + blkTT S) * (1 - Γ_T * blkTT S)⁻¹ := by
            rw [sub_add_cancel, Matrix.add_mul, Matrix.one_mul]
  have hM_det : IsUnit (1 + Γ_T * blkTT (sTilde S Γ_T Θ Γ_R) + blkTT (sTilde S Γ_T Θ Γ_R)).det := by
    rw [hM, det_mul, det_nonsing_inv]; exact h1S.mul hT.ringInverse
  have hbasis : ∀ c : ιT → ℂ, hGenS S Γ_T Θ Γ_R *ᵥ c = hUniS S Γ_T Θ Γ_R *ᵥ c := by
    intro c
    let c' := ((1 - Γ_T * blkTT S) * (1 + blkTT S)⁻¹) *ᵥ c
    let a := aTilde S Γ_T Θ Γ_R *ᵥ vec3 c' 0 0
    let b := S *ᵥ a
    have hsat : SatisfiesScatteringModel S Γ_T Θ Γ_R c' a b :=
      (satisfiesScatteringModel_iff_universal S Γ_T Θ Γ_R c' a b).mpr
        ((satisfiesUniversalFramework_iff_inv _ _ _ _ _ _ _ hdet).mpr ⟨rfl, rfl⟩)
    have hvc' : vecT (voltageOfWaves a b) = c := by
      have haT := (satisfiesUniversalFramework_blocks hdet
        ((satisfiesScatteringModel_iff_universal S Γ_T Θ Γ_R c' a b).mp hsat)).1
      have hbT := (satisfiesScatteringModel_blocks hdet hsat).1
      have hsum : (1 - Γ_T * blkTT S)⁻¹ + blkTT S * (1 - Γ_T * blkTT S)⁻¹ =
          (1 + blkTT S) * (1 - Γ_T * blkTT S)⁻¹ := by rw [add_mul, Matrix.one_mul]
      rw [voltageOfWaves_def, vecT_add, haT, hbT, hTTa, hTTs, ← add_mulVec, hsum,
        show c' = ((1 - Γ_T * blkTT S) * (1 + blkTT S)⁻¹) *ᵥ c from rfl,
        mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mul_assoc (1 - Γ_T * blkTT S)⁻¹,
        nonsing_inv_mul _ hT, Matrix.one_mul, mul_nonsing_inv _ h1S, one_mulVec]
    simpa [hvc'] using (satisfiesScatteringModel_channel_eq hdet hM_det hsat).symm.trans
      (satisfiesScatteringModel_unilateral_channel hS h1S hI hR' hsat)
  ext i j; simpa [mulVec_single] using congr_fun (hbasis (Pi.single j 1)) i

end ScatteringChannel

end UnilateralChannelModels

/-! ### 6. Direct Parameter-Mapping Equivalences and Non-Vacuity Witness -/

section UnilateralEquivalences

variable {ιT ιI ιR : Type*} [Fintype ιT] [Fintype ιI] [Fintype ιR]
  [DecidableEq ιT] [DecidableEq ιI] [DecidableEq ιR]

private theorem inv_add_inv_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : IsUnit A.det) (hB : IsUnit B.det) (hAB : IsUnit (A + B).det) :
    (A⁻¹ + B⁻¹)⁻¹ = B * (A + B)⁻¹ * A := by
  rw [show A⁻¹ + B⁻¹ = A⁻¹ * (A + B) * B⁻¹ by
    rw [Matrix.mul_add, add_mul, nonsing_inv_mul _ hA, Matrix.one_mul, Matrix.mul_assoc,
      mul_nonsing_inv _ hB, Matrix.mul_one, add_comm]]
  apply inv_eq_right_inv; simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc B⁻¹, nonsing_inv_mul _ hB, Matrix.one_mul,
    ← Matrix.mul_assoc (A + B), mul_nonsing_inv _ hAB, Matrix.one_mul, nonsing_inv_mul _ hA]

private theorem one_sub_cayley_mul_cayley {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Z₀ : ℂ} (A B : Matrix ι ι ℂ) (hA : IsUnit (A + Z₀ • 1).det) (hB : IsUnit (B + Z₀ • 1).det) :
    1 - impedanceToScattering Z₀ A * impedanceToScattering Z₀ B =
      (2 * Z₀) • ((A + Z₀ • 1)⁻¹ * (A + B) * (B + Z₀ • 1)⁻¹) := by
  rw [impedanceToScattering_def, impedanceToScattering_eq_mul_inv hB]
  have halg : (A + Z₀ • (1 : Matrix ι ι ℂ)) * (B + Z₀ • 1) - (A - Z₀ • 1) * (B - Z₀ • 1) =
      (2 * Z₀) • (A + B) := by
    simp only [add_mul, mul_add, sub_mul, mul_sub, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul]
    ext i j; simp; ring
  have h1 :
      (A + Z₀ • 1)⁻¹ * ((A + Z₀ • 1) * (B + Z₀ • 1)) * (B + Z₀ • 1)⁻¹ =
        (1 : Matrix ι ι ℂ) := by
    rw [← Matrix.mul_assoc (A + Z₀ • 1)⁻¹, nonsing_inv_mul _ hA, Matrix.one_mul,
      mul_nonsing_inv _ hB]
  calc
    1 - (A + Z₀ • 1)⁻¹ * (A - Z₀ • 1) * ((B - Z₀ • 1) * (B + Z₀ • 1)⁻¹)
      = (A + Z₀ • 1)⁻¹ * ((A + Z₀ • 1) * (B + Z₀ • 1)) * (B + Z₀ • 1)⁻¹ -
          (A + Z₀ • 1)⁻¹ * ((A - Z₀ • 1) * (B - Z₀ • 1)) * (B + Z₀ • 1)⁻¹ := by
          rw [h1]; simp only [Matrix.mul_assoc]
    _ = (A + Z₀ • 1)⁻¹ * ((A + Z₀ • 1) * (B + Z₀ • 1) - (A - Z₀ • 1) * (B - Z₀ • 1)) *
          (B + Z₀ • 1)⁻¹ := by rw [← sub_mul, ← Matrix.mul_sub]
    _ = (2 * Z₀) • ((A + Z₀ • 1)⁻¹ * (A + B) * (B + Z₀ • 1)⁻¹) := by
          rw [halg, Matrix.mul_smul, Matrix.smul_mul]

private theorem inv_one_sub_cayley_mul_cayley {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Z₀ : ℂ} (hZ₀ : Z₀ ≠ 0) {A B : Matrix ι ι ℂ}
    (hA : IsUnit (A + Z₀ • 1).det) (hB : IsUnit (B + Z₀ • 1).det) (hAB : IsUnit (A + B).det) :
    (1 - impedanceToScattering Z₀ A * impedanceToScattering Z₀ B)⁻¹ =
      (2 * Z₀)⁻¹ • ((B + Z₀ • 1) * (A + B)⁻¹ * (A + Z₀ • 1)) := by
  rw [one_sub_cayley_mul_cayley A B hA hB, matrix_inv_smul_uni (mul_ne_zero two_ne_zero hZ₀)]
  congr 1; apply inv_eq_right_inv; simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (B + Z₀ • 1)⁻¹, nonsing_inv_mul _ hB, Matrix.one_mul,
    ← Matrix.mul_assoc (A + B), mul_nonsing_inv _ hAB, Matrix.one_mul, nonsing_inv_mul _ hA]

/-- Direct algebraic equivalence between `hUniY` and `hUniZ` via the unilateral `Z`-to-`Y`
mappings (`eq:YRI-YIT-uni`, `eq:YRT-uni`). -/
theorem hUniY_eq_hUniZ
    {Z : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ}
    {Z_T : Matrix ιT ιT ℂ} {Z_I : Matrix ιI ιI ℂ} {Z_R : Matrix ιR ιR ℂ}
    (hZ : IsUnilateralBlock Z)
    (hTT : IsUnit (blkTT Z).det) (hII : IsUnit (blkII Z).det) (hRR : IsUnit (blkRR Z).det)
    (hZI : IsUnit Z_I.det) (hZR : IsUnit Z_R.det)
    (hII' : IsUnit (Z_I + blkII Z).det) (hRR' : IsUnit (Z_R + blkRR Z).det) :
    hUniY Z⁻¹ Z_T⁻¹ Z_I⁻¹ Z_R⁻¹ = hUniZ Z Z_T Z_I Z_R := by
  rw [hUniY_def, hUniZ_def, blkRR_inv_of_isUnilateralBlock hZ hTT hII hRR,
    blkII_inv_of_isUnilateralBlock hZ hTT hII hRR, blkRT_inv_of_isUnilateralBlock hZ hTT hII hRR,
    blkRI_inv_of_isUnilateralBlock hZ hTT hII hRR, blkIT_inv_of_isUnilateralBlock hZ hTT hII hRR,
    inv_add_inv_eq hZI hII hII', inv_add_inv_eq hZR hRR hRR', mul_add_inv_mul_comm hRR']
  have hmid : -(blkII Z)⁻¹ + (Z_I + blkII Z)⁻¹ * Z_I * (blkII Z)⁻¹ = -(Z_I + blkII Z)⁻¹ := by
    calc
      -(blkII Z)⁻¹ + (Z_I + blkII Z)⁻¹ * Z_I * (blkII Z)⁻¹
        = (Z_I + blkII Z)⁻¹ * (Z_I - (Z_I + blkII Z)) * (blkII Z)⁻¹ := by
            rw [Matrix.mul_sub, sub_mul, nonsing_inv_mul _ hII', Matrix.one_mul,
              sub_eq_add_neg, add_comm]
      _ = -(Z_I + blkII Z)⁻¹ := by
            rw [sub_add_cancel_left, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc,
              mul_nonsing_inv _ hII, Matrix.mul_one]
  have h1 :
      -((blkRR Z)⁻¹ * blkRI Z * (blkII Z)⁻¹) * (blkII Z * (Z_I + blkII Z)⁻¹ * Z_I) *
          -((blkII Z)⁻¹ * blkIT Z * (blkTT Z)⁻¹) =
        (blkRR Z)⁻¹ * (blkRI Z * ((Z_I + blkII Z)⁻¹ * Z_I * (blkII Z)⁻¹) * blkIT Z) *
          (blkTT Z)⁻¹ := by
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (blkII Z)⁻¹, nonsing_inv_mul _ hII, Matrix.one_mul]
  have h2 :
      -((blkRR Z)⁻¹ * (-blkRT Z + blkRI Z * (blkII Z)⁻¹ * blkIT Z) * (blkTT Z)⁻¹) +
          (blkRR Z)⁻¹ * (blkRI Z * ((Z_I + blkII Z)⁻¹ * Z_I * (blkII Z)⁻¹) * blkIT Z) *
            (blkTT Z)⁻¹ =
        (blkRR Z)⁻¹ * (blkRT Z - blkRI Z * (Z_I + blkII Z)⁻¹ * blkIT Z) * (blkTT Z)⁻¹ := by
    calc
      _ = (blkRR Z)⁻¹ * (-(-blkRT Z + blkRI Z * (blkII Z)⁻¹ * blkIT Z) +
            blkRI Z * ((Z_I + blkII Z)⁻¹ * Z_I * (blkII Z)⁻¹) * blkIT Z) * (blkTT Z)⁻¹ := by
            rw [← Matrix.neg_mul, ← Matrix.mul_neg (blkRR Z)⁻¹,
              ← Matrix.add_mul, ← Matrix.mul_add]
      _ = (blkRR Z)⁻¹ * (blkRT Z + blkRI Z * (-(blkII Z)⁻¹ +
            (Z_I + blkII Z)⁻¹ * Z_I * (blkII Z)⁻¹) * blkIT Z) * (blkTT Z)⁻¹ := by
            rw [neg_add, neg_neg, add_assoc]
            congr 2
            rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul]
      _ = (blkRR Z)⁻¹ * (blkRT Z - blkRI Z * (Z_I + blkII Z)⁻¹ * blkIT Z) * (blkTT Z)⁻¹ := by
            rw [hmid, Matrix.mul_neg, Matrix.neg_mul, ← sub_eq_add_neg]
  rw [h1, h2]; simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (blkRR Z), mul_nonsing_inv _ hRR, Matrix.one_mul]

/-- Direct algebraic equivalence between `hUniS` and `hUniZ` via the unilateral `Z`-to-`S`
mappings (`eq:SRI-uni`–`eq:SRT-uni`). -/
theorem hUniS_eq_hUniZ
    {Z₀ : ℂ} (hZ₀ : Z₀ ≠ 0)
    {Z : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ}
    {Z_T : Matrix ιT ιT ℂ} {Z_I : Matrix ιI ιI ℂ} {Z_R : Matrix ιR ιR ℂ}
    (hZ : IsUnilateralBlock Z) (hTT : IsUnit (blkTT Z).det)
    (hTTZ₀ : IsUnit (blkTT Z + Z₀ • 1).det) (hIIZ₀ : IsUnit (blkII Z + Z₀ • 1).det)
    (hRRZ₀ : IsUnit (blkRR Z + Z₀ • 1).det) (hZIZ₀ : IsUnit (Z_I + Z₀ • 1).det)
    (hZRZ₀ : IsUnit (Z_R + Z₀ • 1).det) (hZII : IsUnit (Z_I + blkII Z).det)
    (hZRR : IsUnit (Z_R + blkRR Z).det) :
    hUniS (impedanceToScattering Z₀ Z) (impedanceToScattering Z₀ Z_T)
      (impedanceToScattering Z₀ Z_I) (impedanceToScattering Z₀ Z_R) =
      hUniZ Z Z_T Z_I Z_R := by
  have hZRR' : IsUnit (blkRR Z + Z_R).det := by rwa [add_comm]
  rw [hUniS_def, hUniZ_def,
    blkTT_impedanceToScattering_of_isUnilateralBlock Z₀ hZ hTTZ₀ hIIZ₀ hRRZ₀,
    blkII_impedanceToScattering_of_isUnilateralBlock Z₀ hZ hTTZ₀ hIIZ₀ hRRZ₀,
    blkRR_impedanceToScattering_of_isUnilateralBlock Z₀ hZ hTTZ₀ hIIZ₀ hRRZ₀,
    blkRT_impedanceToScattering_of_isUnilateralBlock Z₀ hZ hTTZ₀ hIIZ₀ hRRZ₀,
    blkRI_impedanceToScattering_of_isUnilateralBlock Z₀ hZ hTTZ₀ hIIZ₀ hRRZ₀,
    blkIT_impedanceToScattering_of_isUnilateralBlock Z₀ hZ hTTZ₀ hIIZ₀ hRRZ₀]
  have hL : (impedanceToScattering Z₀ Z_R + 1) *
      (1 - impedanceToScattering Z₀ (blkRR Z) * impedanceToScattering Z₀ Z_R)⁻¹ =
      Z₀⁻¹ • (Z_R * (Z_R + blkRR Z)⁻¹ * (blkRR Z + Z₀ • 1)) := by
    rw [add_comm (impedanceToScattering Z₀ Z_R) 1, one_add_impedanceToScattering hZRZ₀,
      inv_one_sub_cayley_mul_cayley hZ₀ hRRZ₀ hZRZ₀ hZRR', smul_mul_assoc, mul_smul_comm,
      smul_smul, show (2 : ℂ) * (2 * Z₀)⁻¹ = Z₀⁻¹ by field_simp [hZ₀]]
    congr 1
    have hcomm : Z_R * (Z_R + Z₀ • (1 : Matrix ιR ιR ℂ)) = (Z_R + Z₀ • 1) * Z_R := by
      simp [mul_add, add_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Z_R, hcomm, ← Matrix.mul_assoc (Z_R + Z₀ • 1)⁻¹,
      ← Matrix.mul_assoc (Z_R + Z₀ • 1)⁻¹, nonsing_inv_mul _ hZRZ₀, Matrix.one_mul,
      add_comm (blkRR Z) Z_R]
  have hTheta : (1 - impedanceToScattering Z₀ Z_I * impedanceToScattering Z₀ (blkII Z))⁻¹ *
      impedanceToScattering Z₀ Z_I =
      (2 * Z₀)⁻¹ • ((blkII Z + Z₀ • 1) -
        (blkII Z + Z₀ • 1) * (Z_I + blkII Z)⁻¹ * (blkII Z + Z₀ • 1)) := by
    rw [inv_one_sub_cayley_mul_cayley hZ₀ hZIZ₀ hIIZ₀ hZII, impedanceToScattering_def,
      smul_mul_assoc]
    congr 1; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Z_I + Z₀ • 1), mul_nonsing_inv _ hZIZ₀, Matrix.one_mul]
    have hsub : Z_I - Z₀ • (1 : Matrix ιI ιI ℂ) = (Z_I + blkII Z) - (blkII Z + Z₀ • 1) := by
      ext a b; simp [Matrix.one_apply]; split_ifs <;> ring
    rw [hsub, mul_sub, nonsing_inv_mul _ hZII, Matrix.mul_sub, Matrix.mul_one]
  have hMid :
      (2 * Z₀) • ((blkRR Z + Z₀ • 1)⁻¹ *
          (blkRT Z - blkRI Z * (blkII Z + Z₀ • 1)⁻¹ * blkIT Z) * (blkTT Z + Z₀ • 1)⁻¹) +
        (2 * Z₀) • ((blkRR Z + Z₀ • 1)⁻¹ * blkRI Z * (blkII Z + Z₀ • 1)⁻¹) *
          ((1 - impedanceToScattering Z₀ Z_I * impedanceToScattering Z₀ (blkII Z))⁻¹ *
            impedanceToScattering Z₀ Z_I) *
          ((2 * Z₀) • ((blkII Z + Z₀ • 1)⁻¹ * blkIT Z * (blkTT Z + Z₀ • 1)⁻¹)) =
      (2 * Z₀) • ((blkRR Z + Z₀ • 1)⁻¹ *
        (blkRT Z - blkRI Z * (Z_I + blkII Z)⁻¹ * blkIT Z) * (blkTT Z + Z₀ • 1)⁻¹) := by
    rw [hTheta]; simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    rw [show 2 * Z₀ * ((2 * Z₀)⁻¹ * (2 * Z₀)) = 2 * Z₀ by field_simp [hZ₀], ← smul_add]
    congr 1
    have hstep : (blkII Z + Z₀ • 1)⁻¹ *
        ((blkII Z + Z₀ • 1) - (blkII Z + Z₀ • 1) * (Z_I + blkII Z)⁻¹ * (blkII Z + Z₀ • 1)) *
        (blkII Z + Z₀ • 1)⁻¹ = (blkII Z + Z₀ • 1)⁻¹ - (Z_I + blkII Z)⁻¹ := by
      rw [mul_sub, sub_mul, nonsing_inv_mul _ hIIZ₀, Matrix.one_mul,
        ← Matrix.mul_assoc (blkII Z + Z₀ • 1)⁻¹, ← Matrix.mul_assoc (blkII Z + Z₀ • 1)⁻¹,
        nonsing_inv_mul _ hIIZ₀, Matrix.one_mul, Matrix.mul_assoc _ (blkII Z + Z₀ • 1),
        mul_nonsing_inv _ hIIZ₀, Matrix.mul_one]
    calc
      _ = (blkRR Z + Z₀ • 1)⁻¹ * (blkRT Z - blkRI Z * (blkII Z + Z₀ • 1)⁻¹ * blkIT Z) *
            (blkTT Z + Z₀ • 1)⁻¹ +
          (blkRR Z + Z₀ • 1)⁻¹ * (blkRI Z * ((blkII Z + Z₀ • 1)⁻¹ *
            ((blkII Z + Z₀ • 1) - (blkII Z + Z₀ • 1) * (Z_I + blkII Z)⁻¹ * (blkII Z + Z₀ • 1)) *
            (blkII Z + Z₀ • 1)⁻¹) * blkIT Z) * (blkTT Z + Z₀ • 1)⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = (blkRR Z + Z₀ • 1)⁻¹ * ((blkRT Z - blkRI Z * (blkII Z + Z₀ • 1)⁻¹ * blkIT Z) +
            blkRI Z * ((blkII Z + Z₀ • 1)⁻¹ - (Z_I + blkII Z)⁻¹) * blkIT Z) *
            (blkTT Z + Z₀ • 1)⁻¹ := by
            rw [hstep, ← Matrix.add_mul, ← Matrix.mul_add]
      _ = _ := by
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc (blkRI Z) (blkII Z + Z₀ • 1)⁻¹,
              Matrix.mul_assoc (blkRI Z) (Z_I + blkII Z)⁻¹, sub_add_sub_cancel]
  have hRinv : (1 + impedanceToScattering Z₀ (blkTT Z))⁻¹ =
      (2 : ℂ)⁻¹ • ((blkTT Z)⁻¹ * (blkTT Z + Z₀ • 1)) := by
    rw [one_add_impedanceToScattering hTTZ₀, matrix_inv_smul_uni two_ne_zero]
    congr 1; apply inv_eq_right_inv; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (blkTT Z), mul_nonsing_inv _ hTT, Matrix.one_mul,
      nonsing_inv_mul _ hTTZ₀]
  have hT_cancel :
      (blkTT Z + Z₀ • 1)⁻¹ * ((blkTT Z)⁻¹ * (blkTT Z + Z₀ • 1)) = (blkTT Z)⁻¹ := by
    have hcommT : blkTT Z * (blkTT Z + Z₀ • 1) = (blkTT Z + Z₀ • 1) * blkTT Z := by
      simp [mul_add, add_mul]
    have hTinv_comm : (blkTT Z)⁻¹ * (blkTT Z + Z₀ • 1) = (blkTT Z + Z₀ • 1) * (blkTT Z)⁻¹ := by
      calc (blkTT Z)⁻¹ * (blkTT Z + Z₀ • 1)
        _ = (blkTT Z)⁻¹ * (blkTT Z + Z₀ • 1) * (blkTT Z * (blkTT Z)⁻¹) := by
            rw [mul_nonsing_inv _ hTT, Matrix.mul_one]
        _ = (blkTT Z)⁻¹ * ((blkTT Z + Z₀ • 1) * blkTT Z) * (blkTT Z)⁻¹ := by
            simp only [Matrix.mul_assoc]
        _ = (blkTT Z)⁻¹ * (blkTT Z * (blkTT Z + Z₀ • 1)) * (blkTT Z)⁻¹ := by rw [← hcommT]
        _ = (blkTT Z + Z₀ • 1) * (blkTT Z)⁻¹ := by
            rw [← Matrix.mul_assoc (blkTT Z)⁻¹ (blkTT Z), nonsing_inv_mul _ hTT, Matrix.one_mul]
    rw [hTinv_comm, ← Matrix.mul_assoc, nonsing_inv_mul _ hTTZ₀, Matrix.one_mul]
  calc
    (impedanceToScattering Z₀ Z_R + 1) *
          (1 - impedanceToScattering Z₀ (blkRR Z) * impedanceToScattering Z₀ Z_R)⁻¹ *
        ((2 * Z₀) • ((blkRR Z + Z₀ • 1)⁻¹ *
            (blkRT Z - blkRI Z * (blkII Z + Z₀ • 1)⁻¹ * blkIT Z) * (blkTT Z + Z₀ • 1)⁻¹) +
          (2 * Z₀) • ((blkRR Z + Z₀ • 1)⁻¹ * blkRI Z * (blkII Z + Z₀ • 1)⁻¹) *
            (1 - impedanceToScattering Z₀ Z_I * impedanceToScattering Z₀ (blkII Z))⁻¹ *
            impedanceToScattering Z₀ Z_I *
            (2 * Z₀) • ((blkII Z + Z₀ • 1)⁻¹ * blkIT Z * (blkTT Z + Z₀ • 1)⁻¹)) *
        (1 + impedanceToScattering Z₀ (blkTT Z))⁻¹
      = Z₀⁻¹ • (Z_R * (Z_R + blkRR Z)⁻¹ * (blkRR Z + Z₀ • 1)) *
          ((2 * Z₀) • ((blkRR Z + Z₀ • 1)⁻¹ *
            (blkRT Z - blkRI Z * (Z_I + blkII Z)⁻¹ * blkIT Z) * (blkTT Z + Z₀ • 1)⁻¹)) *
          ((2 : ℂ)⁻¹ • ((blkTT Z)⁻¹ * (blkTT Z + Z₀ • 1))) := by
          rw [hL, hRinv]; congr 2; simpa only [Matrix.mul_assoc] using hMid
    _ = Z_R * (Z_R + blkRR Z)⁻¹ * (blkRT Z - blkRI Z * (Z_I + blkII Z)⁻¹ * blkIT Z) *
          (blkTT Z)⁻¹ := by
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
          rw [show (2 : ℂ)⁻¹ * (2 * Z₀ * Z₀⁻¹) = 1 by field_simp [hZ₀], one_smul]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (blkRR Z + Z₀ • 1), mul_nonsing_inv _ hRRZ₀, Matrix.one_mul,
            hT_cancel]

/-- Direct algebraic equivalence between `hUniS` and `hUniY` by transitivity through
`hUniZ`. -/
theorem hUniS_eq_hUniY
    {Z₀ : ℂ} (hZ₀ : Z₀ ≠ 0)
    {Z : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ}
    {Z_T : Matrix ιT ιT ℂ} {Z_I : Matrix ιI ιI ℂ} {Z_R : Matrix ιR ιR ℂ}
    (hZ : IsUnilateralBlock Z)
    (hTT : IsUnit (blkTT Z).det) (hII : IsUnit (blkII Z).det) (hRR : IsUnit (blkRR Z).det)
    (hZI : IsUnit Z_I.det) (hZR : IsUnit Z_R.det)
    (hTTZ₀ : IsUnit (blkTT Z + Z₀ • 1).det) (hIIZ₀ : IsUnit (blkII Z + Z₀ • 1).det)
    (hRRZ₀ : IsUnit (blkRR Z + Z₀ • 1).det) (hZIZ₀ : IsUnit (Z_I + Z₀ • 1).det)
    (hZRZ₀ : IsUnit (Z_R + Z₀ • 1).det) (hZII : IsUnit (Z_I + blkII Z).det)
    (hZRR : IsUnit (Z_R + blkRR Z).det) :
    hUniS (impedanceToScattering Z₀ Z) (impedanceToScattering Z₀ Z_T)
      (impedanceToScattering Z₀ Z_I) (impedanceToScattering Z₀ Z_R) =
      hUniY Z⁻¹ Z_T⁻¹ Z_I⁻¹ Z_R⁻¹ :=
  (hUniS_eq_hUniZ hZ₀ hZ hTT hTTZ₀ hIIZ₀ hRRZ₀ hZIZ₀ hZRZ₀ hZII hZRR).trans
    (hUniY_eq_hUniZ hZ hTT hII hRR hZI hZR hZII hZRR).symm

/-- Joint non-vacuity and non-triviality witness for the unilateral `Z`-, `Y`-, and `S`-parameter
models (`hUniZ ≠ 0`) on `Fin 1, Fin 1, Fin 1` (`Z₀ = 1`) with non-zero feedforward couplings. -/
theorem unilateralModel_nonvacuity_witness :
    ∃ (Z : Matrix (PortIdx (Fin 1) (Fin 1) (Fin 1)) (PortIdx (Fin 1) (Fin 1) (Fin 1)) ℂ)
      (Z_T Z_I Z_R : Matrix (Fin 1) (Fin 1) ℂ) (v i a b : PortIdx (Fin 1) (Fin 1) (Fin 1) → ℂ),
      IsUnilateralBlock Z ∧
      IsUnit (blkTT Z).det ∧ IsUnit (blkII Z).det ∧ IsUnit (blkRR Z).det ∧
      IsUnit Z_T.det ∧ IsUnit Z_I.det ∧ IsUnit Z_R.det ∧
      IsUnit (Z_T + blkTT Z).det ∧ IsUnit (Z_I + blkII Z).det ∧ IsUnit (Z_R + blkRR Z).det ∧
      IsUnit (blkTT Z + (1 : ℂ) • 1).det ∧ IsUnit (blkII Z + (1 : ℂ) • 1).det ∧
      IsUnit (blkRR Z + (1 : ℂ) • 1).det ∧
      IsUnit (Z_I + (1 : ℂ) • 1).det ∧ IsUnit (Z_R + (1 : ℂ) • 1).det ∧
      hGenZ Z Z_T Z_I Z_R = hUniZ Z Z_T Z_I Z_R ∧
      hGenY Z⁻¹ Z_T⁻¹ Z_I⁻¹ Z_R⁻¹ = hUniY Z⁻¹ Z_T⁻¹ Z_I⁻¹ Z_R⁻¹ ∧
      hGenS (impedanceToScattering 1 Z) (impedanceToScattering 1 Z_T)
        (impedanceToScattering 1 Z_I) (impedanceToScattering 1 Z_R) =
        hUniS (impedanceToScattering 1 Z) (impedanceToScattering 1 Z_T)
          (impedanceToScattering 1 Z_I) (impedanceToScattering 1 Z_R) ∧
      hUniY Z⁻¹ Z_T⁻¹ Z_I⁻¹ Z_R⁻¹ = hUniZ Z Z_T Z_I Z_R ∧
      hUniS (impedanceToScattering 1 Z) (impedanceToScattering 1 Z_T)
        (impedanceToScattering 1 Z_I) (impedanceToScattering 1 Z_R) = hUniZ Z Z_T Z_I Z_R ∧
      hUniZ Z Z_T Z_I Z_R ≠ 0 ∧
      SatisfiesImpedanceModel Z Z_T Z_I Z_R (fun _ ↦ 1) v i ∧
      SatisfiesAdmittanceModel Z⁻¹ Z_T⁻¹ Z_I⁻¹ Z_R⁻¹ (Z_T⁻¹ *ᵥ fun _ ↦ 1) v i ∧
      SatisfiesScatteringModel (impedanceToScattering 1 Z) (impedanceToScattering 1 Z_T)
        (impedanceToScattering 1 Z_I) (impedanceToScattering 1 Z_R)
        (((2 : ℂ)⁻¹ • ((1 : Matrix (Fin 1) (Fin 1) ℂ) - impedanceToScattering 1 Z_T)) *ᵥ
          fun _ ↦ 1) a b := by
  let m : ℂ → Matrix (Fin 1) (Fin 1) ℂ := fun c ↦ Matrix.of fun _ _ ↦ c
  have hm_add (x y : ℂ) : m x + m y = m (x + y) := rfl
  have hm_sub (x y : ℂ) : m x - m y = m (x - y) := rfl
  have hm_mul (x y : ℂ) : m x * m y = m (x * y) := by ext; simp [m, Matrix.mul_apply]
  have hm_one : (1 : Matrix (Fin 1) (Fin 1) ℂ) = m 1 := by
    ext j k; simp [m, Matrix.one_apply, Subsingleton.elim j k]
  have hm_u {c : ℂ} (hc : c ≠ 0) : IsUnit (m c).det := by
    rw [det_fin_one]; exact isUnit_iff_ne_zero.mpr hc
  have hm_u1 {c : ℂ} (hc : c + 1 ≠ 0) : IsUnit (m c + (1 : ℂ) • 1).det := by
    rw [one_smul, hm_one, hm_add]; exact hm_u hc
  have hm_inv {c : ℂ} (hc : c ≠ 0) : (m c)⁻¹ = m c⁻¹ :=
    inv_eq_right_inv (by rw [hm_mul, mul_inv_cancel₀ hc, hm_one])
  have hre_ne {z : ℂ} (hz : z.re ≠ 0) : z ≠ 0 := fun h ↦ hz (by rw [h, Complex.zero_re])
  have hm_cay {x y : ℂ} (hx : IsUnit (m x + (1 : ℂ) • 1).det)
      (hy : IsUnit (m y + (1 : ℂ) • 1).det) (hxy : IsUnit (m x + m y).det) :
      IsUnit (1 - impedanceToScattering 1 (m x) * impedanceToScattering 1 (m y)).det := by
    rw [one_sub_cayley_mul_cayley (m x) (m y) hx hy, det_smul, det_mul, det_mul,
      det_nonsing_inv, det_nonsing_inv]
    exact ((isUnit_iff_ne_zero.mpr (by norm_num)).pow _).mul
      ((hx.ringInverse.mul hxy).mul hy.ringInverse)
  let Z := block3Mat (m 2) 0 0 (m 1) (m 3) 0 (m 1) (m 2) (m 4)
  let Z_T := m 2; let Z_I := m Complex.I; let Z_R := m 3
  have hZ : IsUnilateralBlock Z := isUnilateralBlock_block3Mat ..
  have hTT_eq : blkTT Z = m 2 := blkTT_block3Mat ..
  have hII_eq : blkII Z = m 3 := blkII_block3Mat ..
  have hRR_eq : blkRR Z = m 4 := blkRR_block3Mat ..
  have hTT : IsUnit (blkTT Z).det := by rw [hTT_eq]; exact hm_u (by norm_num)
  have hII : IsUnit (blkII Z).det := by rw [hII_eq]; exact hm_u (by norm_num)
  have hRR : IsUnit (blkRR Z).det := by rw [hRR_eq]; exact hm_u (by norm_num)
  have hZT := hm_u (by norm_num : (2 : ℂ) ≠ 0)
  have hZI := hm_u Complex.I_ne_zero
  have hZR := hm_u (by norm_num : (3 : ℂ) ≠ 0)
  have hZT' : IsUnit (Z_T + blkTT Z).det := by rw [hTT_eq, hm_add]; exact hm_u (by norm_num)
  have hZI' : IsUnit (Z_I + blkII Z).det := by
    rw [hII_eq, hm_add]; exact hm_u (hre_ne (by norm_num))
  have hZR' : IsUnit (Z_R + blkRR Z).det := by rw [hRR_eq, hm_add]; exact hm_u (by norm_num)
  have hTTZ₀ : IsUnit (blkTT Z + (1 : ℂ) • 1).det := by rw [hTT_eq]; exact hm_u1 (by norm_num)
  have hIIZ₀ : IsUnit (blkII Z + (1 : ℂ) • 1).det := by rw [hII_eq]; exact hm_u1 (by norm_num)
  have hRRZ₀ : IsUnit (blkRR Z + (1 : ℂ) • 1).det := by rw [hRR_eq]; exact hm_u1 (by norm_num)
  have hZTZ₀ := hm_u1 (by norm_num : (2 : ℂ) + 1 ≠ 0)
  have hZIZ₀ := hm_u1 (hre_ne (by norm_num : (Complex.I + 1).re ≠ 0))
  have hZRZ₀ := hm_u1 (by norm_num : (3 : ℂ) + 1 ≠ 0)
  have hZdet := isUnit_det_of_isUnilateralBlock hZ hTT hII hRR
  have hZZ₀ := isUnit_det_add_smul_of_isUnilateralBlock 1 hZ hTTZ₀ hIIZ₀ hRRZ₀
  have hZinv := isUnilateralBlock_inv hZ hTT hII hRR
  have hTTinv : IsUnit (blkTT Z⁻¹).det := by
    rw [blkTT_inv_of_isUnilateralBlock hZ hTT hII hRR, det_nonsing_inv]; exact hTT.ringInverse
  have hIIinv : IsUnit (blkII Z⁻¹).det := by
    rw [blkII_inv_of_isUnilateralBlock hZ hTT hII hRR, det_nonsing_inv]; exact hII.ringInverse
  have hRRinv : IsUnit (blkRR Z⁻¹).det := by
    rw [blkRR_inv_of_isUnilateralBlock hZ hTT hII hRR, det_nonsing_inv]; exact hRR.ringInverse
  have hZTinv : IsUnit Z_T⁻¹.det := by rw [det_nonsing_inv]; exact hZT.ringInverse
  have hZRinv : IsUnit Z_R⁻¹.det := by rw [det_nonsing_inv]; exact hZR.ringInverse
  have hZTinv' : IsUnit (Z_T⁻¹ + blkTT Z⁻¹).det := by
    rw [blkTT_inv_of_isUnilateralBlock hZ hTT hII hRR, hTT_eq, hm_inv (by norm_num), hm_add]
    exact hm_u (by norm_num)
  have hZIinv' : IsUnit (Z_I⁻¹ + blkII Z⁻¹).det := by
    rw [blkII_inv_of_isUnilateralBlock hZ hTT hII hRR, hII_eq, hm_inv Complex.I_ne_zero,
      hm_inv (by norm_num), hm_add]
    exact hm_u (hre_ne (by norm_num))
  have hZRinv' : IsUnit (Z_R⁻¹ + blkRR Z⁻¹).det := by
    rw [blkRR_inv_of_isUnilateralBlock hZ hTT hII hRR, hRR_eq, hm_inv (by norm_num),
      hm_inv (by norm_num), hm_add]
    exact hm_u (by norm_num)
  have hS := isUnilateralBlock_impedanceToScattering 1 hZ hTTZ₀ hIIZ₀ hRRZ₀
  have h1S : IsUnit (1 + blkTT (impedanceToScattering 1 Z)).det := by
    rw [blkTT_impedanceToScattering_of_isUnilateralBlock 1 hZ hTTZ₀ hIIZ₀ hRRZ₀,
      one_add_impedanceToScattering hTTZ₀, det_smul, det_mul, det_nonsing_inv]
    exact ((isUnit_iff_ne_zero.mpr two_ne_zero).pow _).mul (hTTZ₀.ringInverse.mul hTT)
  have hT_S : IsUnit (1 - impedanceToScattering 1 Z_T *
      blkTT (impedanceToScattering 1 Z)).det := by
    rw [blkTT_impedanceToScattering_of_isUnilateralBlock 1 hZ hTTZ₀ hIIZ₀ hRRZ₀, hTT_eq]
    exact hm_cay hZTZ₀ (by rw [← hTT_eq]; exact hTTZ₀)
      (by have := hZT'; rw [hTT_eq] at this; exact this)
  have hI_S : IsUnit (1 - impedanceToScattering 1 Z_I *
      blkII (impedanceToScattering 1 Z)).det := by
    rw [blkII_impedanceToScattering_of_isUnilateralBlock 1 hZ hTTZ₀ hIIZ₀ hRRZ₀, hII_eq]
    exact hm_cay hZIZ₀ (by rw [← hII_eq]; exact hIIZ₀) (by rw [← hII_eq]; exact hZI')
  have hR_S : IsUnit (1 - impedanceToScattering 1 Z_R *
      blkRR (impedanceToScattering 1 Z)).det := by
    rw [blkRR_impedanceToScattering_of_isUnilateralBlock 1 hZ hTTZ₀ hIIZ₀ hRRZ₀, hRR_eq]
    exact hm_cay hZRZ₀ (by rw [← hRR_eq]; exact hRRZ₀) (by rw [← hRR_eq]; exact hZR')
  have hUniZ_ne : hUniZ Z Z_T Z_I Z_R ≠ 0 := by
    rw [hUniZ_def, hRR_eq, hII_eq, hTT_eq]; dsimp only [Z, Z_T, Z_I, Z_R]
    rw [blkRT_block3Mat, blkRI_block3Mat, blkIT_block3Mat, hm_add, hm_add,
      show (3 : ℂ) + 4 = 7 by norm_num, hm_inv (by norm_num : (7 : ℂ) ≠ 0),
      hm_inv (hre_ne (by norm_num)), hm_inv (by norm_num : (2 : ℂ) ≠ 0)]
    simp only [hm_mul, hm_sub]
    intro h
    have h0 := congr_fun (congr_fun h 0) 0
    simp only [m, Matrix.of_apply, Matrix.zero_apply] at h0
    have hne : (1 - 2 * (Complex.I + 3)⁻¹ * 1) ≠ 0 := by
      intro hc
      have h2 := congr_arg (· * (Complex.I + 3)) (sub_eq_zero.mp hc).symm
      rw [mul_one, mul_assoc, inv_mul_cancel₀ (hre_ne (by norm_num)), mul_one, one_mul] at h2
      exact absurd (congr_arg Complex.im h2) (by norm_num)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (inv_ne_zero (by norm_num))) hne)
      (inv_ne_zero (by norm_num)) h0
  have hdetZ := (unilateral_add_diag_inv hZ hTT hII hRR hZT' hZI' hZR').1
  let v := zTilde Z Z_T Z_I Z_R *ᵥ vec3 (fun _ ↦ 1) 0 0
  let i := Z⁻¹ *ᵥ v; let a := incidentWaveOfVI 1 v i; let b := reflectedWaveOfVI 1 v i
  have hZsat : SatisfiesImpedanceModel Z Z_T Z_I Z_R (fun _ ↦ 1) v i :=
    (satisfiesImpedanceModel_iff_universal hZdet Z_T Z_I Z_R (fun _ ↦ 1) v i).mpr
      ((satisfiesUniversalFramework_iff_inv _ _ _ _ _ _ _ (by simpa [← blockDiag3_neg] using
        hdetZ)).mpr ⟨by simp [v, aTilde_def, ← blockDiag3_neg, zTilde_def], rfl⟩)
  exact ⟨Z, Z_T, Z_I, Z_R, v, i, a, b, hZ, hTT, hII, hRR, hZT, hZI, hZR, hZT', hZI', hZR',
    hTTZ₀, hIIZ₀, hRRZ₀, hZIZ₀, hZRZ₀,
    hGenZ_eq_hUniZ hZ hTT hII hRR hZT' hZI' hZR',
    hGenY_eq_hUniY hZinv hZTinv hZRinv hTTinv hIIinv hRRinv hZTinv' hZIinv' hZRinv',
    hGenS_eq_hUniS hS hT_S hI_S hR_S h1S,
    hUniY_eq_hUniZ hZ hTT hII hRR hZI hZR hZI' hZR',
    hUniS_eq_hUniZ one_ne_zero hZ hTT hTTZ₀ hIIZ₀ hRRZ₀ hZIZ₀ hZRZ₀ hZI' hZR',
    hUniZ_ne, hZsat,
    (impedance_iff_admittance_model hZdet hZT hZI hZR (fun _ ↦ 1) v i).mp hZsat,
    (impedance_iff_scattering_model one_ne_zero hZZ₀ hZTZ₀ hZIZ₀ hZRZ₀ _ a b).mp
      (by rwa [voltageOfWaves_wavesOfVI, currentOfWaves_wavesOfVI one_ne_zero])⟩

end UnilateralEquivalences

end Papers.arxiv_2311_10561
