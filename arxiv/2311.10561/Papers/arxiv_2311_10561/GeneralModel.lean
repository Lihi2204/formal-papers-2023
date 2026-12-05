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

/-!
# General RIS-Aided Communication Models and Equivalences

Formalizes Section III (`sec:model-general`) of *A Universal Framework for Multiport Network
Analysis of Reconfigurable Intelligent Surfaces* (`arXiv:2311.10561v2`), all proved under standard
Lean axioms.

## Main declarations

- `SatisfiesUniversalFramework`, `aTilde`: universal 3-block linear system (`eq:sys-gen1`,
  `eq:sys-gen2`, `eq:sol-gen`, `eq:sol-univ`) and Table I (`tab:universal-mapping`) equivalences.
- `zTilde`, `hGenZ`, `yTilde`, `hGenY`, `sTilde`, `hGenS`: general `Z`-, `Y`-, and `S`-parameter
  channel models (`eq:Hgen-z`, `eq:Hgen-y`, `eq:Hgen-s`).
- `sourceCurrent_eq`, `sourceWave_eq`, `wave_b_eq_inv_scattering_inv_add_one_mulVec`,
  `hGenY_eq_hGenZ`, `hGenZ_inv_eq_hGenY`, `hGenS_eq_hGenZ`, `hGenZ_scatteringToImpedance_eq_hGenS`,
  `hGenS_eq_hGenY`: exact equivalence of the three general models (`eq:is`, `eq:bs`,
  `eq:proof-gen1`, `eq:proof-gen2`, Propositions 1 & 2), plus `generalModel_nonvacuity_witness`.

## Source correspondence

- `main.tex`, Section III (`sec:model-general`, lines 328–658), Table I (`tab:universal-mapping`),
  equations `eq:sys-gen1`–`eq:proof-gen2` (`eq:is` at line 604, `eq:bs` at line 609), and
  Propositions 1 & 2 (lines 613–657).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_10561

open Matrix

/-! ### Block-Extraction and Linear-System Helpers -/

section BlockHelpers

variable {ιT ιI ιR κT κI κR α : Type*}

@[simp] theorem blkTT_add [Add α] (M N : Matrix (PortIdx ιT ιI ιR) (PortIdx κT κI κR) α) :
    blkTT (M + N) = blkTT M + blkTT N := by ext i j; simp
@[simp] theorem blkRT_add [Add α] (M N : Matrix (PortIdx ιT ιI ιR) (PortIdx κT κI κR) α) :
    blkRT (M + N) = blkRT M + blkRT N := by ext i j; simp
@[simp] theorem blkTT_sub [Sub α] (M N : Matrix (PortIdx ιT ιI ιR) (PortIdx κT κI κR) α) :
    blkTT (M - N) = blkTT M - blkTT N := by ext i j; simp
@[simp] theorem blkRT_sub [Sub α] (M N : Matrix (PortIdx ιT ιI ιR) (PortIdx κT κI κR) α) :
    blkRT (M - N) = blkRT M - blkRT N := by ext i j; simp

@[simp] theorem blkTT_smul {β : Type*} [SMul α β] (c : α)
    (M : Matrix (PortIdx ιT ιI ιR) (PortIdx κT κI κR) β) :
    blkTT (c • M) = c • blkTT M := by ext i j; simp
@[simp] theorem blkRT_smul {β : Type*} [SMul α β] (c : α)
    (M : Matrix (PortIdx ιT ιI ιR) (PortIdx κT κI κR) β) :
    blkRT (c • M) = c • blkRT M := by ext i j; simp

@[simp] theorem blkTT_one [Zero α] [One α] [DecidableEq ιT] [DecidableEq ιI] [DecidableEq ιR] :
    blkTT (1 : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) α) = 1 := by
  rw [← blockDiag3_one, blkTT_blockDiag3]
@[simp] theorem blkRT_one [Zero α] [One α] [DecidableEq ιT] [DecidableEq ιI] [DecidableEq ιR] :
    blkRT (1 : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) α) = 0 := by
  rw [← blockDiag3_one, blkRT_blockDiag3]

theorem blkTT_blockDiag3_mul [Fintype ιT] [Fintype ιI] [Fintype ιR] [NonUnitalNonAssocSemiring α]
    (D₁ : Matrix ιT ιT α) (D₂ : Matrix ιI ιI α) (D₃ : Matrix ιR ιR α)
    (M : Matrix (PortIdx ιT ιI ιR) (PortIdx κT κI κR) α) :
    blkTT (blockDiag3 D₁ D₂ D₃ * M) = D₁ * blkTT M := by
  conv_lhs => rw [blockDiag3_def, ← block3Mat_decomp M, block3Mat_mul]
  simp only [blkTT_block3Mat, Matrix.zero_mul, add_zero]
theorem blkRT_blockDiag3_mul [Fintype ιT] [Fintype ιI] [Fintype ιR] [NonUnitalNonAssocSemiring α]
    (D₁ : Matrix ιT ιT α) (D₂ : Matrix ιI ιI α) (D₃ : Matrix ιR ιR α)
    (M : Matrix (PortIdx ιT ιI ιR) (PortIdx κT κI κR) α) :
    blkRT (blockDiag3 D₁ D₂ D₃ * M) = D₃ * blkRT M := by
  conv_lhs => rw [blockDiag3_def, ← block3Mat_decomp M, block3Mat_mul]
  simp only [blkRT_block3Mat, Matrix.zero_mul, zero_add]

theorem blkTT_mul_blockDiag3 [Fintype κT] [Fintype κI] [Fintype κR] [NonUnitalNonAssocSemiring α]
    (M : Matrix (PortIdx ιT ιI ιR) (PortIdx κT κI κR) α)
    (D₁ : Matrix κT κT α) (D₂ : Matrix κI κI α) (D₃ : Matrix κR κR α) :
    blkTT (M * blockDiag3 D₁ D₂ D₃) = blkTT M * D₁ := by
  conv_lhs => rw [blockDiag3_def, ← block3Mat_decomp M, block3Mat_mul]
  simp only [blkTT_block3Mat, Matrix.mul_zero, add_zero]
theorem blkRT_mul_blockDiag3 [Fintype κT] [Fintype κI] [Fintype κR] [NonUnitalNonAssocSemiring α]
    (M : Matrix (PortIdx ιT ιI ιR) (PortIdx κT κI κR) α)
    (D₁ : Matrix κT κT α) (D₂ : Matrix κI κI α) (D₃ : Matrix κR κR α) :
    blkRT (M * blockDiag3 D₁ D₂ D₃) = blkRT M * D₁ := by
  conv_lhs => rw [blockDiag3_def, ← block3Mat_decomp M, block3Mat_mul]
  simp only [blkRT_block3Mat, Matrix.mul_zero, add_zero]

end BlockHelpers

private theorem mulVec_eq_iff_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : IsUnit M.det) (x y : ι → ℂ) : M *ᵥ x = y ↔ x = M⁻¹ *ᵥ y :=
  ⟨fun h ↦ by rw [← h, mulVec_mulVec, nonsing_inv_mul _ hM, one_mulVec],
   fun h ↦ by rw [h, mulVec_mulVec, mul_nonsing_inv _ hM, one_mulVec]⟩

private theorem blockDiag3_mulVec_first {ιT ιI ιR : Type*} [Fintype ιT] [Fintype ιI] [Fintype ιR]
    (D₁ : Matrix ιT ιT ℂ) (D₂ : Matrix ιI ιI ℂ) (D₃ : Matrix ιR ιR ℂ) (c₁ : ιT → ℂ) :
    blockDiag3 D₁ D₂ D₃ *ᵥ vec3 c₁ 0 0 = vec3 (D₁ *ᵥ c₁) 0 0 := by
  rw [blockDiag3_mulVec, vecT_vec3, vecI_vec3, vecR_vec3, mulVec_zero, mulVec_zero]

private theorem linear_system_iff_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (c x y : ι → ℂ) (h : IsUnit (1 - B * A).det) :
    (y = A *ᵥ x ∧ x = c + B *ᵥ y) ↔ (x = (1 - B * A)⁻¹ *ᵥ c ∧ y = A *ᵥ x) := by
  have hmul : (1 - B * A) *ᵥ x = x - B *ᵥ (A *ᵥ x) := by rw [sub_mulVec, one_mulVec, mulVec_mulVec]
  refine ⟨fun ⟨hy, hx⟩ ↦ ⟨(mulVec_eq_iff_inv h x c).mp (by rw [hmul, ← hy, hx]; abel), hy⟩,
    fun ⟨hx, hy⟩ ↦ ⟨hy, ?_⟩⟩
  have hc := (mulVec_eq_iff_inv h x c).mpr hx; rw [hmul, ← hy] at hc; rw [← hc]; abel

private theorem matrix_inv_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c : ℂ} (hc : c ≠ 0) (A : Matrix ι ι ℂ) : (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  by_cases hA : IsUnit A.det
  · exact inv_eq_right_inv (by rw [smul_mul_assoc, mul_smul_comm, smul_smul,
      mul_inv_cancel₀ hc, one_smul, mul_nonsing_inv _ hA])
  · have hcA : ¬IsUnit (c • A).det := by rw [det_smul, IsUnit.mul_iff, not_and]; exact fun _ ↦ hA
    rw [nonsing_inv_apply_not_isUnit _ hcA, nonsing_inv_apply_not_isUnit _ hA, smul_zero]

private theorem isUnit_det_smul_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c : ℂ} (hc : c ≠ 0) {A : Matrix ι ι ℂ} (hA : IsUnit A.det) : IsUnit (c • A).det := by
  rw [det_smul]; exact IsUnit.mul ((isUnit_iff_ne_zero.mpr hc).pow _) hA

private theorem one_sub_blockDiag3_eq {ιT ιI ιR α : Type*} [Ring α] [DecidableEq ιT]
    [DecidableEq ιI] [DecidableEq ιR] (A : Matrix ιT ιT α) (B : Matrix ιI ιI α)
    (C : Matrix ιR ιR α) : 1 - blockDiag3 A B C = blockDiag3 (1 - A) (1 - B) (1 - C) := by
  rw [← blockDiag3_one, blockDiag3_sub]

/-! ### Universal Framework (Section III-A) -/

section UniversalFramework

variable {ιT ιI ιR : Type*} [Fintype ιT] [Fintype ιI] [Fintype ιR]

section
variable (A : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ) (c₁ : ιT → ℂ)
  (A₁ : Matrix ιT ιT ℂ) (A₂ : Matrix ιI ιI ℂ) (A₃ : Matrix ιR ιR ℂ)
  (x y : PortIdx ιT ιI ιR → ℂ)

/-- Universal 3-block linear system (`eq:sys-gen1`). -/
def SatisfiesUniversalFramework : Prop :=
  y = A *ᵥ x ∧ vecT x = c₁ + A₁ *ᵥ vecT y ∧ vecI x = A₂ *ᵥ vecI y ∧ vecR x = A₃ *ᵥ vecR y

theorem satisfiesUniversalFramework_def : SatisfiesUniversalFramework A c₁ A₁ A₂ A₃ x y ↔
    y = A *ᵥ x ∧ vecT x = c₁ + A₁ *ᵥ vecT y ∧
    vecI x = A₂ *ᵥ vecI y ∧ vecR x = A₃ *ᵥ vecR y := by rfl

/-- Compact block-matrix form of the universal system (`eq:sys-gen2`). -/
theorem satisfiesUniversalFramework_iff_compact : SatisfiesUniversalFramework A c₁ A₁ A₂ A₃ x y ↔
    y = A *ᵥ x ∧ x = vec3 c₁ 0 0 + blockDiag3 A₁ A₂ A₃ *ᵥ y := by
  rw [satisfiesUniversalFramework_def]
  refine ⟨fun ⟨hy, hT, hI, hR⟩ ↦ ⟨hy, vec3_ext (by simpa [blockDiag3_mulVec] using hT)
    (by simpa [blockDiag3_mulVec] using hI) (by simpa [blockDiag3_mulVec] using hR)⟩,
    fun ⟨hy, hx⟩ ↦ ⟨hy, ?_, ?_, ?_⟩⟩
  · simpa [blockDiag3_mulVec] using congr_arg vecT hx
  · simpa [blockDiag3_mulVec] using congr_arg vecI hx
  · simpa [blockDiag3_mulVec] using congr_arg vecR hx

variable [DecidableEq ιT] [DecidableEq ιI] [DecidableEq ιR]

/-- Universal resolvent matrix `aTilde = (1 - blockDiag3 A₁ A₂ A₃ * A)⁻¹` (`eq:sol-gen`). -/
def aTilde (A : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ)
    (A₁ : Matrix ιT ιT ℂ) (A₂ : Matrix ιI ιI ℂ) (A₃ : Matrix ιR ιR ℂ) :
    Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ := (1 - blockDiag3 A₁ A₂ A₃ * A)⁻¹
theorem aTilde_def (A : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ)
    (A₁ : Matrix ιT ιT ℂ) (A₂ : Matrix ιI ιI ℂ) (A₃ : Matrix ιR ιR ℂ) :
    aTilde A A₁ A₂ A₃ = (1 - blockDiag3 A₁ A₂ A₃ * A)⁻¹ := by rfl

/-- Explicit solution of the universal system (`eq:sol-gen`). -/
theorem satisfiesUniversalFramework_iff_inv (hdet : IsUnit (1 - blockDiag3 A₁ A₂ A₃ * A).det) :
    SatisfiesUniversalFramework A c₁ A₁ A₂ A₃ x y ↔
      x = aTilde A A₁ A₂ A₃ *ᵥ vec3 c₁ 0 0 ∧ y = A *ᵥ x := by
  rw [satisfiesUniversalFramework_iff_compact, aTilde_def]
  exact linear_system_iff_inv A (blockDiag3 A₁ A₂ A₃) (vec3 c₁ 0 0) x y hdet
end

section
variable [DecidableEq ιT] [DecidableEq ιI] [DecidableEq ιR]
  {A : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ} {c₁ : ιT → ℂ}
  {A₁ : Matrix ιT ιT ℂ} {A₂ : Matrix ιI ιI ℂ} {A₃ : Matrix ιR ιR ℂ}
  {x y : PortIdx ιT ιI ιR → ℂ}

/-- Block-vector solution of the universal system (`eq:sol-univ`). -/
theorem satisfiesUniversalFramework_blocks (hdet : IsUnit (1 - blockDiag3 A₁ A₂ A₃ * A).det)
    (hsat : SatisfiesUniversalFramework A c₁ A₁ A₂ A₃ x y) :
    vecT x = blkTT (aTilde A A₁ A₂ A₃) *ᵥ c₁ ∧
    vecI x = blkIT (aTilde A A₁ A₂ A₃) *ᵥ c₁ ∧
    vecR x = blkRT (aTilde A A₁ A₂ A₃) *ᵥ c₁ := by
  obtain ⟨hx, _⟩ := (satisfiesUniversalFramework_iff_inv A c₁ A₁ A₂ A₃ x y hdet).mp hsat
  rw [hx, block3Mat_mul_vec3_first]; exact ⟨vecT_vec3 _ _ _, vecI_vec3 _ _ _, vecR_vec3 _ _ _⟩

/-- Universal input-output block relation between `vecT x` and `vecR x`. -/
theorem satisfiesUniversalFramework_channel_eq (hdet : IsUnit (1 - blockDiag3 A₁ A₂ A₃ * A).det)
    (hTT : IsUnit (blkTT (aTilde A A₁ A₂ A₃)).det)
    (hsat : SatisfiesUniversalFramework A c₁ A₁ A₂ A₃ x y) :
    vecR x = (blkRT (aTilde A A₁ A₂ A₃) * (blkTT (aTilde A A₁ A₂ A₃))⁻¹) *ᵥ vecT x := by
  obtain ⟨hxT, _, hxR⟩ := satisfiesUniversalFramework_blocks hdet hsat
  rw [hxR, (mulVec_eq_iff_inv hTT c₁ _).mp hxT.symm, mulVec_mulVec]
end

end UniversalFramework

section TableIMappings

variable {ιT ιI ιR : Type*} [Fintype ιT] [Fintype ιI] [Fintype ιR]

private theorem universal_inv_iff [DecidableEq ιT] [DecidableEq ιI] [DecidableEq ιR]
    {M : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ} (hM : IsUnit M.det)
    (D₁ : Matrix ιT ιT ℂ) (D₂ : Matrix ιI ιI ℂ) (D₃ : Matrix ιR ιR ℂ)
    (c₁ : ιT → ℂ) (x y : PortIdx ιT ιI ιR → ℂ) :
    (x = M *ᵥ y ∧ vecT x = c₁ - D₁ *ᵥ vecT y ∧
      vecI x = -(D₂ *ᵥ vecI y) ∧ vecR x = -(D₃ *ᵥ vecR y)) ↔
      SatisfiesUniversalFramework M⁻¹ c₁ (-D₁) (-D₂) (-D₃) x y := by
  rw [satisfiesUniversalFramework_def]; simp only [neg_mulVec, ← sub_eq_add_neg]
  exact and_congr_left fun _ ↦
    ⟨fun h ↦ (mulVec_eq_iff_inv hM y x).mp h.symm, fun h ↦ ((mulVec_eq_iff_inv hM y x).mpr h).symm⟩

/-- Impedance equations in universal form (`tab:universal-mapping`). -/
theorem satisfiesImpedanceModel_iff_universal [DecidableEq ιT] [DecidableEq ιI] [DecidableEq ιR]
    {Z : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ} (hZ : IsUnit Z.det)
    (Z_T : Matrix ιT ιT ℂ) (Z_I : Matrix ιI ιI ℂ) (Z_R : Matrix ιR ιR ℂ)
    (v_sT : ιT → ℂ) (v i : PortIdx ιT ιI ιR → ℂ) : SatisfiesImpedanceModel Z Z_T Z_I Z_R v_sT v i ↔
      SatisfiesUniversalFramework Z⁻¹ v_sT (-Z_T) (-Z_I) (-Z_R) v i := by
  rw [satisfiesImpedanceModel_def]; exact universal_inv_iff hZ Z_T Z_I Z_R v_sT v i

/-- Admittance equations in universal form (`tab:universal-mapping`). -/
theorem satisfiesAdmittanceModel_iff_universal [DecidableEq ιT] [DecidableEq ιI] [DecidableEq ιR]
    {Y : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ} (hY : IsUnit Y.det)
    (Y_T : Matrix ιT ιT ℂ) (Y_I : Matrix ιI ιI ℂ) (Y_R : Matrix ιR ιR ℂ)
    (i_sT : ιT → ℂ) (v i : PortIdx ιT ιI ιR → ℂ) : SatisfiesAdmittanceModel Y Y_T Y_I Y_R i_sT v i ↔
      SatisfiesUniversalFramework Y⁻¹ i_sT (-Y_T) (-Y_I) (-Y_R) i v := by
  rw [satisfiesAdmittanceModel_def]; exact universal_inv_iff hY Y_T Y_I Y_R i_sT i v

/-- Scattering equations in universal form (`tab:universal-mapping`). -/
theorem satisfiesScatteringModel_iff_universal
    (S : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ) (Γ_T : Matrix ιT ιT ℂ)
    (Θ : Matrix ιI ιI ℂ) (Γ_R : Matrix ιR ιR ℂ) (b_sT : ιT → ℂ) (a b : PortIdx ιT ιI ιR → ℂ) :
    SatisfiesScatteringModel S Γ_T Θ Γ_R b_sT a b ↔
      SatisfiesUniversalFramework S b_sT Γ_T Θ Γ_R a b := by
  rw [satisfiesScatteringModel_def, satisfiesUniversalFramework_def]

end TableIMappings

/-! ### General Channel Models in Z-, Y-, and S-Parameters (Sections III-B to III-D) -/

section GeneralModels

variable {ιT ιI ιR : Type*} [Fintype ιT] [Fintype ιI] [Fintype ιR]
  [DecidableEq ιT] [DecidableEq ιI] [DecidableEq ιR]

/-- General impedance resolvent `zTilde = (1 + blockDiag3 Z_T Z_I Z_R * Z⁻¹)⁻¹` (`eq:sol-z1`). -/
def zTilde (Z : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ)
    (Z_T : Matrix ιT ιT ℂ) (Z_I : Matrix ιI ιI ℂ) (Z_R : Matrix ιR ιR ℂ) :
    Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ := (1 + blockDiag3 Z_T Z_I Z_R * Z⁻¹)⁻¹
theorem zTilde_def (Z : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ) (Z_T : Matrix ιT ιT ℂ)
    (Z_I : Matrix ιI ιI ℂ) (Z_R : Matrix ιR ιR ℂ) :
    zTilde Z Z_T Z_I Z_R = (1 + blockDiag3 Z_T Z_I Z_R * Z⁻¹)⁻¹ := by rfl

/-- General wireless channel matrix in `Z`-parameters (`eq:Hgen-z`). -/
def hGenZ (Z : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ)
    (Z_T : Matrix ιT ιT ℂ) (Z_I : Matrix ιI ιI ℂ) (Z_R : Matrix ιR ιR ℂ) : Matrix ιR ιT ℂ :=
  blkRT (zTilde Z Z_T Z_I Z_R) * (blkTT (zTilde Z Z_T Z_I Z_R))⁻¹
theorem hGenZ_def (Z : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ) (Z_T : Matrix ιT ιT ℂ)
    (Z_I : Matrix ιI ιI ℂ) (Z_R : Matrix ιR ιR ℂ) :
    hGenZ Z Z_T Z_I Z_R = blkRT (zTilde Z Z_T Z_I Z_R) * (blkTT (zTilde Z Z_T Z_I Z_R))⁻¹ := by rfl

section
variable {Z : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ} {Z_T : Matrix ιT ιT ℂ}
  {Z_I : Matrix ιI ιI ℂ} {Z_R : Matrix ιR ιR ℂ} {v_sT : ιT → ℂ} {v i : PortIdx ιT ιI ιR → ℂ}

/-- Port voltage solution in terms of `zTilde` (`eq:sol-z1`). -/
theorem satisfiesImpedanceModel_sol_eq (hZ : IsUnit Z.det)
    (hdet : IsUnit (1 + blockDiag3 Z_T Z_I Z_R * Z⁻¹).det)
    (hsat : SatisfiesImpedanceModel Z Z_T Z_I Z_R v_sT v i) :
    v = zTilde Z Z_T Z_I Z_R *ᵥ vec3 v_sT 0 0 := by
  obtain ⟨hv, _⟩ := (satisfiesUniversalFramework_iff_inv _ _ _ _ _ _ _
    (by simpa [← blockDiag3_neg] using hdet)).mp
    ((satisfiesImpedanceModel_iff_universal hZ Z_T Z_I Z_R v_sT v i).mp hsat)
  simpa [aTilde_def, ← blockDiag3_neg, zTilde_def] using hv

/-- Transmitter and receiver voltage blocks in `Z`-parameters (`eq:sol-z2`). -/
theorem satisfiesImpedanceModel_blocks (hZ : IsUnit Z.det)
    (hdet : IsUnit (1 + blockDiag3 Z_T Z_I Z_R * Z⁻¹).det)
    (hsat : SatisfiesImpedanceModel Z Z_T Z_I Z_R v_sT v i) :
    vecT v = blkTT (zTilde Z Z_T Z_I Z_R) *ᵥ v_sT ∧
    vecR v = blkRT (zTilde Z Z_T Z_I Z_R) *ᵥ v_sT := by
  rw [satisfiesImpedanceModel_sol_eq hZ hdet hsat, block3Mat_mul_vec3_first]
  exact ⟨vecT_vec3 _ _ _, vecR_vec3 _ _ _⟩

/-- General `Z`-parameter channel relation `vecR v = hGenZ *ᵥ vecT v` (`eq:Hgen-z`). -/
theorem satisfiesImpedanceModel_channel_eq (hZ : IsUnit Z.det)
    (hdet : IsUnit (1 + blockDiag3 Z_T Z_I Z_R * Z⁻¹).det)
    (hTT : IsUnit (blkTT (zTilde Z Z_T Z_I Z_R)).det)
    (hsat : SatisfiesImpedanceModel Z Z_T Z_I Z_R v_sT v i) :
    vecR v = hGenZ Z Z_T Z_I Z_R *ᵥ vecT v := by
  obtain ⟨hvT, hvR⟩ := satisfiesImpedanceModel_blocks hZ hdet hsat
  rw [hvR, (mulVec_eq_iff_inv hTT v_sT _).mp hvT.symm, mulVec_mulVec, hGenZ_def]
end

/-- General admittance resolvent `yTilde = (1 + blockDiag3 Y_T Y_I Y_R * Y⁻¹)⁻¹` (`eq:sol-y1`). -/
def yTilde (Y : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ)
    (Y_T : Matrix ιT ιT ℂ) (Y_I : Matrix ιI ιI ℂ) (Y_R : Matrix ιR ιR ℂ) :
    Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ := (1 + blockDiag3 Y_T Y_I Y_R * Y⁻¹)⁻¹
theorem yTilde_def (Y : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ) (Y_T : Matrix ιT ιT ℂ)
    (Y_I : Matrix ιI ιI ℂ) (Y_R : Matrix ιR ιR ℂ) :
    yTilde Y Y_T Y_I Y_R = (1 + blockDiag3 Y_T Y_I Y_R * Y⁻¹)⁻¹ := by rfl

/-- General wireless channel matrix in `Y`-parameters (`eq:Hgen-y`). -/
def hGenY (Y : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ)
    (Y_T : Matrix ιT ιT ℂ) (Y_I : Matrix ιI ιI ℂ) (Y_R : Matrix ιR ιR ℂ) : Matrix ιR ιT ℂ :=
  Y_R⁻¹ * blkRT (yTilde Y Y_T Y_I Y_R) * (blkTT (yTilde Y Y_T Y_I Y_R) - 1)⁻¹ * Y_T
theorem hGenY_def (Y : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ) (Y_T : Matrix ιT ιT ℂ)
    (Y_I : Matrix ιI ιI ℂ) (Y_R : Matrix ιR ιR ℂ) : hGenY Y Y_T Y_I Y_R =
      Y_R⁻¹ * blkRT (yTilde Y Y_T Y_I Y_R) * (blkTT (yTilde Y Y_T Y_I Y_R) - 1)⁻¹ * Y_T := by rfl

section
variable {Y : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ} {Y_T : Matrix ιT ιT ℂ}
  {Y_I : Matrix ιI ιI ℂ} {Y_R : Matrix ιR ιR ℂ} {i_sT : ιT → ℂ} {v i : PortIdx ιT ιI ιR → ℂ}

/-- Port current solution in terms of `yTilde` (`eq:sol-y1`). -/
theorem satisfiesAdmittanceModel_sol_eq (hY : IsUnit Y.det)
    (hdet : IsUnit (1 + blockDiag3 Y_T Y_I Y_R * Y⁻¹).det)
    (hsat : SatisfiesAdmittanceModel Y Y_T Y_I Y_R i_sT v i) :
    i = yTilde Y Y_T Y_I Y_R *ᵥ vec3 i_sT 0 0 := by
  obtain ⟨hi, _⟩ := (satisfiesUniversalFramework_iff_inv _ _ _ _ _ _ _
    (by simpa [← blockDiag3_neg] using hdet)).mp
    ((satisfiesAdmittanceModel_iff_universal hY Y_T Y_I Y_R i_sT v i).mp hsat)
  simpa [aTilde_def, ← blockDiag3_neg, yTilde_def] using hi

/-- Transmitter and receiver current blocks in `Y`-parameters (`eq:sol-y2`). -/
theorem satisfiesAdmittanceModel_blocks (hY : IsUnit Y.det)
    (hdet : IsUnit (1 + blockDiag3 Y_T Y_I Y_R * Y⁻¹).det)
    (hsat : SatisfiesAdmittanceModel Y Y_T Y_I Y_R i_sT v i) :
    vecT i = blkTT (yTilde Y Y_T Y_I Y_R) *ᵥ i_sT ∧
    vecR i = blkRT (yTilde Y Y_T Y_I Y_R) *ᵥ i_sT := by
  rw [satisfiesAdmittanceModel_sol_eq hY hdet hsat, block3Mat_mul_vec3_first]
  exact ⟨vecT_vec3 _ _ _, vecR_vec3 _ _ _⟩

/-- General `Y`-parameter channel relation `vecR v = hGenY *ᵥ vecT v` (`eq:Hgen-y`). -/
theorem satisfiesAdmittanceModel_channel_eq (hY : IsUnit Y.det) (hYR : IsUnit Y_R.det)
    (hdet : IsUnit (1 + blockDiag3 Y_T Y_I Y_R * Y⁻¹).det)
    (hTT : IsUnit (blkTT (yTilde Y Y_T Y_I Y_R) - 1).det)
    (hsat : SatisfiesAdmittanceModel Y Y_T Y_I Y_R i_sT v i) :
    vecR v = hGenY Y Y_T Y_I Y_R *ᵥ vecT v := by
  obtain ⟨hiT, hiR⟩ := satisfiesAdmittanceModel_blocks hY hdet hsat
  obtain ⟨_, hTX, _, hRX⟩ := (satisfiesAdmittanceModel_def Y Y_T Y_I Y_R i_sT v i).mp hsat
  have hisT := (mulVec_eq_iff_inv hTT i_sT (-(Y_T *ᵥ vecT v))).mp
    (by rw [sub_mulVec, one_mulVec, ← hiT, hTX]; abel)
  rw [(mulVec_eq_iff_inv hYR (vecR v) (-vecR i)).mp (by rw [hRX, neg_neg]), hiR, hisT, hGenY_def]
  simp only [mulVec_neg, neg_neg, Matrix.mul_assoc, mulVec_mulVec]
end

/-- General scattering resolvent `sTilde = S * (1 - blockDiag3 Γ_T Θ Γ_R * S)⁻¹` (`eq:sol-s1`). -/
def sTilde (S : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ)
    (Γ_T : Matrix ιT ιT ℂ) (Θ : Matrix ιI ιI ℂ) (Γ_R : Matrix ιR ιR ℂ) :
    Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ := S * (1 - blockDiag3 Γ_T Θ Γ_R * S)⁻¹
theorem sTilde_def (S : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ) (Γ_T : Matrix ιT ιT ℂ)
    (Θ : Matrix ιI ιI ℂ) (Γ_R : Matrix ιR ιR ℂ) :
    sTilde S Γ_T Θ Γ_R = S * (1 - blockDiag3 Γ_T Θ Γ_R * S)⁻¹ := by rfl

/-- General wireless channel matrix in `S`-parameters (`eq:Hgen-s`). -/
def hGenS (S : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ)
    (Γ_T : Matrix ιT ιT ℂ) (Θ : Matrix ιI ιI ℂ) (Γ_R : Matrix ιR ιR ℂ) : Matrix ιR ιT ℂ :=
  (Γ_R + 1) * blkRT (sTilde S Γ_T Θ Γ_R) *
    (1 + Γ_T * blkTT (sTilde S Γ_T Θ Γ_R) + blkTT (sTilde S Γ_T Θ Γ_R))⁻¹
theorem hGenS_def (S : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ) (Γ_T : Matrix ιT ιT ℂ)
    (Θ : Matrix ιI ιI ℂ) (Γ_R : Matrix ιR ιR ℂ) : hGenS S Γ_T Θ Γ_R = (Γ_R + 1) *
      blkRT (sTilde S Γ_T Θ Γ_R) *
      (1 + Γ_T * blkTT (sTilde S Γ_T Θ Γ_R) + blkTT (sTilde S Γ_T Θ Γ_R))⁻¹ := by rfl

section
variable {S : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ} {Γ_T : Matrix ιT ιT ℂ}
  {Θ : Matrix ιI ιI ℂ} {Γ_R : Matrix ιR ιR ℂ} {b_sT : ιT → ℂ} {a b : PortIdx ιT ιI ιR → ℂ}

/-- Reflected wave solution in terms of `sTilde` (`eq:sol-s1`). -/
theorem satisfiesScatteringModel_sol_eq (hdet : IsUnit (1 - blockDiag3 Γ_T Θ Γ_R * S).det)
    (hsat : SatisfiesScatteringModel S Γ_T Θ Γ_R b_sT a b) :
    b = sTilde S Γ_T Θ Γ_R *ᵥ vec3 b_sT 0 0 := by
  obtain ⟨ha, hb⟩ := (satisfiesUniversalFramework_iff_inv _ _ _ _ _ _ _ hdet).mp
    ((satisfiesScatteringModel_iff_universal S Γ_T Θ Γ_R b_sT a b).mp hsat)
  rw [hb, ha, mulVec_mulVec, aTilde_def, sTilde_def]

/-- Transmitter and receiver reflected-wave blocks in `S`-parameters (`eq:sol-s2`). -/
theorem satisfiesScatteringModel_blocks (hdet : IsUnit (1 - blockDiag3 Γ_T Θ Γ_R * S).det)
    (hsat : SatisfiesScatteringModel S Γ_T Θ Γ_R b_sT a b) :
    vecT b = blkTT (sTilde S Γ_T Θ Γ_R) *ᵥ b_sT ∧
    vecR b = blkRT (sTilde S Γ_T Θ Γ_R) *ᵥ b_sT := by
  rw [satisfiesScatteringModel_sol_eq hdet hsat, block3Mat_mul_vec3_first]
  exact ⟨vecT_vec3 _ _ _, vecR_vec3 _ _ _⟩

/-- General `S`-parameter channel relation for `v = voltageOfWaves a b` (`eq:Hgen-s`). -/
theorem satisfiesScatteringModel_channel_eq (hdet : IsUnit (1 - blockDiag3 Γ_T Θ Γ_R * S).det)
    (hM : IsUnit (1 + Γ_T * blkTT (sTilde S Γ_T Θ Γ_R) + blkTT (sTilde S Γ_T Θ Γ_R)).det)
    (hsat : SatisfiesScatteringModel S Γ_T Θ Γ_R b_sT a b) :
    vecR (voltageOfWaves a b) = hGenS S Γ_T Θ Γ_R *ᵥ vecT (voltageOfWaves a b) := by
  obtain ⟨hbT, hbR⟩ := satisfiesScatteringModel_blocks hdet hsat
  obtain ⟨_, haT, _, haR⟩ := (satisfiesScatteringModel_def S Γ_T Θ Γ_R b_sT a b).mp hsat
  have hbsT := (mulVec_eq_iff_inv hM b_sT (vecT (voltageOfWaves a b))).mp (by
    rw [voltageOfWaves_def, vecT_add, haT, hbT]; simp only [add_mulVec, one_mulVec, mulVec_mulVec])
  rw [voltageOfWaves_def, vecR_add, haR, hbR, hbsT, hGenS_def]
  simp only [voltageOfWaves_def, Matrix.mul_assoc, Matrix.add_mul, Matrix.one_mul, add_mulVec,
    mulVec_mulVec]
end
end GeneralModels

/-! ### Equivalence Between General Models (Section III-E) -/

section EquivalenceModels

/-- Source current relation `i_{s,T} = Z_T⁻¹ v_{s,T}` (`eq:is`). -/
theorem sourceCurrent_eq {ιT : Type*} [Fintype ιT] [DecidableEq ιT]
    {Z_T : Matrix ιT ιT ℂ} (hZT : IsUnit Z_T.det) {v_sT i_sT vT iT : ιT → ℂ}
    (hv : vT = v_sT - Z_T *ᵥ iT) (hi : iT = i_sT - Z_T⁻¹ *ᵥ vT) : i_sT = Z_T⁻¹ *ᵥ v_sT := by
  rw [hv, mulVec_sub, mulVec_mulVec, nonsing_inv_mul _ hZT, one_mulVec] at hi
  ext k; have hk := congr_fun hi k; simp only [Pi.sub_apply] at hk; linear_combination -hk

/-- Source wave relation `b_{s,T} = ((1 - Γ_T) / 2) *ᵥ v_{s,T}` (`eq:bs`). -/
theorem sourceWave_eq {ιT : Type*} [Fintype ιT] [DecidableEq ιT]
    {Z₀ : ℂ} (hZ₀ : Z₀ ≠ 0) {Z_T : Matrix ιT ιT ℂ} (hZT : IsUnit (Z_T + Z₀ • 1).det)
    {v_sT b_sT vT iT aT bT : ιT → ℂ} (hv : vT = aT + bT) (hi : iT = Z₀⁻¹ • (aT - bT))
    (hZ : vT = v_sT - Z_T *ᵥ iT) (hS : aT = b_sT + impedanceToScattering Z₀ Z_T *ᵥ bT) :
    b_sT = ((2 : ℂ)⁻¹ • ((1 : Matrix ιT ιT ℂ) - impedanceToScattering Z₀ Z_T)) *ᵥ v_sT := by
  have hstep : (Z_T + Z₀ • 1) *ᵥ aT = Z₀ • v_sT + (Z_T - Z₀ • 1) *ᵥ bT := by
    ext k; have hk := congr_arg (Z₀ * ·)
      (congr_fun (by rw [← hv, ← hi, hZ] : aT + bT = v_sT - Z_T *ᵥ (Z₀⁻¹ • (aT - bT))) k)
    simp only [add_mulVec, sub_mulVec, smul_mulVec, mulVec_smul, mulVec_sub, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, one_mulVec, smul_eq_mul, mul_sub] at hk ⊢
    simp only [mul_inv_cancel_left₀ hZ₀] at hk; linear_combination hk
  have haT := (mulVec_eq_iff_inv hZT aT _).mp hstep
  rw [mulVec_add, mulVec_smul, ← smul_mulVec, mulVec_mulVec, ← impedanceToScattering_def] at haT
  rw [show ((2 : ℂ)⁻¹ • ((1 : Matrix ιT ιT ℂ) - impedanceToScattering Z₀ Z_T)) *ᵥ v_sT =
      (Z₀ • (Z_T + Z₀ • 1)⁻¹) *ᵥ v_sT by
    rw [one_sub_impedanceToScattering hZT, smul_smul]; congr 2; field_simp [hZ₀]]
  exact add_right_cancel (hS.symm.trans haT)

/-- Reflected-wave recovery `b = (S⁻¹ + 1)⁻¹ *ᵥ v` from `b = S *ᵥ a` and `v = a + b`
(`eq:proof-gen2`). -/
theorem wave_b_eq_inv_scattering_inv_add_one_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℂ} (hS : IsUnit S.det) (hSinv : IsUnit (S⁻¹ + 1).det)
    {a b : ι → ℂ} (hb : b = S *ᵥ a) :
    b = (S⁻¹ + 1)⁻¹ *ᵥ voltageOfWaves a b := by
  refine (mulVec_eq_iff_inv hSinv b (voltageOfWaves a b)).mp ?_
  have ha : S⁻¹ *ᵥ b = a := by rw [hb, mulVec_mulVec, nonsing_inv_mul _ hS, one_mulVec]
  rw [voltageOfWaves_def, add_mulVec, one_mulVec, ha]

section ZyEquivalence

variable {ιT ιI ιR : Type*} [Fintype ιT] [Fintype ιI] [Fintype ιR]
  [DecidableEq ιT] [DecidableEq ιI] [DecidableEq ιR]
  {Z : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ}
  {Z_T : Matrix ιT ιT ℂ} {Z_I : Matrix ιI ιI ℂ} {Z_R : Matrix ιR ιR ℂ}

/-- Rewriting `zTilde` in `(1 + \bar{Y}⁻¹ Y)⁻¹` form (`eq:proof-gen1`). -/
theorem zTilde_eq_inv_blockDiag3_inv
    (hZT : IsUnit Z_T.det) (hZI : IsUnit Z_I.det) (hZR : IsUnit Z_R.det) :
    zTilde Z Z_T Z_I Z_R = (1 + (blockDiag3 Z_T⁻¹ Z_I⁻¹ Z_R⁻¹)⁻¹ * Z⁻¹)⁻¹ := by
  rw [zTilde_def, ← blockDiag3_inv hZT hZI hZR,
    nonsing_inv_nonsing_inv _ (isUnit_det_blockDiag3 hZT hZI hZR)]

section
variable (hZ : IsUnit Z.det) (hZT : IsUnit Z_T.det) (hZI : IsUnit Z_I.det) (hZR : IsUnit Z_R.det)
include hZ hZT hZI hZR

private theorem one_add_blockDiag3_inv_mul_eq :
    1 + blockDiag3 Z_T⁻¹ Z_I⁻¹ Z_R⁻¹ * Z =
      blockDiag3 Z_T⁻¹ Z_I⁻¹ Z_R⁻¹ * (1 + blockDiag3 Z_T Z_I Z_R * Z⁻¹) * Z := by
  rw [show 1 + blockDiag3 Z_T⁻¹ Z_I⁻¹ Z_R⁻¹ * Z = (blockDiag3 Z_T⁻¹ Z_I⁻¹ Z_R⁻¹ + Z⁻¹) * Z by
      rw [add_mul, nonsing_inv_mul _ hZ, add_comm],
    mul_add, Matrix.mul_one, ← Matrix.mul_assoc, inv_mul_blockDiag3_eq_one hZT hZI hZR,
    Matrix.one_mul]

section
variable (hdetZ : IsUnit (1 + blockDiag3 Z_T Z_I Z_R * Z⁻¹).det)
include hdetZ

/-- Invertibility of `1 + blockDiag3 Z_T⁻¹ Z_I⁻¹ Z_R⁻¹ * (Z⁻¹)⁻¹`. -/
theorem isUnit_det_one_add_blockDiag3_inv_mul :
    IsUnit (1 + blockDiag3 Z_T⁻¹ Z_I⁻¹ Z_R⁻¹ * (Z⁻¹)⁻¹).det := by
  rw [nonsing_inv_nonsing_inv _ hZ, one_add_blockDiag3_inv_mul_eq hZ hZT hZI hZR, det_mul, det_mul]
  exact ((isUnit_det_of_right_inverse (inv_mul_blockDiag3_eq_one hZT hZI hZR)).mul hdetZ).mul hZ

/-- Multiplicative form of `yTilde` in terms of `zTilde` (`eq:proof-gen1`). -/
theorem yTilde_inv_eq_mul_zTilde :
    yTilde Z⁻¹ Z_T⁻¹ Z_I⁻¹ Z_R⁻¹ = Z⁻¹ * zTilde Z Z_T Z_I Z_R * blockDiag3 Z_T Z_I Z_R := by
  rw [yTilde_def, nonsing_inv_nonsing_inv _ hZ, zTilde_def]
  apply inv_eq_right_inv; rw [one_add_blockDiag3_inv_mul_eq hZ hZT hZI hZR]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Z, mul_nonsing_inv _ hZ, Matrix.one_mul,
    ← Matrix.mul_assoc (1 + blockDiag3 Z_T Z_I Z_R * Z⁻¹), mul_nonsing_inv _ hdetZ,
    Matrix.one_mul, inv_mul_blockDiag3_eq_one hZT hZI hZR]

/-- Matrix identity relating `yTilde Z⁻¹ Z_T⁻¹ Z_I⁻¹ Z_R⁻¹` and `zTilde Z Z_T Z_I Z_R`. -/
theorem yTilde_inv_eq : yTilde Z⁻¹ Z_T⁻¹ Z_I⁻¹ Z_R⁻¹ =
      1 - blockDiag3 Z_T⁻¹ Z_I⁻¹ Z_R⁻¹ * zTilde Z Z_T Z_I Z_R * blockDiag3 Z_T Z_I Z_R := by
  have hz : (1 + blockDiag3 Z_T Z_I Z_R * Z⁻¹) * zTilde Z Z_T Z_I Z_R = 1 := by
    rw [zTilde_def, mul_nonsing_inv _ hdetZ]
  have hstep : blockDiag3 Z_T Z_I Z_R * (Z⁻¹ * zTilde Z Z_T Z_I Z_R) = 1 - zTilde Z Z_T Z_I Z_R :=
    eq_sub_of_add_eq' (by simpa [add_mul, Matrix.one_mul, Matrix.mul_assoc] using hz)
  rw [yTilde_inv_eq_mul_zTilde hZ hZT hZI hZR hdetZ, ← Matrix.one_mul (Z⁻¹ * zTilde Z Z_T Z_I Z_R),
    ← inv_mul_blockDiag3_eq_one hZT hZI hZR, Matrix.mul_assoc _ (blockDiag3 Z_T Z_I Z_R),
    hstep, mul_sub, sub_mul, Matrix.mul_one, inv_mul_blockDiag3_eq_one hZT hZI hZR]

/-- Block `(T, T)` identity `blkTT yTilde - 1 = -(Z_T⁻¹ * blkTT zTilde * Z_T)`. -/
theorem blkTT_yTilde_inv_sub_one :
    blkTT (yTilde Z⁻¹ Z_T⁻¹ Z_I⁻¹ Z_R⁻¹) - 1 = -(Z_T⁻¹ * blkTT (zTilde Z Z_T Z_I Z_R) * Z_T) := by
  rw [yTilde_inv_eq hZ hZT hZI hZR hdetZ, blkTT_sub, blkTT_one, blkTT_mul_blockDiag3,
    blkTT_blockDiag3_mul]; abel

/-- Block `(R, T)` identity `blkRT yTilde = -(Z_R⁻¹ * blkRT zTilde * Z_T)`. -/
theorem blkRT_yTilde_inv :
    blkRT (yTilde Z⁻¹ Z_T⁻¹ Z_I⁻¹ Z_R⁻¹) = -(Z_R⁻¹ * blkRT (zTilde Z Z_T Z_I Z_R) * Z_T) := by
  rw [yTilde_inv_eq hZ hZT hZI hZR hdetZ, blkRT_sub, blkRT_one, blkRT_mul_blockDiag3,
    blkRT_blockDiag3_mul, zero_sub]

private theorem blkTT_yTilde_inv_sub_one_mul_inv (hTT : IsUnit (blkTT (zTilde Z Z_T Z_I Z_R)).det) :
    (blkTT (yTilde Z⁻¹ Z_T⁻¹ Z_I⁻¹ Z_R⁻¹) - 1) *
      (-(Z_T⁻¹ * (blkTT (zTilde Z Z_T Z_I Z_R))⁻¹ * Z_T)) = 1 := by
  rw [blkTT_yTilde_inv_sub_one hZ hZT hZI hZR hdetZ]; simp only [neg_mul_neg, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Z_T, mul_nonsing_inv _ hZT, Matrix.one_mul,
    ← Matrix.mul_assoc (blkTT _), mul_nonsing_inv _ hTT, Matrix.one_mul, nonsing_inv_mul _ hZT]

/-- Invertibility of `blkTT (yTilde Z⁻¹ Z_T⁻¹ Z_I⁻¹ Z_R⁻¹) - 1`. -/
theorem isUnit_det_blkTT_yTilde_inv_sub_one (hTT : IsUnit (blkTT (zTilde Z Z_T Z_I Z_R)).det) :
    IsUnit (blkTT (yTilde Z⁻¹ Z_T⁻¹ Z_I⁻¹ Z_R⁻¹) - 1).det :=
  isUnit_det_of_right_inverse (blkTT_yTilde_inv_sub_one_mul_inv hZ hZT hZI hZR hdetZ hTT)

/-- Equivalence of the `Z`- and `Y`-parameter current solutions (`eq:proof-gen1`). -/
theorem general_zy_sol_equiv (v_sT : ιT → ℂ) : Z⁻¹ *ᵥ (zTilde Z Z_T Z_I Z_R *ᵥ vec3 v_sT 0 0) =
      yTilde Z⁻¹ Z_T⁻¹ Z_I⁻¹ Z_R⁻¹ *ᵥ vec3 (Z_T⁻¹ *ᵥ v_sT) 0 0 := by
  have hv : blockDiag3 Z_T Z_I Z_R *ᵥ vec3 (Z_T⁻¹ *ᵥ v_sT) 0 0 = vec3 v_sT 0 0 := by
    rw [blockDiag3_mulVec_first, mulVec_mulVec, mul_nonsing_inv _ hZT, one_mulVec]
  rw [yTilde_inv_eq_mul_zTilde hZ hZT hZI hZR hdetZ, ← mulVec_mulVec, ← mulVec_mulVec, hv]

/-- Exact equivalence between the general `Y`- and `Z`-parameter channel matrices. -/
theorem hGenY_eq_hGenZ (hTT : IsUnit (blkTT (zTilde Z Z_T Z_I Z_R)).det) :
    hGenY Z⁻¹ Z_T⁻¹ Z_I⁻¹ Z_R⁻¹ = hGenZ Z Z_T Z_I Z_R := by
  rw [hGenY_def, nonsing_inv_nonsing_inv _ hZR, blkRT_yTilde_inv hZ hZT hZI hZR hdetZ,
    inv_eq_right_inv (blkTT_yTilde_inv_sub_one_mul_inv hZ hZT hZI hZR hdetZ hTT), hGenZ_def]
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
  rw [mul_nonsing_inv _ hZT, Matrix.mul_one, ← Matrix.mul_assoc Z_T, mul_nonsing_inv _ hZT,
    Matrix.one_mul, ← Matrix.mul_assoc Z_R, mul_nonsing_inv _ hZR, Matrix.one_mul]
end
end

/-- Converse equivalence between the general `Z`- and `Y`-parameter channel matrices. -/
theorem hGenZ_inv_eq_hGenY
    {Y : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ}
    {Y_T : Matrix ιT ιT ℂ} {Y_I : Matrix ιI ιI ℂ} {Y_R : Matrix ιR ιR ℂ}
    (hY : IsUnit Y.det) (hYT : IsUnit Y_T.det) (hYI : IsUnit Y_I.det) (hYR : IsUnit Y_R.det)
    (hdetY : IsUnit (1 + blockDiag3 Y_T Y_I Y_R * Y⁻¹).det)
    (hTT : IsUnit (blkTT (yTilde Y Y_T Y_I Y_R) - 1).det) :
    hGenZ Y⁻¹ Y_T⁻¹ Y_I⁻¹ Y_R⁻¹ = hGenY Y Y_T Y_I Y_R := by
  have hY' : IsUnit Y⁻¹.det := by rw [det_nonsing_inv]; exact hY.ringInverse
  have hYT' : IsUnit Y_T⁻¹.det := by rw [det_nonsing_inv]; exact hYT.ringInverse
  have hYI' : IsUnit Y_I⁻¹.det := by rw [det_nonsing_inv]; exact hYI.ringInverse
  have hYR' : IsUnit Y_R⁻¹.det := by rw [det_nonsing_inv]; exact hYR.ringInverse
  have hdetZ : IsUnit (1 + blockDiag3 Y_T⁻¹ Y_I⁻¹ Y_R⁻¹ * (Y⁻¹)⁻¹).det :=
    isUnit_det_one_add_blockDiag3_inv_mul hY hYT hYI hYR hdetY
  have hblk := blkTT_yTilde_inv_sub_one hY' hYT' hYI' hYR' hdetZ
  rw [nonsing_inv_nonsing_inv _ hY, nonsing_inv_nonsing_inv _ hYT,
    nonsing_inv_nonsing_inv _ hYI, nonsing_inv_nonsing_inv _ hYR] at hblk
  have hTTZ : IsUnit (blkTT (zTilde Y⁻¹ Y_T⁻¹ Y_I⁻¹ Y_R⁻¹)).det := by
    rw [hblk, det_neg, det_mul, det_mul] at hTT
    exact (IsUnit.mul_iff.mp (IsUnit.mul_iff.mp (IsUnit.mul_iff.mp hTT).2).1).2
  have h := hGenY_eq_hGenZ hY' hYT' hYI' hYR' hdetZ hTTZ
  rw [nonsing_inv_nonsing_inv _ hY, nonsing_inv_nonsing_inv _ hYT,
    nonsing_inv_nonsing_inv _ hYI, nonsing_inv_nonsing_inv _ hYR] at h
  exact h.symm

end ZyEquivalence

section ZsEquivalence

variable {ιT ιI ιR : Type*} [Fintype ιT] [Fintype ιI] [Fintype ιR]
  [DecidableEq ιT] [DecidableEq ιI] [DecidableEq ιR]
  {Z₀ : ℂ} {Z : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ}
  {Z_T : Matrix ιT ιT ℂ} {Z_I : Matrix ιI ιI ℂ} {Z_R : Matrix ιR ιR ℂ}

private theorem isUnit_det_one_add_scattering {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Z₀ : ℂ} {Z : Matrix ι ι ℂ} (hZ : IsUnit Z.det) (hZZ₀ : IsUnit (Z + Z₀ • 1).det) :
    IsUnit (1 + impedanceToScattering Z₀ Z).det := by
  rw [one_add_impedanceToScattering hZZ₀]
  exact isUnit_det_smul_of_isUnit two_ne_zero
    (by rw [det_mul, det_nonsing_inv]; exact hZZ₀.ringInverse.mul hZ)

private theorem isUnit_det_one_sub_scattering {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Z₀ : ℂ} (hZ₀ : Z₀ ≠ 0) {Z : Matrix ι ι ℂ} (hZZ₀ : IsUnit (Z + Z₀ • 1).det) :
    IsUnit (1 - impedanceToScattering Z₀ Z).det := by
  rw [one_sub_impedanceToScattering hZZ₀]
  exact isUnit_det_smul_of_isUnit (mul_ne_zero two_ne_zero hZ₀)
    (by rw [det_nonsing_inv]; exact hZZ₀.ringInverse)

private theorem isUnit_det_one_sub_blockDiag3_scattering (hZ₀ : Z₀ ≠ 0)
    (hZT : IsUnit (Z_T + Z₀ • 1).det) (hZI : IsUnit (Z_I + Z₀ • 1).det)
    (hZR : IsUnit (Z_R + Z₀ • 1).det) :
    IsUnit (1 - blockDiag3 (impedanceToScattering Z₀ Z_T)
      (impedanceToScattering Z₀ Z_I) (impedanceToScattering Z₀ Z_R)).det := by
  rw [← impedanceToScattering_blockDiag3 Z₀ hZT hZI hZR]
  exact isUnit_det_one_sub_scattering hZ₀ (isUnit_det_blockDiag3_add_smul_one Z₀ hZT hZI hZR)

/-- Invertibility of `S⁻¹ + 1`. -/
theorem isUnit_det_scattering_inv_add_one (hZ : IsUnit Z.det) (hZZ₀ : IsUnit (Z + Z₀ • 1).det)
    (hS : IsUnit (impedanceToScattering Z₀ Z).det) :
    IsUnit ((impedanceToScattering Z₀ Z)⁻¹ + 1).det := by
  set S := impedanceToScattering Z₀ Z
  rw [show S⁻¹ + 1 = S⁻¹ * (1 + S) by rw [Matrix.mul_add, Matrix.mul_one, nonsing_inv_mul _ hS],
    det_mul, det_nonsing_inv]
  exact IsUnit.mul hS.ringInverse (isUnit_det_one_add_scattering hZ hZZ₀)

section
variable (hZ₀ : Z₀ ≠ 0) (hZ : IsUnit Z.det) (hZZ₀ : IsUnit (Z + Z₀ • 1).det)
  (hZT : IsUnit (Z_T + Z₀ • 1).det) (hZI : IsUnit (Z_I + Z₀ • 1).det)
  (hZR : IsUnit (Z_R + Z₀ • 1).det)
include hZ₀ hZ hZZ₀ hZT hZI hZR

private theorem one_add_Z_bar_Z_inv_eq :
    1 + blockDiag3 Z_T Z_I Z_R * Z⁻¹ =
      (2 : ℂ) • ((1 - blockDiag3 (impedanceToScattering Z₀ Z_T)
        (impedanceToScattering Z₀ Z_I) (impedanceToScattering Z₀ Z_R))⁻¹ *
        (1 - blockDiag3 (impedanceToScattering Z₀ Z_T)
          (impedanceToScattering Z₀ Z_I) (impedanceToScattering Z₀ Z_R) *
          impedanceToScattering Z₀ Z) * (1 + impedanceToScattering Z₀ Z)⁻¹) := by
  set S := impedanceToScattering Z₀ Z
  set Γ := blockDiag3 (impedanceToScattering Z₀ Z_T)
    (impedanceToScattering Z₀ Z_I) (impedanceToScattering Z₀ Z_R)
  have h1S := isUnit_det_one_add_scattering hZ hZZ₀
  have h1Γ := isUnit_det_one_sub_blockDiag3_scattering hZ₀ hZT hZI hZR
  have hZ_inv : Z⁻¹ = Z₀⁻¹ • ((1 - S) * (1 + S)⁻¹) := by
    rw [← scatteringToImpedance_impedanceToScattering hZ₀ hZZ₀, scatteringToImpedance_def,
      matrix_inv_smul hZ₀]
    congr 1; apply inv_eq_right_inv; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (1 - S)⁻¹,
      nonsing_inv_mul _ (isUnit_det_one_sub_scattering hZ₀ hZZ₀), Matrix.one_mul,
      mul_nonsing_inv _ h1S]
  have hZbar_eq : blockDiag3 Z_T Z_I Z_R = Z₀ • ((1 - Γ)⁻¹ * (1 + Γ)) := by
    have hsc := scatteringToImpedance_impedanceToScattering hZ₀
      (isUnit_det_blockDiag3_add_smul_one Z₀ hZT hZI hZR)
    rwa [impedanceToScattering_blockDiag3 Z₀ hZT hZI hZR,
      scatteringToImpedance_eq_inv_mul h1Γ, eq_comm] at hsc
  have halg : (1 - Γ) * (1 + S) + (1 + Γ) * (1 - S) = (2 : ℂ) • (1 - Γ * S) := by
    rw [sub_mul, mul_add, mul_add, add_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.mul_one]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [show 1 + blockDiag3 Z_T Z_I Z_R * Z⁻¹ =
      (1 - Γ)⁻¹ * ((1 - Γ) * (1 + S) + (1 + Γ) * (1 - S)) * (1 + S)⁻¹ by
      rw [mul_add, add_mul, ← Matrix.mul_assoc (1 - Γ)⁻¹, nonsing_inv_mul _ h1Γ, Matrix.one_mul,
        mul_nonsing_inv _ h1S, hZbar_eq, hZ_inv, smul_mul_assoc, mul_smul_comm, smul_smul,
        mul_inv_cancel₀ hZ₀, one_smul]; simp only [Matrix.mul_assoc],
    halg, mul_smul_comm, smul_mul_assoc]

section
variable (hdetZ : IsUnit (1 + blockDiag3 Z_T Z_I Z_R * Z⁻¹).det)
include hdetZ

/-- Invertibility of `1 - blockDiag3 Γ_T Θ Γ_R * S`. -/
theorem isUnit_det_one_sub_blockDiag3_mul_scattering :
    IsUnit (1 - blockDiag3 (impedanceToScattering Z₀ Z_T)
      (impedanceToScattering Z₀ Z_I) (impedanceToScattering Z₀ Z_R) *
      impedanceToScattering Z₀ Z).det := by
  set S := impedanceToScattering Z₀ Z
  set Γ := blockDiag3 (impedanceToScattering Z₀ Z_T)
    (impedanceToScattering Z₀ Z_I) (impedanceToScattering Z₀ Z_R)
  have h1S := isUnit_det_one_add_scattering hZ hZZ₀
  have h1Γ := isUnit_det_one_sub_blockDiag3_scattering hZ₀ hZT hZI hZR
  rw [show 1 - Γ * S = (2 : ℂ)⁻¹ • ((1 - Γ) * (1 + blockDiag3 Z_T Z_I Z_R * Z⁻¹) * (1 + S)) by
    rw [one_add_Z_bar_Z_inv_eq hZ₀ hZ hZZ₀ hZT hZI hZR, mul_smul_comm, smul_mul_assoc, smul_smul,
      inv_mul_cancel₀ two_ne_zero, one_smul]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (1 - Γ), mul_nonsing_inv _ h1Γ, Matrix.one_mul]
    dsimp only [S, Γ]; rw [nonsing_inv_mul _ h1S, Matrix.mul_one]]
  refine isUnit_det_smul_of_isUnit (inv_ne_zero two_ne_zero) ?_
  rw [det_mul, det_mul]; exact IsUnit.mul (IsUnit.mul h1Γ hdetZ) h1S

/-- Matrix identity `zTilde = (2 : ℂ)⁻¹ • ((1 + S) * (1 - Γ * S)⁻¹ * (1 - Γ))` (`eq:proof-gen2`). -/
theorem zTilde_eq_half_one_add_scattering_mul :
    zTilde Z Z_T Z_I Z_R = (2 : ℂ)⁻¹ • ((1 + impedanceToScattering Z₀ Z) *
      (1 - blockDiag3 (impedanceToScattering Z₀ Z_T) (impedanceToScattering Z₀ Z_I)
        (impedanceToScattering Z₀ Z_R) * impedanceToScattering Z₀ Z)⁻¹ *
      (1 - blockDiag3 (impedanceToScattering Z₀ Z_T) (impedanceToScattering Z₀ Z_I)
        (impedanceToScattering Z₀ Z_R))) := by
  set S := impedanceToScattering Z₀ Z
  set Γ := blockDiag3 (impedanceToScattering Z₀ Z_T)
    (impedanceToScattering Z₀ Z_I) (impedanceToScattering Z₀ Z_R)
  rw [zTilde_def, one_add_Z_bar_Z_inv_eq hZ₀ hZ hZZ₀ hZT hZI hZR]; apply inv_eq_right_inv
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (1 + S)⁻¹, nonsing_inv_mul _ (isUnit_det_one_add_scattering hZ hZZ₀),
    Matrix.one_mul, ← Matrix.mul_assoc (1 - Γ * S),
    mul_nonsing_inv _ (isUnit_det_one_sub_blockDiag3_mul_scattering hZ₀ hZ hZZ₀ hZT hZI hZR hdetZ),
    Matrix.one_mul, nonsing_inv_mul _ (isUnit_det_one_sub_blockDiag3_scattering hZ₀ hZT hZI hZR)]

/-- Matrix identity expressing `zTilde` via `sTilde` and `Γ`. -/
theorem zTilde_eq_half_sTilde : zTilde Z Z_T Z_I Z_R = (2 : ℂ)⁻¹ •
      ((1 + blockDiag3 (impedanceToScattering Z₀ Z_T) (impedanceToScattering Z₀ Z_I)
          (impedanceToScattering Z₀ Z_R) *
        sTilde (impedanceToScattering Z₀ Z) (impedanceToScattering Z₀ Z_T)
          (impedanceToScattering Z₀ Z_I) (impedanceToScattering Z₀ Z_R) +
        sTilde (impedanceToScattering Z₀ Z) (impedanceToScattering Z₀ Z_T)
          (impedanceToScattering Z₀ Z_I) (impedanceToScattering Z₀ Z_R)) *
      (1 - blockDiag3 (impedanceToScattering Z₀ Z_T) (impedanceToScattering Z₀ Z_I)
        (impedanceToScattering Z₀ Z_R))) := by
  set S := impedanceToScattering Z₀ Z; set Γ_T := impedanceToScattering Z₀ Z_T
  set Θ := impedanceToScattering Z₀ Z_I; set Γ_R := impedanceToScattering Z₀ Z_R
  have hmul := mul_nonsing_inv _
    (isUnit_det_one_sub_blockDiag3_mul_scattering hZ₀ hZ hZZ₀ hZT hZI hZR hdetZ)
  rw [sub_mul, Matrix.one_mul, Matrix.mul_assoc, ← sTilde_def S Γ_T Θ Γ_R] at hmul
  rw [zTilde_eq_half_one_add_scattering_mul hZ₀ hZ hZZ₀ hZT hZI hZR hdetZ]
  congr 2; rw [add_mul, Matrix.one_mul, ← sTilde_def S Γ_T Θ Γ_R, eq_add_of_sub_eq hmul]

/-- Vector equivalence for the `Z`- and `S`-parameter solutions (`eq:proof-gen2`). -/
theorem general_zs_sol_equiv (v_sT : ιT → ℂ) : zTilde Z Z_T Z_I Z_R *ᵥ vec3 v_sT 0 0 =
      ((2 : ℂ)⁻¹ • ((1 + impedanceToScattering Z₀ Z) *
        (1 - blockDiag3 (impedanceToScattering Z₀ Z_T) (impedanceToScattering Z₀ Z_I)
          (impedanceToScattering Z₀ Z_R) * impedanceToScattering Z₀ Z)⁻¹ *
        (1 - blockDiag3 (impedanceToScattering Z₀ Z_T) (impedanceToScattering Z₀ Z_I)
          (impedanceToScattering Z₀ Z_R)))) *ᵥ vec3 v_sT 0 0 := by
  rw [zTilde_eq_half_one_add_scattering_mul hZ₀ hZ hZZ₀ hZT hZI hZR hdetZ]

/-- Equivalence between the `(S⁻¹ + 1)⁻¹ v` recovery and `sTilde` (`eq:proof-gen2`). -/
theorem general_zs_sol_scattering_eq (hS : IsUnit (impedanceToScattering Z₀ Z).det)
    (v_sT : ιT → ℂ) :
    ((impedanceToScattering Z₀ Z)⁻¹ + 1)⁻¹ *ᵥ (zTilde Z Z_T Z_I Z_R *ᵥ vec3 v_sT 0 0) =
      sTilde (impedanceToScattering Z₀ Z) (impedanceToScattering Z₀ Z_T)
        (impedanceToScattering Z₀ Z_I) (impedanceToScattering Z₀ Z_R) *ᵥ
        vec3 (((2 : ℂ)⁻¹ • (1 - impedanceToScattering Z₀ Z_T)) *ᵥ v_sT) 0 0 := by
  set S := impedanceToScattering Z₀ Z; set Γ_T := impedanceToScattering Z₀ Z_T
  set Θ := impedanceToScattering Z₀ Z_I; set Γ_R := impedanceToScattering Z₀ Z_R
  set Γ := blockDiag3 Γ_T Θ Γ_R
  have hSinv_mul : (S⁻¹ + 1)⁻¹ * (1 + S) = S := by
    rw [← show (S⁻¹ + 1) * S = 1 + S by rw [add_mul, one_mul, nonsing_inv_mul _ hS, add_comm],
      ← Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_det_scattering_inv_add_one hZ hZZ₀ hS),
      Matrix.one_mul]
  have hΓv : ((2 : ℂ)⁻¹ • (1 - Γ)) *ᵥ vec3 v_sT 0 0 =
      vec3 (((2 : ℂ)⁻¹ • (1 - Γ_T)) *ᵥ v_sT) 0 0 := by
    rw [smul_mulVec, one_sub_blockDiag3_eq, blockDiag3_mulVec_first]
    apply vec3_ext <;> simp [smul_mulVec]
  have hmat : (S⁻¹ + 1)⁻¹ * zTilde Z Z_T Z_I Z_R = sTilde S Γ_T Θ Γ_R * ((2 : ℂ)⁻¹ • (1 - Γ)) := by
    rw [zTilde_eq_half_one_add_scattering_mul hZ₀ hZ hZZ₀ hZT hZI hZR hdetZ,
      Matrix.mul_smul, Matrix.mul_smul]; congr 1
    change (S⁻¹ + 1)⁻¹ * ((1 + S) * (1 - Γ * S)⁻¹ * (1 - Γ)) = sTilde S Γ_T Θ Γ_R * (1 - Γ)
    simp only [← Matrix.mul_assoc, hSinv_mul, sTilde_def]; rfl
  rw [mulVec_mulVec, hmat, ← mulVec_mulVec, hΓv]

/-- Block `(T, T)` formula relating `zTilde` and `sTilde`. -/
theorem blkTT_zTilde_eq_of_scattering : blkTT (zTilde Z Z_T Z_I Z_R) = (2 : ℂ)⁻¹ •
      ((1 + impedanceToScattering Z₀ Z_T *
          blkTT (sTilde (impedanceToScattering Z₀ Z) (impedanceToScattering Z₀ Z_T)
            (impedanceToScattering Z₀ Z_I) (impedanceToScattering Z₀ Z_R)) +
          blkTT (sTilde (impedanceToScattering Z₀ Z) (impedanceToScattering Z₀ Z_T)
            (impedanceToScattering Z₀ Z_I) (impedanceToScattering Z₀ Z_R))) *
        (1 - impedanceToScattering Z₀ Z_T)) := by
  rw [zTilde_eq_half_sTilde hZ₀ hZ hZZ₀ hZT hZI hZR hdetZ, blkTT_smul, one_sub_blockDiag3_eq,
    blkTT_mul_blockDiag3, blkTT_add, blkTT_add, blkTT_one, blkTT_blockDiag3_mul]

/-- Block `(R, T)` formula relating `zTilde` and `sTilde`. -/
theorem blkRT_zTilde_eq_of_scattering : blkRT (zTilde Z Z_T Z_I Z_R) = (2 : ℂ)⁻¹ •
      (((impedanceToScattering Z₀ Z_R + 1) *
          blkRT (sTilde (impedanceToScattering Z₀ Z) (impedanceToScattering Z₀ Z_T)
            (impedanceToScattering Z₀ Z_I) (impedanceToScattering Z₀ Z_R))) *
        (1 - impedanceToScattering Z₀ Z_T)) := by
  rw [zTilde_eq_half_sTilde hZ₀ hZ hZZ₀ hZT hZI hZR hdetZ, blkRT_smul, one_sub_blockDiag3_eq,
    blkRT_mul_blockDiag3, blkRT_add, blkRT_add, blkRT_one, blkRT_blockDiag3_mul, zero_add]
  congr 2; rw [Matrix.add_mul, Matrix.one_mul]

/-- Invertibility of `1 + Γ_T * blkTT sTilde + blkTT sTilde`. -/
theorem isUnit_det_one_add_mul_blkTT_sTilde (hTT : IsUnit (blkTT (zTilde Z Z_T Z_I Z_R)).det) :
    IsUnit (1 + impedanceToScattering Z₀ Z_T *
      blkTT (sTilde (impedanceToScattering Z₀ Z) (impedanceToScattering Z₀ Z_T)
        (impedanceToScattering Z₀ Z_I) (impedanceToScattering Z₀ Z_R)) +
      blkTT (sTilde (impedanceToScattering Z₀ Z) (impedanceToScattering Z₀ Z_T)
        (impedanceToScattering Z₀ Z_I) (impedanceToScattering Z₀ Z_R))).det := by
  set S := impedanceToScattering Z₀ Z; set Γ_T := impedanceToScattering Z₀ Z_T
  set Θ := impedanceToScattering Z₀ Z_I; set Γ_R := impedanceToScattering Z₀ Z_R
  have h2 : (2 : ℂ) • blkTT (zTilde Z Z_T Z_I Z_R) =
      (1 + Γ_T * blkTT (sTilde S Γ_T Θ Γ_R) + blkTT (sTilde S Γ_T Θ Γ_R)) * (1 - Γ_T) := by
    rw [blkTT_zTilde_eq_of_scattering hZ₀ hZ hZZ₀ hZT hZI hZR hdetZ, smul_smul,
      mul_inv_cancel₀ two_ne_zero, one_smul]
  have hd := isUnit_det_smul_of_isUnit two_ne_zero hTT
  rw [h2, det_mul] at hd; exact (IsUnit.mul_iff.mp hd).1

/-- Exact equivalence between the general `S`- and `Z`-parameter channel matrices. -/
theorem hGenS_eq_hGenZ (hTT : IsUnit (blkTT (zTilde Z Z_T Z_I Z_R)).det) :
    hGenS (impedanceToScattering Z₀ Z) (impedanceToScattering Z₀ Z_T)
      (impedanceToScattering Z₀ Z_I) (impedanceToScattering Z₀ Z_R) = hGenZ Z Z_T Z_I Z_R := by
  set S := impedanceToScattering Z₀ Z; set Γ_T := impedanceToScattering Z₀ Z_T
  set Θ := impedanceToScattering Z₀ Z_I; set Γ_R := impedanceToScattering Z₀ Z_R
  set M := 1 + Γ_T * blkTT (sTilde S Γ_T Θ Γ_R) + blkTT (sTilde S Γ_T Θ Γ_R)
  have hM := isUnit_det_one_add_mul_blkTT_sTilde hZ₀ hZ hZZ₀ hZT hZI hZR hdetZ hTT
  have hmul :
      hGenS S Γ_T Θ Γ_R * blkTT (zTilde Z Z_T Z_I Z_R) = blkRT (zTilde Z Z_T Z_I Z_R) := by
    rw [hGenS_def, blkTT_zTilde_eq_of_scattering hZ₀ hZ hZZ₀ hZT hZI hZR hdetZ,
      blkRT_zTilde_eq_of_scattering hZ₀ hZ hZZ₀ hZT hZI hZR hdetZ, Matrix.mul_smul]
    congr 1; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc M⁻¹, nonsing_inv_mul _ hM, Matrix.one_mul]
  rw [hGenZ_def, ← hmul, Matrix.mul_assoc, mul_nonsing_inv _ hTT, Matrix.mul_one]
end
end

/-- Exact equivalence between the general `S`- and `Y`-parameter channel matrices. -/
theorem hGenS_eq_hGenY
    (hZ₀ : Z₀ ≠ 0) (hZ : IsUnit Z.det) (hZT : IsUnit Z_T.det)
    (hZI : IsUnit Z_I.det) (hZR : IsUnit Z_R.det)
    (hZZ₀ : IsUnit (Z + Z₀ • 1).det) (hZTZ₀ : IsUnit (Z_T + Z₀ • 1).det)
    (hZIZ₀ : IsUnit (Z_I + Z₀ • 1).det) (hZRZ₀ : IsUnit (Z_R + Z₀ • 1).det)
    (hdetZ : IsUnit (1 + blockDiag3 Z_T Z_I Z_R * Z⁻¹).det)
    (hTT : IsUnit (blkTT (zTilde Z Z_T Z_I Z_R)).det) :
    hGenS (impedanceToScattering Z₀ Z) (impedanceToScattering Z₀ Z_T)
      (impedanceToScattering Z₀ Z_I) (impedanceToScattering Z₀ Z_R) =
      hGenY Z⁻¹ Z_T⁻¹ Z_I⁻¹ Z_R⁻¹ :=
  (hGenS_eq_hGenZ hZ₀ hZ hZZ₀ hZTZ₀ hZIZ₀ hZRZ₀ hdetZ hTT).trans
    (hGenY_eq_hGenZ hZ hZT hZI hZR hdetZ hTT).symm

private theorem isUnit_det_scatteringToImpedance_add_smul_one {ι : Type*} [Fintype ι]
    [DecidableEq ι] {Z₀ : ℂ} (hZ₀ : Z₀ ≠ 0) {M : Matrix ι ι ℂ} (hM : IsUnit (1 - M).det) :
    IsUnit (scatteringToImpedance Z₀ M + Z₀ • 1).det := by
  rw [scatteringToImpedance_eq_two_mul_inv_sub hM, sub_add_cancel]
  exact isUnit_det_smul_of_isUnit (mul_ne_zero two_ne_zero hZ₀)
    (by rw [det_nonsing_inv]; exact hM.ringInverse)

/-- Converse equivalence between the general `Z`- and `S`-parameter channel matrices. -/
theorem hGenZ_scatteringToImpedance_eq_hGenS
    {S : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ}
    {Γ_T : Matrix ιT ιT ℂ} {Θ : Matrix ιI ιI ℂ} {Γ_R : Matrix ιR ιR ℂ}
    (hZ₀ : Z₀ ≠ 0)
    (h1subS : IsUnit (1 - S).det) (h1addS : IsUnit (1 + S).det)
    (h1subΓT : IsUnit (1 - Γ_T).det) (h1subΘ : IsUnit (1 - Θ).det)
    (h1subΓR : IsUnit (1 - Γ_R).det)
    (hdetS : IsUnit (1 - blockDiag3 Γ_T Θ Γ_R * S).det)
    (hM : IsUnit (1 + Γ_T * blkTT (sTilde S Γ_T Θ Γ_R) + blkTT (sTilde S Γ_T Θ Γ_R)).det) :
    hGenZ (scatteringToImpedance Z₀ S) (scatteringToImpedance Z₀ Γ_T)
      (scatteringToImpedance Z₀ Θ) (scatteringToImpedance Z₀ Γ_R) = hGenS S Γ_T Θ Γ_R := by
  set Z := scatteringToImpedance Z₀ S
  set Z_T := scatteringToImpedance Z₀ Γ_T
  set Z_I := scatteringToImpedance Z₀ Θ
  set Z_R := scatteringToImpedance Z₀ Γ_R
  have hS_eq : impedanceToScattering Z₀ Z = S :=
    impedanceToScattering_scatteringToImpedance hZ₀ h1subS
  have hΓT_eq : impedanceToScattering Z₀ Z_T = Γ_T :=
    impedanceToScattering_scatteringToImpedance hZ₀ h1subΓT
  have hΘ_eq : impedanceToScattering Z₀ Z_I = Θ :=
    impedanceToScattering_scatteringToImpedance hZ₀ h1subΘ
  have hΓR_eq : impedanceToScattering Z₀ Z_R = Γ_R :=
    impedanceToScattering_scatteringToImpedance hZ₀ h1subΓR
  have hZ : IsUnit Z.det := by
    rw [show Z = Z₀ • ((1 + S) * (1 - S)⁻¹) from scatteringToImpedance_def Z₀ S]
    exact isUnit_det_smul_of_isUnit hZ₀
      (by rw [det_mul, det_nonsing_inv]; exact h1addS.mul h1subS.ringInverse)
  have hZZ₀ : IsUnit (Z + Z₀ • 1).det :=
    isUnit_det_scatteringToImpedance_add_smul_one hZ₀ h1subS
  have hZT : IsUnit (Z_T + Z₀ • 1).det :=
    isUnit_det_scatteringToImpedance_add_smul_one hZ₀ h1subΓT
  have hZI : IsUnit (Z_I + Z₀ • 1).det :=
    isUnit_det_scatteringToImpedance_add_smul_one hZ₀ h1subΘ
  have hZR : IsUnit (Z_R + Z₀ • 1).det :=
    isUnit_det_scatteringToImpedance_add_smul_one hZ₀ h1subΓR
  have hdetZ : IsUnit (1 + blockDiag3 Z_T Z_I Z_R * Z⁻¹).det := by
    have heq := one_add_Z_bar_Z_inv_eq hZ₀ hZ hZZ₀ hZT hZI hZR
    rw [hS_eq, hΓT_eq, hΘ_eq, hΓR_eq] at heq
    rw [heq]
    refine isUnit_det_smul_of_isUnit two_ne_zero ?_
    have h1Γ : IsUnit (1 - blockDiag3 Γ_T Θ Γ_R).det := by
      rw [one_sub_blockDiag3_eq]; exact isUnit_det_blockDiag3 h1subΓT h1subΘ h1subΓR
    rw [det_mul, det_mul, det_nonsing_inv, det_nonsing_inv]
    exact (h1Γ.ringInverse.mul hdetS).mul h1addS.ringInverse
  have hTT : IsUnit (blkTT (zTilde Z Z_T Z_I Z_R)).det := by
    have heq := blkTT_zTilde_eq_of_scattering hZ₀ hZ hZZ₀ hZT hZI hZR hdetZ
    rw [hS_eq, hΓT_eq, hΘ_eq, hΓR_eq] at heq
    rw [heq]
    refine isUnit_det_smul_of_isUnit (inv_ne_zero two_ne_zero) ?_
    rw [det_mul]; exact hM.mul h1subΓT
  have h := hGenS_eq_hGenZ hZ₀ hZ hZZ₀ hZT hZI hZR hdetZ hTT
  rw [hS_eq, hΓT_eq, hΘ_eq, hΓR_eq] at h
  exact h.symm

end ZsEquivalence

end EquivalenceModels

/-! ### Non-Vacuity Witness (Coupled 3-Port Network) -/

/-- Joint satisfiability and non-triviality witness on `Fin 1, Fin 1, Fin 1` (`Z₀ = 1`) with a
coupled impedance matrix `Z` and reactive RIS load `Z_I = i`. -/
theorem generalModel_nonvacuity_witness :
    ∃ (Z : Matrix (PortIdx (Fin 1) (Fin 1) (Fin 1)) (PortIdx (Fin 1) (Fin 1) (Fin 1)) ℂ)
      (Z_T Z_I Z_R : Matrix (Fin 1) (Fin 1) ℂ) (v i a b : PortIdx (Fin 1) (Fin 1) (Fin 1) → ℂ),
      IsUnit Z.det ∧ IsUnit Z_T.det ∧ IsUnit Z_I.det ∧ IsUnit Z_R.det ∧
      IsUnit (Z + (1 : ℂ) • 1).det ∧ IsUnit (Z_T + (1 : ℂ) • 1).det ∧
      IsUnit (Z_I + (1 : ℂ) • 1).det ∧ IsUnit (Z_R + (1 : ℂ) • 1).det ∧
      IsUnit (1 + blockDiag3 Z_T Z_I Z_R * Z⁻¹).det ∧ IsUnit (blkTT (zTilde Z Z_T Z_I Z_R)).det ∧
      IsUnit (1 + blockDiag3 Z_T⁻¹ Z_I⁻¹ Z_R⁻¹ * (Z⁻¹)⁻¹).det ∧
      IsUnit (blkTT (yTilde Z⁻¹ Z_T⁻¹ Z_I⁻¹ Z_R⁻¹) - 1).det ∧
      IsUnit (1 - blockDiag3 (impedanceToScattering 1 Z_T) (impedanceToScattering 1 Z_I)
        (impedanceToScattering 1 Z_R) * impedanceToScattering 1 Z).det ∧
      IsUnit (1 + impedanceToScattering 1 Z_T * blkTT (sTilde (impedanceToScattering 1 Z)
          (impedanceToScattering 1 Z_T) (impedanceToScattering 1 Z_I) (impedanceToScattering 1 Z_R))
        + blkTT (sTilde (impedanceToScattering 1 Z) (impedanceToScattering 1 Z_T)
          (impedanceToScattering 1 Z_I) (impedanceToScattering 1 Z_R))).det ∧
      IsUnit (impedanceToScattering 1 Z).det ∧
      hGenZ Z Z_T Z_I Z_R = hGenY Z⁻¹ Z_T⁻¹ Z_I⁻¹ Z_R⁻¹ ∧
      hGenS (impedanceToScattering 1 Z) (impedanceToScattering 1 Z_T)
        (impedanceToScattering 1 Z_I) (impedanceToScattering 1 Z_R) = hGenZ Z Z_T Z_I Z_R ∧
      hGenS (impedanceToScattering 1 Z) (impedanceToScattering 1 Z_T)
        (impedanceToScattering 1 Z_I) (impedanceToScattering 1 Z_R) =
        hGenY Z⁻¹ Z_T⁻¹ Z_I⁻¹ Z_R⁻¹ ∧ hGenZ Z Z_T Z_I Z_R ≠ 0 ∧
      SatisfiesImpedanceModel Z Z_T Z_I Z_R (fun _ ↦ 1) v i ∧
      SatisfiesAdmittanceModel Z⁻¹ Z_T⁻¹ Z_I⁻¹ Z_R⁻¹ (Z_T⁻¹ *ᵥ fun _ ↦ 1) v i ∧
      SatisfiesScatteringModel (impedanceToScattering 1 Z) (impedanceToScattering 1 Z_T)
        (impedanceToScattering 1 Z_I) (impedanceToScattering 1 Z_R)
        (((2 : ℂ)⁻¹ • ((1 : Matrix (Fin 1) (Fin 1) ℂ) - impedanceToScattering 1 Z_T)) *ᵥ
          fun _ ↦ 1) a b := by
  let m : ℂ → Matrix (Fin 1) (Fin 1) ℂ := fun c ↦ Matrix.of fun _ _ ↦ c
  have hm_add (a b : ℂ) : m a + m b = m (a + b) := rfl
  have hm_smul (c a : ℂ) : c • m a = m (c * a) := rfl
  have hm_mul (a b : ℂ) : m a * m b = m (a * b) := by ext; simp [m, Matrix.mul_apply]
  have hm_one : (1 : Matrix (Fin 1) (Fin 1) ℂ) = m 1 := by ext i j; fin_cases i; fin_cases j; rfl
  have hm_zero : (0 : Matrix (Fin 1) (Fin 1) ℂ) = m 0 := rfl
  have hm_isUnit {c : ℂ} (hc : c ≠ 0) : IsUnit (m c).det := by
    rw [det_fin_one]; exact isUnit_iff_ne_zero.mpr hc
  have hre_ne {z : ℂ} (hz : z.re ≠ 0) : z ≠ 0 := fun h ↦ hz (by rw [h, Complex.zero_re])
  let blkSym (a b : ℂ) := block3Mat (m a) (m b) (m b) (m b) (m a) (m b) (m b) (m b) (m a)
  have hsym_isUnit (a b : ℂ) (hs : a * (a + b) - 2 * b * b ≠ 0) : IsUnit (blkSym a b).det := by
    refine isUnit_det_of_right_inverse (B := (a * (a + b) - 2 * b * b)⁻¹ • blkSym (a + b) (-b)) ?_
    rw [Matrix.mul_smul, inv_smul_eq_iff₀ hs, block3Mat_mul, ← block3Mat_one, hm_one, hm_zero,
      block3Mat_smul]
    simp only [hm_mul, hm_add, hm_smul]; congr 1 <;> apply congr_arg m <;> ring
  have hsym_shift (a b : ℂ) (heq : 3 + a = b) (hs : b * (b + 1) - 2 ≠ 0) :
      IsUnit (blkSym 3 1 + a • 1).det := by
    rw [show blkSym 3 1 + a • (1 : Matrix _ _ ℂ) = blkSym b 1 by
      rw [← block3Mat_one, block3Mat_smul, hm_one, hm_zero, block3Mat_add]
      simp only [hm_smul, mul_one, mul_zero, hm_add, add_zero, heq]; rfl]
    exact hsym_isUnit b 1 (by simpa using hs)
  let Z := blkSym 3 1; let Z_T := m 2; let Z_I := m Complex.I; let Z_R := m 3
  let denom : ℂ := 78 + 29 * Complex.I; have hdenom : denom ≠ 0 := hre_ne (by norm_num [denom])
  let ZZbarM := block3Mat (m (17 + 6 * Complex.I)) (m (-5)) (m (-2 - Complex.I))
    (m (-5)) (m 29) (m (-4)) (m (-2 - Complex.I)) (m (-4)) (m (14 + 5 * Complex.I))
  have hZ : IsUnit Z.det := hsym_isUnit 3 1 (by norm_num)
  have hZZ₀ : IsUnit (Z + (1 : ℂ) • 1).det := hsym_shift 1 4 (by norm_num) (by norm_num)
  have hZm1 : IsUnit (Z - (1 : ℂ) • 1).det := by
    rw [sub_eq_add_neg, ← neg_smul]; exact hsym_shift (-1) 2 (by norm_num) (by norm_num)
  have hS : IsUnit (impedanceToScattering 1 Z).det := by
    rw [impedanceToScattering_def, det_mul, det_nonsing_inv]; exact IsUnit.mul hZZ₀.ringInverse hZm1
  have hm_add1 {c : ℂ} (hc : c + 1 ≠ 0) : IsUnit (m c + (1 : ℂ) • 1).det := by
    rw [one_smul, hm_one, hm_add]; exact hm_isUnit hc
  have hZT := hm_isUnit (by norm_num : (2 : ℂ) ≠ 0); have hZI := hm_isUnit Complex.I_ne_zero
  have hZR := hm_isUnit (by norm_num : (3 : ℂ) ≠ 0)
  have hZTZ₀ := hm_add1 (by norm_num : (2 : ℂ) + 1 ≠ 0)
  have hZIZ₀ := hm_add1 (hre_ne (by norm_num : (Complex.I + 1).re ≠ 0))
  have hZRZ₀ := hm_add1 (by norm_num : (3 : ℂ) + 1 ≠ 0)
  have hZZbar_mul : (Z + blockDiag3 Z_T Z_I Z_R) * (denom⁻¹ • ZZbarM) = 1 := by
    dsimp only [Z, Z_T, Z_I, Z_R, blkSym, ZZbarM]
    rw [blockDiag3_def, hm_zero, block3Mat_add, Matrix.mul_smul, inv_smul_eq_iff₀ hdenom,
      block3Mat_mul, ← block3Mat_one, hm_one, hm_zero, block3Mat_smul]
    simp only [hm_add, hm_mul, hm_smul]
    congr 1 <;> apply congr_arg m <;> (apply Complex.ext <;> simp [denom] <;> norm_num)
  have hdetZ_mul : (1 + blockDiag3 Z_T Z_I Z_R * Z⁻¹) * (Z * (denom⁻¹ • ZZbarM)) = 1 := by
    rw [add_mul, Matrix.one_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Z⁻¹,
      nonsing_inv_mul _ hZ, Matrix.one_mul, ← add_mul, hZZbar_mul]
  have hdetZ := isUnit_det_of_right_inverse hdetZ_mul
  have hzTilde_eq : zTilde Z Z_T Z_I Z_R = denom⁻¹ • (Z * ZZbarM) := by
    rw [zTilde_def, inv_eq_right_inv hdetZ_mul, Matrix.mul_smul]
  have hTT_eq : blkTT (zTilde Z Z_T Z_I Z_R) = m ((44 + 17 * Complex.I) / denom) := by
    rw [hzTilde_eq, blkTT_smul, block3Mat_mul, blkTT_block3Mat]
    simp only [hm_mul, hm_add, hm_smul]; apply congr_arg m
    apply Complex.ext <;> simp [denom, div_eq_inv_mul] <;> ring
  have hRT_eq : blkRT (zTilde Z Z_T Z_I Z_R) = m ((6 + 3 * Complex.I) / denom) := by
    rw [hzTilde_eq, blkRT_smul, block3Mat_mul, blkRT_block3Mat]
    simp only [hm_mul, hm_add, hm_smul]; apply congr_arg m
    apply Complex.ext <;> simp [denom, div_eq_inv_mul] <;> ring
  have hTT : IsUnit (blkTT (zTilde Z Z_T Z_I Z_R)).det := by
    rw [hTT_eq]; exact hm_isUnit (div_ne_zero (hre_ne (by norm_num)) hdenom)
  have hGenZ_ne : hGenZ Z Z_T Z_I Z_R ≠ 0 := by
    have h44 : (44 + 17 * Complex.I) ≠ 0 := hre_ne (by norm_num)
    rw [hGenZ_def, hRT_eq, hTT_eq, show (m ((44 + 17 * Complex.I) / denom))⁻¹ =
        m (denom / (44 + 17 * Complex.I)) from inv_eq_right_inv (by
      rw [hm_mul, div_mul_div_cancel₀ hdenom, div_self h44, hm_one]),
      hm_mul, div_mul_div_cancel₀ hdenom]
    intro h; exact div_ne_zero (hre_ne (by norm_num : (6 + 3 * Complex.I).re ≠ 0)) h44
      (by simpa [m] using congr_fun (congr_fun h 0) 0)
  let v := zTilde Z Z_T Z_I Z_R *ᵥ vec3 (fun _ ↦ 1) 0 0
  let i := Z⁻¹ *ᵥ v; let a := incidentWaveOfVI 1 v i; let b := reflectedWaveOfVI 1 v i
  have hZsat : SatisfiesImpedanceModel Z Z_T Z_I Z_R (fun _ ↦ 1) v i :=
    (satisfiesImpedanceModel_iff_universal hZ Z_T Z_I Z_R (fun _ ↦ 1) v i).mpr
      ((satisfiesUniversalFramework_iff_inv _ _ _ _ _ _ _ (by simpa [← blockDiag3_neg] using
        hdetZ)).mpr ⟨by simp [v, aTilde_def, ← blockDiag3_neg, zTilde_def], rfl⟩)
  exact ⟨Z, Z_T, Z_I, Z_R, v, i, a, b, hZ, hZT, hZI, hZR, hZZ₀, hZTZ₀, hZIZ₀, hZRZ₀, hdetZ, hTT,
    isUnit_det_one_add_blockDiag3_inv_mul hZ hZT hZI hZR hdetZ,
    isUnit_det_blkTT_yTilde_inv_sub_one hZ hZT hZI hZR hdetZ hTT,
    isUnit_det_one_sub_blockDiag3_mul_scattering one_ne_zero hZ hZZ₀ hZTZ₀ hZIZ₀ hZRZ₀ hdetZ,
    isUnit_det_one_add_mul_blkTT_sTilde one_ne_zero hZ hZZ₀ hZTZ₀ hZIZ₀ hZRZ₀ hdetZ hTT, hS,
    (hGenY_eq_hGenZ hZ hZT hZI hZR hdetZ hTT).symm,
    hGenS_eq_hGenZ one_ne_zero hZ hZZ₀ hZTZ₀ hZIZ₀ hZRZ₀ hdetZ hTT,
    hGenS_eq_hGenY one_ne_zero hZ hZT hZI hZR hZZ₀ hZTZ₀ hZIZ₀ hZRZ₀ hdetZ hTT, hGenZ_ne, hZsat,
    (impedance_iff_admittance_model hZ hZT hZI hZR (fun _ ↦ 1) v i).mp hZsat,
    (impedance_iff_scattering_model one_ne_zero hZZ₀ hZTZ₀ hZIZ₀ hZRZ₀ _ a b).mp
      (by rwa [voltageOfWaves_wavesOfVI, currentOfWaves_wavesOfVI one_ne_zero])⟩

end Papers.arxiv_2311_10561
