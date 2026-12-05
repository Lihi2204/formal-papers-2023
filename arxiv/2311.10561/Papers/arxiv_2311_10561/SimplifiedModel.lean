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
public import Papers.arxiv_2311_10561.UnilateralModel
public import Papers.arxiv_2311_10561.SisoScaling
public import Mathlib.Analysis.Matrix.Normed

/-!
# Simplified RIS-Aided Channel Models, Parameter Mappings, and Structural Scattering

Formalizes Table II (`tab:summary`, rows A2–A4, lines 817–837) and Section V
(`sec:model-simplified2`, lines 846–993) of *A Universal Framework for Multiport Network Analysis of
Reconfigurable Intelligent Surfaces* (`arXiv:2311.10561v2`), all proved under standard Lean axioms.

## Main declarations

- **Assumptions A2–A4**: `IsMatchedUncoupledTXRX_{Z,Y,S}`, `IsMatchedUncoupledRIS_{Z,Y,S}`,
  `loadImpedance_inv_eq`, `loadImpedance_inv_eq_iff`, `loadImpedance_scattering_eq_zero`,
  `loadImpedance_scattering_eq_zero_iff`, and automatic diagonal invertibility.
- **Simplified channels & mappings**: `hSimp{Z,Y,S}{Mc,}` (`eq:Hsimp-z-mc`–`eq:Hsimp-s`),
  `hUni*`/`hGen*` reductions, `hSimpZ_openCircuit_tendsto`, `eq:YRI-YIT-mc`–`eq:SRT`.
- **Widely-used model, Neumann bounds & structural scattering**: `widelyUsedChannel` (`eq:Hij`,
  `eq:H`), `inv_one_sub_sub_one_add`, `scatteringToImpedance_sub_firstOrderApprox` (`eq:Z`),
  `blkRT_scattering_sub_firstOrder` (`eq:SRT-approx`),
  `isUnit_det_one_sub_of_frobenius_norm_lt_one`, `frobenius_norm_inv_one_sub_le`,
  `frobenius_norm_inv_one_sub_sub_one_add_le`, `tendsto_norm_inv_one_sub_sub_one_add_zero`,
  `tendsto_inv_one_sub_sub_one_add_zero`, `blkRT_scattering_of_obstructed`,
  `structuralScattering_nonzero_witness`, and SISO bridges.

## Source correspondence

- `main.tex`, Table II (`tab:summary`, rows A2–A4, lines 817–837) and Section V
  (`sec:model-simplified2`, lines 846–993), equations `eq:Hsimp-z-mc`–`eq:hprime`.

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2311_10561
open Matrix
open scoped Topology

/-! ### Private Matrix Algebra Helpers -/

private theorem isUnit_det_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ℂ}
    (hc : c ≠ 0) : IsUnit (c • (1 : Matrix ι ι ℂ)).det := by
  rw [det_smul, det_one, mul_one]; exact (isUnit_iff_ne_zero.mpr hc).pow _
private theorem isUnit_det_smul_add_smul {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ℂ}
    (hc : c ≠ 0) : IsUnit (c • (1 : Matrix ι ι ℂ) + c • 1).det := by
  rw [← two_smul ℂ, smul_smul]; exact isUnit_det_smul_one (mul_ne_zero two_ne_zero hc)
private theorem inv_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ℂ} (hc : c ≠ 0) :
    (c • (1 : Matrix ι ι ℂ))⁻¹ = c⁻¹ • 1 := inv_eq_right_inv (by
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ hc, one_smul, Matrix.one_mul])
private theorem inv_two_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ℂ} (hc : c ≠ 0) :
    (c • (1 : Matrix ι ι ℂ) + c • 1)⁻¹ = (2 * c)⁻¹ • 1 := by
  rw [← two_smul ℂ, smul_smul, inv_smul_one (mul_ne_zero two_ne_zero hc)]
private theorem matrix_inv_eq_inv_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℂ}
    (hA : IsUnit A.det) (hB : IsUnit B.det) : A⁻¹ = B⁻¹ ↔ A = B :=
  ⟨fun h ↦ by rw [← nonsing_inv_nonsing_inv A hA, ← nonsing_inv_nonsing_inv B hB, h],
   congrArg Inv.inv⟩
private theorem impedanceToScattering_eq_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Z₀ : ℂ} {A : Matrix ι ι ℂ} (hA : IsUnit (A + Z₀ • 1).det) :
    impedanceToScattering Z₀ A = 0 ↔ A = Z₀ • 1 := by
  rw [impedanceToScattering_def]
  refine ⟨fun h ↦ sub_eq_zero.mp ?_, fun h ↦ by rw [h, sub_self, Matrix.mul_zero]⟩
  have h0 : (A + Z₀ • 1) * ((A + Z₀ • 1)⁻¹ * (A - Z₀ • 1)) = 0 := by rw [h, Matrix.mul_zero]
  rwa [← Matrix.mul_assoc, mul_nonsing_inv _ hA, Matrix.one_mul] at h0
private theorem impedanceToScattering_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι] (Z₀ : ℂ) :
    impedanceToScattering Z₀ (Z₀ • (1 : Matrix ι ι ℂ)) = 0 := by
  rw [impedanceToScattering_def, sub_self, Matrix.mul_zero]
private theorem inv_add_inv_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι] {Z₀ : ℂ}
    (hZ₀ : Z₀ ≠ 0) {Z_I : Matrix ι ι ℂ} (hZI : IsUnit Z_I.det) (hZIZ₀ : IsUnit (Z_I + Z₀ • 1).det) :
    (Z_I⁻¹ + Z₀⁻¹ • 1)⁻¹ = Z₀ • (1 - Z₀ • (Z_I + Z₀ • 1)⁻¹) := by
  have hadd : Z_I⁻¹ + Z₀⁻¹ • (1 : Matrix ι ι ℂ) = Z₀⁻¹ • (Z_I⁻¹ * (Z_I + Z₀ • 1)) := by
    rw [Matrix.mul_add, nonsing_inv_mul _ hZI, mul_smul_comm, Matrix.mul_one, smul_add, smul_smul,
      inv_mul_cancel₀ hZ₀, one_smul, add_comm]
  have hsub : 1 - Z₀ • (Z_I + Z₀ • 1)⁻¹ = (Z_I + Z₀ • 1)⁻¹ * Z_I := sub_eq_iff_eq_add.mpr <| by
    have h1 := (nonsing_inv_mul _ hZIZ₀).symm
    rwa [Matrix.mul_add, mul_smul_comm, Matrix.mul_one] at h1
  rw [hadd, hsub]; apply inv_eq_right_inv
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀ hZ₀, one_smul]
  simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (Z_I + Z₀ • 1), mul_nonsing_inv _ hZIZ₀,
    Matrix.one_mul, nonsing_inv_mul _ hZI]

/-! ### 1. Table II Assumptions A2, A3, A4 and Z ↔ Y ↔ S Characterizations -/

section AssumptionsA2A3A4
variable {ιT ιI ιR : Type*}

/-- Assumption A2 in `Z`-parameters: `Z_TT = Z₀ I` and `Z_RR = Z₀ I` (Table II row A2). -/
def IsMatchedUncoupledTXRX_Z [DecidableEq ιT] [DecidableEq ιR] (Z₀ : ℂ)
    (Z : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ) : Prop :=
  blkTT Z = Z₀ • 1 ∧ blkRR Z = Z₀ • 1
theorem isMatchedUncoupledTXRX_Z_def [DecidableEq ιT] [DecidableEq ιR] (Z₀ : ℂ)
    (Z : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ) :
    IsMatchedUncoupledTXRX_Z Z₀ Z ↔ blkTT Z = Z₀ • 1 ∧ blkRR Z = Z₀ • 1 := Iff.rfl
/-- Assumption A2 in `Y`-parameters: `Y_TT = Y₀ I` and `Y_RR = Y₀ I` (Table II row A2). -/
def IsMatchedUncoupledTXRX_Y [DecidableEq ιT] [DecidableEq ιR] (Y₀ : ℂ)
    (Y : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ) : Prop :=
  blkTT Y = Y₀ • 1 ∧ blkRR Y = Y₀ • 1
theorem isMatchedUncoupledTXRX_Y_def [DecidableEq ιT] [DecidableEq ιR] (Y₀ : ℂ)
    (Y : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ) :
    IsMatchedUncoupledTXRX_Y Y₀ Y ↔ blkTT Y = Y₀ • 1 ∧ blkRR Y = Y₀ • 1 := Iff.rfl
/-- Assumption A2 in `S`-parameters: `S_TT = 0` and `S_RR = 0` (Table II row A2). -/
def IsMatchedUncoupledTXRX_S (S : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ) : Prop :=
  blkTT S = 0 ∧ blkRR S = 0
theorem isMatchedUncoupledTXRX_S_def (S : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ) :
    IsMatchedUncoupledTXRX_S S ↔ blkTT S = 0 ∧ blkRR S = 0 := Iff.rfl
/-- Assumption A4 in `Z`-parameters: `Z_II = Z₀ I` (Table II row A4). -/
def IsMatchedUncoupledRIS_Z [DecidableEq ιI] (Z₀ : ℂ)
    (Z : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ) : Prop := blkII Z = Z₀ • 1
theorem isMatchedUncoupledRIS_Z_def [DecidableEq ιI] (Z₀ : ℂ)
    (Z : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ) :
    IsMatchedUncoupledRIS_Z Z₀ Z ↔ blkII Z = Z₀ • 1 := Iff.rfl
/-- Assumption A4 in `Y`-parameters: `Y_II = Y₀ I` (Table II row A4). -/
def IsMatchedUncoupledRIS_Y [DecidableEq ιI] (Y₀ : ℂ)
    (Y : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ) : Prop := blkII Y = Y₀ • 1
theorem isMatchedUncoupledRIS_Y_def [DecidableEq ιI] (Y₀ : ℂ)
    (Y : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ) :
    IsMatchedUncoupledRIS_Y Y₀ Y ↔ blkII Y = Y₀ • 1 := Iff.rfl
/-- Assumption A4 in `S`-parameters: `S_II = 0` (Table II row A4). -/
def IsMatchedUncoupledRIS_S (S : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ) : Prop :=
  blkII S = 0
theorem isMatchedUncoupledRIS_S_def (S : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ) :
    IsMatchedUncoupledRIS_S S ↔ blkII S = 0 := Iff.rfl

section AutoInvertibility
variable {Z₀ : ℂ} {Z : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ}
theorem isUnit_det_blkTT_of_matchedUncoupledTXRX [Fintype ιT] [DecidableEq ιT] [DecidableEq ιR]
    (hZ₀ : Z₀ ≠ 0) (hA2 : IsMatchedUncoupledTXRX_Z Z₀ Z) : IsUnit (blkTT Z).det := by
  rw [(isMatchedUncoupledTXRX_Z_def Z₀ Z).mp hA2 |>.1]; exact isUnit_det_smul_one hZ₀
theorem isUnit_det_blkRR_of_matchedUncoupledTXRX [Fintype ιR] [DecidableEq ιT] [DecidableEq ιR]
    (hZ₀ : Z₀ ≠ 0) (hA2 : IsMatchedUncoupledTXRX_Z Z₀ Z) : IsUnit (blkRR Z).det := by
  rw [(isMatchedUncoupledTXRX_Z_def Z₀ Z).mp hA2 |>.2]; exact isUnit_det_smul_one hZ₀
theorem isUnit_det_blkTT_add_smul_of_matchedUncoupledTXRX [Fintype ιT] [DecidableEq ιT]
    [DecidableEq ιR] (hZ₀ : Z₀ ≠ 0) (hA2 : IsMatchedUncoupledTXRX_Z Z₀ Z) :
    IsUnit (blkTT Z + Z₀ • 1).det := by
  rw [(isMatchedUncoupledTXRX_Z_def Z₀ Z).mp hA2 |>.1]; exact isUnit_det_smul_add_smul hZ₀
theorem isUnit_det_blkRR_add_smul_of_matchedUncoupledTXRX [Fintype ιR] [DecidableEq ιT]
    [DecidableEq ιR] (hZ₀ : Z₀ ≠ 0) (hA2 : IsMatchedUncoupledTXRX_Z Z₀ Z) :
    IsUnit (blkRR Z + Z₀ • 1).det := by
  rw [(isMatchedUncoupledTXRX_Z_def Z₀ Z).mp hA2 |>.2]; exact isUnit_det_smul_add_smul hZ₀
theorem isUnit_det_blkII_of_matchedUncoupledRIS [Fintype ιI] [DecidableEq ιI]
    (hZ₀ : Z₀ ≠ 0) (hA4 : IsMatchedUncoupledRIS_Z Z₀ Z) : IsUnit (blkII Z).det := by
  rw [(isMatchedUncoupledRIS_Z_def Z₀ Z).mp hA4]; exact isUnit_det_smul_one hZ₀
theorem isUnit_det_blkII_add_smul_of_matchedUncoupledRIS [Fintype ιI] [DecidableEq ιI]
    (hZ₀ : Z₀ ≠ 0) (hA4 : IsMatchedUncoupledRIS_Z Z₀ Z) : IsUnit (blkII Z + Z₀ • 1).det := by
  rw [(isMatchedUncoupledRIS_Z_def Z₀ Z).mp hA4]; exact isUnit_det_smul_add_smul hZ₀
end AutoInvertibility

section EquivTXRXAndRIS
variable [Fintype ιT] [Fintype ιI] [Fintype ιR] [DecidableEq ιT] [DecidableEq ιI] [DecidableEq ιR]
  {Z₀ : ℂ} {Z : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ}
/-- Equivalence of A2 in `Y`- and `Z`-parameters under A1 and invertible diagonal blocks. -/
theorem isMatchedUncoupledTXRX_Y_inv_iff (hZ : IsUnilateralBlock Z) (hZ₀ : Z₀ ≠ 0)
    (hTT : IsUnit (blkTT Z).det) (hII : IsUnit (blkII Z).det) (hRR : IsUnit (blkRR Z).det) :
    IsMatchedUncoupledTXRX_Y Z₀⁻¹ Z⁻¹ ↔ IsMatchedUncoupledTXRX_Z Z₀ Z := by
  rw [isMatchedUncoupledTXRX_Y_def, isMatchedUncoupledTXRX_Z_def,
    blkTT_inv_of_isUnilateralBlock hZ hTT hII hRR, blkRR_inv_of_isUnilateralBlock hZ hTT hII hRR,
    ← inv_smul_one (ι := ιT) hZ₀, ← inv_smul_one (ι := ιR) hZ₀,
    matrix_inv_eq_inv_iff hTT (isUnit_det_smul_one hZ₀),
    matrix_inv_eq_inv_iff hRR (isUnit_det_smul_one hZ₀)]
/-- Under A1 and `Z₀ ≠ 0`, A2 in `Z`-parameters implies A2 in `Y`-parameters (`Y₀ = Z₀⁻¹`). -/
theorem isMatchedUncoupledTXRX_Y_inv_of_Z (hZ : IsUnilateralBlock Z) (hZ₀ : Z₀ ≠ 0)
    (hII : IsUnit (blkII Z).det) (hA2 : IsMatchedUncoupledTXRX_Z Z₀ Z) :
    IsMatchedUncoupledTXRX_Y Z₀⁻¹ Z⁻¹ :=
  (isMatchedUncoupledTXRX_Y_inv_iff hZ hZ₀ (isUnit_det_blkTT_of_matchedUncoupledTXRX hZ₀ hA2) hII
    (isUnit_det_blkRR_of_matchedUncoupledTXRX hZ₀ hA2)).mpr hA2
/-- Equivalence of A2 in `S`- and `Z`-parameters under A1 and invertible `Z_ii + Z₀ I`. -/
theorem isMatchedUncoupledTXRX_S_scattering_iff (hZ : IsUnilateralBlock Z)
    (hTT : IsUnit (blkTT Z + Z₀ • 1).det) (hII : IsUnit (blkII Z + Z₀ • 1).det)
    (hRR : IsUnit (blkRR Z + Z₀ • 1).det) :
    IsMatchedUncoupledTXRX_S (impedanceToScattering Z₀ Z) ↔ IsMatchedUncoupledTXRX_Z Z₀ Z := by
  rw [isMatchedUncoupledTXRX_S_def, isMatchedUncoupledTXRX_Z_def,
    blkTT_impedanceToScattering_of_isUnilateralBlock Z₀ hZ hTT hII hRR,
    blkRR_impedanceToScattering_of_isUnilateralBlock Z₀ hZ hTT hII hRR,
    impedanceToScattering_eq_zero_iff hTT, impedanceToScattering_eq_zero_iff hRR]
/-- Under A1 and `Z₀ ≠ 0`, A2 in `Z`-parameters implies A2 in `S`-parameters. -/
theorem isMatchedUncoupledTXRX_S_scattering_of_Z (hZ : IsUnilateralBlock Z) (hZ₀ : Z₀ ≠ 0)
    (hII : IsUnit (blkII Z + Z₀ • 1).det) (hA2 : IsMatchedUncoupledTXRX_Z Z₀ Z) :
    IsMatchedUncoupledTXRX_S (impedanceToScattering Z₀ Z) :=
  (isMatchedUncoupledTXRX_S_scattering_iff hZ
    (isUnit_det_blkTT_add_smul_of_matchedUncoupledTXRX hZ₀ hA2) hII
    (isUnit_det_blkRR_add_smul_of_matchedUncoupledTXRX hZ₀ hA2)).mpr hA2
/-- Equivalence of A4 in `Y`- and `Z`-parameters under A1 and invertible diagonal blocks. -/
theorem isMatchedUncoupledRIS_Y_inv_iff (hZ : IsUnilateralBlock Z) (hZ₀ : Z₀ ≠ 0)
    (hTT : IsUnit (blkTT Z).det) (hII : IsUnit (blkII Z).det) (hRR : IsUnit (blkRR Z).det) :
    IsMatchedUncoupledRIS_Y Z₀⁻¹ Z⁻¹ ↔ IsMatchedUncoupledRIS_Z Z₀ Z := by
  rw [isMatchedUncoupledRIS_Y_def, isMatchedUncoupledRIS_Z_def,
    blkII_inv_of_isUnilateralBlock hZ hTT hII hRR, ← inv_smul_one hZ₀,
    matrix_inv_eq_inv_iff hII (isUnit_det_smul_one hZ₀)]
/-- Under A1 and `Z₀ ≠ 0`, A4 in `Z`-parameters implies A4 in `Y`-parameters (`Y₀ = Z₀⁻¹`). -/
theorem isMatchedUncoupledRIS_Y_inv_of_Z (hZ : IsUnilateralBlock Z) (hZ₀ : Z₀ ≠ 0)
    (hTT : IsUnit (blkTT Z).det) (hRR : IsUnit (blkRR Z).det)
    (hA4 : IsMatchedUncoupledRIS_Z Z₀ Z) : IsMatchedUncoupledRIS_Y Z₀⁻¹ Z⁻¹ :=
  (isMatchedUncoupledRIS_Y_inv_iff hZ hZ₀ hTT (isUnit_det_blkII_of_matchedUncoupledRIS hZ₀ hA4)
    hRR).mpr hA4
/-- Equivalence of A4 in `S`- and `Z`-parameters under A1 and invertible `Z_ii + Z₀ I`. -/
theorem isMatchedUncoupledRIS_S_scattering_iff (hZ : IsUnilateralBlock Z)
    (hTT : IsUnit (blkTT Z + Z₀ • 1).det) (hII : IsUnit (blkII Z + Z₀ • 1).det)
    (hRR : IsUnit (blkRR Z + Z₀ • 1).det) :
    IsMatchedUncoupledRIS_S (impedanceToScattering Z₀ Z) ↔ IsMatchedUncoupledRIS_Z Z₀ Z := by
  rw [isMatchedUncoupledRIS_S_def, isMatchedUncoupledRIS_Z_def,
    blkII_impedanceToScattering_of_isUnilateralBlock Z₀ hZ hTT hII hRR,
    impedanceToScattering_eq_zero_iff hII]
/-- Under A1 and `Z₀ ≠ 0`, A4 in `Z`-parameters implies A4 in `S`-parameters. -/
theorem isMatchedUncoupledRIS_S_scattering_of_Z (hZ : IsUnilateralBlock Z) (hZ₀ : Z₀ ≠ 0)
    (hTT : IsUnit (blkTT Z + Z₀ • 1).det) (hRR : IsUnit (blkRR Z + Z₀ • 1).det)
    (hA4 : IsMatchedUncoupledRIS_Z Z₀ Z) :
    IsMatchedUncoupledRIS_S (impedanceToScattering Z₀ Z) :=
  (isMatchedUncoupledRIS_S_scattering_iff hZ hTT
    (isUnit_det_blkII_add_smul_of_matchedUncoupledRIS hZ₀ hA4) hRR).mpr hA4
end EquivTXRXAndRIS

section EquivLoad
variable [Fintype ιT] [Fintype ιR] [DecidableEq ιT] [DecidableEq ιR]
  {Z₀ : ℂ} {Z_T : Matrix ιT ιT ℂ} {Z_R : Matrix ιR ιR ℂ}
/-- Assumption A3: `Z_T = Z₀ I ∧ Z_R = Z₀ I` implies `Z_T⁻¹ = Z₀⁻¹ I ∧ Z_R⁻¹ = Z₀⁻¹ I`. -/
theorem loadImpedance_inv_eq (hZ₀ : Z₀ ≠ 0) (hA3 : Z_T = Z₀ • 1 ∧ Z_R = Z₀ • 1) :
    Z_T⁻¹ = Z₀⁻¹ • 1 ∧ Z_R⁻¹ = Z₀⁻¹ • 1 :=
  ⟨by rw [hA3.1, inv_smul_one hZ₀], by rw [hA3.2, inv_smul_one hZ₀]⟩
theorem loadImpedance_inv_eq_iff (hZ₀ : Z₀ ≠ 0) (hZT : IsUnit Z_T.det) (hZR : IsUnit Z_R.det) :
    (Z_T⁻¹ = Z₀⁻¹ • 1 ∧ Z_R⁻¹ = Z₀⁻¹ • 1) ↔ (Z_T = Z₀ • 1 ∧ Z_R = Z₀ • 1) := by
  rw [← inv_smul_one (ι := ιT) hZ₀, ← inv_smul_one (ι := ιR) hZ₀,
    matrix_inv_eq_inv_iff hZT (isUnit_det_smul_one hZ₀),
    matrix_inv_eq_inv_iff hZR (isUnit_det_smul_one hZ₀)]
/-- Assumption A3: `Z_T = Z₀ I ∧ Z_R = Z₀ I` implies `Γ_T = 0 ∧ Γ_R = 0`. -/
theorem loadImpedance_scattering_eq_zero (hA3 : Z_T = Z₀ • 1 ∧ Z_R = Z₀ • 1) :
    impedanceToScattering Z₀ Z_T = 0 ∧ impedanceToScattering Z₀ Z_R = 0 :=
  ⟨by rw [hA3.1, impedanceToScattering_smul_one], by rw [hA3.2, impedanceToScattering_smul_one]⟩
theorem loadImpedance_scattering_eq_zero_iff (hZT : IsUnit (Z_T + Z₀ • 1).det)
    (hZR : IsUnit (Z_R + Z₀ • 1).det) :
    (impedanceToScattering Z₀ Z_T = 0 ∧ impedanceToScattering Z₀ Z_R = 0) ↔
      (Z_T = Z₀ • 1 ∧ Z_R = Z₀ • 1) := by
  rw [impedanceToScattering_eq_zero_iff hZT, impedanceToScattering_eq_zero_iff hZR]
end EquivLoad
end AssumptionsA2A3A4

/-! ### 2. Simplified Channel Models (`eq:Hsimp-z-mc`–`eq:Hsimp-s`) -/

section SimplifiedChannels
variable {ιT ιI ιR : Type*}

/-- Simplified `Z`-parameter channel under A1, A2, A3 with RIS mutual coupling (`eq:Hsimp-z-mc`). -/
def hSimpZMc [Fintype ιI] [DecidableEq ιI] (Z₀ : ℂ)
    (Z : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ) (Z_I : Matrix ιI ιI ℂ) : Matrix ιR ιT ℂ :=
  (2 * Z₀)⁻¹ • (blkRT Z - blkRI Z * (Z_I + blkII Z)⁻¹ * blkIT Z)
theorem hSimpZMc_def [Fintype ιI] [DecidableEq ιI] (Z₀ : ℂ)
    (Z : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ) (Z_I : Matrix ιI ιI ℂ) :
    hSimpZMc Z₀ Z Z_I = (2 * Z₀)⁻¹ • (blkRT Z - blkRI Z * (Z_I + blkII Z)⁻¹ * blkIT Z) := by rfl
/-- Simplified `Z`-parameter channel under A1, A2, A3, and A4 (`eq:Hsimp-z`). -/
def hSimpZ [Fintype ιI] [DecidableEq ιI] (Z₀ : ℂ)
    (Z : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ) (Z_I : Matrix ιI ιI ℂ) : Matrix ιR ιT ℂ :=
  (2 * Z₀)⁻¹ • (blkRT Z - blkRI Z * (Z_I + Z₀ • 1)⁻¹ * blkIT Z)
theorem hSimpZ_def [Fintype ιI] [DecidableEq ιI] (Z₀ : ℂ)
    (Z : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ) (Z_I : Matrix ιI ιI ℂ) :
    hSimpZ Z₀ Z Z_I = (2 * Z₀)⁻¹ • (blkRT Z - blkRI Z * (Z_I + Z₀ • 1)⁻¹ * blkIT Z) := by rfl
/-- Simplified `Y`-parameter channel under A1, A2, A3 with RIS mutual coupling (`eq:Hsimp-y-mc`). -/
def hSimpYMc [Fintype ιI] [DecidableEq ιI] (Y₀ : ℂ)
    (Y : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ) (Y_I : Matrix ιI ιI ℂ) : Matrix ιR ιT ℂ :=
  (2 * Y₀)⁻¹ • (-blkRT Y + blkRI Y * (Y_I + blkII Y)⁻¹ * blkIT Y)
theorem hSimpYMc_def [Fintype ιI] [DecidableEq ιI] (Y₀ : ℂ)
    (Y : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ) (Y_I : Matrix ιI ιI ℂ) :
    hSimpYMc Y₀ Y Y_I = (2 * Y₀)⁻¹ • (-blkRT Y + blkRI Y * (Y_I + blkII Y)⁻¹ * blkIT Y) := by rfl
/-- Simplified `Y`-parameter channel under A1, A2, A3, and A4 (`eq:Hsimp-y`). -/
def hSimpY [Fintype ιI] [DecidableEq ιI] (Y₀ : ℂ)
    (Y : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ) (Y_I : Matrix ιI ιI ℂ) : Matrix ιR ιT ℂ :=
  (2 * Y₀)⁻¹ • (-blkRT Y + blkRI Y * (Y_I + Y₀ • 1)⁻¹ * blkIT Y)
theorem hSimpY_def [Fintype ιI] [DecidableEq ιI] (Y₀ : ℂ)
    (Y : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ) (Y_I : Matrix ιI ιI ℂ) :
    hSimpY Y₀ Y Y_I = (2 * Y₀)⁻¹ • (-blkRT Y + blkRI Y * (Y_I + Y₀ • 1)⁻¹ * blkIT Y) := by rfl
/-- Simplified `S`-parameter channel under A1, A2, A3 with RIS mutual coupling (`eq:Hsimp-s-mc`). -/
def hSimpSMc [Fintype ιI] [DecidableEq ιI]
    (S : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ) (Θ : Matrix ιI ιI ℂ) : Matrix ιR ιT ℂ :=
  blkRT S + blkRI S * (1 - Θ * blkII S)⁻¹ * Θ * blkIT S
theorem hSimpSMc_def [Fintype ιI] [DecidableEq ιI]
    (S : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ) (Θ : Matrix ιI ιI ℂ) :
    hSimpSMc S Θ = blkRT S + blkRI S * (1 - Θ * blkII S)⁻¹ * Θ * blkIT S := by rfl
/-- Simplified `S`-parameter channel under A1, A2, A3, and A4 (`eq:Hsimp-s`). -/
def hSimpS [Fintype ιI] (S : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ)
    (Θ : Matrix ιI ιI ℂ) : Matrix ιR ιT ℂ := blkRT S + blkRI S * Θ * blkIT S
theorem hSimpS_def [Fintype ιI] (S : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ)
    (Θ : Matrix ιI ιI ℂ) : hSimpS S Θ = blkRT S + blkRI S * Θ * blkIT S := by rfl

section ReductionsA4AndLimit
variable [Fintype ιI] [DecidableEq ιI]
theorem hSimpZMc_eq_hSimpZ {Z₀ : ℂ} {Z : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ}
    {Z_I : Matrix ιI ιI ℂ} (hA4 : IsMatchedUncoupledRIS_Z Z₀ Z) :
    hSimpZMc Z₀ Z Z_I = hSimpZ Z₀ Z Z_I := by
  rw [hSimpZMc_def, hSimpZ_def, (isMatchedUncoupledRIS_Z_def Z₀ Z).mp hA4]
theorem hSimpYMc_eq_hSimpY {Y₀ : ℂ} {Y : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ}
    {Y_I : Matrix ιI ιI ℂ} (hA4 : IsMatchedUncoupledRIS_Y Y₀ Y) :
    hSimpYMc Y₀ Y Y_I = hSimpY Y₀ Y Y_I := by
  rw [hSimpYMc_def, hSimpY_def, (isMatchedUncoupledRIS_Y_def Y₀ Y).mp hA4]
theorem hSimpSMc_eq_hSimpS {S : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ}
    {Θ : Matrix ιI ιI ℂ} (hA4 : IsMatchedUncoupledRIS_S S) : hSimpSMc S Θ = hSimpS S Θ := by
  rw [hSimpSMc_def, hSimpS_def, (isMatchedUncoupledRIS_S_def S).mp hA4, Matrix.mul_zero, sub_zero,
    inv_one, Matrix.mul_one]
/-- Open-circuit RIS limit (`main.tex:866`): `hSimpZ Z₀ Z (z • 1) → (2 * Z₀)⁻¹ • blkRT Z`. -/
theorem hSimpZ_openCircuit_tendsto (Z₀ : ℂ) (Z : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ) :
    Filter.Tendsto (fun z : ℂ ↦ hSimpZ Z₀ Z (z • 1))
      (Bornology.cobounded ℂ) (𝓝 ((2 * Z₀)⁻¹ • blkRT Z)) := by
  have hinv := Filter.tendsto_inv₀_cobounded.comp (tendsto_add_const_cobounded Z₀)
  have hmat := ((tendsto_const_nhds (x := blkRT Z)).sub
    (hinv.smul (tendsto_const_nhds (x := blkRI Z * blkIT Z)))).const_smul (2 * Z₀)⁻¹
  rw [zero_smul, sub_zero] at hmat; refine hmat.congr' ?_
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop ‖Z₀‖] with z hz
  rw [hSimpZ_def, ← add_smul, inv_smul_one fun h ↦
    lt_irrefl _ (by rwa [eq_neg_of_add_eq_zero_left h, norm_neg] at hz)]
  simp only [Function.comp_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
end ReductionsA4AndLimit

section ReductionsUniAndGen
variable [Fintype ιT] [Fintype ιI] [Fintype ιR] [DecidableEq ιT] [DecidableEq ιI] [DecidableEq ιR]
  {Z₀ Y₀ : ℂ} {Z Y S : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ}
  {Z_T Y_T Γ_T : Matrix ιT ιT ℂ} {Z_I Y_I Θ : Matrix ιI ιI ℂ} {Z_R Y_R Γ_R : Matrix ιR ιR ℂ}
omit [Fintype ιT] in
theorem hUniY_eq_hSimpYMc (hY₀ : Y₀ ≠ 0) (hA2 : IsMatchedUncoupledTXRX_Y Y₀ Y)
    (hYR : Y_R = Y₀ • 1) : hUniY Y Y_T Y_I Y_R = hSimpYMc Y₀ Y Y_I := by
  rw [hUniY_def, hSimpYMc_def, hYR, (isMatchedUncoupledTXRX_Y_def Y₀ Y).mp hA2 |>.2,
    inv_two_smul_one hY₀, Matrix.smul_mul, Matrix.one_mul]
omit [Fintype ιT] in
theorem hUniY_eq_hSimpY (hY₀ : Y₀ ≠ 0) (hA2 : IsMatchedUncoupledTXRX_Y Y₀ Y)
    (hYR : Y_R = Y₀ • 1) (hA4 : IsMatchedUncoupledRIS_Y Y₀ Y) :
    hUniY Y Y_T Y_I Y_R = hSimpY Y₀ Y Y_I :=
  (hUniY_eq_hSimpYMc hY₀ hA2 hYR).trans (hSimpYMc_eq_hSimpY hA4)
theorem hUniZ_eq_hSimpZMc (hZ₀ : Z₀ ≠ 0) (hA2 : IsMatchedUncoupledTXRX_Z Z₀ Z)
    (hZR : Z_R = Z₀ • 1) : hUniZ Z Z_T Z_I Z_R = hSimpZMc Z₀ Z Z_I := by
  obtain ⟨hZTT, hZRR⟩ := (isMatchedUncoupledTXRX_Z_def Z₀ Z).mp hA2
  rw [hUniZ_def, hSimpZMc_def, hZTT, hZRR, hZR, inv_two_smul_one hZ₀, inv_smul_one hZ₀]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
  congr 1; field_simp [hZ₀]
theorem hUniZ_eq_hSimpZ (hZ₀ : Z₀ ≠ 0) (hA2 : IsMatchedUncoupledTXRX_Z Z₀ Z)
    (hZR : Z_R = Z₀ • 1) (hA4 : IsMatchedUncoupledRIS_Z Z₀ Z) :
    hUniZ Z Z_T Z_I Z_R = hSimpZ Z₀ Z Z_I :=
  (hUniZ_eq_hSimpZMc hZ₀ hA2 hZR).trans (hSimpZMc_eq_hSimpZ hA4)
theorem hUniS_eq_hSimpSMc (hA2 : IsMatchedUncoupledTXRX_S S) (hΓR : Γ_R = 0) :
    hUniS S Γ_T Θ Γ_R = hSimpSMc S Θ := by
  obtain ⟨hSTT, hSRR⟩ := (isMatchedUncoupledTXRX_S_def S).mp hA2
  rw [hUniS_def, hSimpSMc_def, hSTT, hSRR, hΓR]
  simp only [zero_add, add_zero, Matrix.zero_mul, sub_zero, inv_one, Matrix.one_mul, Matrix.mul_one]
theorem hUniS_eq_hSimpS (hA2 : IsMatchedUncoupledTXRX_S S) (hΓR : Γ_R = 0)
    (hA4 : IsMatchedUncoupledRIS_S S) : hUniS S Γ_T Θ Γ_R = hSimpS S Θ :=
  (hUniS_eq_hSimpSMc hA2 hΓR).trans (hSimpSMc_eq_hSimpS hA4)
/-- End-to-end reduction from `hGenZ` to `hSimpZMc` under A1, A2, and A3 (`eq:Hsimp-z-mc`). -/
theorem hGenZ_eq_hSimpZMc (hZ₀ : Z₀ ≠ 0) (hZ : IsUnilateralBlock Z) (hII : IsUnit (blkII Z).det)
    (hA2 : IsMatchedUncoupledTXRX_Z Z₀ Z) (hZT : Z_T = Z₀ • 1) (hZR : Z_R = Z₀ • 1)
    (hZI : IsUnit (Z_I + blkII Z).det) : hGenZ Z Z_T Z_I Z_R = hSimpZMc Z₀ Z Z_I := by
  obtain ⟨hZTT, hZRR⟩ := (isMatchedUncoupledTXRX_Z_def Z₀ Z).mp hA2
  refine (hGenZ_eq_hUniZ hZ ?_ hII ?_ ?_ hZI ?_).trans (hUniZ_eq_hSimpZMc hZ₀ hA2 hZR) <;>
    simp only [hZT, hZR, hZTT, hZRR, isUnit_det_smul_one hZ₀, isUnit_det_smul_add_smul hZ₀]
/-- End-to-end reduction from `hGenZ` to `hSimpZ` under A1, A2, A3, and A4 (`eq:Hsimp-z`). -/
theorem hGenZ_eq_hSimpZ (hZ₀ : Z₀ ≠ 0) (hZ : IsUnilateralBlock Z)
    (hA2 : IsMatchedUncoupledTXRX_Z Z₀ Z) (hZT : Z_T = Z₀ • 1) (hZR : Z_R = Z₀ • 1)
    (hA4 : IsMatchedUncoupledRIS_Z Z₀ Z) (hZI : IsUnit (Z_I + Z₀ • 1).det) :
    hGenZ Z Z_T Z_I Z_R = hSimpZ Z₀ Z Z_I :=
  (hGenZ_eq_hSimpZMc hZ₀ hZ (isUnit_det_blkII_of_matchedUncoupledRIS hZ₀ hA4) hA2 hZT hZR
    (by rwa [(isMatchedUncoupledRIS_Z_def Z₀ Z).mp hA4])).trans (hSimpZMc_eq_hSimpZ hA4)
/-- End-to-end reduction from `hGenY` to `hSimpYMc` under A1, A2, and A3 (`eq:Hsimp-y-mc`). -/
theorem hGenY_eq_hSimpYMc (hY₀ : Y₀ ≠ 0) (hY : IsUnilateralBlock Y) (hII : IsUnit (blkII Y).det)
    (hA2 : IsMatchedUncoupledTXRX_Y Y₀ Y) (hYT : Y_T = Y₀ • 1) (hYR : Y_R = Y₀ • 1)
    (hYI : IsUnit (Y_I + blkII Y).det) : hGenY Y Y_T Y_I Y_R = hSimpYMc Y₀ Y Y_I := by
  obtain ⟨hYTT, hYRR⟩ := (isMatchedUncoupledTXRX_Y_def Y₀ Y).mp hA2
  refine (hGenY_eq_hUniY hY ?_ ?_ ?_ hII ?_ ?_ hYI ?_).trans (hUniY_eq_hSimpYMc hY₀ hA2 hYR) <;>
    simp only [hYT, hYR, hYTT, hYRR, isUnit_det_smul_one hY₀, isUnit_det_smul_add_smul hY₀]
/-- End-to-end reduction from `hGenY` to `hSimpY` under A1, A2, A3, and A4 (`eq:Hsimp-y`). -/
theorem hGenY_eq_hSimpY (hY₀ : Y₀ ≠ 0) (hY : IsUnilateralBlock Y)
    (hA2 : IsMatchedUncoupledTXRX_Y Y₀ Y) (hYT : Y_T = Y₀ • 1) (hYR : Y_R = Y₀ • 1)
    (hA4 : IsMatchedUncoupledRIS_Y Y₀ Y) (hYI : IsUnit (Y_I + Y₀ • 1).det) :
    hGenY Y Y_T Y_I Y_R = hSimpY Y₀ Y Y_I :=
  let h := (isMatchedUncoupledRIS_Y_def Y₀ Y).mp hA4
  (hGenY_eq_hSimpYMc hY₀ hY (by rw [h]; exact isUnit_det_smul_one hY₀) hA2 hYT hYR
    (by rwa [h])).trans (hSimpYMc_eq_hSimpY hA4)
/-- End-to-end reduction from `hGenS` to `hSimpSMc` under A1, A2, and A3 (`eq:Hsimp-s-mc`). -/
theorem hGenS_eq_hSimpSMc (hS : IsUnilateralBlock S) (hA2 : IsMatchedUncoupledTXRX_S S)
    (hΓT : Γ_T = 0) (hΓR : Γ_R = 0) (hI : IsUnit (1 - Θ * blkII S).det) :
    hGenS S Γ_T Θ Γ_R = hSimpSMc S Θ := by
  obtain ⟨hSTT, _⟩ := (isMatchedUncoupledTXRX_S_def S).mp hA2
  refine (hGenS_eq_hUniS hS ?_ hI ?_ ?_).trans (hUniS_eq_hSimpSMc hA2 hΓR) <;>
    simp only [hΓT, hΓR, hSTT, Matrix.zero_mul, sub_zero, add_zero, det_one, isUnit_one]
/-- End-to-end reduction from `hGenS` to `hSimpS` under A1, A2, A3, and A4 (`eq:Hsimp-s`). -/
theorem hGenS_eq_hSimpS (hS : IsUnilateralBlock S) (hA2 : IsMatchedUncoupledTXRX_S S)
    (hΓT : Γ_T = 0) (hΓR : Γ_R = 0) (hA4 : IsMatchedUncoupledRIS_S S) :
    hGenS S Γ_T Θ Γ_R = hSimpS S Θ :=
  (hGenS_eq_hSimpSMc hS hA2 hΓT hΓR (by rw [(isMatchedUncoupledRIS_S_def S).mp hA4,
    Matrix.mul_zero, sub_zero, det_one]; exact isUnit_one)).trans (hSimpSMc_eq_hSimpS hA4)
end ReductionsUniAndGen
end SimplifiedChannels

/-! ### 3. Simplified Parameter Mappings (`sec:model-simplified2`, `eq:YRI-YIT-mc`–`eq:SRT`) -/

section ParameterMappings
variable {ιT ιI ιR : Type*} [Fintype ιT] [Fintype ιI] [Fintype ιR]
  [DecidableEq ιT] [DecidableEq ιI] [DecidableEq ιR]

section BlockMappings
variable {Z₀ : ℂ} {Z : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ}
/-- Simplified `Z`-to-`Y` `(R, I)` block mapping with RIS mutual coupling (`eq:YRI-YIT-mc`). -/
theorem blkRI_inv_of_matchedUncoupledTXRX (hZ₀ : Z₀ ≠ 0) (hZ : IsUnilateralBlock Z)
    (hII : IsUnit (blkII Z).det) (hA2 : IsMatchedUncoupledTXRX_Z Z₀ Z) :
    blkRI Z⁻¹ = -(Z₀⁻¹ • (blkRI Z * (blkII Z)⁻¹)) := by
  rw [blkRI_inv_of_isUnilateralBlock hZ (isUnit_det_blkTT_of_matchedUncoupledTXRX hZ₀ hA2) hII
    (isUnit_det_blkRR_of_matchedUncoupledTXRX hZ₀ hA2),
    (isMatchedUncoupledTXRX_Z_def Z₀ Z).mp hA2 |>.2, inv_smul_one hZ₀, Matrix.smul_mul,
    Matrix.one_mul, Matrix.smul_mul]
/-- Simplified `Z`-to-`Y` `(I, T)` block mapping with RIS mutual coupling (`eq:YRI-YIT-mc`). -/
theorem blkIT_inv_of_matchedUncoupledTXRX (hZ₀ : Z₀ ≠ 0) (hZ : IsUnilateralBlock Z)
    (hII : IsUnit (blkII Z).det) (hA2 : IsMatchedUncoupledTXRX_Z Z₀ Z) :
    blkIT Z⁻¹ = -(Z₀⁻¹ • ((blkII Z)⁻¹ * blkIT Z)) := by
  rw [blkIT_inv_of_isUnilateralBlock hZ (isUnit_det_blkTT_of_matchedUncoupledTXRX hZ₀ hA2) hII
    (isUnit_det_blkRR_of_matchedUncoupledTXRX hZ₀ hA2),
    (isMatchedUncoupledTXRX_Z_def Z₀ Z).mp hA2 |>.1, inv_smul_one hZ₀, Matrix.mul_smul,
    Matrix.mul_one]
/-- Simplified `Z`-to-`Y` `(R, T)` block mapping with RIS mutual coupling (`eq:YRT-mc`). -/
theorem blkRT_inv_of_matchedUncoupledTXRX (hZ₀ : Z₀ ≠ 0) (hZ : IsUnilateralBlock Z)
    (hII : IsUnit (blkII Z).det) (hA2 : IsMatchedUncoupledTXRX_Z Z₀ Z) :
    blkRT Z⁻¹ = (Z₀ ^ 2)⁻¹ • (-blkRT Z + blkRI Z * (blkII Z)⁻¹ * blkIT Z) := by
  obtain ⟨hTT, hRR⟩ := (isMatchedUncoupledTXRX_Z_def Z₀ Z).mp hA2
  rw [blkRT_inv_of_isUnilateralBlock hZ (isUnit_det_blkTT_of_matchedUncoupledTXRX hZ₀ hA2) hII
    (isUnit_det_blkRR_of_matchedUncoupledTXRX hZ₀ hA2), hTT, hRR, inv_smul_one hZ₀,
    inv_smul_one hZ₀]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, sq,
    mul_inv]
/-- Simplified `Z`-to-`Y` `(R, I)` block mapping under A1, A2, and A4 (`eq:YRI-YIT`). -/
theorem blkRI_inv_of_matchedUncoupled (hZ₀ : Z₀ ≠ 0) (hZ : IsUnilateralBlock Z)
    (hA2 : IsMatchedUncoupledTXRX_Z Z₀ Z) (hA4 : IsMatchedUncoupledRIS_Z Z₀ Z) :
    blkRI Z⁻¹ = -((Z₀ ^ 2)⁻¹ • blkRI Z) := by
  rw [blkRI_inv_of_matchedUncoupledTXRX hZ₀ hZ
      (isUnit_det_blkII_of_matchedUncoupledRIS hZ₀ hA4) hA2,
    (isMatchedUncoupledRIS_Z_def Z₀ Z).mp hA4, inv_smul_one hZ₀, Matrix.mul_smul,
    Matrix.mul_one, smul_smul, sq, mul_inv]
/-- Simplified `Z`-to-`Y` `(I, T)` block mapping under A1, A2, and A4 (`eq:YRI-YIT`). -/
theorem blkIT_inv_of_matchedUncoupled (hZ₀ : Z₀ ≠ 0) (hZ : IsUnilateralBlock Z)
    (hA2 : IsMatchedUncoupledTXRX_Z Z₀ Z) (hA4 : IsMatchedUncoupledRIS_Z Z₀ Z) :
    blkIT Z⁻¹ = -((Z₀ ^ 2)⁻¹ • blkIT Z) := by
  rw [blkIT_inv_of_matchedUncoupledTXRX hZ₀ hZ
      (isUnit_det_blkII_of_matchedUncoupledRIS hZ₀ hA4) hA2,
    (isMatchedUncoupledRIS_Z_def Z₀ Z).mp hA4, inv_smul_one hZ₀, Matrix.smul_mul,
    Matrix.one_mul, smul_smul, sq, mul_inv]
/-- Simplified `Z`-to-`Y` `(R, T)` block mapping under A1, A2, and A4 (`eq:YRT`). -/
theorem blkRT_inv_of_matchedUncoupled (hZ₀ : Z₀ ≠ 0) (hZ : IsUnilateralBlock Z)
    (hA2 : IsMatchedUncoupledTXRX_Z Z₀ Z) (hA4 : IsMatchedUncoupledRIS_Z Z₀ Z) :
    blkRT Z⁻¹ = (Z₀ ^ 2)⁻¹ • (-blkRT Z + Z₀⁻¹ • (blkRI Z * blkIT Z)) := by
  rw [blkRT_inv_of_matchedUncoupledTXRX hZ₀ hZ
      (isUnit_det_blkII_of_matchedUncoupledRIS hZ₀ hA4) hA2,
    (isMatchedUncoupledRIS_Z_def Z₀ Z).mp hA4, inv_smul_one hZ₀, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one]
/-- Simplified `Z`-to-`S` `(R, I)` block mapping with RIS mutual coupling (`eq:SRI-SIT-mc`). -/
theorem blkRI_scattering_of_matchedUncoupledTXRX (hZ₀ : Z₀ ≠ 0) (hZ : IsUnilateralBlock Z)
    (hII : IsUnit (blkII Z + Z₀ • 1).det) (hA2 : IsMatchedUncoupledTXRX_Z Z₀ Z) :
    blkRI (impedanceToScattering Z₀ Z) = blkRI Z * (blkII Z + Z₀ • 1)⁻¹ := by
  rw [blkRI_impedanceToScattering_of_isUnilateralBlock Z₀ hZ
    (isUnit_det_blkTT_add_smul_of_matchedUncoupledTXRX hZ₀ hA2) hII
    (isUnit_det_blkRR_add_smul_of_matchedUncoupledTXRX hZ₀ hA2),
    (isMatchedUncoupledTXRX_Z_def Z₀ Z).mp hA2 |>.2, inv_two_smul_one hZ₀]
  simp only [Matrix.smul_mul, Matrix.one_mul, smul_smul,
    mul_inv_cancel₀ (mul_ne_zero two_ne_zero hZ₀), one_smul]
/-- Simplified `Z`-to-`S` `(I, T)` block mapping with RIS mutual coupling (`eq:SRI-SIT-mc`). -/
theorem blkIT_scattering_of_matchedUncoupledTXRX (hZ₀ : Z₀ ≠ 0) (hZ : IsUnilateralBlock Z)
    (hII : IsUnit (blkII Z + Z₀ • 1).det) (hA2 : IsMatchedUncoupledTXRX_Z Z₀ Z) :
    blkIT (impedanceToScattering Z₀ Z) = (blkII Z + Z₀ • 1)⁻¹ * blkIT Z := by
  rw [blkIT_impedanceToScattering_of_isUnilateralBlock Z₀ hZ
    (isUnit_det_blkTT_add_smul_of_matchedUncoupledTXRX hZ₀ hA2) hII
    (isUnit_det_blkRR_add_smul_of_matchedUncoupledTXRX hZ₀ hA2),
    (isMatchedUncoupledTXRX_Z_def Z₀ Z).mp hA2 |>.1, inv_two_smul_one hZ₀]
  simp only [Matrix.mul_smul, Matrix.mul_one, smul_smul,
    mul_inv_cancel₀ (mul_ne_zero two_ne_zero hZ₀), one_smul]
/-- Simplified `Z`-to-`S` `(R, T)` block mapping with RIS mutual coupling (`eq:SRT-mc`). -/
theorem blkRT_scattering_of_matchedUncoupledTXRX (hZ₀ : Z₀ ≠ 0) (hZ : IsUnilateralBlock Z)
    (hII : IsUnit (blkII Z + Z₀ • 1).det) (hA2 : IsMatchedUncoupledTXRX_Z Z₀ Z) :
    blkRT (impedanceToScattering Z₀ Z) =
      (2 * Z₀)⁻¹ • (blkRT Z - blkRI Z * (blkII Z + Z₀ • 1)⁻¹ * blkIT Z) := by
  obtain ⟨hTT, hRR⟩ := (isMatchedUncoupledTXRX_Z_def Z₀ Z).mp hA2
  rw [blkRT_impedanceToScattering_of_isUnilateralBlock Z₀ hZ
    (isUnit_det_blkTT_add_smul_of_matchedUncoupledTXRX hZ₀ hA2) hII
    (isUnit_det_blkRR_add_smul_of_matchedUncoupledTXRX hZ₀ hA2),
    hTT, hRR, inv_two_smul_one hZ₀, inv_two_smul_one hZ₀]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
  congr 1; field_simp [hZ₀]
/-- Simplified `Z`-to-`S` `(R, I)` block mapping under A1, A2, and A4 (`eq:SRI-SIT`). -/
theorem blkRI_scattering_of_matchedUncoupled (hZ₀ : Z₀ ≠ 0) (hZ : IsUnilateralBlock Z)
    (hA2 : IsMatchedUncoupledTXRX_Z Z₀ Z) (hA4 : IsMatchedUncoupledRIS_Z Z₀ Z) :
    blkRI (impedanceToScattering Z₀ Z) = (2 * Z₀)⁻¹ • blkRI Z := by
  rw [blkRI_scattering_of_matchedUncoupledTXRX hZ₀ hZ
    (isUnit_det_blkII_add_smul_of_matchedUncoupledRIS hZ₀ hA4) hA2,
    (isMatchedUncoupledRIS_Z_def Z₀ Z).mp hA4, inv_two_smul_one hZ₀, Matrix.mul_smul,
    Matrix.mul_one]
/-- Simplified `Z`-to-`S` `(I, T)` block mapping under A1, A2, and A4 (`eq:SRI-SIT`). -/
theorem blkIT_scattering_of_matchedUncoupled (hZ₀ : Z₀ ≠ 0) (hZ : IsUnilateralBlock Z)
    (hA2 : IsMatchedUncoupledTXRX_Z Z₀ Z) (hA4 : IsMatchedUncoupledRIS_Z Z₀ Z) :
    blkIT (impedanceToScattering Z₀ Z) = (2 * Z₀)⁻¹ • blkIT Z := by
  rw [blkIT_scattering_of_matchedUncoupledTXRX hZ₀ hZ
    (isUnit_det_blkII_add_smul_of_matchedUncoupledRIS hZ₀ hA4) hA2,
    (isMatchedUncoupledRIS_Z_def Z₀ Z).mp hA4, inv_two_smul_one hZ₀, Matrix.smul_mul,
    Matrix.one_mul]
/-- Simplified `Z`-to-`S` `(R, T)` block mapping under A1, A2, and A4 (`eq:SRT`). -/
theorem blkRT_scattering_of_matchedUncoupled (hZ₀ : Z₀ ≠ 0) (hZ : IsUnilateralBlock Z)
    (hA2 : IsMatchedUncoupledTXRX_Z Z₀ Z) (hA4 : IsMatchedUncoupledRIS_Z Z₀ Z) :
    blkRT (impedanceToScattering Z₀ Z) =
      (2 * Z₀)⁻¹ • (blkRT Z - (2 * Z₀)⁻¹ • (blkRI Z * blkIT Z)) := by
  rw [blkRT_scattering_of_matchedUncoupledTXRX hZ₀ hZ
    (isUnit_det_blkII_add_smul_of_matchedUncoupledRIS hZ₀ hA4) hA2,
    (isMatchedUncoupledRIS_Z_def Z₀ Z).mp hA4, inv_two_smul_one hZ₀, Matrix.mul_smul,
    Matrix.mul_one, Matrix.smul_mul]
end BlockMappings

section EquivAll
omit [Fintype ιT] [Fintype ιR] [DecidableEq ιT] [DecidableEq ιR] in
/-- Direct substitution (`main.tex:920`): `eq:YRI-YIT` and `eq:YRT` give `hSimpY = hSimpZ`. -/
theorem hSimpY_eq_hSimpZ_of_mappings {Z₀ : ℂ} (hZ₀ : Z₀ ≠ 0)
    {Z Y : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ} {Z_I : Matrix ιI ιI ℂ}
    (hRI : blkRI Y = -((Z₀ ^ 2)⁻¹ • blkRI Z)) (hIT : blkIT Y = -((Z₀ ^ 2)⁻¹ • blkIT Z))
    (hRT : blkRT Y = (Z₀ ^ 2)⁻¹ • (-blkRT Z + Z₀⁻¹ • (blkRI Z * blkIT Z)))
    (hZI : IsUnit Z_I.det) (hZIZ₀ : IsUnit (Z_I + Z₀ • 1).det) :
    hSimpY Z₀⁻¹ Y Z_I⁻¹ = hSimpZ Z₀ Z Z_I := by
  rw [hSimpY_def, hSimpZ_def, hRI, hIT, hRT, inv_add_inv_smul_one hZ₀ hZI hZIZ₀]
  simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_add, smul_neg, smul_smul]
  rw [show (2 * Z₀⁻¹)⁻¹ * ((Z₀ ^ 2)⁻¹ * Z₀⁻¹) =
      (2 * Z₀⁻¹)⁻¹ * ((Z₀ ^ 2)⁻¹ * (Z₀ * (Z₀ ^ 2)⁻¹)) by field_simp [hZ₀],
    show (2 * Z₀⁻¹)⁻¹ * (Z₀ ^ 2)⁻¹ = (2 * Z₀)⁻¹ by field_simp [hZ₀],
    show (2 * Z₀⁻¹)⁻¹ * ((Z₀ ^ 2)⁻¹ * (Z₀ * Z₀ * (Z₀ ^ 2)⁻¹)) = (2 * Z₀)⁻¹ by
      field_simp [hZ₀]]; abel
omit [Fintype ιT] [Fintype ιR] [DecidableEq ιT] [DecidableEq ιR] in
/-- Direct substitution (`main.tex:938`): `eq:SRI-SIT` and `eq:SRT` give `hSimpS = hSimpZ`. -/
theorem hSimpS_eq_hSimpZ_of_mappings {Z₀ : ℂ} (hZ₀ : Z₀ ≠ 0)
    {Z S : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ} {Z_I : Matrix ιI ιI ℂ}
    (hRI : blkRI S = (2 * Z₀)⁻¹ • blkRI Z) (hIT : blkIT S = (2 * Z₀)⁻¹ • blkIT Z)
    (hRT : blkRT S = (2 * Z₀)⁻¹ • (blkRT Z - (2 * Z₀)⁻¹ • (blkRI Z * blkIT Z)))
    (hZIZ₀ : IsUnit (Z_I + Z₀ • 1).det) :
    hSimpS S (impedanceToScattering Z₀ Z_I) = hSimpZ Z₀ Z Z_I := by
  rw [hSimpS_def, hSimpZ_def, hRI, hIT, hRT, ← sub_sub_cancel 1 (impedanceToScattering Z₀ Z_I),
    one_sub_impedanceToScattering hZIZ₀]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
    smul_sub, smul_smul]
  rw [show (2 * Z₀)⁻¹ * (2 * Z₀ * (2 * Z₀)⁻¹) = (2 * Z₀)⁻¹ by field_simp [hZ₀],
    sub_add_sub_cancel, ← smul_sub]

variable {Z₀ : ℂ} {Z : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ} {Z_I : Matrix ιI ιI ℂ}
theorem hSimpYMc_eq_hSimpZMc (hZ₀ : Z₀ ≠ 0) (hZ : IsUnilateralBlock Z)
    (hA2 : IsMatchedUncoupledTXRX_Z Z₀ Z) (hII : IsUnit (blkII Z).det)
    (hZI : IsUnit Z_I.det) (hZII : IsUnit (Z_I + blkII Z).det) :
    hSimpYMc Z₀⁻¹ Z⁻¹ Z_I⁻¹ = hSimpZMc Z₀ Z Z_I := by
  have h := hUniY_eq_hUniZ (Z_T := Z₀ • 1) hZ (isUnit_det_blkTT_of_matchedUncoupledTXRX hZ₀ hA2)
    hII (isUnit_det_blkRR_of_matchedUncoupledTXRX hZ₀ hA2) hZI (isUnit_det_smul_one hZ₀) hZII
    (by rw [(isMatchedUncoupledTXRX_Z_def Z₀ Z).mp hA2 |>.2]; exact isUnit_det_smul_add_smul hZ₀)
  rwa [hUniY_eq_hSimpYMc (inv_ne_zero hZ₀) (isMatchedUncoupledTXRX_Y_inv_of_Z hZ hZ₀ hII hA2)
    (inv_smul_one hZ₀), hUniZ_eq_hSimpZMc hZ₀ hA2 rfl] at h
theorem hSimpSMc_eq_hSimpZMc (hZ₀ : Z₀ ≠ 0) (hZ : IsUnilateralBlock Z)
    (hA2 : IsMatchedUncoupledTXRX_Z Z₀ Z) (hIIZ₀ : IsUnit (blkII Z + Z₀ • 1).det)
    (hZIZ₀ : IsUnit (Z_I + Z₀ • 1).det) (hZII : IsUnit (Z_I + blkII Z).det) :
    hSimpSMc (impedanceToScattering Z₀ Z) (impedanceToScattering Z₀ Z_I) =
      hSimpZMc Z₀ Z Z_I := by
  obtain ⟨hTT, hRR⟩ := (isMatchedUncoupledTXRX_Z_def Z₀ Z).mp hA2
  have h := hUniS_eq_hUniZ (Z_T := Z₀ • 1) (Z_R := Z₀ • 1) hZ₀ hZ
    (by rw [hTT]; exact isUnit_det_smul_one hZ₀) (by rw [hTT]; exact isUnit_det_smul_add_smul hZ₀)
    hIIZ₀ (by rw [hRR]; exact isUnit_det_smul_add_smul hZ₀) hZIZ₀ (isUnit_det_smul_add_smul hZ₀)
    hZII (by rw [hRR]; exact isUnit_det_smul_add_smul hZ₀)
  rwa [impedanceToScattering_smul_one, impedanceToScattering_smul_one, hUniS_eq_hSimpSMc
    (isMatchedUncoupledTXRX_S_scattering_of_Z hZ hZ₀ hIIZ₀ hA2) rfl,
    hUniZ_eq_hSimpZMc hZ₀ hA2 rfl] at h
theorem hSimpSMc_eq_hSimpYMc (hZ₀ : Z₀ ≠ 0) (hZ : IsUnilateralBlock Z)
    (hA2 : IsMatchedUncoupledTXRX_Z Z₀ Z) (hII : IsUnit (blkII Z).det)
    (hIIZ₀ : IsUnit (blkII Z + Z₀ • 1).det) (hZI : IsUnit Z_I.det)
    (hZIZ₀ : IsUnit (Z_I + Z₀ • 1).det) (hZII : IsUnit (Z_I + blkII Z).det) :
    hSimpSMc (impedanceToScattering Z₀ Z) (impedanceToScattering Z₀ Z_I) =
      hSimpYMc Z₀⁻¹ Z⁻¹ Z_I⁻¹ :=
  (hSimpSMc_eq_hSimpZMc hZ₀ hZ hA2 hIIZ₀ hZIZ₀ hZII).trans
    (hSimpYMc_eq_hSimpZMc hZ₀ hZ hA2 hII hZI hZII).symm
theorem hSimpY_eq_hSimpZ (hZ₀ : Z₀ ≠ 0) (hZ : IsUnilateralBlock Z)
    (hA2 : IsMatchedUncoupledTXRX_Z Z₀ Z) (hA4 : IsMatchedUncoupledRIS_Z Z₀ Z)
    (hZI : IsUnit Z_I.det) (hZIZ₀ : IsUnit (Z_I + Z₀ • 1).det) :
    hSimpY Z₀⁻¹ Z⁻¹ Z_I⁻¹ = hSimpZ Z₀ Z Z_I :=
  hSimpY_eq_hSimpZ_of_mappings hZ₀ (blkRI_inv_of_matchedUncoupled hZ₀ hZ hA2 hA4)
    (blkIT_inv_of_matchedUncoupled hZ₀ hZ hA2 hA4)
    (blkRT_inv_of_matchedUncoupled hZ₀ hZ hA2 hA4) hZI hZIZ₀
theorem hSimpS_eq_hSimpZ (hZ₀ : Z₀ ≠ 0) (hZ : IsUnilateralBlock Z)
    (hA2 : IsMatchedUncoupledTXRX_Z Z₀ Z) (hA4 : IsMatchedUncoupledRIS_Z Z₀ Z)
    (hZIZ₀ : IsUnit (Z_I + Z₀ • 1).det) :
    hSimpS (impedanceToScattering Z₀ Z) (impedanceToScattering Z₀ Z_I) = hSimpZ Z₀ Z Z_I :=
  hSimpS_eq_hSimpZ_of_mappings hZ₀ (blkRI_scattering_of_matchedUncoupled hZ₀ hZ hA2 hA4)
    (blkIT_scattering_of_matchedUncoupled hZ₀ hZ hA2 hA4)
    (blkRT_scattering_of_matchedUncoupled hZ₀ hZ hA2 hA4) hZIZ₀
theorem hSimpS_eq_hSimpY (hZ₀ : Z₀ ≠ 0) (hZ : IsUnilateralBlock Z)
    (hA2 : IsMatchedUncoupledTXRX_Z Z₀ Z) (hA4 : IsMatchedUncoupledRIS_Z Z₀ Z)
    (hZI : IsUnit Z_I.det) (hZIZ₀ : IsUnit (Z_I + Z₀ • 1).det) :
    hSimpS (impedanceToScattering Z₀ Z) (impedanceToScattering Z₀ Z_I) =
      hSimpY Z₀⁻¹ Z⁻¹ Z_I⁻¹ :=
  (hSimpS_eq_hSimpZ hZ₀ hZ hA2 hA4 hZIZ₀).trans (hSimpY_eq_hSimpZ hZ₀ hZ hA2 hA4 hZI hZIZ₀).symm
end EquivAll
end ParameterMappings

/-! ### 4. Widely-Used Model, Neumann Approximation, and Structural Scattering -/

/-- Widely-used RIS-aided channel model `H = H_RT + H_RI * Θ * H_IT` (`eq:H`). -/
def widelyUsedChannel {ιT ιI ιR : Type*} [Fintype ιI] (H_RT : Matrix ιR ιT ℂ)
    (H_RI : Matrix ιR ιI ℂ) (Θ : Matrix ιI ιI ℂ) (H_IT : Matrix ιI ιT ℂ) : Matrix ιR ιT ℂ :=
  H_RT + H_RI * Θ * H_IT
theorem widelyUsedChannel_def {ιT ιI ιR : Type*} [Fintype ιI] (H_RT : Matrix ιR ιT ℂ)
    (H_RI : Matrix ιR ιI ℂ) (Θ : Matrix ιI ιI ℂ) (H_IT : Matrix ιI ιT ℂ) :
    widelyUsedChannel H_RT H_RI Θ H_IT = H_RT + H_RI * Θ * H_IT := by rfl
/-- Identification of `hSimpS` with `widelyUsedChannel` under `eq:Hij` (`eq:H`). -/
theorem hSimpS_eq_widelyUsedChannel {ιT ιI ιR : Type*} [Fintype ιI]
    (S : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ) (Θ : Matrix ιI ιI ℂ) :
    hSimpS S Θ = widelyUsedChannel (blkRT S) (blkRI S) Θ (blkIT S) := by rfl

/-- Exact first-order Neumann remainder identity `(1 - S)⁻¹ - (1 + S) = S ^ 2 * (1 - S)⁻¹`. -/
theorem inv_one_sub_sub_one_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℂ} (h : IsUnit (1 - S).det) : (1 - S)⁻¹ - (1 + S) = S ^ 2 * (1 - S)⁻¹ := by
  have hprod : (1 + S) * (1 - S) = 1 - S ^ 2 := by
    simp only [add_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, sq]; abel
  have h0 : ((1 - S)⁻¹ - (1 + S)) * (1 - S) = S ^ 2 := by
    rw [sub_mul, nonsing_inv_mul _ h, hprod, sub_sub_cancel]
  rw [← h0, Matrix.mul_assoc, mul_nonsing_inv _ h, Matrix.mul_one]
/-- Exact remainder for the first-order impedance approximation `Z ≈ Z₀ (I + 2 S)` (`eq:Z`). -/
theorem scatteringToImpedance_sub_firstOrderApprox {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Z₀ : ℂ) {S : Matrix ι ι ℂ} (h : IsUnit (1 - S).det) :
    scatteringToImpedance Z₀ S - Z₀ • (1 + (2 : ℂ) • S) = (2 * Z₀) • (S ^ 2 * (1 - S)⁻¹) := by
  rw [scatteringToImpedance_eq_two_mul_inv_sub h, sub_sub, ← inv_one_sub_sub_one_add h, smul_sub]
  congr 1; rw [smul_add, smul_add, smul_smul, mul_comm Z₀ 2, ← add_assoc, ← two_smul ℂ, smul_smul]
/-- Exact remainder between `S_RT` and `Z_RT / (2 Z₀)` (`eq:SRT-approx`). -/
theorem blkRT_scattering_sub_firstOrder {ιT ιI ιR : Type*} [Fintype ιT] [Fintype ιI] [Fintype ιR]
    [DecidableEq ιT] [DecidableEq ιI] [DecidableEq ιR] {Z₀ : ℂ} (hZ₀ : Z₀ ≠ 0)
    {S : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ} (h : IsUnit (1 - S).det) :
    blkRT S - (2 * Z₀)⁻¹ • blkRT (scatteringToImpedance Z₀ S) = -blkRT (S ^ 2 * (1 - S)⁻¹) := by
  have hblk := congrArg ((2 * Z₀)⁻¹ • blkRT ·) (scatteringToImpedance_sub_firstOrderApprox Z₀ h)
  simp only [blkRT_sub, blkRT_smul, blkRT_add, blkRT_one, zero_add, smul_sub, smul_smul] at hblk
  rw [show (2 * Z₀)⁻¹ * (Z₀ * 2) = 1 by field_simp [hZ₀],
    inv_mul_cancel₀ (mul_ne_zero two_ne_zero hZ₀), one_smul, one_smul, ← neg_sub] at hblk
  exact neg_eq_iff_eq_neg.mp hblk

section FrobeniusBounds
open scoped Matrix.Norms.Frobenius
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
private theorem frobenius_norm_one_complex :
    ‖(1 : Matrix ι ι ℂ)‖ = Real.sqrt (Fintype.card ι : ℝ) := by
  simpa using congrArg ((↑) : NNReal → ℝ) (Matrix.frobenius_nnNorm_one (n := ι) (α := ℂ))
private theorem l2_norm_mulVec_le_frobenius (S : Matrix ι ι ℂ) (x : ι → ℂ) :
    ‖WithLp.toLp 2 (S *ᵥ x)‖ ≤ ‖S‖ * ‖WithLp.toLp 2 x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Matrix.frobenius_norm_def,
    ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity), Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ (pow_le_pow_left₀ (norm_nonneg _) (by
    simpa [mulVec, dotProduct] using norm_sum_le Finset.univ fun j ↦ S i j * x j) 2).trans ?_
  simpa [Real.rpow_two] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖S i j‖) (fun j ↦ ‖x j‖)
private theorem continuous_frobenius_norm : Continuous (fun S : Matrix ι ι ℂ ↦ ‖S‖) := by
  simp_rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]; fun_prop
/-- If the Frobenius norm satisfies `‖S‖ < 1`, then `1 - S` is invertible. -/
theorem isUnit_det_one_sub_of_frobenius_norm_lt_one {S : Matrix ι ι ℂ} (hS : ‖S‖ < 1) :
    IsUnit (1 - S).det := by
  by_contra hdet; rw [isUnit_iff_ne_zero, not_not] at hdet
  obtain ⟨x, hx0, hmx⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := 1 - S)).mpr hdet
  have hx_eq : x = S *ᵥ x := sub_eq_zero.mp (by simpa [sub_mulVec, one_mulVec] using hmx)
  have hnorm_le : ‖WithLp.toLp 2 x‖ ≤ ‖S‖ * ‖WithLp.toLp 2 x‖ := by
    simpa only [← hx_eq] using l2_norm_mulVec_le_frobenius S x
  have hpos : 0 < ‖WithLp.toLp 2 x‖ := norm_pos_iff.mpr fun hz ↦ hx0 (congrArg WithLp.ofLp hz)
  nlinarith
/-- Frobenius-norm bound on `(1 - S)⁻¹` when `‖S‖ < 1`. -/
theorem frobenius_norm_inv_one_sub_le {S : Matrix ι ι ℂ} (hS : ‖S‖ < 1) :
    ‖(1 - S)⁻¹‖ ≤ Real.sqrt (Fintype.card ι : ℝ) / (1 - ‖S‖) := by
  have hid : (1 - S)⁻¹ = 1 + S * (1 - S)⁻¹ := eq_add_of_sub_eq <| by
    have hmul := mul_nonsing_inv _ (isUnit_det_one_sub_of_frobenius_norm_lt_one hS)
    rwa [sub_mul, Matrix.one_mul] at hmul
  have hnorm : ‖(1 - S)⁻¹‖ ≤ Real.sqrt (Fintype.card ι : ℝ) + ‖S‖ * ‖(1 - S)⁻¹‖ := by
    conv_lhs => rw [hid]
    exact (norm_add_le _ _).trans <| by
      rw [frobenius_norm_one_complex]
      exact add_le_add le_rfl (Matrix.frobenius_norm_mul S (1 - S)⁻¹)
  exact (le_div_iff₀ (sub_pos.mpr hS)).mpr (by linarith)
/-- Quadratic Frobenius-norm error bound for `(1 - S)⁻¹ - (1 + S)` when `‖S‖ < 1`. -/
theorem frobenius_norm_inv_one_sub_sub_one_add_le {S : Matrix ι ι ℂ} (hS : ‖S‖ < 1) :
    ‖(1 - S)⁻¹ - (1 + S)‖ ≤ ‖S‖ ^ 2 * (Real.sqrt (Fintype.card ι : ℝ) / (1 - ‖S‖)) := by
  rw [inv_one_sub_sub_one_add (isUnit_det_one_sub_of_frobenius_norm_lt_one hS)]
  exact (Matrix.frobenius_norm_mul _ _).trans <| (mul_le_mul_of_nonneg_right
    (norm_pow_le' S (by decide)) (norm_nonneg _)).trans <|
    mul_le_mul_of_nonneg_left (frobenius_norm_inv_one_sub_le hS) (sq_nonneg _)
/-- Frobenius-norm error bound for the first-order impedance approximation (`eq:Z`). -/
theorem frobenius_norm_scatteringToImpedance_sub_firstOrderApprox_le (Z₀ : ℂ) {S : Matrix ι ι ℂ}
    (hS : ‖S‖ < 1) : ‖scatteringToImpedance Z₀ S - Z₀ • (1 + (2 : ℂ) • S)‖ ≤
      ‖2 * Z₀‖ * (‖S‖ ^ 2 * (Real.sqrt (Fintype.card ι : ℝ) / (1 - ‖S‖))) := by
  have hdet := isUnit_det_one_sub_of_frobenius_norm_lt_one hS
  rw [scatteringToImpedance_sub_firstOrderApprox Z₀ hdet, norm_smul, ← inv_one_sub_sub_one_add hdet]
  exact mul_le_mul_of_nonneg_left (frobenius_norm_inv_one_sub_sub_one_add_le hS) (norm_nonneg _)
/-- Vanishing of the Frobenius norm of `(1 - S)⁻¹ - (1 + S)` as `S → 0`. -/
theorem tendsto_norm_inv_one_sub_sub_one_add_zero :
    Filter.Tendsto (fun S : Matrix ι ι ℂ ↦ ‖(1 - S)⁻¹ - (1 + S)‖) (𝓝 0) (𝓝 0) := by
  have hnorm : Filter.Tendsto (fun S : Matrix ι ι ℂ ↦ ‖S‖) (𝓝 0) (𝓝 0) := by
    simpa [norm_zero] using (continuous_frobenius_norm (ι := ι)).tendsto 0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (hnorm.pow 2).mul (tendsto_const_nhds.div
      (tendsto_const_nhds.sub hnorm) (by norm_num)))
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((hnorm.eventually (gt_mem_nhds zero_lt_one)).mono fun _ ↦
      frobenius_norm_inv_one_sub_sub_one_add_le)
/-- Entrywise/topological vanishing of `(1 - S)⁻¹ - (1 + S)` as `S → 0`. -/
theorem tendsto_inv_one_sub_sub_one_add_zero :
    Filter.Tendsto (fun S : Matrix ι ι ℂ ↦ (1 - S)⁻¹ - (1 + S)) (𝓝 0) (𝓝 0) :=
  tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦
    tendsto_zero_iff_norm_tendsto_zero.mpr <| tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds tendsto_norm_inv_one_sub_sub_one_add_zero
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Filter.Eventually.of_forall fun _ ↦ Matrix.norm_apply_le_frobenius_norm _ i j)
end
/-- Frobenius norm of the `(R, T)` block is at most the Frobenius norm of the full matrix. -/
theorem frobenius_norm_blkRT_le {ιT ιI ιR κT κI κR : Type*}
    [Fintype ιT] [Fintype ιI] [Fintype ιR] [Fintype κT] [Fintype κI] [Fintype κR]
    (M : Matrix (PortIdx ιT ιI ιR) (PortIdx κT κI κR) ℂ) : ‖blkRT M‖ ≤ ‖M‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [Matrix.frobenius_norm_def, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have h1 : ∀ i : ιR, ∑ j : κT, ‖blkRT M i j‖ ^ (2 : ℝ) ≤
      ∑ y : PortIdx κT κI κR, ‖M (idxR i) y‖ ^ (2 : ℝ) := fun i ↦ by
    simp only [blkRT_apply, idxT_def, Fintype.sum_sum_type]
    exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg le_rfl (by positivity)) (by positivity)
  refine (Finset.sum_le_sum fun i _ ↦ h1 i).trans ?_
  simp only [Fintype.sum_sum_type, idxR_def]; exact le_add_of_nonneg_of_le (by positivity) le_rfl
/-- Frobenius-norm error bound for `S_RT ≈ Z_RT / (2 Z₀)` (`eq:SRT-approx`). -/
theorem frobenius_norm_blkRT_scattering_sub_firstOrder_le {ιT ιI ιR : Type*}
    [Fintype ιT] [Fintype ιI] [Fintype ιR] [DecidableEq ιT] [DecidableEq ιI] [DecidableEq ιR]
    {Z₀ : ℂ} (hZ₀ : Z₀ ≠ 0) {S : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ}
    (hS : ‖S‖ < 1) : ‖blkRT S - (2 * Z₀)⁻¹ • blkRT (scatteringToImpedance Z₀ S)‖ ≤
      ‖S‖ ^ 2 * (Real.sqrt (Fintype.card (PortIdx ιT ιI ιR) : ℝ) / (1 - ‖S‖)) := by
  have hdet := isUnit_det_one_sub_of_frobenius_norm_lt_one hS
  rw [blkRT_scattering_sub_firstOrder hZ₀ hdet, norm_neg, ← inv_one_sub_sub_one_add hdet]
  exact (frobenius_norm_blkRT_le _).trans (frobenius_norm_inv_one_sub_sub_one_add_le hS)
end FrobeniusBounds

section
variable {ιT ιI ιR : Type*} [Fintype ιT] [Fintype ιI] [Fintype ιR]
  [DecidableEq ιT] [DecidableEq ιI] [DecidableEq ιR]
/-- Structural scattering (`main.tex:978`): under A1, A2, A4 with `Z₀ ≠ 0` and an obstructed
direct link `Z_RT = 0`, `S_RT = -(S_RI * S_IT)`. -/
theorem blkRT_scattering_of_obstructed {Z₀ : ℂ} (hZ₀ : Z₀ ≠ 0)
    {Z : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ} (hZ : IsUnilateralBlock Z)
    (hA2 : IsMatchedUncoupledTXRX_Z Z₀ Z) (hA4 : IsMatchedUncoupledRIS_Z Z₀ Z)
    (hObs : blkRT Z = 0) : blkRT (impedanceToScattering Z₀ Z) =
      -(blkRI (impedanceToScattering Z₀ Z) * blkIT (impedanceToScattering Z₀ Z)) := by
  rw [blkRT_scattering_of_matchedUncoupled hZ₀ hZ hA2 hA4,
    blkRI_scattering_of_matchedUncoupled hZ₀ hZ hA2 hA4,
    blkIT_scattering_of_matchedUncoupled hZ₀ hZ hA2 hA4, hObs, zero_sub,
    Matrix.smul_mul, Matrix.mul_smul, smul_neg]
theorem hSimpS_of_obstructed {Z₀ : ℂ} (hZ₀ : Z₀ ≠ 0)
    {Z : Matrix (PortIdx ιT ιI ιR) (PortIdx ιT ιI ιR) ℂ} (hZ : IsUnilateralBlock Z)
    (hA2 : IsMatchedUncoupledTXRX_Z Z₀ Z) (hA4 : IsMatchedUncoupledRIS_Z Z₀ Z)
    (hObs : blkRT Z = 0) (Θ : Matrix ιI ιI ℂ) :
    hSimpS (impedanceToScattering Z₀ Z) Θ =
      -(blkRI (impedanceToScattering Z₀ Z) * blkIT (impedanceToScattering Z₀ Z)) +
        blkRI (impedanceToScattering Z₀ Z) * Θ * blkIT (impedanceToScattering Z₀ Z) := by
  rw [hSimpS_def, blkRT_scattering_of_obstructed hZ₀ hZ hA2 hA4 hObs]
end

/-- Witness on `Fin 1, Fin 1, Fin 1` (`Z₀ = 1`) showing nonzero structural scattering `S_RT ≠ 0`
when `Z_RT = 0`. -/
theorem structuralScattering_nonzero_witness :
    ∃ Z : Matrix (PortIdx (Fin 1) (Fin 1) (Fin 1)) (PortIdx (Fin 1) (Fin 1) (Fin 1)) ℂ,
      IsUnilateralBlock Z ∧ IsMatchedUncoupledTXRX_Z 1 Z ∧
      IsMatchedUncoupledRIS_Z 1 Z ∧ blkRT Z = 0 ∧ blkRT (impedanceToScattering 1 Z) ≠ 0 := by
  let Z : Matrix (PortIdx (Fin 1) (Fin 1) (Fin 1)) (PortIdx (Fin 1) (Fin 1) (Fin 1)) ℂ :=
    block3Mat 1 0 0 1 1 0 0 1 1
  have hZ : IsUnilateralBlock Z := isUnilateralBlock_block3Mat ..
  have hA2 : IsMatchedUncoupledTXRX_Z 1 Z := (isMatchedUncoupledTXRX_Z_def 1 Z).mpr <| by
    rw [one_smul]; exact ⟨blkTT_block3Mat .., blkRR_block3Mat ..⟩
  have hA4 : IsMatchedUncoupledRIS_Z 1 Z := (isMatchedUncoupledRIS_Z_def 1 Z).mpr <| by
    rw [one_smul]; exact blkII_block3Mat ..
  refine ⟨Z, hZ, hA2, hA4, blkRT_block3Mat .., ?_⟩
  rw [blkRT_scattering_of_matchedUncoupled one_ne_zero hZ hA2 hA4, blkRT_block3Mat, zero_sub]
  simp only [Z, blkRI_block3Mat, blkIT_block3Mat, Matrix.mul_one, smul_neg]
  intro h; have h0 := congr_fun (congr_fun h 0) 0; norm_num at h0
/-- SISO bridge (`eq:h`): under `S_RT = -(S_RI * S_IT)`, `(hSimpS S (diagonal θ)) 0 0` equals
`sisoChannel`. -/
theorem hSimpS_apply_zero_of_obstructed {ιI : Type*} [Fintype ιI] [DecidableEq ιI]
    {S : Matrix (PortIdx (Fin 1) ιI (Fin 1)) (PortIdx (Fin 1) ιI (Fin 1)) ℂ}
    (hObs : blkRT S = -(blkRI S * blkIT S)) (θ : ιI → ℂ) : (hSimpS S (diagonal θ)) 0 0 =
      sisoChannel (fun k ↦ blkRI S 0 k) (fun k ↦ blkIT S k 0) θ := by
  rw [hSimpS_def, hObs, sisoChannel_def]
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, dotProduct]
/-- SISO bridge (`eq:hprime`): neglecting structural scattering (`H_RT = 0`) in `widelyUsedChannel`
yields `sisoApproxChannel`. -/
theorem widelyUsedChannel_apply_zero_of_zero {ιI : Type*} [Fintype ιI] [DecidableEq ιI]
    (hRI hIT : ιI → ℂ) (θ : ιI → ℂ) :
    (widelyUsedChannel 0 (replicateRow (Fin 1) hRI) (diagonal θ) (replicateCol (Fin 1) hIT)) 0 0 =
      sisoApproxChannel hRI hIT θ := by
  rw [widelyUsedChannel_def, Matrix.add_apply, Matrix.zero_apply, zero_add,
    sisoApproxChannel_eq_matrix_apply]

end Papers.arxiv_2311_10561
