module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaodong Cheng, Tudor C. Ionescu,
   "Time-Domain Moment Matching for Second-Order Systems [Extended Version]", arXiv:2305.01254
   (v3), https://arxiv.org/abs/2305.01254. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01254.TwoSided

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Zero Placement and Pole-Zero Placement for Second-Order Moment Matching

Formalizes the zero-placement and simultaneous pole-zero-placement theory of Section IV-A
(`main_V05arXiv_ExtendedVersion.tex`, lines 800–975, and Appendix G, lines 2298–2365) of
`arXiv:2305.01254v3`:

1. **Second-order Rosenbrock system matrix and zero set** (Eq. (31)):
   `SecondOrderSystem.rosenbrockMatrix`, `SecondOrderSystem.zeroSet`, and the Schur-complement
   equivalence `SecondOrderSystem.mem_zeroSet_iff_transferFun_eq_zero` away from `poleSet`.
2. **Zero-moment Sylvester vanishing** (`main_V05arXiv_ExtendedVersion.tex:855`):
   `upsZ_mul_B_eq_zero_of_zero_moments` and `upsZ_mul_B_eq_zero_of_diagonal_zero_transferFun`
   connecting `W(z_i) = 0` at `σ(Q_z)` to `Υ_z B = 0`.
3. **Theorem 4 (Zero Placement)** (Eqs. (34), (35a)–(35d)):
   `zeroPlacement_rosenbrock_left_annihilator`,
   `matrixSpectrum_subset_zeroSet_reducedFamilyG` (under controllability of `(Q_z, R_z)`), and
   `matrixSpectrum_subset_zeroSet_reducedFamilyG_of_rank` (under full row rank of `Υ_z Π`).
4. **Corollary 1 (Simultaneous Pole-Zero Placement)** (Eqs. (36a)–(36c), (37a)–(37b)):
   `poleZeroPlacement_reducedFamilyG` and `poleZeroPlacement_reducedFamilyG_of_isUnit`.
5. **Remark 3 sharpness witness and joint `Fin 3 → Fin 2` pole-zero witness**:
   `remark3_poleSet_strict_superset_counterexample` and
   `exists_poleZeroPlacement_fin3_to_fin2_witness`.

## Main declarations

- `Papers.«arxiv-2305.01254».SecondOrderSystem.rosenbrockMatrix`,
  `Papers.«arxiv-2305.01254».SecondOrderSystem.zeroSet`,
  `Papers.«arxiv-2305.01254».SecondOrderSystem.mem_zeroSet_iff_transferFun_eq_zero`.
- `Papers.«arxiv-2305.01254».upsZ_mul_B_eq_zero_of_zero_moments`,
  `Papers.«arxiv-2305.01254».upsZ_mul_B_eq_zero_of_diagonal_zero_transferFun`.
- `Papers.«arxiv-2305.01254».zeroPlacement_rosenbrock_left_annihilator`,
  `Papers.«arxiv-2305.01254».matrixSpectrum_subset_zeroSet_reducedFamilyG`,
  `Papers.«arxiv-2305.01254».matrixSpectrum_subset_zeroSet_reducedFamilyG_of_rank`.
- `Papers.«arxiv-2305.01254».poleZeroPlacement_reducedFamilyG`,
  `Papers.«arxiv-2305.01254».poleZeroPlacement_reducedFamilyG_of_isUnit`.
- `Papers.«arxiv-2305.01254».remark3_poleSet_strict_superset_counterexample`,
  `Papers.«arxiv-2305.01254».exists_poleZeroPlacement_fin3_to_fin2_witness`.

## Source correspondence

Corresponds to `main_V05arXiv_ExtendedVersion.tex`
(`arXiv:2305.01254v3`), Section IV-A (`lines 800–975`) and Appendix G (`lines 2298–2365`):
Remark 3, Eq. (31), Theorem 4, and Corollary 1.

## Formalization notes

- Theorem 4 uses the standing zero-interpolation hypothesis `Υ_z B = 0` stated immediately before
  the theorem (`line 855`) and invoked in Appendix G (`line 2334`).
- In Remark 3 (`lines 800–806`), a regular `ν`-dimensional second-order pencil has `2ν` poles
  counted with multiplicity, so when `m_P = ν` and `Υ_P Π` is invertible the constraints of
  Theorem 3 ensure `σ(Q_P) ⊆ poleSet` rather than `poleSet = σ(Q_P)` in general (witnessed by
  `remark3_poleSet_strict_superset_counterexample`).
-/

public section

namespace Papers.arxiv_2305_01254

open scoped Matrix

/-! ### 1. Second-Order Rosenbrock System Matrix and Zero Set -/

section RosenbrockZeros

variable {n p q 𝕜 : Type*}

/-- The second-order Rosenbrock system matrix
`[[z^2 M + z D + K, -B], [z C_v + C_p, 0]]` at `z : 𝕜` (Eq. (31)). -/
def SecondOrderSystem.rosenbrockMatrix [CommRing 𝕜]
    (sys : SecondOrderSystem n p q 𝕜) (z : 𝕜) : Matrix (n ⊕ q) (n ⊕ p) 𝕜 :=
  Matrix.fromBlocks (Matrix.quadPencilEval sys.M sys.D sys.K z) (-sys.B)
    (z • sys.Cv + sys.Cp) 0

/-- Definitional unfolding of `SecondOrderSystem.rosenbrockMatrix`. -/
theorem SecondOrderSystem.rosenbrockMatrix_def [CommRing 𝕜]
    (sys : SecondOrderSystem n p q 𝕜) (z : 𝕜) :
    sys.rosenbrockMatrix z =
      Matrix.fromBlocks (Matrix.quadPencilEval sys.M sys.D sys.K z) (-sys.B)
        (z • sys.Cv + sys.Cp) 0 := by rfl

/-- The set of complex zeros `{z ∈ ℂ | det (sys.rosenbrockMatrix z) = 0}` of a SISO
second-order system (Eq. (31)). -/
def SecondOrderSystem.zeroSet [Fintype n] [DecidableEq n]
    (sys : SecondOrderSystem n (Fin 1) (Fin 1) ℂ) : Set ℂ :=
  {z : ℂ | (sys.rosenbrockMatrix z).det = 0}

/-- Definitional unfolding of `SecondOrderSystem.zeroSet`. -/
theorem SecondOrderSystem.zeroSet_def [Fintype n] [DecidableEq n]
    (sys : SecondOrderSystem n (Fin 1) (Fin 1) ℂ) :
    sys.zeroSet = {z : ℂ | (sys.rosenbrockMatrix z).det = 0} := by rfl

/-- Membership characterization for `SecondOrderSystem.zeroSet`. -/
@[simp, grind =]
theorem SecondOrderSystem.mem_zeroSet_iff [Fintype n] [DecidableEq n]
    {sys : SecondOrderSystem n (Fin 1) (Fin 1) ℂ} {z : ℂ} :
    z ∈ sys.zeroSet ↔ (sys.rosenbrockMatrix z).det = 0 := by rfl

/-- Away from `sys.poleSet`, `z ∈ sys.zeroSet` holds if and only if the scalar transfer function
vanishes at `z` (`sys.transferFun z 0 0 = 0`). -/
theorem SecondOrderSystem.mem_zeroSet_iff_transferFun_eq_zero [Fintype n] [DecidableEq n]
    {sys : SecondOrderSystem n (Fin 1) (Fin 1) ℂ} {z : ℂ} (hz : z ∉ sys.poleSet) :
    z ∈ sys.zeroSet ↔ sys.transferFun z 0 0 = 0 := by
  have hQ_unit : IsUnit (Matrix.quadPencilEval sys.M sys.D sys.K z) :=
    SecondOrderSystem.notMem_poleSet_iff_isUnit.mp hz
  have hQ_det : (Matrix.quadPencilEval sys.M sys.D sys.K z).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hQ_unit)
  have hdet : (sys.rosenbrockMatrix z).det =
      (Matrix.quadPencilEval sys.M sys.D sys.K z).det * (sys.transferFun z).det := by
    rw [SecondOrderSystem.rosenbrockMatrix_def]
    let _ : Invertible (Matrix.quadPencilEval sys.M sys.D sys.K z) :=
      Matrix.invertibleOfIsUnitDet _ ((Matrix.isUnit_iff_isUnit_det _).mp hQ_unit)
    have hschur := Matrix.det_fromBlocks₁₁ (Matrix.quadPencilEval sys.M sys.D sys.K z)
      (-sys.B) (z • sys.Cv + sys.Cp) (0 : Matrix (Fin 1) (Fin 1) ℂ)
    rw [hschur, Matrix.invOf_eq_nonsing_inv]
    congr 1
    have hW : (0 : Matrix (Fin 1) (Fin 1) ℂ) -
        (z • sys.Cv + sys.Cp) * (Matrix.quadPencilEval sys.M sys.D sys.K z)⁻¹ * (-sys.B) =
        sys.transferFun z := by
      rw [SecondOrderSystem.transferFun_def, add_comm sys.Cp (z • sys.Cv)]
      simp only [Matrix.mul_neg, sub_neg_eq_add, zero_add]
    rw [hW]
  rw [SecondOrderSystem.mem_zeroSet_iff, hdet, mul_eq_zero, or_iff_right hQ_det,
    Matrix.det_fin_one]

end RosenbrockZeros

/-! ### 2. Connection Between Zero Moments and `Υ_z B = 0` -/

section ZeroMomentSylvester

/-- If `(Q_z, R_z)` is controllable, `σ(Q_z)` is disjoint from `sys.poleSet`, `UpsZ` solves the
left second-order Sylvester equation (34), and all SISO moments of `sys` at `σ(Q_z)` up to
multiplicity vanish, then `UpsZ * sys.B = 0` (`main_V05arXiv_ExtendedVersion.tex:855`). -/
theorem upsZ_mul_B_eq_zero_of_zero_moments {n κ : Type*} [Fintype n] [DecidableEq n]
    [Fintype κ] [DecidableEq κ] {sys : SecondOrderSystem n (Fin 1) (Fin 1) ℂ}
    {Qz : Matrix κ κ ℂ} {Rz : Matrix κ (Fin 1) ℂ} {UpsZ : Matrix κ n ℂ}
    (hctrl : Matrix.IsControllable Qz Rz)
    (hdisj : Disjoint (matrixSpectrum Qz) sys.poleSet)
    (hSylvQz : sys.IsLeftSecondOrderSylvester Qz Rz UpsZ)
    (hzero : ∀ z ∈ matrixSpectrum Qz, ∀ k < Qz.charpoly.rootMultiplicity z,
      sys.complexMoment k z = 0) :
    UpsZ * sys.B = 0 := by
  let zeroSys : SecondOrderSystem (Fin 1) (Fin 1) (Fin 1) ℂ :=
    { M := 0, D := 0, K := 1, B := 0, Cp := 0, Cv := 0 }
  have hzero_pole : zeroSys.poleSet = ∅ := by
    ext z
    simp [zeroSys, SecondOrderSystem.mem_poleSet_iff, Matrix.quadPencilEval_def]
  have hdisj0 : Disjoint (matrixSpectrum Qz) zeroSys.poleSet := by
    rw [hzero_pole]; exact Set.disjoint_empty _
  have hSylv0 : zeroSys.IsLeftSecondOrderSylvester Qz Rz (0 : Matrix κ (Fin 1) ℂ) := by
    rw [SecondOrderSystem.isLeftSecondOrderSylvester_iff]
    simp [zeroSys]
  have hmom0 : ∀ k s, zeroSys.complexMoment k s = 0 := fun k s ↦ by
    rw [SecondOrderSystem.complexMoment_def]
    have htf0 : (fun z : ℂ ↦ zeroSys.transferFun z 0 0) = 0 := funext fun z ↦ by
      simp [zeroSys]
    rw [htf0, iteratedDeriv_const_zero, mul_zero]
  have hEq : SecondOrderMomentsEqAtSpectrum sys zeroSys Qz := by
    rw [secondOrderMomentsEqAtSpectrum_iff]
    intro z hz k hk
    rw [hzero z hz k hk, hmom0]
  have hiff := (secondOrderMomentsEqAtSpectrum_iff_left_eq hctrl hdisj hdisj0 hSylvQz hSylv0).mp hEq
  simpa [zeroSys] using hiff

/-- Diagonal-`Q_z` specialization of `main_V05arXiv_ExtendedVersion.tex:855`: if `Q_z = diag(z_i)`
with `z_i ∉ sys.poleSet` and `W(z_i) = 0` for all `i`, then `UpsZ * sys.B = 0`. -/
theorem upsZ_mul_B_eq_zero_of_diagonal_zero_transferFun {n κ : Type*} [Fintype n] [DecidableEq n]
    [Fintype κ] [DecidableEq κ] {sys : SecondOrderSystem n (Fin 1) (Fin 1) ℂ}
    {z : κ → ℂ} {Rz : Matrix κ (Fin 1) ℂ} {UpsZ : Matrix κ n ℂ}
    (hz_pole : ∀ i : κ, z i ∉ sys.poleSet)
    (hSylvQz : sys.IsLeftSecondOrderSylvester (Matrix.diagonal z) Rz UpsZ)
    (hW : ∀ i : κ, sys.transferFun (z i) 0 0 = 0) :
    UpsZ * sys.B = 0 := by
  ext i j
  obtain rfl := Subsingleton.elim j 0
  have hrow := congrFun (row_output_leftSylvester_diagonal hSylvQz (hz_pole i)) 0
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_one,
    SecondOrderSystem.matrixMoment_zero] at hrow
  have h_eq : (UpsZ * sys.B) i 0 = Rz i 0 * sys.transferFun (z i) 0 0 := hrow
  rw [h_eq, hW i, mul_zero]; rfl

end ZeroMomentSylvester

/-! ### 3. Theorem 4: Zero Placement for `Σ̂_G` -/

section ZeroPlacementTheorem

/-- **Algebraic left-annihilator identity for Theorem 4 (`main_V05arXiv_ExtendedVersion.tex`,
Appendix G)**: if `w ᵥ* Q_z = z • w`, `PiMat` solves (13), `UpsZ` solves (34) with `UpsZ * B = 0`,
and `(F₂, F₁, G, H₁)` satisfy the zero-placement constraints (35a)–(35d), then the block row vector
`Sum.elim (w ᵥ* (UpsZ * PiMat)) (w ᵥ* Rz)` annihilates `red.rosenbrockMatrix z` on the left. -/
theorem zeroPlacement_rosenbrock_left_annihilator {n p q ν κ 𝕜 : Type*}
    [Fintype n] [Fintype p] [Fintype q] [Fintype ν] [Fintype κ]
    [DecidableEq ν] [DecidableEq κ] [CommRing 𝕜]
    {sys : SecondOrderSystem n p q 𝕜} {S : Matrix ν ν 𝕜} {L : Matrix p ν 𝕜} {PiMat : Matrix n ν 𝕜}
    {Qz : Matrix κ κ 𝕜} {Rz : Matrix κ q 𝕜} {UpsZ : Matrix κ n 𝕜}
    {F₂ F₁ : Matrix ν ν 𝕜} {G : Matrix ν p 𝕜}
    (hSylvR : sys.IsRightSecondOrderSylvester S L PiMat)
    (hSylvQz : sys.IsLeftSecondOrderSylvester Qz Rz UpsZ)
    (hUpsZ_B : UpsZ * sys.B = 0)
    (hF₂ : UpsZ * PiMat * F₂ = -(UpsZ * sys.M * PiMat))
    (hF₁ : UpsZ * PiMat * F₁ = -(UpsZ * sys.D * PiMat))
    (hG : UpsZ * PiMat * G = 0)
    {z : 𝕜} {w : κ → 𝕜} (hw : w ᵥ* Qz = z • w) :
    let red := sys.reducedFamilyG S L PiMat F₂ F₁ G (sys.Cv * PiMat)
    Sum.elim (w ᵥ* (UpsZ * PiMat)) (w ᵥ* Rz) ᵥ* red.rosenbrockMatrix z = 0 := by
  intro red
  have hw2 : w ᵥ* Qz ^ 2 = z ^ 2 • w := by
    rw [sq, ← Matrix.vecMul_vecMul, hw, Matrix.smul_vecMul, hw, smul_smul, sq]
  have h1 := congrArg (UpsZ * ·) (SecondOrderSystem.isRightSecondOrderSylvester_iff.mp hSylvR)
  have h2 := congrArg (· * PiMat) (SecondOrderSystem.isLeftSecondOrderSylvester_iff.mp hSylvQz)
  rw [← Matrix.mul_assoc UpsZ sys.B L, hUpsZ_B, Matrix.zero_mul] at h1
  have hred_Cp : red.Cp = sys.Cp * PiMat := by
    simp only [red, SecondOrderSystem.reducedFamilyG_Cp, add_sub_cancel_right]
  have hred_Cv : red.Cv = sys.Cv * PiMat := SecondOrderSystem.reducedFamilyG_Cv ..
  have hleft_block :
      (w ᵥ* (UpsZ * PiMat)) ᵥ* Matrix.quadPencilEval red.M red.D red.K z +
        (w ᵥ* Rz) ᵥ* (z • red.Cv + red.Cp) = 0 := by
    rw [Matrix.quadPencilEval_def, SecondOrderSystem.reducedFamilyG_M,
      SecondOrderSystem.reducedFamilyG_D, SecondOrderSystem.reducedFamilyG_K,
      hred_Cp, hred_Cv]
    have hsmul1 : (w ᵥ* (UpsZ * PiMat)) ᵥ* (z ^ 2 • F₂) = w ᵥ* (Qz ^ 2 * (UpsZ * PiMat * F₂)) := by
      rw [Matrix.vecMul_smul, Matrix.vecMul_vecMul, ← Matrix.smul_vecMul, ← hw2,
        Matrix.vecMul_vecMul]
    have hsmul2 : (w ᵥ* (UpsZ * PiMat)) ᵥ* (z • F₁) = w ᵥ* (Qz * (UpsZ * PiMat * F₁)) := by
      rw [Matrix.vecMul_smul, Matrix.vecMul_vecMul, ← Matrix.smul_vecMul, ← hw,
        Matrix.vecMul_vecMul]
    have hsmul3 : (w ᵥ* Rz) ᵥ* (z • (sys.Cv * PiMat)) = w ᵥ* (Qz * Rz * sys.Cv * PiMat) := by
      rw [Matrix.vecMul_smul, Matrix.vecMul_vecMul, ← Matrix.smul_vecMul, ← hw,
        Matrix.vecMul_vecMul, Matrix.mul_assoc, Matrix.mul_assoc]
    have hconst : (w ᵥ* (UpsZ * PiMat)) ᵥ* (G * L - F₂ * S ^ 2 - F₁ * S) =
        w ᵥ* (UpsZ * PiMat * G * L - UpsZ * PiMat * F₂ * S ^ 2 - UpsZ * PiMat * F₁ * S) := by
      simp only [Matrix.vecMul_sub, Matrix.vecMul_vecMul, Matrix.mul_assoc]
    rw [Matrix.vecMul_add, Matrix.vecMul_add, Matrix.vecMul_add, hsmul1, hsmul2, hconst, hsmul3,
      Matrix.vecMul_vecMul, ← Matrix.mul_assoc Rz sys.Cp PiMat]
    rw [hF₂, hF₁, hG, Matrix.zero_mul, zero_sub]
    simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, sub_neg_eq_add, ← Matrix.vecMul_add]
    have hmat :
        -(Qz ^ 2 * (UpsZ * sys.M * PiMat)) + -(Qz * (UpsZ * sys.D * PiMat)) +
          (UpsZ * sys.M * PiMat * S ^ 2 + UpsZ * sys.D * PiMat * S) +
          (Qz * Rz * sys.Cv * PiMat + Rz * sys.Cp * PiMat) = 0 := by
      have h2' : Qz ^ 2 * (UpsZ * sys.M * PiMat) + Qz * (UpsZ * sys.D * PiMat) +
          UpsZ * sys.K * PiMat =
          Rz * sys.Cp * PiMat + Qz * Rz * sys.Cv * PiMat := by
        simpa only [Matrix.add_mul, Matrix.mul_assoc] using h2
      have h1' : UpsZ * sys.M * PiMat * S ^ 2 + UpsZ * sys.D * PiMat * S +
          UpsZ * sys.K * PiMat = 0 := by
        simpa only [Matrix.mul_add, Matrix.mul_assoc] using h1
      calc
        -(Qz ^ 2 * (UpsZ * sys.M * PiMat)) + -(Qz * (UpsZ * sys.D * PiMat)) +
            (UpsZ * sys.M * PiMat * S ^ 2 + UpsZ * sys.D * PiMat * S) +
            (Qz * Rz * sys.Cv * PiMat + Rz * sys.Cp * PiMat)
            = -(Qz ^ 2 * (UpsZ * sys.M * PiMat)) - Qz * (UpsZ * sys.D * PiMat) +
                (UpsZ * sys.M * PiMat * S ^ 2 + UpsZ * sys.D * PiMat * S) +
                (Rz * sys.Cp * PiMat + Qz * Rz * sys.Cv * PiMat) := by abel
        _ = -(Qz ^ 2 * (UpsZ * sys.M * PiMat)) - Qz * (UpsZ * sys.D * PiMat) +
                (UpsZ * sys.M * PiMat * S ^ 2 + UpsZ * sys.D * PiMat * S) +
                (Qz ^ 2 * (UpsZ * sys.M * PiMat) + Qz * (UpsZ * sys.D * PiMat) +
                  UpsZ * sys.K * PiMat) := by rw [← h2']
        _ = UpsZ * sys.M * PiMat * S ^ 2 + UpsZ * sys.D * PiMat * S +
              UpsZ * sys.K * PiMat := by abel
        _ = 0 := h1'
    rw [hmat, Matrix.vecMul_zero]
  have hright_block : (w ᵥ* (UpsZ * PiMat)) ᵥ* (-red.B) + (w ᵥ* Rz) ᵥ* 0 = 0 := by
    rw [Matrix.vecMul_zero, add_zero, SecondOrderSystem.reducedFamilyG_B, Matrix.vecMul_neg,
      Matrix.vecMul_vecMul, hG, Matrix.vecMul_zero, neg_zero]
  rw [SecondOrderSystem.rosenbrockMatrix_def, Matrix.vecMul_fromBlocks]
  ext idx
  cases idx with
  | inl i => exact congrFun hleft_block i
  | inr j => exact congrFun hright_block j

/-- **Theorem 4 (Zero Placement, `main_V05arXiv_ExtendedVersion.tex:857–869`)**:
given `PiMat` solving (13), `(Q_z, R_z)` controllable with `UpsZ` solving (34) and `UpsZ * B = 0`
(line 855), and `(F₂, F₁, G, H₁)` satisfying (35a)–(35d), every eigenvalue of `Q_z` is a zero of
`sys.reducedFamilyG S L PiMat F₂ F₁ G (sys.Cv * PiMat)`. -/
theorem matrixSpectrum_subset_zeroSet_reducedFamilyG {n ν κ : Type*}
    [Fintype n] [Fintype ν] [Fintype κ] [DecidableEq ν] [DecidableEq κ]
    {sys : SecondOrderSystem n (Fin 1) (Fin 1) ℂ}
    {S : Matrix ν ν ℂ} {L : Matrix (Fin 1) ν ℂ} {PiMat : Matrix n ν ℂ}
    {Qz : Matrix κ κ ℂ} {Rz : Matrix κ (Fin 1) ℂ} {UpsZ : Matrix κ n ℂ}
    {F₂ F₁ : Matrix ν ν ℂ} {G : Matrix ν (Fin 1) ℂ}
    (hctrl : Matrix.IsControllable Qz Rz)
    (hSylvR : sys.IsRightSecondOrderSylvester S L PiMat)
    (hSylvQz : sys.IsLeftSecondOrderSylvester Qz Rz UpsZ)
    (hUpsZ_B : UpsZ * sys.B = 0)
    (hF₂ : UpsZ * PiMat * F₂ = -(UpsZ * sys.M * PiMat))
    (hF₁ : UpsZ * PiMat * F₁ = -(UpsZ * sys.D * PiMat))
    (hG : UpsZ * PiMat * G = 0) :
    matrixSpectrum Qz ⊆
      (sys.reducedFamilyG S L PiMat F₂ F₁ G (sys.Cv * PiMat)).zeroSet := by
  intro z hz
  rw [mem_matrixSpectrum_iff, ← Matrix.det_transpose, Matrix.transpose_sub, Matrix.transpose_smul,
    Matrix.transpose_one, ← Matrix.exists_mulVec_eq_zero_iff] at hz
  obtain ⟨w, hw_ne, hw_eig⟩ := hz
  have hwT : Qzᵀ *ᵥ w = z • w := by
    have h1 : z • w - Qzᵀ *ᵥ w = 0 := by
      simpa only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using hw_eig
    exact (sub_eq_zero.mp h1).symm
  have hw_Q : w ᵥ* Qz = z • w := by rwa [Matrix.mulVec_transpose] at hwT
  have hwRz_ne : w ᵥ* Rz ≠ 0 := by
    intro h0
    have hRzT : Rzᵀ *ᵥ w = 0 := by rwa [Matrix.mulVec_transpose]
    exact (Matrix.isControllable_iff_pbh.mp hctrl) z w hw_ne hwT hRzT
  have hvec_ne : Sum.elim (w ᵥ* (UpsZ * PiMat)) (w ᵥ* Rz) ≠ 0 := by
    intro h0
    apply hwRz_ne
    ext j
    exact congrFun h0 (Sum.inr j)
  have hann := zeroPlacement_rosenbrock_left_annihilator hSylvR hSylvQz hUpsZ_B hF₂ hF₁ hG hw_Q
  rw [SecondOrderSystem.mem_zeroSet_iff, ← Matrix.det_transpose,
    ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨Sum.elim (w ᵥ* (UpsZ * PiMat)) (w ᵥ* Rz), hvec_ne, ?_⟩
  rw [Matrix.mulVec_transpose]
  exact hann

/-- **Theorem 4 (rank variant)**: full row rank `(UpsZ * PiMat).rank = Fintype.card κ` alone
suffices for `matrixSpectrum Qz ⊆ red.zeroSet` (without needing controllability of `(Q_z, R_z)`). -/
theorem matrixSpectrum_subset_zeroSet_reducedFamilyG_of_rank {n ν κ : Type*}
    [Fintype n] [Fintype ν] [Fintype κ] [DecidableEq ν] [DecidableEq κ]
    {sys : SecondOrderSystem n (Fin 1) (Fin 1) ℂ}
    {S : Matrix ν ν ℂ} {L : Matrix (Fin 1) ν ℂ} {PiMat : Matrix n ν ℂ}
    {Qz : Matrix κ κ ℂ} {Rz : Matrix κ (Fin 1) ℂ} {UpsZ : Matrix κ n ℂ}
    {F₂ F₁ : Matrix ν ν ℂ} {G : Matrix ν (Fin 1) ℂ}
    (hSylvR : sys.IsRightSecondOrderSylvester S L PiMat)
    (hSylvQz : sys.IsLeftSecondOrderSylvester Qz Rz UpsZ)
    (hUpsZ_B : UpsZ * sys.B = 0)
    (hrank : (UpsZ * PiMat).rank = Fintype.card κ)
    (hF₂ : UpsZ * PiMat * F₂ = -(UpsZ * sys.M * PiMat))
    (hF₁ : UpsZ * PiMat * F₁ = -(UpsZ * sys.D * PiMat))
    (hG : UpsZ * PiMat * G = 0) :
    matrixSpectrum Qz ⊆
      (sys.reducedFamilyG S L PiMat F₂ F₁ G (sys.Cv * PiMat)).zeroSet := by
  intro z hz
  rw [mem_matrixSpectrum_iff, ← Matrix.det_transpose, Matrix.transpose_sub, Matrix.transpose_smul,
    Matrix.transpose_one, ← Matrix.exists_mulVec_eq_zero_iff] at hz
  obtain ⟨w, hw_ne, hw_eig⟩ := hz
  have hw_Q : w ᵥ* Qz = z • w := by
    have h1 : z • w - Qzᵀ *ᵥ w = 0 := by
      simpa only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using hw_eig
    have h2 : Qzᵀ *ᵥ w = z • w := (sub_eq_zero.mp h1).symm
    rwa [Matrix.mulVec_transpose] at h2
  have hinjT : Function.Injective (UpsZ * PiMat)ᵀ.mulVec :=
    (Matrix.rank_eq_card_iff_mulVec_injective (UpsZ * PiMat)ᵀ).mp (by
      rw [Matrix.rank_transpose]; exact hrank)
  have hwUP_ne : w ᵥ* (UpsZ * PiMat) ≠ 0 := by
    intro h0
    have hmul : (UpsZ * PiMat)ᵀ *ᵥ w = 0 := by rwa [Matrix.mulVec_transpose]
    exact hw_ne (hinjT (hmul.trans (Matrix.mulVec_zero _).symm))
  have hvec_ne : Sum.elim (w ᵥ* (UpsZ * PiMat)) (w ᵥ* Rz) ≠ 0 := by
    intro h0
    apply hwUP_ne
    ext i
    exact congrFun h0 (Sum.inl i)
  have hann := zeroPlacement_rosenbrock_left_annihilator hSylvR hSylvQz hUpsZ_B hF₂ hF₁ hG hw_Q
  rw [SecondOrderSystem.mem_zeroSet_iff, ← Matrix.det_transpose,
    ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨Sum.elim (w ᵥ* (UpsZ * PiMat)) (w ᵥ* Rz), hvec_ne, ?_⟩
  rw [Matrix.mulVec_transpose]
  exact hann

end ZeroPlacementTheorem

/-! ### 4. Corollary 1: Simultaneous Pole-Zero Placement -/

section PoleZeroPlacementCorollary

/-- **Corollary 1 (Simultaneous Pole-Zero Placement, `main_V05arXiv_ExtendedVersion.tex:875–898`,
Eqs. (36a)–(36c))**: stacking `Υ = [Υ_P; Υ_Z]`, if `H₁ = C_v Π` and `(F₂, F₁, G)` satisfy the
stacked linear constraints (36a)–(36c), then every eigenvalue of `Q_P` is a pole and every
eigenvalue of `Q_Z` is a zero of `sys.reducedFamilyG S L PiMat F₂ F₁ G (sys.Cv * PiMat)`. -/
theorem poleZeroPlacement_reducedFamilyG {n ν κp κz : Type*}
    [Fintype n] [Fintype ν] [Fintype κp] [Fintype κz]
    [DecidableEq ν] [DecidableEq κp] [DecidableEq κz]
    {sys : SecondOrderSystem n (Fin 1) (Fin 1) ℂ}
    {S : Matrix ν ν ℂ} {L : Matrix (Fin 1) ν ℂ} {PiMat : Matrix n ν ℂ}
    {Qp : Matrix κp κp ℂ} {Rp : Matrix κp (Fin 1) ℂ} {UpsP : Matrix κp n ℂ}
    (Cp0 Cp1 : Matrix (Fin 1) n ℂ)
    {Qz : Matrix κz κz ℂ} {Rz : Matrix κz (Fin 1) ℂ} {UpsZ : Matrix κz n ℂ}
    {F₂ F₁ : Matrix ν ν ℂ} {G : Matrix ν (Fin 1) ℂ}
    (hSylvR : sys.IsRightSecondOrderSylvester S L PiMat)
    (hSylvQp : Qp ^ 2 * UpsP * sys.M + Qp * UpsP * sys.D + UpsP * sys.K =
      Rp * Cp0 + Qp * Rp * Cp1)
    (hCp0 : Cp0 * PiMat = 0) (hCp1 : Cp1 * PiMat = 0)
    (hrankP : (UpsP * PiMat).rank = Fintype.card κp)
    (hctrlZ : Matrix.IsControllable Qz Rz)
    (hSylvQz : sys.IsLeftSecondOrderSylvester Qz Rz UpsZ)
    (hUpsZ_B : UpsZ * sys.B = 0)
    (hF₂ : Matrix.fromRows UpsP UpsZ * PiMat * F₂ =
      Matrix.fromRows (UpsP * sys.M * PiMat) (-(UpsZ * sys.M * PiMat)))
    (hF₁ : Matrix.fromRows UpsP UpsZ * PiMat * F₁ =
      Matrix.fromRows (UpsP * sys.D * PiMat) (-(UpsZ * sys.D * PiMat)))
    (hG : Matrix.fromRows UpsP UpsZ * PiMat * G =
      Matrix.fromRows (UpsP * sys.B) 0) :
    let red := sys.reducedFamilyG S L PiMat F₂ F₁ G (sys.Cv * PiMat)
    matrixSpectrum Qp ⊆ red.poleSet ∧ matrixSpectrum Qz ⊆ red.zeroSet := by
  have hF₂_top : UpsP * PiMat * F₂ = UpsP * sys.M * PiMat := by
    ext i j
    have h := congrFun (congrFun hF₂ (Sum.inl i)) j
    simpa only [Matrix.fromRows_mul, Matrix.fromRows_apply_inl] using h
  have hF₂_bot : UpsZ * PiMat * F₂ = -(UpsZ * sys.M * PiMat) := by
    ext i j
    have h := congrFun (congrFun hF₂ (Sum.inr i)) j
    simpa only [Matrix.fromRows_mul, Matrix.fromRows_apply_inr] using h
  have hF₁_top : UpsP * PiMat * F₁ = UpsP * sys.D * PiMat := by
    ext i j
    have h := congrFun (congrFun hF₁ (Sum.inl i)) j
    simpa only [Matrix.fromRows_mul, Matrix.fromRows_apply_inl] using h
  have hF₁_bot : UpsZ * PiMat * F₁ = -(UpsZ * sys.D * PiMat) := by
    ext i j
    have h := congrFun (congrFun hF₁ (Sum.inr i)) j
    simpa only [Matrix.fromRows_mul, Matrix.fromRows_apply_inr] using h
  have hG_top : UpsP * PiMat * G = UpsP * sys.B := by
    ext i j
    have h := congrFun (congrFun hG (Sum.inl i)) j
    simpa only [Matrix.fromRows_mul, Matrix.fromRows_apply_inl] using h
  have hG_bot : UpsZ * PiMat * G = 0 := by
    ext i j
    have h := congrFun (congrFun hG (Sum.inr i)) j
    simpa only [Matrix.fromRows_mul, Matrix.fromRows_apply_inr] using h
  exact ⟨matrixSpectrum_subset_poleSet_reducedFamilyG Cp0 Cp1 hSylvR hSylvQp hCp0 hCp1 hrankP
      hF₂_top hF₁_top hG_top,
    matrixSpectrum_subset_zeroSet_reducedFamilyG hctrlZ hSylvR hSylvQz hUpsZ_B
      hF₂_bot hF₁_bot hG_bot⟩

/-- **Corollary 1, exact-dimension `m_P + m_Z = ν` specialization (Eqs. (37a)–(37b),
`main_V05arXiv_ExtendedVersion.tex:905–922`)**: when `Υ * Π` is square (`ν = κp ⊕ κz`) and
invertible, Eqs. (37a)–(37b) give the unique `(F₂, F₁, G)` satisfying Eqs. (36a)–(36c) and place
both `σ(Q_P) ⊆ red.poleSet` and `σ(Q_Z) ⊆ red.zeroSet`. -/
theorem poleZeroPlacement_reducedFamilyG_of_isUnit {n κp κz : Type*}
    [Fintype n] [Fintype κp] [Fintype κz] [DecidableEq κp] [DecidableEq κz]
    {sys : SecondOrderSystem n (Fin 1) (Fin 1) ℂ}
    {S : Matrix (κp ⊕ κz) (κp ⊕ κz) ℂ} {L : Matrix (Fin 1) (κp ⊕ κz) ℂ}
    {PiMat : Matrix n (κp ⊕ κz) ℂ}
    {Qp : Matrix κp κp ℂ} {Rp : Matrix κp (Fin 1) ℂ} {UpsP : Matrix κp n ℂ}
    (Cp0 Cp1 : Matrix (Fin 1) n ℂ)
    {Qz : Matrix κz κz ℂ} {Rz : Matrix κz (Fin 1) ℂ} {UpsZ : Matrix κz n ℂ}
    (hSylvR : sys.IsRightSecondOrderSylvester S L PiMat)
    (hSylvQp : Qp ^ 2 * UpsP * sys.M + Qp * UpsP * sys.D + UpsP * sys.K =
      Rp * Cp0 + Qp * Rp * Cp1)
    (hCp0 : Cp0 * PiMat = 0) (hCp1 : Cp1 * PiMat = 0)
    (hctrlZ : Matrix.IsControllable Qz Rz)
    (hSylvQz : sys.IsLeftSecondOrderSylvester Qz Rz UpsZ)
    (hUpsZ_B : UpsZ * sys.B = 0)
    (hUP : IsUnit (Matrix.fromRows UpsP UpsZ * PiMat)) :
    let Ups := Matrix.fromRows UpsP UpsZ
    let F₂ := (Ups * PiMat)⁻¹ * Matrix.fromRows (UpsP * sys.M * PiMat) (-(UpsZ * sys.M * PiMat))
    let F₁ := (Ups * PiMat)⁻¹ * Matrix.fromRows (UpsP * sys.D * PiMat) (-(UpsZ * sys.D * PiMat))
    let G := (Ups * PiMat)⁻¹ * Matrix.fromRows (UpsP * sys.B) 0
    let red := sys.reducedFamilyG S L PiMat F₂ F₁ G (sys.Cv * PiMat)
    matrixSpectrum Qp ⊆ red.poleSet ∧ matrixSpectrum Qz ⊆ red.zeroSet := by
  intro Ups F₂ F₁ G red
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hUP
  have hF₂ : Ups * PiMat * F₂ =
      Matrix.fromRows (UpsP * sys.M * PiMat) (-(UpsZ * sys.M * PiMat)) := by
    dsimp only [F₂]
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
  have hF₁ : Ups * PiMat * F₁ =
      Matrix.fromRows (UpsP * sys.D * PiMat) (-(UpsZ * sys.D * PiMat)) := by
    dsimp only [F₁]
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
  have hG : Ups * PiMat * G = Matrix.fromRows (UpsP * sys.B) 0 := by
    dsimp only [G]
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
  have hUP_vecMul_inj : Function.Injective (Ups * PiMat).vecMul := fun u v huv ↦ by
    have h1 := congrArg (· ᵥ* (Ups * PiMat)⁻¹) huv
    dsimp only [Ups] at h1
    simpa only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hdet, Matrix.vecMul_one] using h1
  have hrankP : (UpsP * PiMat).rank = Fintype.card κp := by
    rw [← Matrix.rank_transpose]
    refine (Matrix.rank_eq_card_iff_mulVec_injective (UpsP * PiMat)ᵀ).mpr fun a b hab ↦ ?_
    have hab' : a ᵥ* (UpsP * PiMat) = b ᵥ* (UpsP * PiMat) := by
      rwa [Matrix.mulVec_transpose, Matrix.mulVec_transpose] at hab
    have hsum : Sum.elim a (0 : κz → ℂ) ᵥ* (Ups * PiMat) =
        Sum.elim b (0 : κz → ℂ) ᵥ* (Ups * PiMat) := by
      dsimp only [Ups]
      simp only [Matrix.fromRows_mul, Matrix.vecMul_fromRows, Sum.elim_comp_inl, Sum.elim_comp_inr,
        Matrix.zero_vecMul, add_zero, hab']
    have heq := hUP_vecMul_inj hsum
    ext i
    exact congrFun heq (Sum.inl i)
  exact poleZeroPlacement_reducedFamilyG Cp0 Cp1 hSylvR hSylvQp hCp0 hCp1 hrankP
    hctrlZ hSylvQz hUpsZ_B hF₂ hF₁ hG

end PoleZeroPlacementCorollary

/-! ### 5. Remark 3 Sharpness Witness and Joint `Fin 3 → Fin 2` Pole-Zero Witness -/

section Remark3AndNonVacuity

/-- **Sharpness counterexample for Remark 3 (`main_V05arXiv_ExtendedVersion.tex:800–806`)**:
exhibits a `Fin 2 → Fin 1` system with `m_P = ν = 1`, invertible `UpsP * PiMat`, and `(F₂, F₁, G)`
given by Eq. (30), where `σ(Q_P) = {-3} ⊆ red.poleSet`, yet `-5/7 ∈ red.poleSet \ σ(Q_P)`,
demonstrating that `red.poleSet = σ(Q_P)` fails in general because a regular `ν`-order quadratic
pencil has `2ν` poles (with multiplicity). -/
theorem remark3_poleSet_strict_superset_counterexample :
    ∃ (sys : SecondOrderSystem (Fin 2) (Fin 1) (Fin 1) ℂ)
      (S L Qp Rp : Matrix (Fin 1) (Fin 1) ℂ)
      (PiMat : Matrix (Fin 2) (Fin 1) ℂ) (UpsP : Matrix (Fin 1) (Fin 2) ℂ)
      (Cp0 Cp1 : Matrix (Fin 1) (Fin 2) ℂ)
      (F₂ F₁ G : Matrix (Fin 1) (Fin 1) ℂ),
      let red := sys.reducedFamilyG S L PiMat F₂ F₁ G 0
      sys.IsRightSecondOrderSylvester S L PiMat ∧
      Qp ^ 2 * UpsP * sys.M + Qp * UpsP * sys.D + UpsP * sys.K = Rp * Cp0 + Qp * Rp * Cp1 ∧
      Cp0 * PiMat = 0 ∧ Cp1 * PiMat = 0 ∧
      IsUnit (UpsP * PiMat) ∧
      F₂ = (UpsP * PiMat)⁻¹ * (UpsP * sys.M * PiMat) ∧
      F₁ = (UpsP * PiMat)⁻¹ * (UpsP * sys.D * PiMat) ∧
      G = (UpsP * PiMat)⁻¹ * (UpsP * sys.B) ∧
      matrixSpectrum Qp ⊆ red.poleSet ∧
      (-(5 : ℂ) / 7) ∈ red.poleSet ∧ (-(5 : ℂ) / 7) ∉ matrixSpectrum Qp := by
  let S : Matrix (Fin 1) (Fin 1) ℂ := 0
  let L : Matrix (Fin 1) (Fin 1) ℂ := 1
  let PiMat : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![1], ![1 / 3]]
  let Rp : Matrix (Fin 1) (Fin 1) ℂ := 1
  let Cp0 : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of ![![1, -3]]
  let Cp1 : Matrix (Fin 1) (Fin 2) ℂ := 0
  let Qp : Matrix (Fin 1) (Fin 1) ℂ := (-3 : ℂ) • 1
  let sys : SecondOrderSystem (Fin 2) (Fin 1) (Fin 1) ℂ :=
    { M := 1, D := Matrix.diagonal ![2, 5], K := Matrix.diagonal ![1, 3]
      B := Matrix.of ![![1], ![1]], Cp := Matrix.of ![![1, 0]], Cv := 0 }
  let UpsP : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of ![![1 / 4, 1]]
  let F₂ : Matrix (Fin 1) (Fin 1) ℂ := 1
  let F₁ : Matrix (Fin 1) (Fin 1) ℂ := (26 / 7 : ℂ) • 1
  let G : Matrix (Fin 1) (Fin 1) ℂ := (15 / 7 : ℂ) • 1
  have hUP_eq : UpsP * PiMat = Matrix.of ![![7 / 12]] := by
    ext i j; fin_cases i; fin_cases j
    simp only [UpsP, PiMat, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; norm_num
  have hUP : IsUnit (UpsP * PiMat) := by
    rw [Matrix.isUnit_iff_isUnit_det, hUP_eq, Matrix.det_fin_one]; norm_num
  have hUPinv : (UpsP * PiMat)⁻¹ = Matrix.of ![![12 / 7]] := by
    refine Matrix.inv_eq_right_inv ?_; rw [hUP_eq]
    ext i j; fin_cases i; fin_cases j; simp
  have hSylvR : sys.IsRightSecondOrderSylvester S L PiMat := by
    rw [SecondOrderSystem.isRightSecondOrderSylvester_iff]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [sys, S, L, PiMat]
  have hSylvQp : Qp ^ 2 * UpsP * sys.M + Qp * UpsP * sys.D + UpsP * sys.K =
      Rp * Cp0 + Qp * Rp * Cp1 := by
    ext i j; fin_cases i; fin_cases j <;>
      · simp only [sys, Qp, Rp, UpsP, Cp0, Cp1, sq, Matrix.add_apply, Matrix.mul_apply,
          Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, Matrix.of_apply,
          Matrix.mul_zero, Matrix.zero_apply, Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul,
          ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceEq]
        norm_num
  have hCp0 : Cp0 * PiMat = 0 := by
    ext i j; fin_cases i; fin_cases j
    simp only [Cp0, PiMat, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply, Fin.sum_univ_two,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; norm_num
  have hCp1 : Cp1 * PiMat = 0 := by simp [Cp1]
  have hF₂ : F₂ = (UpsP * PiMat)⁻¹ * (UpsP * sys.M * PiMat) := by
    rw [hUPinv]; ext i j; fin_cases i; fin_cases j
    simp only [sys, UpsP, PiMat, F₂, Matrix.mul_apply, Matrix.one_apply, Matrix.of_apply,
      Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, ↓reduceIte, Fin.reduceEq]; norm_num
  have hF₁ : F₁ = (UpsP * PiMat)⁻¹ * (UpsP * sys.D * PiMat) := by
    rw [hUPinv]; ext i j; fin_cases i; fin_cases j
    simp only [sys, UpsP, PiMat, F₁, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.diagonal_apply, Matrix.of_apply, Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul,
      ↓reduceIte, Fin.zero_eta, Fin.reduceEq]; norm_num
  have hG : G = (UpsP * PiMat)⁻¹ * (UpsP * sys.B) := by
    rw [hUPinv]; ext i j; fin_cases i; fin_cases j
    simp only [sys, UpsP, G, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.of_apply, Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, ↓reduceIte]; norm_num
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hUP
  have hF₂' : UpsP * PiMat * F₂ = UpsP * sys.M * PiMat := by
    rw [hF₂, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
  have hF₁' : UpsP * PiMat * F₁ = UpsP * sys.D * PiMat := by
    rw [hF₁, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
  have hG' : UpsP * PiMat * G = UpsP * sys.B := by
    rw [hG, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
  have hrank : (UpsP * PiMat).rank = Fintype.card (Fin 1) := by
    rw [← Matrix.rank_transpose]
    refine (Matrix.rank_eq_card_iff_mulVec_injective (UpsP * PiMat)ᵀ).mpr fun a b hab ↦ ?_
    have hab' : a ᵥ* (UpsP * PiMat) = b ᵥ* (UpsP * PiMat) := by
      rwa [Matrix.mulVec_transpose, Matrix.mulVec_transpose] at hab
    have hmul := congrArg (· ᵥ* (UpsP * PiMat)⁻¹) hab'
    simpa only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hdet, Matrix.vecMul_one] using hmul
  have hsub := matrixSpectrum_subset_poleSet_reducedFamilyG Cp0 Cp1 hSylvR hSylvQp hCp0 hCp1
    hrank hF₂' hF₁' hG' (H₁ := 0)
  have hother : (-(5 : ℂ) / 7) ∈ (sys.reducedFamilyG S L PiMat F₂ F₁ G 0).poleSet := by
    rw [SecondOrderSystem.mem_poleSet_iff, Matrix.det_fin_one, Matrix.quadPencilEval_apply,
      SecondOrderSystem.reducedFamilyG_M, SecondOrderSystem.reducedFamilyG_D,
      SecondOrderSystem.reducedFamilyG_K]
    simp only [S, L, F₂, F₁, G, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.zero_apply, Fin.sum_univ_one, ↓reduceIte, smul_eq_mul, sq]
    norm_num
  have hnot_Qp : (-(5 : ℂ) / 7) ∉ matrixSpectrum Qp := by
    rw [mem_matrixSpectrum_iff, Matrix.det_fin_one]
    simp only [Qp, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul,
      mul_one]
    norm_num
  exact ⟨sys, S, L, Qp, Rp, PiMat, UpsP, Cp0, Cp1, F₂, F₁, G,
    hSylvR, hSylvQp, hCp0, hCp1, hUP, hF₂, hF₁, hG, hsub, hother, hnot_Qp⟩

/-- Joint non-vacuity witness for **Theorem 4** and **Corollary 1** on an asymptotically stable
`Fin 3 → Fin 2` (`Fin 1 ⊕ Fin 1`) system with genuine zero `z = 0` (`W(0) = 0`, `W(1) ≠ 0`),
simultaneously matching moments at `{1, 2}`, placing a prescribed pole at `-2`, and placing a
prescribed zero at `0` (while `0 ∉ red.poleSet`, so `red.transferFun 0 0 0 = 0`). -/
theorem exists_poleZeroPlacement_fin3_to_fin2_witness :
    ∃ (sys : SecondOrderSystem (Fin 3) (Fin 1) (Fin 1) ℂ)
      (S : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ) (L : Matrix (Fin 1) (Fin 1 ⊕ Fin 1) ℂ)
      (PiMat : Matrix (Fin 3) (Fin 1 ⊕ Fin 1) ℂ)
      (Qp Rp Qz Rz : Matrix (Fin 1) (Fin 1) ℂ)
      (UpsP UpsZ : Matrix (Fin 1) (Fin 3) ℂ)
      (Cp0 Cp1 : Matrix (Fin 1) (Fin 3) ℂ),
      let Ups := Matrix.fromRows UpsP UpsZ
      let F₂ := (Ups * PiMat)⁻¹ * Matrix.fromRows (UpsP * sys.M * PiMat) (-(UpsZ * sys.M * PiMat))
      let F₁ := (Ups * PiMat)⁻¹ * Matrix.fromRows (UpsP * sys.D * PiMat) (-(UpsZ * sys.D * PiMat))
      let G := (Ups * PiMat)⁻¹ * Matrix.fromRows (UpsP * sys.B) 0
      let red := sys.reducedFamilyG S L PiMat F₂ F₁ G (sys.Cv * PiMat)
      sys.IsRightSecondOrderSylvester S L PiMat ∧
      Qp ^ 2 * UpsP * sys.M + Qp * UpsP * sys.D + UpsP * sys.K = Rp * Cp0 + Qp * Rp * Cp1 ∧
      Cp0 * PiMat = 0 ∧ Cp1 * PiMat = 0 ∧
      Matrix.IsControllable Qz Rz ∧
      sys.IsLeftSecondOrderSylvester Qz Rz UpsZ ∧
      UpsZ * sys.B = 0 ∧
      IsUnit (Ups * PiMat) ∧
      matrixSpectrum Qp ⊆ red.poleSet ∧
      matrixSpectrum Qz ⊆ red.zeroSet ∧
      (-2 : ℂ) ∈ red.poleSet ∧
      (0 : ℂ) ∈ red.zeroSet ∧
      (0 : ℂ) ∉ red.poleSet ∧
      red.transferFun 0 0 0 = 0 := by
  let sys : SecondOrderSystem (Fin 3) (Fin 1) (Fin 1) ℂ :=
    { M := 1, D := Matrix.diagonal ![2, 4, 6], K := Matrix.diagonal ![1, 3, 5]
      B := Matrix.of ![![1], ![1], ![1]], Cp := Matrix.of ![![1, -3, 0]], Cv := 0 }
  let S : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ :=
    Matrix.diagonal (Sum.elim (fun _ ↦ (1 : ℂ)) (fun _ ↦ (2 : ℂ)))
  let L : Matrix (Fin 1) (Fin 1 ⊕ Fin 1) ℂ := Matrix.of fun _ _ ↦ 1
  let PiMat : Matrix (Fin 3) (Fin 1 ⊕ Fin 1) ℂ :=
    Matrix.of fun i j ↦
      match j with
      | Sum.inl _ => (![1 / 4, 1 / 8, 1 / 12] : Fin 3 → ℂ) i
      | Sum.inr _ => (![1 / 9, 1 / 15, 1 / 21] : Fin 3 → ℂ) i
  let Qp : Matrix (Fin 1) (Fin 1) ℂ := (-2 : ℂ) • 1
  let Rp : Matrix (Fin 1) (Fin 1) ℂ := 1
  let UpsP : Matrix (Fin 1) (Fin 3) ℂ := Matrix.of ![![3, 20, -7]]
  let Cp0 : Matrix (Fin 1) (Fin 3) ℂ := Matrix.of ![![3, -20, 21]]
  let Cp1 : Matrix (Fin 1) (Fin 3) ℂ := 0
  let Qz : Matrix (Fin 1) (Fin 1) ℂ := 0
  let Rz : Matrix (Fin 1) (Fin 1) ℂ := 1
  let UpsZ : Matrix (Fin 1) (Fin 3) ℂ := Matrix.of ![![1, -1, 0]]
  have hSylvR : sys.IsRightSecondOrderSylvester S L PiMat := by
    rw [SecondOrderSystem.isRightSecondOrderSylvester_iff]
    ext i j; fin_cases i <;> rcases j with j | j <;> fin_cases j <;>
      · simp only [sys, S, L, PiMat, sq, Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply,
          Matrix.diagonal_apply, Matrix.of_apply, Fintype.sum_sum_type, Fin.sum_univ_three,
          Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Sum.elim_inl, Sum.elim_inr, ↓reduceIte, reduceCtorEq]
        norm_num
  have hSylvQp : Qp ^ 2 * UpsP * sys.M + Qp * UpsP * sys.D + UpsP * sys.K =
      Rp * Cp0 + Qp * Rp * Cp1 := by
    ext i j; fin_cases i; fin_cases j <;>
      · simp only [sys, Qp, Rp, UpsP, Cp0, Cp1, sq, Matrix.add_apply, Matrix.mul_apply,
          Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, Matrix.of_apply,
          Matrix.mul_zero, Matrix.zero_apply, Fin.sum_univ_three, Fin.sum_univ_one, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_fin_one,
          smul_eq_mul, ↓reduceIte]
        norm_num
  have hCp0 : Cp0 * PiMat = 0 := by
    ext i j; fin_cases i; rcases j with j | j <;> fin_cases j <;>
      · simp only [Cp0, PiMat, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply,
          Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two]
        norm_num
  have hCp1 : Cp1 * PiMat = 0 := by simp [Cp1]
  have hctrlZ : Matrix.IsControllable Qz Rz :=
    Matrix.isControllable_iff_pbh.mpr fun _ v hv _ hRv ↦ hv (by simpa [Rz] using hRv)
  have hSylvQz : sys.IsLeftSecondOrderSylvester Qz Rz UpsZ := by
    rw [SecondOrderSystem.isLeftSecondOrderSylvester_iff]
    ext i j; fin_cases i; fin_cases j <;>
      · simp only [sys, Qz, Rz, UpsZ, sq, Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply,
          Matrix.diagonal_apply, Matrix.of_apply, Matrix.zero_mul, Matrix.mul_zero,
          Matrix.zero_apply, Fin.sum_univ_three, Fin.sum_univ_one, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_fin_one]
        norm_num
  have hUpsZ_B : UpsZ * sys.B = 0 := by
    ext i j; fin_cases i; fin_cases j
    simp only [sys, UpsZ, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply, Fin.sum_univ_three,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_fin_one]
    norm_num
  let Ups := Matrix.fromRows UpsP UpsZ
  have hUP_eq : Ups * PiMat = Matrix.fromBlocks
      (Matrix.of ![![(8 : ℂ) / 3]]) (Matrix.of ![![(4 : ℂ) / 3]])
      (Matrix.of ![![(1 : ℂ) / 8]]) (Matrix.of ![![(2 : ℂ) / 45]]) := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      · simp only [Ups, UpsP, UpsZ, PiMat, Matrix.mul_apply, Matrix.fromRows_apply_inl,
          Matrix.fromRows_apply_inr, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply,
          Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_fin_one]
        norm_num
  let UPinv : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ := Matrix.fromBlocks
      (Matrix.of ![![-(12 : ℂ) / 13]]) (Matrix.of ![![(360 : ℂ) / 13]])
      (Matrix.of ![![(135 : ℂ) / 52]]) (Matrix.of ![![-(720 : ℂ) / 13]])
  have hUP_mul : (Ups * PiMat) * UPinv = 1 := by
    rw [hUP_eq]
    ext i j; rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      · simp only [UPinv, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
          Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.one_apply, Matrix.cons_val_fin_one,
          ↓reduceIte, reduceCtorEq]
        norm_num
  have hUP_inv_mul : UPinv * (Ups * PiMat) = 1 := by
    rw [hUP_eq]
    ext i j; rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      · simp only [UPinv, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
          Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.one_apply, Matrix.cons_val_fin_one,
          ↓reduceIte, reduceCtorEq]
        norm_num
  have hUP : IsUnit (Ups * PiMat) := ⟨⟨Ups * PiMat, UPinv, hUP_mul, hUP_inv_mul⟩, rfl⟩
  have hUPinv_eq : (Ups * PiMat)⁻¹ = UPinv := Matrix.inv_eq_right_inv hUP_mul
  obtain ⟨hP, hZ⟩ := poleZeroPlacement_reducedFamilyG_of_isUnit Cp0 Cp1 hSylvR hSylvQp hCp0 hCp1
    hctrlZ hSylvQz hUpsZ_B hUP
  have hm2 : (-2 : ℂ) ∈ matrixSpectrum Qp := by simp [Qp, mem_matrixSpectrum_iff]
  have h0_Qz : (0 : ℂ) ∈ matrixSpectrum Qz := by simp [Qz, mem_matrixSpectrum_iff]
  let F₂ := (Ups * PiMat)⁻¹ * Matrix.fromRows (UpsP * sys.M * PiMat) (-(UpsZ * sys.M * PiMat))
  let F₁ := (Ups * PiMat)⁻¹ * Matrix.fromRows (UpsP * sys.D * PiMat) (-(UpsZ * sys.D * PiMat))
  let G := (Ups * PiMat)⁻¹ * Matrix.fromRows (UpsP * sys.B) 0
  let red := sys.reducedFamilyG S L PiMat F₂ F₁ G (sys.Cv * PiMat)
  have hredK : red.K = Matrix.fromBlocks
      (Matrix.of ![![-(19 : ℂ) / 13]]) (0 : Matrix (Fin 1) (Fin 1) ℂ)
      (Matrix.of ![![(90 : ℂ) / 13]]) (Matrix.of ![![(2 : ℂ)]]) := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      · simp only [red, F₂, F₁, G, SecondOrderSystem.reducedFamilyG_K, hUPinv_eq, UPinv,
          sys, S, L, PiMat, UpsP, UpsZ, sq, Matrix.sub_apply, Matrix.mul_apply,
          Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.diagonal_apply, Matrix.one_apply, Matrix.neg_apply, Matrix.zero_apply,
          Matrix.of_apply, Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_one,
          Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_fin_one, Sum.elim_inl, Sum.elim_inr, ↓reduceIte, Fin.reduceEq,
          reduceCtorEq]
        norm_num
  have h0_not_pole : (0 : ℂ) ∉ red.poleSet := by
    rw [SecondOrderSystem.mem_poleSet_iff, Matrix.quadPencilEval_zero, hredK,
      Matrix.det_fromBlocks_zero₁₂, Matrix.det_fin_one, Matrix.det_fin_one]
    simp only [Matrix.of_apply, Matrix.cons_val_fin_one]
    norm_num
  have htf0 : red.transferFun 0 0 0 = 0 :=
    (SecondOrderSystem.mem_zeroSet_iff_transferFun_eq_zero h0_not_pole).mp (hZ h0_Qz)
  exact ⟨sys, S, L, PiMat, Qp, Rp, Qz, Rz, UpsP, UpsZ, Cp0, Cp1,
    hSylvR, hSylvQp, hCp0, hCp1, hctrlZ, hSylvQz, hUpsZ_B, hUP, hP, hZ, hP hm2, hZ h0_Qz,
    h0_not_pole, htf0⟩

end Remark3AndNonVacuity

end Papers.arxiv_2305_01254
