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

public import PaperLib.LinearAlgebra.Submodule.EndomorphismOrder.InvariantFactors
public import PaperLib.LinearAlgebra.JordanNormalForm.Basic
public import Papers.arxiv_2305_01254.QuadResolvent

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Zero
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Moments, Second-Order Sylvester Characterizations, and Reduced-Order Families

Formalizes Section III-A and Section III-B of `arXiv:2305.01254v3`
(`main_V05arXiv_ExtendedVersion.tex`, lines 351–539, and Appendices A–C): Lemma 1, Lemma 2,
Theorem 1, Proposition 3, and the reduced-order families (17)–(18).

## Main declarations

- `Papers.«arxiv-2305.01254».existsUnique_rightSylvester_diagonal`,
  `Papers.«arxiv-2305.01254».col_rightSylvester_diagonal`,
  `Papers.«arxiv-2305.01254».col_output_rightSylvester_diagonal`,
  `Papers.«arxiv-2305.01254».entry_output_rightSylvester_diagonal_siso`,
  `Papers.«arxiv-2305.01254».existsUnique_leftSylvester_diagonal`,
  `Papers.«arxiv-2305.01254».row_leftSylvester_diagonal`,
  `Papers.«arxiv-2305.01254».row_output_leftSylvester_diagonal`,
  `Papers.«arxiv-2305.01254».entry_output_leftSylvester_diagonal_siso`.
- `Papers.«arxiv-2305.01254».alternatingSignDiag`,
  `Papers.«arxiv-2305.01254».SecondOrderMomentsEqAtSpectrum`,
  `Papers.«arxiv-2305.01254».RealSecondOrderMomentsEqAtSpectrum`,
  `Papers.«arxiv-2305.01254».mulVec_output_rightSylvester_of_pow_eq_zero`,
  `Papers.«arxiv-2305.01254».vecMul_output_leftSylvester_of_pow_eq_zero`,
  `Papers.«arxiv-2305.01254».col_output_upperJordanBlock_mul_alternatingSignDiag`,
  `Papers.«arxiv-2305.01254».row_alternatingSignDiag_mul_output_lowerJordanBlock`,
  `Papers.«arxiv-2305.01254».isNonderogatory_of_isObservable_siso`.
- `Papers.«arxiv-2305.01254».secondOrderMomentsEqAtSpectrum_iff_right_eq`,
  `Papers.«arxiv-2305.01254».secondOrderMomentsEqAtSpectrum_iff_left_eq`,
  `Papers.«arxiv-2305.01254».momentsEq_singlePoint_iff_right_eq`,
  `Papers.«arxiv-2305.01254».momentsEq_singlePoint_iff_left_eq`.
- `Papers.«arxiv-2305.01254».secondOrderMomentsEqAtSpectrum_reduced_right_iff`,
  `Papers.«arxiv-2305.01254».secondOrderMomentsEqAtSpectrum_reduced_left_iff`,
  `Papers.«arxiv-2305.01254».isRightSecondOrderSylvester_reducedFamilyG_one`,
  `Papers.«arxiv-2305.01254».secondOrderMomentsEqAtSpectrum_reducedFamilyG`,
  `Papers.«arxiv-2305.01254».transferFun_reducedFamilyG_mulVec_col`,
  `Papers.«arxiv-2305.01254».isLeftSecondOrderSylvester_reducedFamilyH_one`,
  `Papers.«arxiv-2305.01254».secondOrderMomentsEqAtSpectrum_reducedFamilyH`,
  `Papers.«arxiv-2305.01254».vecMul_transferFun_reducedFamilyH_row`,
  `Papers.«arxiv-2305.01254».exists_fin2_to_fin1_reducedFamily_witness`.

## Source correspondence

Corresponds to `main_V05arXiv_ExtendedVersion.tex`
(`arXiv:2305.01254v3`), Section III-A/III-B (`lines 351–539`) and Appendices A–C:
- Lemma 1: distinct interpolation points via diagonal `S` and `Q` (Eqs. (10a)–(10b)).
- Lemma 2: single interpolation point with higher derivatives using canonical Jordan blocks
  `Matrix.upperJordanBlock` and its transpose (Eqs. (11)–(12)).
- Theorem 1: general Sylvester characterizations at `σ(S)` and `σ(Q)` (Eqs. (13)–(14)).
- Proposition 3 and reduced-order families (17)–(18).

## Formalization notes

- `main_V05arXiv_ExtendedVersion.tex:391, 1672, 1678` (Lemma 1): repeated subscripts in
  `Q = diag(s_{ν+1}, s_{ν+1}, …)` and `Υᵀ = [Υ₁ᵀ, Υ₁ᵀ, …]`, plus index swap `s_{i+ν}`; formalized
  with uniform indexing.
- `main_V05arXiv_ExtendedVersion.tex:420–421, 445–446` (Lemma 2, Theorem 1): `S, L, Q, R` are
  typed over `ℝ` alongside complex `s_*, z_* ∈ ℂ \ Ω`; formalized over `ℂ` throughout.
-/

public section

namespace Papers.arxiv_2305_01254

open scoped Matrix ContDiff Topology
/-! ### 3. Lemma 1: Distinct Interpolation Points (Diagonal `S` and `Q`) -/

section Lemma1Diagonal

section Right
variable {n p q ν : Type*} [Fintype n] [DecidableEq n] [Fintype p] [Fintype ν] [DecidableEq ν]

/-- **Lemma 1, Part 1 (`\label{lem:2Omoments1}`, `\eqref{eq:Sylv_nu}`)**. -/
theorem existsUnique_rightSylvester_diagonal (sys : SecondOrderSystem n p q ℂ)
    (s_right : ν → ℂ) (L : Matrix p ν ℂ) (hs : ∀ i : ν, s_right i ∉ sys.poleSet) :
    ∃! PiMat : Matrix n ν ℂ,
      sys.IsRightSecondOrderSylvester (Matrix.diagonal s_right) L PiMat := by
  refine existsUnique_rightSecondOrderSylvester sys (Matrix.diagonal s_right) L ?_
  rw [matrixSpectrum_diagonal, Set.disjoint_left]; rintro _ ⟨i, rfl⟩; exact hs i

/-- Exact column formula for `sys.IsRightSecondOrderSylvester (Matrix.diagonal s_right) L`. -/
theorem col_rightSylvester_diagonal {sys : SecondOrderSystem n p q ℂ} {s_right : ν → ℂ}
    {L : Matrix p ν ℂ} {PiMat : Matrix n ν ℂ}
    (hSylv : sys.IsRightSecondOrderSylvester (Matrix.diagonal s_right) L PiMat)
    {i : ν} (hi : s_right i ∉ sys.poleSet) :
    (fun r : n ↦ PiMat r i) =
      ((Matrix.quadPencilEval sys.M sys.D sys.K (s_right i))⁻¹ * sys.B) *ᵥ
        (fun c : p ↦ L c i) := by
  let e : ν → ℂ := Pi.single i 1
  have hSe : Matrix.diagonal s_right *ᵥ e = s_right i • e := by
    ext j; by_cases hij : j = i <;> simp [e, hij]
  have hS2e : (Matrix.diagonal s_right ^ 2) *ᵥ e = s_right i ^ 2 • e := by
    rw [sq, ← Matrix.mulVec_mulVec, hSe, Matrix.mulVec_smul, hSe, smul_smul, sq]
  have hcol := congrArg (· *ᵥ e) (SecondOrderSystem.isRightSecondOrderSylvester_iff.mp hSylv)
  simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hS2e, hSe, Matrix.mulVec_smul] at hcol
  have hpen : Matrix.quadPencilEval sys.M sys.D sys.K (s_right i) *ᵥ (PiMat *ᵥ e) =
      sys.B *ᵥ (L *ᵥ e) := by
    rwa [Matrix.quadPencilEval_def, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec]
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp
    (SecondOrderSystem.notMem_poleSet_iff_isUnit.mp hi)
  have hPe : PiMat *ᵥ e =
      ((Matrix.quadPencilEval sys.M sys.D sys.K (s_right i))⁻¹ * sys.B) *ᵥ (L *ᵥ e) := by
    calc PiMat *ᵥ e = ((Matrix.quadPencilEval sys.M sys.D sys.K (s_right i))⁻¹ *
            Matrix.quadPencilEval sys.M sys.D sys.K (s_right i)) *ᵥ (PiMat *ᵥ e) := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
      _ = ((Matrix.quadPencilEval sys.M sys.D sys.K (s_right i))⁻¹ * sys.B) *ᵥ (L *ᵥ e) := by
          rw [← Matrix.mulVec_mulVec, hpen, Matrix.mulVec_mulVec]
  rw [show L *ᵥ e = fun c ↦ L c i by ext c; simp [e]] at hPe
  ext r; rw [show PiMat r i = (PiMat *ᵥ e) r by simp [e], hPe]

/-- **Lemma 1, Part 1 output relation (`\label{lem:2Omoments1}`)**. -/
theorem col_output_rightSylvester_diagonal {sys : SecondOrderSystem n p q ℂ} {s_right : ν → ℂ}
    {L : Matrix p ν ℂ} {PiMat : Matrix n ν ℂ}
    (hSylv : sys.IsRightSecondOrderSylvester (Matrix.diagonal s_right) L PiMat)
    {i : ν} (hi : s_right i ∉ sys.poleSet) :
    (fun r : q ↦ (sys.Cp * PiMat + sys.Cv * PiMat * Matrix.diagonal s_right) r i) =
      sys.matrixMoment 0 (s_right i) *ᵥ (fun c : p ↦ L c i) := by
  let e : ν → ℂ := Pi.single i 1
  have hSe : Matrix.diagonal s_right *ᵥ e = s_right i • e := by
    ext j; by_cases hij : j = i <;> simp [e, hij]
  have hcol : PiMat *ᵥ e =
      ((Matrix.quadPencilEval sys.M sys.D sys.K (s_right i))⁻¹ * sys.B) *ᵥ
        (fun c : p ↦ L c i) := by
    rw [show PiMat *ᵥ e = fun r ↦ PiMat r i by ext r; simp [e]]
    exact col_rightSylvester_diagonal hSylv hi
  have hout : (sys.Cp * PiMat + sys.Cv * PiMat * Matrix.diagonal s_right) *ᵥ e =
      sys.matrixMoment 0 (s_right i) *ᵥ (fun c : p ↦ L c i) := by
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hSe, Matrix.mulVec_smul, Matrix.mulVec_smul, ← Matrix.smul_mulVec, ← Matrix.add_mulVec, hcol,
      Matrix.mulVec_mulVec, SecondOrderSystem.matrixMoment_zero, SecondOrderSystem.transferFun_def,
      Matrix.mul_assoc]
  ext r; rw [show (sys.Cp * PiMat + sys.Cv * PiMat * Matrix.diagonal s_right) r i =
    ((sys.Cp * PiMat + sys.Cv * PiMat * Matrix.diagonal s_right) *ᵥ e) r by simp [e], hout]

/-- SISO specialization of Lemma 1 Part 1 (`p = q = Fin 1`, `L 0 i = 1`). -/
theorem entry_output_rightSylvester_diagonal_siso {sys : SecondOrderSystem n (Fin 1) (Fin 1) ℂ}
    {s_right : ν → ℂ} {L : Matrix (Fin 1) ν ℂ} {PiMat : Matrix n ν ℂ}
    (hSylv : sys.IsRightSecondOrderSylvester (Matrix.diagonal s_right) L PiMat)
    {i : ν} (hi : s_right i ∉ sys.poleSet) (hLi : L 0 i = 1) :
    (sys.Cp * PiMat + sys.Cv * PiMat * Matrix.diagonal s_right) 0 i =
      sys.complexMoment 0 (s_right i) := by
  have h := congrFun (col_output_rightSylvester_diagonal hSylv hi) 0
  simpa [Matrix.mulVec, dotProduct, hLi, SecondOrderSystem.matrixMoment_apply_zero_zero] using h

end Right

section Left
variable {n p q ν : Type*} [Fintype n] [DecidableEq n] [Fintype q] [Fintype ν] [DecidableEq ν]

/-- **Lemma 1, Part 2 (`\label{lem:2Omoments1}`, `\eqref{eq:Sylv_nu2}`)**. -/
theorem existsUnique_leftSylvester_diagonal (sys : SecondOrderSystem n p q ℂ)
    (s_left : ν → ℂ) (R : Matrix ν q ℂ) (hs : ∀ i : ν, s_left i ∉ sys.poleSet) :
    ∃! UpsMat : Matrix ν n ℂ,
      sys.IsLeftSecondOrderSylvester (Matrix.diagonal s_left) R UpsMat := by
  refine existsUnique_leftSecondOrderSylvester sys (Matrix.diagonal s_left) R ?_
  rw [matrixSpectrum_diagonal, Set.disjoint_left]; rintro _ ⟨i, rfl⟩; exact hs i

/-- Exact row formula for `sys.IsLeftSecondOrderSylvester (Matrix.diagonal s_left) R`. -/
theorem row_leftSylvester_diagonal {sys : SecondOrderSystem n p q ℂ} {s_left : ν → ℂ}
    {R : Matrix ν q ℂ} {UpsMat : Matrix ν n ℂ}
    (hSylv : sys.IsLeftSecondOrderSylvester (Matrix.diagonal s_left) R UpsMat)
    {i : ν} (hi : s_left i ∉ sys.poleSet) :
    (fun c : n ↦ UpsMat i c) = (fun r : q ↦ R i r) ᵥ*
      ((sys.Cp + s_left i • sys.Cv) *
        (Matrix.quadPencilEval sys.M sys.D sys.K (s_left i))⁻¹) := by
  let e : ν → ℂ := Pi.single i 1
  have heQ : e ᵥ* Matrix.diagonal s_left = s_left i • e := by
    ext j; by_cases hij : j = i <;> simp [e, hij]
  have heQ2 : e ᵥ* Matrix.diagonal s_left ^ 2 = s_left i ^ 2 • e := by
    rw [sq, ← Matrix.vecMul_vecMul, heQ, Matrix.smul_vecMul, heQ, smul_smul, sq]
  have hrow := congrArg (e ᵥ* ·) (SecondOrderSystem.isLeftSecondOrderSylvester_iff.mp hSylv)
  simp only [Matrix.vecMul_add, ← Matrix.vecMul_vecMul, heQ2, heQ, Matrix.smul_vecMul] at hrow
  have hpen : (e ᵥ* UpsMat) ᵥ* Matrix.quadPencilEval sys.M sys.D sys.K (s_left i) =
      (e ᵥ* R) ᵥ* (sys.Cp + s_left i • sys.Cv) := by
    rw [Matrix.quadPencilEval_def, Matrix.vecMul_add, Matrix.vecMul_add, Matrix.vecMul_smul,
      Matrix.vecMul_smul, Matrix.vecMul_add, Matrix.vecMul_smul]; exact hrow
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp
    (SecondOrderSystem.notMem_poleSet_iff_isUnit.mp hi)
  have hUe : e ᵥ* UpsMat =
      (e ᵥ* R) ᵥ* ((sys.Cp + s_left i • sys.Cv) *
        (Matrix.quadPencilEval sys.M sys.D sys.K (s_left i))⁻¹) := by
    calc e ᵥ* UpsMat = (e ᵥ* UpsMat) ᵥ* (Matrix.quadPencilEval sys.M sys.D sys.K (s_left i) *
            (Matrix.quadPencilEval sys.M sys.D sys.K (s_left i))⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ hdet, Matrix.vecMul_one]
      _ = (e ᵥ* R) ᵥ*
            ((sys.Cp + s_left i • sys.Cv) *
              (Matrix.quadPencilEval sys.M sys.D sys.K (s_left i))⁻¹) := by
          rw [← Matrix.vecMul_vecMul, hpen, Matrix.vecMul_vecMul]
  rw [show e ᵥ* R = fun r ↦ R i r by ext r; simp [e]] at hUe
  ext c; rw [show UpsMat i c = (e ᵥ* UpsMat) c by simp [e], hUe]

/-- **Lemma 1, Part 2 output relation (`\label{lem:2Omoments1}`)**. -/
theorem row_output_leftSylvester_diagonal {sys : SecondOrderSystem n p q ℂ} {s_left : ν → ℂ}
    {R : Matrix ν q ℂ} {UpsMat : Matrix ν n ℂ}
    (hSylv : sys.IsLeftSecondOrderSylvester (Matrix.diagonal s_left) R UpsMat)
    {i : ν} (hi : s_left i ∉ sys.poleSet) :
    (fun c : p ↦ (UpsMat * sys.B) i c) =
      (fun r : q ↦ R i r) ᵥ* sys.matrixMoment 0 (s_left i) := by
  let e : ν → ℂ := Pi.single i 1
  have hrow : e ᵥ* UpsMat = (fun r : q ↦ R i r) ᵥ*
      ((sys.Cp + s_left i • sys.Cv) * (Matrix.quadPencilEval sys.M sys.D sys.K (s_left i))⁻¹) := by
    rw [show e ᵥ* UpsMat = fun c ↦ UpsMat i c by ext c; simp [e]]
    exact row_leftSylvester_diagonal hSylv hi
  have hout : e ᵥ* (UpsMat * sys.B) = (fun r : q ↦ R i r) ᵥ* sys.matrixMoment 0 (s_left i) := by
    rw [← Matrix.vecMul_vecMul, hrow, Matrix.vecMul_vecMul, SecondOrderSystem.matrixMoment_zero,
      SecondOrderSystem.transferFun_def]
  ext c; rw [show (UpsMat * sys.B) i c = (e ᵥ* (UpsMat * sys.B)) c by simp [e], hout]

/-- SISO specialization of Lemma 1 Part 2 (`p = q = Fin 1`, `R i 0 = 1`). -/
theorem entry_output_leftSylvester_diagonal_siso {sys : SecondOrderSystem n (Fin 1) (Fin 1) ℂ}
    {s_left : ν → ℂ} {R : Matrix ν (Fin 1) ℂ} {UpsMat : Matrix ν n ℂ}
    (hSylv : sys.IsLeftSecondOrderSylvester (Matrix.diagonal s_left) R UpsMat)
    {i : ν} (hi : s_left i ∉ sys.poleSet) (hRi : R i 0 = 1) :
    (UpsMat * sys.B) i 0 = sys.complexMoment 0 (s_left i) := by
  have h := congrFun (row_output_leftSylvester_diagonal hSylv hi) 0
  simpa [Matrix.vecMul, dotProduct, hRi, SecondOrderSystem.matrixMoment_apply_zero_zero] using h

end Left
end Lemma1Diagonal

/-! ### 4. Generalized Eigenvector Moment Formulas, Lemma 2, Theorem 1, and Proposition 3 -/

section MomentsAndTheorem1

/-- Alternating-sign diagonal matrix `Φ_ν = diag(1, -1, ..., (-1)^ν)` (`\eqref{eq:one2one}`). -/
def alternatingSignDiag (ν : ℕ) : Matrix (Fin (ν + 1)) (Fin (ν + 1)) ℂ :=
  Matrix.diagonal fun k : Fin (ν + 1) ↦ (-1 : ℂ) ^ (k.1 : ℕ)

theorem alternatingSignDiag_def (ν : ℕ) :
    alternatingSignDiag ν = Matrix.diagonal fun k : Fin (ν + 1) ↦ (-1 : ℂ) ^ (k.1 : ℕ) := by rfl

@[simp, grind =] theorem alternatingSignDiag_apply (ν : ℕ) (i j : Fin (ν + 1)) :
    alternatingSignDiag ν i j = if i = j then (-1 : ℂ) ^ (i.1 : ℕ) else 0 := by
  rw [alternatingSignDiag_def, Matrix.diagonal_apply]

section SpectrumDefs
variable {n₁ n₂ ν : Type*} [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
  [Fintype ν] [DecidableEq ν]

/-- Two complex SISO second-order systems match moments at `matrixSpectrum S` (with multiplicities
given by `S.charpoly.rootMultiplicity`). -/
def SecondOrderMomentsEqAtSpectrum (sys₁ : SecondOrderSystem n₁ (Fin 1) (Fin 1) ℂ)
    (sys₂ : SecondOrderSystem n₂ (Fin 1) (Fin 1) ℂ) (S : Matrix ν ν ℂ) : Prop :=
  ∀ s ∈ matrixSpectrum S, ∀ k < S.charpoly.rootMultiplicity s,
    sys₁.complexMoment k s = sys₂.complexMoment k s

theorem secondOrderMomentsEqAtSpectrum_def (sys₁ : SecondOrderSystem n₁ (Fin 1) (Fin 1) ℂ)
    (sys₂ : SecondOrderSystem n₂ (Fin 1) (Fin 1) ℂ) (S : Matrix ν ν ℂ) :
    SecondOrderMomentsEqAtSpectrum sys₁ sys₂ S =
      (∀ s ∈ matrixSpectrum S, ∀ k < S.charpoly.rootMultiplicity s,
        sys₁.complexMoment k s = sys₂.complexMoment k s) := by rfl

@[simp, grind =] theorem secondOrderMomentsEqAtSpectrum_iff
    {sys₁ : SecondOrderSystem n₁ (Fin 1) (Fin 1) ℂ}
    {sys₂ : SecondOrderSystem n₂ (Fin 1) (Fin 1) ℂ} {S : Matrix ν ν ℂ} :
    SecondOrderMomentsEqAtSpectrum sys₁ sys₂ S ↔
      ∀ s ∈ matrixSpectrum S, ∀ k < S.charpoly.rootMultiplicity s,
        sys₁.complexMoment k s = sys₂.complexMoment k s := by rfl

/-- Real wrapper for `SecondOrderMomentsEqAtSpectrum` via `toComplex` and `S.map Complex.ofReal`. -/
def RealSecondOrderMomentsEqAtSpectrum (sys₁ : SecondOrderSystem n₁ (Fin 1) (Fin 1) ℝ)
    (sys₂ : SecondOrderSystem n₂ (Fin 1) (Fin 1) ℝ) (S : Matrix ν ν ℝ) : Prop :=
  SecondOrderMomentsEqAtSpectrum sys₁.toComplex sys₂.toComplex (S.map Complex.ofReal)

theorem realSecondOrderMomentsEqAtSpectrum_def (sys₁ : SecondOrderSystem n₁ (Fin 1) (Fin 1) ℝ)
    (sys₂ : SecondOrderSystem n₂ (Fin 1) (Fin 1) ℝ) (S : Matrix ν ν ℝ) :
    RealSecondOrderMomentsEqAtSpectrum sys₁ sys₂ S =
      SecondOrderMomentsEqAtSpectrum sys₁.toComplex sys₂.toComplex (S.map Complex.ofReal) := by rfl

@[simp, grind =] theorem realSecondOrderMomentsEqAtSpectrum_iff
    {sys₁ : SecondOrderSystem n₁ (Fin 1) (Fin 1) ℝ}
    {sys₂ : SecondOrderSystem n₂ (Fin 1) (Fin 1) ℝ} {S : Matrix ν ν ℝ} :
    RealSecondOrderMomentsEqAtSpectrum sys₁ sys₂ S ↔
      SecondOrderMomentsEqAtSpectrum sys₁.toComplex sys₂.toComplex (S.map Complex.ofReal) := by rfl

end SpectrumDefs

section ScaledQuadRes
variable {n : Type*} [Fintype n] [DecidableEq n] (M D K : Matrix n n ℂ)

private noncomputable def scaledQuadRes (k : ℕ) (s : ℂ) : Matrix n n ℂ :=
  ((-1 : ℂ) ^ k / (k.factorial : ℂ)) • quadResolventDeriv M D K k s

private lemma scaledQuadRes_zero (s : ℂ) :
    scaledQuadRes M D K 0 s = (Matrix.quadPencilEval M D K s)⁻¹ := by
  simp [scaledQuadRes]

private lemma scaledQuadRes_one {s : ℂ} (hs : IsUnit (Matrix.quadPencilEval M D K s)) :
    scaledQuadRes M D K 1 s =
      (Matrix.quadPencilEval M D K s)⁻¹ * ((2 : ℂ) • s • M + D) *
        (Matrix.quadPencilEval M D K s)⁻¹ := by
  simp [scaledQuadRes, quadResolventDeriv_one M D K hs]

private lemma scaledQuadRes_left_rec (m : ℕ) {s : ℂ}
    (hs : IsUnit (Matrix.quadPencilEval M D K s)) :
    Matrix.quadPencilEval M D K s * scaledQuadRes M D K (m + 2) s =
      ((2 : ℂ) • s • M + D) * scaledQuadRes M D K (m + 1) s - M * scaledQuadRes M D K m s := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hs
  have hrec := quadResolventDeriv_left_rec M D K (k := m + 2) (by omega) hs
  rw [show (m + 2) - 1 = m + 1 by omega, show (m + 2) - 2 = m by omega] at hrec
  have hmul := congrArg (Matrix.quadPencilEval M D K s * ·) hrec
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul,
    Matrix.one_mul] at hmul
  have hfac1 : ((-1 : ℂ) ^ (m + 2) / ((m + 2).factorial : ℂ)) * (-((m + 2 : ℕ) : ℂ)) =
      ((-1 : ℂ) ^ (m + 1) / ((m + 1).factorial : ℂ)) := by
    have : ((m + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have : ((m + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [Nat.factorial_succ (m + 1), Nat.cast_mul, pow_succ]; field_simp
  have hfac2 : ((-1 : ℂ) ^ (m + 2) / ((m + 2).factorial : ℂ)) *
      ((((m + 2) * (m + 1) : ℕ) / 2 : ℂ)) * (2 : ℂ) = ((-1 : ℂ) ^ m / (m.factorial : ℂ)) := by
    have : ((m + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [Nat.factorial_succ (m + 1), Nat.factorial_succ m, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_mul, pow_succ, pow_succ]; field_simp
  dsimp [scaledQuadRes]
  rw [Matrix.mul_smul, hmul, smul_sub, smul_smul, hfac1, smul_mul_assoc (2 : ℂ) M, smul_smul,
    smul_smul, smul_smul, hfac2, Matrix.mul_smul, Matrix.mul_smul]

end ScaledQuadRes

private lemma matrixMoment_eq_scaledQuadRes {n p q : Type*} [Fintype n] [DecidableEq n]
    (sys : SecondOrderSystem n p q ℂ) (k : ℕ) {s : ℂ} (hs : s ∉ sys.poleSet) :
    sys.matrixMoment k s =
      match k with
      | 0 => (sys.Cp + s • sys.Cv) * scaledQuadRes sys.M sys.D sys.K 0 s * sys.B
      | m + 1 => ((sys.Cp + s • sys.Cv) * scaledQuadRes sys.M sys.D sys.K (m + 1) s -
          sys.Cv * scaledQuadRes sys.M sys.D sys.K m s) * sys.B := by
  cases k with
  | zero =>
    rw [SecondOrderSystem.matrixMoment_zero, SecondOrderSystem.transferFun_def, scaledQuadRes_zero]
  | succ m =>
    have hQ := SecondOrderSystem.notMem_poleSet_iff_isUnit.mp hs
    have hlin := iteratedDeriv_linear_mul_quadResolvent sys.M sys.D sys.K sys.Cp sys.Cv
      (Nat.succ_pos m) hQ
    rw [show m.succ - 1 = m from rfl] at hlin
    have hraw : sys.matrixMoment (m + 1) s = ((-1 : ℂ) ^ (m + 1) / ((m + 1).factorial : ℂ)) •
        ((((m + 1 : ℕ) : ℂ) • (sys.Cv * quadResolventDeriv sys.M sys.D sys.K m s) +
          (sys.Cp + s • sys.Cv) * quadResolventDeriv sys.M sys.D sys.K (m + 1) s) * sys.B) := by
      ext i j; rw [SecondOrderSystem.matrixMoment_apply,
        show (fun z : ℂ ↦ sys.transferFun z i j) = fun z : ℂ ↦ ∑ c : n,
          ((sys.Cp + z • sys.Cv) * (Matrix.quadPencilEval sys.M sys.D sys.K z)⁻¹) i c *
            sys.B c j by
          ext z; simp [SecondOrderSystem.transferFun_apply, Matrix.mul_apply],
        iteratedDeriv_fun_sum fun c _ ↦
          ((contDiffAt_linear_mul_quadResolvent_apply sys.M sys.D sys.K sys.Cp sys.Cv hQ i c).of_le
            le_top).mul contDiffAt_const, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
      congr 1; refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [iteratedDeriv_mul_const_field]
      exact congrArg (· * sys.B c j) (congrFun (congrFun hlin i) c)
    have hfac : ((-1 : ℂ) ^ (m + 1) / ((m + 1).factorial : ℂ)) * ((m + 1 : ℕ) : ℂ) =
        -((-1 : ℂ) ^ m / (m.factorial : ℂ)) := by
      have : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [Nat.factorial_succ m, Nat.cast_mul, pow_succ]; field_simp
    rw [hraw]; dsimp [scaledQuadRes]
    rw [← Matrix.smul_mul, smul_add, smul_smul, hfac, neg_smul, Matrix.mul_smul, Matrix.mul_smul,
      sub_eq_add_neg, add_comm]

private lemma mulVec_sum_range {a b : Type*} [Fintype b] (A : Matrix a b ℂ) (f : ℕ → b → ℂ)
    (t : ℕ) : A *ᵥ (∑ k ∈ Finset.range t, f k) = ∑ k ∈ Finset.range t, A *ᵥ f k := by
  induction t with
  | zero => simp
  | succ t iht => rw [Finset.sum_range_succ, Finset.sum_range_succ, Matrix.mulVec_add, iht]

/-- **Core generalized-eigenvector moment expansion (right Sylvester, valid for ALL `M` including
singular mass matrices)**. -/
theorem mulVec_output_rightSylvester_of_pow_eq_zero {n p q ν : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [Fintype ν] [DecidableEq ν] {sys : SecondOrderSystem n p q ℂ} {S : Matrix ν ν ℂ}
    {L : Matrix p ν ℂ} {PiMat : Matrix n ν ℂ} (hSylv : sys.IsRightSecondOrderSylvester S L PiMat)
    {s : ℂ} (hs : s ∉ sys.poleSet) {m : ℕ} {v : ν → ℂ}
    (hv : ((s • (1 : Matrix ν ν ℂ) - S) ^ m) *ᵥ v = 0) :
    (sys.Cp * PiMat + sys.Cv * PiMat * S) *ᵥ v =
      ∑ k ∈ Finset.range m,
        sys.matrixMoment k s *ᵥ ((L * (s • (1 : Matrix ν ν ℂ) - S) ^ k) *ᵥ v) := by
  have hQ := SecondOrderSystem.notMem_poleSet_iff_isUnit.mp hs
  have hQdet := (Matrix.isUnit_iff_isUnit_det _).mp hQ
  let Qs := Matrix.quadPencilEval sys.M sys.D sys.K s
  let N : Matrix ν ν ℂ := s • (1 : Matrix ν ν ℂ) - S
  let R : ℕ → Matrix n n ℂ := fun k ↦ scaledQuadRes sys.M sys.D sys.K k s
  have hS : S = s • (1 : Matrix ν ν ℂ) - N := by dsimp [N]; abel
  have hS2 : S ^ 2 = s ^ 2 • (1 : Matrix ν ν ℂ) - (2 : ℂ) • s • N + N ^ 2 := by
    dsimp only [N]
    rw [sq (s • (1 : Matrix ν ν ℂ) - S), Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, ← sq S]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hPi_id : Qs * PiMat =
      sys.B * L + ((2 : ℂ) • s • sys.M + sys.D) * PiMat * N - sys.M * PiMat * N ^ 2 := by
    have h0 := SecondOrderSystem.isRightSecondOrderSylvester_iff.mp hSylv
    rw [hS2, hS] at h0; dsimp [Qs]; rw [Matrix.quadPencilEval_def, ← h0]; ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_add,
      Matrix.mul_sub, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]; ring
  have hkey : ∀ j : ℕ, ∀ w : ν → ℂ, (N ^ j) *ᵥ w = 0 →
      PiMat *ᵥ w = ∑ k ∈ Finset.range j, (R k * sys.B) *ᵥ ((L * N ^ k) *ᵥ w) := by
    intro j; induction j using Nat.strongRecOn with
    | ind j ih =>
      intro w hw; rcases j with _ | j
      · rw [show w = 0 by simpa using hw, Matrix.mulVec_zero, Finset.range_zero, Finset.sum_empty]
      · have hNw_pow : (N ^ j) *ᵥ (N *ᵥ w) = 0 := by rwa [Matrix.mulVec_mulVec, ← pow_succ]
        have h1 := ih j (Nat.lt_succ_self j) (N *ᵥ w) hNw_pow
        have hstep_vec : Qs *ᵥ (PiMat *ᵥ w) = sys.B *ᵥ (L *ᵥ w) +
            ((2 : ℂ) • s • sys.M + sys.D) *ᵥ (PiMat *ᵥ (N *ᵥ w)) -
            sys.M *ᵥ (PiMat *ᵥ ((N ^ 2) *ᵥ w)) := by
          simpa only [Matrix.sub_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec] using
            congrArg (· *ᵥ w) hPi_id
        have hNw_shift : ∀ k : ℕ, (L * N ^ k) *ᵥ (N *ᵥ w) = (L * N ^ (k + 1)) *ᵥ w := fun k ↦ by
          rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, ← pow_succ]
        have hmul_sum : Qs *ᵥ (PiMat *ᵥ w) =
            Qs *ᵥ (∑ k ∈ Finset.range (j + 1), (R k * sys.B) *ᵥ ((L * N ^ k) *ᵥ w)) := by
          rw [mulVec_sum_range, Finset.sum_range_succ']
          have hterm0 : Qs *ᵥ ((R 0 * sys.B) *ᵥ ((L * N ^ 0) *ᵥ w)) = sys.B *ᵥ (L *ᵥ w) := by
            rw [pow_zero, Matrix.mul_one, Matrix.mulVec_mulVec (L *ᵥ w), ← Matrix.mul_assoc,
              show R 0 = Qs⁻¹ from scaledQuadRes_zero _ _ _ s, Matrix.mul_nonsing_inv _ hQdet,
              Matrix.one_mul]
          cases j with
          | zero =>
            have hN1 : N *ᵥ w = 0 := by simpa using hw
            have hN2 : (N ^ 2) *ᵥ w = 0 := by
              rw [sq, ← Matrix.mulVec_mulVec, hN1, Matrix.mulVec_zero]
            rw [hstep_vec, hN1, hN2, Matrix.mulVec_zero, Matrix.mulVec_zero, Matrix.mulVec_zero,
              add_zero, sub_zero, Finset.range_zero, Finset.sum_empty, zero_add, hterm0]
          | succ j' =>
            have hN2_pow : (N ^ j') *ᵥ ((N ^ 2) *ᵥ w) = 0 := by
              rwa [Matrix.mulVec_mulVec, ← pow_add]
            have h2 : PiMat *ᵥ ((N ^ 2) *ᵥ w) =
                ∑ k ∈ Finset.range j', (R k * sys.B) *ᵥ ((L * N ^ (k + 2)) *ᵥ w) := by
              rw [ih j' (by omega) ((N ^ 2) *ᵥ w) hN2_pow]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              congr 1; rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, ← pow_add]
            rw [hstep_vec, h1, h2, mulVec_sum_range, mulVec_sum_range, Finset.sum_range_succ',
              Finset.sum_range_succ']
            have hterm1 : Qs *ᵥ ((R 1 * sys.B) *ᵥ ((L * N ^ 1) *ᵥ w)) =
                ((2 : ℂ) • s • sys.M + sys.D) *ᵥ ((R 0 * sys.B) *ᵥ ((L * N ^ 0) *ᵥ (N *ᵥ w))) := by
              rw [hNw_shift 0, Matrix.mulVec_mulVec ((L * N ^ 1) *ᵥ w) Qs,
                show (0 + 1 : ℕ) = 1 from rfl,
                Matrix.mulVec_mulVec ((L * N ^ 1) *ᵥ w) ((2 : ℂ) • s • sys.M + sys.D)]
              congr 1
              rw [show R 1 = Qs⁻¹ * ((2 : ℂ) • s • sys.M + sys.D) * Qs⁻¹ from
                  scaledQuadRes_one _ _ _ hQ, show R 0 = Qs⁻¹ from scaledQuadRes_zero _ _ _ s,
                ← Matrix.mul_assoc Qs (Qs⁻¹ * ((2 : ℂ) • s • sys.M + sys.D) * Qs⁻¹) sys.B,
                ← Matrix.mul_assoc Qs (Qs⁻¹ * ((2 : ℂ) • s • sys.M + sys.D)) Qs⁻¹,
                ← Matrix.mul_assoc Qs Qs⁻¹, Matrix.mul_nonsing_inv _ hQdet, Matrix.one_mul,
                Matrix.mul_assoc]
            have hrest : (∑ x ∈ Finset.range j', Qs *ᵥ ((R (x + 2) * sys.B) *ᵥ
                  ((L * N ^ (x + 2)) *ᵥ w))) =
                (∑ x ∈ Finset.range j', ((2 : ℂ) • s • sys.M + sys.D) *ᵥ
                  ((R (x + 1) * sys.B) *ᵥ ((L * N ^ (x + 1)) *ᵥ (N *ᵥ w)))) -
                (∑ x ∈ Finset.range j', sys.M *ᵥ ((R x * sys.B) *ᵥ ((L * N ^ (x + 2)) *ᵥ w))) := by
              rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [hNw_shift (x + 1), Matrix.mulVec_mulVec ((L * N ^ (x + 2)) *ᵥ w),
                Matrix.mulVec_mulVec ((L * N ^ (x + 1 + 1)) *ᵥ w),
                Matrix.mulVec_mulVec ((L * N ^ (x + 2)) *ᵥ w), ← Matrix.sub_mulVec]; congr 1
              rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.sub_mul]
              exact congrArg (· * sys.B) (scaledQuadRes_left_rec sys.M sys.D sys.K x hQ)
            rw [hterm0, hterm1, hrest]; abel
        calc PiMat *ᵥ w = (Qs⁻¹ * Qs) *ᵥ (PiMat *ᵥ w) := by
              rw [Matrix.nonsing_inv_mul _ hQdet, Matrix.one_mulVec]
          _ = ∑ k ∈ Finset.range (j + 1), (R k * sys.B) *ᵥ ((L * N ^ k) *ᵥ w) := by
              rw [← Matrix.mulVec_mulVec, hmul_sum, Matrix.mulVec_mulVec,
                Matrix.nonsing_inv_mul _ hQdet, Matrix.one_mulVec]
  have hout : (sys.Cp * PiMat + sys.Cv * PiMat * S) *ᵥ v =
      (sys.Cp + s • sys.Cv) *ᵥ (PiMat *ᵥ v) - sys.Cv *ᵥ (PiMat *ᵥ (N *ᵥ v)) := by
    rw [hS, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
    abel
  rw [hout, hkey m v hv]; rcases m with _ | m'
  · simp [show v = 0 by simpa using hv]
  · have hNv_pow : (N ^ m') *ᵥ (N *ᵥ v) = 0 := by rwa [Matrix.mulVec_mulVec, ← pow_succ]
    rw [hkey m' (N *ᵥ v) hNv_pow, mulVec_sum_range, mulVec_sum_range, Finset.sum_range_succ',
      Finset.sum_range_succ']
    have h0 : (sys.Cp + s • sys.Cv) *ᵥ ((R 0 * sys.B) *ᵥ ((L * N ^ 0) *ᵥ v)) =
        sys.matrixMoment 0 s *ᵥ ((L * N ^ 0) *ᵥ v) := by
      rw [matrixMoment_eq_scaledQuadRes sys 0 hs, Matrix.mulVec_mulVec ((L * N ^ 0) *ᵥ v),
        Matrix.mul_assoc]
    have hrest : (∑ k ∈ Finset.range m',
          (sys.Cp + s • sys.Cv) *ᵥ ((R (k + 1) * sys.B) *ᵥ ((L * N ^ (k + 1)) *ᵥ v))) -
        (∑ k ∈ Finset.range m', sys.Cv *ᵥ ((R k * sys.B) *ᵥ ((L * N ^ k) *ᵥ (N *ᵥ v)))) =
        ∑ k ∈ Finset.range m', sys.matrixMoment (k + 1) s *ᵥ ((L * N ^ (k + 1)) *ᵥ v) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show (L * N ^ k) *ᵥ (N *ᵥ v) = (L * N ^ (k + 1)) *ᵥ v by
          rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, ← pow_succ],
        matrixMoment_eq_scaledQuadRes sys (k + 1) hs]; dsimp only
      rw [Matrix.mulVec_mulVec ((L * N ^ (k + 1)) *ᵥ v),
        Matrix.mulVec_mulVec ((L * N ^ (k + 1)) *ᵥ v), ← Matrix.sub_mulVec, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, ← Matrix.sub_mul]
    rw [add_sub_right_comm, hrest, h0]

/-- SISO specialization of `mulVec_output_rightSylvester_of_pow_eq_zero`. -/
theorem mulVec_output_rightSylvester_siso_of_pow_eq_zero {n ν : Type*} [Fintype n] [DecidableEq n]
    [Fintype ν] [DecidableEq ν] {sys : SecondOrderSystem n (Fin 1) (Fin 1) ℂ} {S : Matrix ν ν ℂ}
    {L : Matrix (Fin 1) ν ℂ} {PiMat : Matrix n ν ℂ}
    (hSylv : sys.IsRightSecondOrderSylvester S L PiMat) {s : ℂ} (hs : s ∉ sys.poleSet) {m : ℕ}
    {v : ν → ℂ} (hv : ((s • (1 : Matrix ν ν ℂ) - S) ^ m) *ᵥ v = 0) :
    ((sys.Cp * PiMat + sys.Cv * PiMat * S) *ᵥ v) 0 =
      ∑ k ∈ Finset.range m,
        sys.complexMoment k s * ((L * (s • (1 : Matrix ν ν ℂ) - S) ^ k) *ᵥ v) 0 := by
  rw [congrFun (mulVec_output_rightSylvester_of_pow_eq_zero hSylv hs hv) 0, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← SecondOrderSystem.matrixMoment_apply_zero_zero]; simp [Matrix.mulVec, dotProduct]

/-- **Core generalized-left-eigenvector moment expansion (left Sylvester, valid for ALL `M`)**. -/
theorem vecMul_output_leftSylvester_of_pow_eq_zero {n p q ν : Type*} [Fintype n] [DecidableEq n]
    [Fintype q] [Fintype ν] [DecidableEq ν] {sys : SecondOrderSystem n p q ℂ} {Q : Matrix ν ν ℂ}
    {R : Matrix ν q ℂ} {UpsMat : Matrix ν n ℂ}
    (hSylv : sys.IsLeftSecondOrderSylvester Q R UpsMat) {s : ℂ} (hs : s ∉ sys.poleSet) {m : ℕ}
    {w : ν → ℂ} (hw : w ᵥ* ((s • (1 : Matrix ν ν ℂ) - Q) ^ m) = 0) :
    w ᵥ* (UpsMat * sys.B) =
      ∑ k ∈ Finset.range m,
        (w ᵥ* ((s • (1 : Matrix ν ν ℂ) - Q) ^ k * R)) ᵥ* sys.matrixMoment k s := by
  have hsDual : s ∉ (dualRightSystem sys).poleSet := by rwa [poleSet_dualRightSystem]
  have hSylvDual := (isLeftSylvester_iff_dual sys Q R UpsMat).mp hSylv
  have hwDual : ((s • (1 : Matrix ν ν ℂ) - Qᵀ) ^ m) *ᵥ w = 0 := by
    rwa [show (s • (1 : Matrix ν ν ℂ) - Qᵀ) ^ m = ((s • (1 : Matrix ν ν ℂ) - Q) ^ m)ᵀ by
      rw [Matrix.transpose_pow, Matrix.transpose_sub, Matrix.transpose_smul,
        Matrix.transpose_one], Matrix.mulVec_transpose]
  have hmain := mulVec_output_rightSylvester_of_pow_eq_zero hSylvDual hsDual hwDual
  rw [show ((dualRightSystem sys).Cp * UpsMatᵀ + (dualRightSystem sys).Cv * UpsMatᵀ * Qᵀ) *ᵥ w =
      w ᵥ* (UpsMat * sys.B) by
    simp only [dualRightSystem_Cp, dualRightSystem_Cv, Matrix.zero_mul, add_zero,
      ← Matrix.transpose_mul, Matrix.mulVec_transpose]] at hmain
  rw [hmain]; let N : Matrix ν ν ℂ := s • (1 : Matrix ν ν ℂ) - Q
  have hNT : s • (1 : Matrix ν ν ℂ) - Qᵀ = Nᵀ := by
    dsimp [N]; rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one]
  have hLsplit : ∀ k : ℕ, (Matrix.fromRows Rᵀ (Rᵀ * Qᵀ) * Nᵀ ^ k) *ᵥ w =
      Sum.elim (w ᵥ* (N ^ k * R)) (s • (w ᵥ* (N ^ k * R)) - w ᵥ* (N ^ (k + 1) * R)) := fun k ↦ by
    rw [← Matrix.transpose_pow, Matrix.fromRows_mul]; ext x; rcases x with r | r
    · change ((Rᵀ * (N ^ k)ᵀ) *ᵥ w) r = (w ᵥ* (N ^ k * R)) r
      rw [← Matrix.transpose_mul, Matrix.mulVec_transpose]
    · change ((Rᵀ * Qᵀ * (N ^ k)ᵀ) *ᵥ w) r = _
      rw [Matrix.mul_assoc, ← Matrix.transpose_mul, ← Matrix.transpose_mul, Matrix.mulVec_transpose,
        show N ^ k * Q = s • N ^ k - N ^ (k + 1) by
          rw [show Q = s • (1 : Matrix ν ν ℂ) - N by dsimp [N]; abel, Matrix.mul_sub,
            Matrix.mul_smul, Matrix.mul_one, pow_succ],
        Matrix.sub_mul, Matrix.smul_mul, Matrix.vecMul_sub, Matrix.vecMul_smul]; rfl
  have hmomDual : ∀ k : ℕ, (dualRightSystem sys).matrixMoment k s =
      Matrix.fromCols ((sys.Cp * scaledQuadRes sys.M sys.D sys.K k s * sys.B)ᵀ)
        ((sys.Cv * scaledQuadRes sys.M sys.D sys.K k s * sys.B)ᵀ) := fun k ↦ by
    have hresT : ∀ j : ℕ, scaledQuadRes sys.Mᵀ sys.Dᵀ sys.Kᵀ j s =
        (scaledQuadRes sys.M sys.D sys.K j s)ᵀ := fun j ↦ by
      dsimp [scaledQuadRes]; rw [quadResolventDeriv_transpose, ← Matrix.transpose_smul]
    rw [matrixMoment_eq_scaledQuadRes (dualRightSystem sys) k hsDual]; cases k with
    | zero =>
      simp only [dualRightSystem_Cp, dualRightSystem_Cv, dualRightSystem_M, dualRightSystem_D,
        dualRightSystem_K, dualRightSystem_B, smul_zero, add_zero]
      rw [hresT 0, Matrix.mul_fromCols, ← Matrix.transpose_mul, ← Matrix.transpose_mul,
        ← Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    | succ k' =>
      simp only [dualRightSystem_Cp, dualRightSystem_Cv, dualRightSystem_M, dualRightSystem_D,
        dualRightSystem_K, dualRightSystem_B, smul_zero, add_zero, Matrix.zero_mul, sub_zero]
      rw [hresT (k' + 1), Matrix.mul_fromCols, ← Matrix.transpose_mul, ← Matrix.transpose_mul,
        ← Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  have hmul_sum_elim : ∀ (A B : Matrix p q ℂ) (u v : q → ℂ),
      Matrix.fromCols A B *ᵥ Sum.elim u v = A *ᵥ u + B *ᵥ v := fun A B u v ↦ by
    ext i; simp [Matrix.mulVec, dotProduct]
  have hterm : ∀ k : ℕ,
      (dualRightSystem sys).matrixMoment k s *ᵥ ((Matrix.fromRows Rᵀ (Rᵀ * Qᵀ) * Nᵀ ^ k) *ᵥ w) =
        (w ᵥ* (N ^ k * R)) ᵥ*
          ((sys.Cp + s • sys.Cv) * scaledQuadRes sys.M sys.D sys.K k s * sys.B) -
        (w ᵥ* (N ^ (k + 1) * R)) ᵥ*
          (sys.Cv * scaledQuadRes sys.M sys.D sys.K k s * sys.B) := fun k ↦ by
    rw [hmomDual k, hLsplit k, hmul_sum_elim, Matrix.mulVec_transpose, Matrix.mulVec_transpose,
      Matrix.sub_vecMul, Matrix.smul_vecMul, Matrix.add_mul, Matrix.smul_mul, Matrix.add_mul,
      Matrix.smul_mul, Matrix.vecMul_add, Matrix.vecMul_smul]; abel
  simp_rw [hNT, hterm]; rw [Finset.sum_sub_distrib]; rcases m with _ | m'
  · simp
  · rw [Finset.sum_range_succ' (fun k ↦ (w ᵥ* (N ^ k * R)) ᵥ*
        ((sys.Cp + s • sys.Cv) * scaledQuadRes sys.M sys.D sys.K k s * sys.B)),
      Finset.sum_range_succ (fun k ↦ (w ᵥ* (N ^ (k + 1) * R)) ᵥ*
        (sys.Cv * scaledQuadRes sys.M sys.D sys.K k s * sys.B)),
      Finset.sum_range_succ' (fun k ↦ (w ᵥ* (N ^ k * R)) ᵥ* sys.matrixMoment k s)]
    have hwN : w ᵥ* N ^ (m' + 1) = 0 := hw
    rw [show (w ᵥ* (N ^ (m' + 1) * R)) ᵥ*
        (sys.Cv * scaledQuadRes sys.M sys.D sys.K m' s * sys.B) = 0 by
      rw [← Matrix.vecMul_vecMul w (N ^ (m' + 1)) R, hwN, Matrix.zero_vecMul, Matrix.zero_vecMul],
      add_zero, add_sub_right_comm]; congr 1
    · rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [matrixMoment_eq_scaledQuadRes sys (k + 1) hs]; dsimp only
      rw [Matrix.sub_mul, Matrix.vecMul_sub]
    · rw [matrixMoment_eq_scaledQuadRes sys 0 hs]

/-- SISO specialization of `vecMul_output_leftSylvester_of_pow_eq_zero`. -/
theorem vecMul_output_leftSylvester_siso_of_pow_eq_zero {n ν : Type*} [Fintype n] [DecidableEq n]
    [Fintype ν] [DecidableEq ν] {sys : SecondOrderSystem n (Fin 1) (Fin 1) ℂ} {Q : Matrix ν ν ℂ}
    {R : Matrix ν (Fin 1) ℂ} {UpsMat : Matrix ν n ℂ}
    (hSylv : sys.IsLeftSecondOrderSylvester Q R UpsMat) {s : ℂ} (hs : s ∉ sys.poleSet) {m : ℕ}
    {w : ν → ℂ} (hw : w ᵥ* ((s • (1 : Matrix ν ν ℂ) - Q) ^ m) = 0) :
    (w ᵥ* (UpsMat * sys.B)) 0 =
      ∑ k ∈ Finset.range m,
        sys.complexMoment k s * (w ᵥ* ((s • (1 : Matrix ν ν ℂ) - Q) ^ k * R)) 0 := by
  rw [congrFun (vecMul_output_leftSylvester_of_pow_eq_zero hSylv hs hw) 0, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← SecondOrderSystem.matrixMoment_apply_zero_zero]; simp [Matrix.vecMul, dotProduct, mul_comm]

/-! #### Lemma 2 (`\label{lem:2Omoments2}`): Single Interpolation Point with Higher Derivatives -/

private lemma upperJordanBlock_sub_smul_pow_mulVec_single (s_star : ℂ) (ν : ℕ) :
    ∀ (r : ℕ) (k : Fin (ν + 1)),
      ((s_star • (1 : Matrix (Fin (ν + 1)) (Fin (ν + 1)) ℂ) -
          Matrix.upperJordanBlock (ν + 1) s_star) ^ r) *ᵥ Pi.single k 1 =
        if h : r ≤ k.1 then ((-1 : ℂ) ^ r) • Pi.single ⟨k.1 - r, by omega⟩ 1 else 0 := by
  let N := s_star • (1 : Matrix (Fin (ν + 1)) (Fin (ν + 1)) ℂ) -
    Matrix.upperJordanBlock (ν + 1) s_star
  have hN_apply : ∀ i j : Fin (ν + 1), N i j = if i.1 + 1 = j.1 then -1 else 0 := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp [N]
    · simp only [N, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.upperJordanBlock_apply, hij, ↓reduceIte, smul_eq_mul, mul_zero, zero_sub]
      split_ifs <;> first | omega | norm_num
  have hN_single : ∀ j : Fin (ν + 1), N *ᵥ Pi.single j 1 =
      if h : 1 ≤ j.1 then (-1 : ℂ) • Pi.single ⟨j.1 - 1, by omega⟩ 1 else 0 := fun j ↦ by
    ext i; simp only [Matrix.mulVec, dotProduct, hN_apply, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases hj1 : 1 ≤ j.1
    · rw [dite_eq_left_of_eq_true (eq_true hj1), Pi.smul_apply, Pi.single_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero]
      simp only [show (i = ⟨j.1 - 1, by omega⟩) ↔ i.1 + 1 = j.1 by simp [Fin.ext_iff]; omega]
    · rw [dite_eq_right_of_eq_false (eq_false hj1), Pi.zero_apply]
      simp [show ¬(i.1 + 1 = j.1) by omega]
  intro r; induction r with
  | zero => intro k; rw [pow_zero, Matrix.one_mulVec]; simp
  | succ r ih =>
    intro k; rw [pow_succ, ← Matrix.mulVec_mulVec, hN_single k]
    by_cases hk1 : 1 ≤ k.1
    · rw [dite_eq_left_of_eq_true (eq_true hk1), Matrix.mulVec_smul, ih ⟨k.1 - 1, by omega⟩]
      by_cases hrk : r + 1 ≤ k.1
      · rw [dite_eq_left_of_eq_true (eq_true (by omega : r ≤ k.1 - 1)),
          dite_eq_left_of_eq_true (eq_true hrk), smul_smul, pow_succ']
        congr 2; ext; dsimp; omega
      · rw [dite_eq_right_of_eq_false (eq_false (by omega : ¬ r ≤ k.1 - 1)),
          dite_eq_right_of_eq_false (eq_false hrk), smul_zero]
    · rw [dite_eq_right_of_eq_false (eq_false hk1),
        dite_eq_right_of_eq_false (eq_false (by omega : ¬ r + 1 ≤ k.1)), Matrix.mulVec_zero]

/-- **Lemma 2, canonical Jordan-block column identity (`\eqref{eq:one2one}`)**. -/
theorem col_output_upperJordanBlock_mul_alternatingSignDiag {n p q : Type*} [Fintype n]
    [DecidableEq n] [Fintype p] {sys : SecondOrderSystem n p q ℂ} {s_star : ℂ}
    (hs : s_star ∉ sys.poleSet) {ν : ℕ} (l₀ : p → ℂ) {PiBar : Matrix n (Fin (ν + 1)) ℂ}
    (hSylv : sys.IsRightSecondOrderSylvester (Matrix.upperJordanBlock (ν + 1) s_star)
      (Matrix.of fun r j ↦ if j.1 = 0 then l₀ r else 0) PiBar) (k : Fin (ν + 1)) :
    (fun r : q ↦ ((sys.Cp * PiBar + sys.Cv * PiBar * Matrix.upperJordanBlock (ν + 1) s_star) *
      alternatingSignDiag ν) r k) = sys.matrixMoment k.1 s_star *ᵥ l₀ := by
  let SBar := Matrix.upperJordanBlock (ν + 1) s_star
  let LBar : Matrix p (Fin (ν + 1)) ℂ := Matrix.of fun r j ↦ if j.1 = 0 then l₀ r else 0
  let e : Fin (ν + 1) → ℂ := Pi.single k 1
  have hpow : ((s_star • (1 : Matrix (Fin (ν + 1)) (Fin (ν + 1)) ℂ) - SBar) ^ (k.1 + 1)) *ᵥ e =
      0 := by
    rw [upperJordanBlock_sub_smul_pow_mulVec_single, dite_eq_right_iff.mpr fun h ↦ by omega]
  have hexp := mulVec_output_rightSylvester_of_pow_eq_zero hSylv hs hpow
  have hterm : ∀ j ∈ Finset.range (k.1 + 1), sys.matrixMoment j s_star *ᵥ
      ((LBar * (s_star • (1 : Matrix (Fin (ν + 1)) (Fin (ν + 1)) ℂ) - SBar) ^ j) *ᵥ e) =
      if j = k.1 then ((-1 : ℂ) ^ (k.1 : ℕ)) • (sys.matrixMoment k.1 s_star *ᵥ l₀) else 0 := by
    intro j hj; have hjk : j ≤ k.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [← Matrix.mulVec_mulVec, upperJordanBlock_sub_smul_pow_mulVec_single,
      dite_eq_left_of_eq_true (eq_true hjk), Matrix.mulVec_smul]
    have hLcol : LBar *ᵥ Pi.single (⟨k.1 - j, by omega⟩ : Fin (ν + 1)) 1 =
        if j = k.1 then l₀ else 0 := by
      ext r; simp only [Matrix.mulVec, dotProduct, LBar, Matrix.of_apply, Pi.single_apply, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      by_cases hEq : j = k.1
      · subst hEq; simp
      · simp [hEq, show k.1 - j ≠ 0 by omega]
    rw [hLcol]; split_ifs with hEq
    · subst hEq; rw [Matrix.mulVec_smul]
    · simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hexp
  simp only [Finset.mem_range, Nat.lt_succ_self, ↓reduceIte] at hexp
  rw [show (fun r : q ↦ ((sys.Cp * PiBar + sys.Cv * PiBar * SBar) * alternatingSignDiag ν) r k) =
      ((-1 : ℂ) ^ (k.1 : ℕ)) • ((sys.Cp * PiBar + sys.Cv * PiBar * SBar) *ᵥ e) by
    ext r; simp [alternatingSignDiag_def, e, mul_comm],
    hexp, smul_smul, ← mul_pow, show (-1 : ℂ) * (-1 : ℂ) = 1 by ring, one_pow, one_smul]

/-- **Lemma 2, dual canonical Jordan-block row identity**. -/
theorem row_alternatingSignDiag_mul_output_lowerJordanBlock {n p q : Type*} [Fintype n]
    [DecidableEq n] [Fintype q] {sys : SecondOrderSystem n p q ℂ} {z_star : ℂ}
    (hs : z_star ∉ sys.poleSet) {ν : ℕ} (r₀ : q → ℂ) {UpsBar : Matrix (Fin (ν + 1)) n ℂ}
    (hSylv : sys.IsLeftSecondOrderSylvester (Matrix.upperJordanBlock (ν + 1) z_star)ᵀ
      (Matrix.of fun i c ↦ if i.1 = 0 then r₀ c else 0) UpsBar) (k : Fin (ν + 1)) :
    (fun c : p ↦ (alternatingSignDiag ν * (UpsBar * sys.B)) k c) =
      r₀ ᵥ* sys.matrixMoment k.1 z_star := by
  let QBar := (Matrix.upperJordanBlock (ν + 1) z_star)ᵀ
  let RBar : Matrix (Fin (ν + 1)) q ℂ := Matrix.of fun i c ↦ if i.1 = 0 then r₀ c else 0
  let e : Fin (ν + 1) → ℂ := Pi.single k 1
  have hQBarT : QBarᵀ = Matrix.upperJordanBlock (ν + 1) z_star := Matrix.transpose_transpose _
  have hpow_T : ∀ r : ℕ, e ᵥ* ((z_star • (1 : Matrix (Fin (ν + 1)) (Fin (ν + 1)) ℂ) - QBar) ^ r) =
      if h : r ≤ k.1 then ((-1 : ℂ) ^ r) • Pi.single ⟨k.1 - r, by omega⟩ 1 else 0 := fun r ↦ by
    rw [← Matrix.mulVec_transpose,
      show ((z_star • (1 : Matrix (Fin (ν + 1)) (Fin (ν + 1)) ℂ) - QBar) ^ r)ᵀ =
        (z_star • (1 : Matrix (Fin (ν + 1)) (Fin (ν + 1)) ℂ) -
          Matrix.upperJordanBlock (ν + 1) z_star) ^ r by
        rw [Matrix.transpose_pow, Matrix.transpose_sub, Matrix.transpose_smul,
          Matrix.transpose_one, hQBarT], upperJordanBlock_sub_smul_pow_mulVec_single]
  have hpow : e ᵥ* ((z_star • (1 : Matrix (Fin (ν + 1)) (Fin (ν + 1)) ℂ) - QBar) ^ (k.1 + 1)) =
      0 := by rw [hpow_T, dite_eq_right_iff.mpr fun h ↦ by omega]
  have hexp := vecMul_output_leftSylvester_of_pow_eq_zero hSylv hs hpow
  have hterm : ∀ j ∈ Finset.range (k.1 + 1),
      (e ᵥ* ((z_star • (1 : Matrix (Fin (ν + 1)) (Fin (ν + 1)) ℂ) - QBar) ^ j * RBar)) ᵥ*
        sys.matrixMoment j z_star =
      if j = k.1 then ((-1 : ℂ) ^ (k.1 : ℕ)) • (r₀ ᵥ* sys.matrixMoment k.1 z_star) else 0 := by
    intro j hj; have hjk : j ≤ k.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [← Matrix.vecMul_vecMul, hpow_T j, dite_eq_left_of_eq_true (eq_true hjk), Matrix.smul_vecMul]
    have hRrow : Pi.single (⟨k.1 - j, by omega⟩ : Fin (ν + 1)) 1 ᵥ* RBar =
        if j = k.1 then r₀ else 0 := by
      ext c; rw [Matrix.single_vecMul, one_smul]
      by_cases hEq : j = k.1
      · subst hEq; simp [RBar]
      · simp [RBar, hEq, show k.1 - j ≠ 0 by omega]
    rw [hRrow]; split_ifs with hEq
    · subst hEq; rw [Matrix.smul_vecMul]
    · simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hexp
  simp only [Finset.mem_range, Nat.lt_succ_self, ↓reduceIte] at hexp
  rw [show (fun c : p ↦ (alternatingSignDiag ν * (UpsBar * sys.B)) k c) =
      ((-1 : ℂ) ^ (k.1 : ℕ)) • (e ᵥ* (UpsBar * sys.B)) by ext c; simp [alternatingSignDiag_def, e],
    hexp, smul_smul, ← mul_pow, show (-1 : ℂ) * (-1 : ℂ) = 1 by ring, one_pow, one_smul]

/-! #### Non-Derogatory Property and Generalized-Eigenspace Helpers for Theorem 1 & Lemma 2 -/

/-- **Observability of a SISO pair `(S, L)` implies `S` is non-derogatory
(`minpoly ℂ S = S.charpoly`)**. -/
theorem isNonderogatory_of_isObservable_siso {ν : Type*} [Fintype ν] [DecidableEq ν]
    {S : Matrix ν ν ℂ} {L : Matrix (Fin 1) ν ℂ} (hobs : Matrix.IsObservable S L) :
    minpoly ℂ S = S.charpoly := by
  refine (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic (Matrix.isIntegral S)) S.charpoly_monic (Matrix.minpoly_dvd_charpoly S) ?_).symm
  rw [Matrix.charpoly_natDegree_eq_dim S]; by_contra hlt; push Not at hlt
  let p := minpoly ℂ S
  let B : Matrix ν (Fin 1) ℂ := Lᵀ
  have hctrl := Matrix.isObservable_iff_isControllable_transpose_field.mp hobs
  have hpT : Polynomial.aeval Sᵀ p = 0 := by
    rw [show Polynomial.aeval Sᵀ p = (Polynomial.aeval S p)ᵀ by
      induction p using Polynomial.induction_on' with
      | add f g hf hg => rw [map_add, map_add, Matrix.transpose_add, hf, hg]
      | monomial k a =>
        simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
          Matrix.one_mul, Matrix.transpose_smul, Matrix.transpose_pow],
      minpoly.aeval ℂ S, Matrix.transpose_zero]
  let b : ν → ℂ := fun i ↦ B i 0
  have hB : B = Matrix.replicateCol (Fin 1) b := by ext i j; rw [Fin.eq_zero j]; rfl
  have hrank :
      (Matrix.controllabilityVectorMatrix Sᵀ b).rank = Fintype.card (Fin (Fintype.card ν)) := by
    rw [Fintype.card_fin,
      ← Matrix.controllabilityRank_replicateCol_eq_rank_controllabilityVectorMatrix, ← hB]
    exact (Matrix.controllabilityRank_eq_card_iff_isControllable Sᵀ B).mpr hctrl
  have hinj := (Matrix.rank_eq_card_iff_mulVec_injective _).mp hrank
  let cVec : Fin (Fintype.card ν) → ℂ := fun t ↦ p.coeff t.1
  have haeval : (Polynomial.aeval Sᵀ p) *ᵥ b = Matrix.controllabilityVectorMatrix Sᵀ b *ᵥ cVec := by
    have h1 : Polynomial.aeval Sᵀ p = ∑ t : Fin (Fintype.card ν), p.coeff t.1 • Sᵀ ^ (t.1 : ℕ) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
      have h2 : (∑ k ∈ p.support, p.coeff k • Sᵀ ^ k) =
          ∑ k ∈ Finset.range (Fintype.card ν), p.coeff k • Sᵀ ^ k :=
        Finset.sum_subset (fun k hk ↦ Finset.mem_range.mpr
          (lt_of_le_of_lt (Polynomial.le_natDegree_of_mem_supp k hk) hlt)) fun k _ hk ↦ by
          rw [Polynomial.notMem_support_iff.mp hk, zero_smul]
      rw [← Fin.sum_univ_eq_sum_range (fun k ↦ p.coeff k • Sᵀ ^ k)] at h2
      refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans h2
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, Matrix.one_mul]
    ext i; rw [h1]; simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Finset.sum_mul, Matrix.controllabilityVectorMatrix_apply, cVec]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      ring
  have hc0 : cVec = 0 := hinj (by rw [← haeval, hpT, Matrix.zero_mulVec, Matrix.mulVec_zero])
  apply (minpoly.monic (Matrix.isIntegral S)).ne_zero; ext k
  by_cases hk : k < Fintype.card ν
  · simpa [cVec] using congrFun hc0 ⟨k, hk⟩
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hlt (not_lt.mp hk))

open Polynomial in
private lemma smul_one_sub_pow {ν : Type*} [Fintype ν] [DecidableEq ν] (S : Matrix ν ν ℂ)
    (s : ℂ) (r : ℕ) :
    (s • (1 : Matrix ν ν ℂ) - S) ^ r = (-1 : ℂ) ^ r • Polynomial.aeval S ((X - C s) ^ r) := by
  rw [show s • (1 : Matrix ν ν ℂ) - S = (-1 : ℂ) • (S - s • (1 : Matrix ν ν ℂ)) by ext i j; simp,
    smul_pow, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one]

open Polynomial in
private lemma pow_rootMult_mulVec_eq_zero_of_mem_maxGenEigenspace {ν : Type*}
    [Fintype ν] [DecidableEq ν] {S : Matrix ν ν ℂ} {s : ℂ} {v : ν → ℂ}
    (hv : v ∈ Module.End.maxGenEigenspace S.toLin' s) :
    ((s • (1 : Matrix ν ν ℂ) - S) ^ (S.charpoly.rootMultiplicity s)) *ᵥ v = 0 := by
  obtain ⟨r, hr⟩ := (Module.End.mem_maxGenEigenspace S.toLin' s v).mp hv
  have hr_mat : ((S - s • (1 : Matrix ν ν ℂ)) ^ r) *ᵥ v = 0 := by
    rwa [show S.toLin' - s • (1 : Module.End ℂ (ν → ℂ)) = (S - s • (1 : Matrix ν ν ℂ)).toLin' by
      ext x i; simp, ← Matrix.toLin'_pow, Matrix.toLin'_apply] at hr
  let m := S.charpoly.rootMultiplicity s
  obtain ⟨g, hg_eq, hg_ndvd⟩ :=
    Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd S.charpoly S.charpoly_monic.ne_zero s
  obtain ⟨a, b, hab⟩ := ((Irreducible.coprime_iff_not_dvd (Polynomial.irreducible_X_sub_C s)).mpr
    hg_ndvd).pow_left
  have hbez : a * (X - C s) ^ m * (X - C s) ^ r + b * S.charpoly = (X - C s) ^ m := by
    calc a * (X - C s) ^ m * (X - C s) ^ r + b * S.charpoly
        = (a * (X - C s) ^ r + b * g) * (X - C s) ^ m := by rw [hg_eq]; ring
      _ = (X - C s) ^ m := by rw [hab, one_mul]
  have haev := congrArg (fun p : ℂ[X] ↦ (Polynomial.aeval S p) *ᵥ v) hbez
  have haev_r : Polynomial.aeval S ((X - C s) ^ r) = (S - s • (1 : Matrix ν ν ℂ)) ^ r := by
    rw [map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
  rw [map_add, map_mul, map_mul, map_mul, Matrix.aeval_self_charpoly, mul_zero, add_zero, haev_r,
    ← Matrix.mulVec_mulVec, hr_mat, Matrix.mulVec_zero] at haev
  rw [smul_one_sub_pow, Matrix.smul_mulVec, ← haev, smul_zero]

open Polynomial in
private lemma exists_jordan_vec_of_isObservable {ν : Type*} [Fintype ν] [DecidableEq ν]
    {S : Matrix ν ν ℂ} {L : Matrix (Fin 1) ν ℂ} (hobs : Matrix.IsObservable S L)
    {s : ℂ} {k : ℕ} (hk : k < S.charpoly.rootMultiplicity s) :
    ∃ v : ν → ℂ, ((s • (1 : Matrix ν ν ℂ) - S) ^ (k + 1)) *ᵥ v = 0 ∧
      ((L * (s • (1 : Matrix ν ν ℂ) - S) ^ k) *ᵥ v) 0 ≠ 0 := by
  have hmin := isNonderogatory_of_isObservable_siso hobs
  obtain ⟨g, hg_eq, _⟩ :=
    Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd S.charpoly S.charpoly_monic.ne_zero s
  let p₀ : ℂ[X] := (X - C s) ^ (S.charpoly.rootMultiplicity s - (k + 1)) * g
  let q₀ : ℂ[X] := (X - C s) ^ k * p₀
  have hq_mul : (X - C s) * q₀ = S.charpoly := by
    dsimp [q₀, p₀]; rw [← mul_assoc, ← mul_assoc, ← pow_succ', ← pow_add,
      show k + 1 + (S.charpoly.rootMultiplicity s - (k + 1)) = S.charpoly.rootMultiplicity s by
        omega, ← hg_eq]
  have hq_ne : q₀ ≠ 0 := fun h0 ↦ S.charpoly_monic.ne_zero (by rw [← hq_mul, h0, mul_zero])
  have hdeg_lt : q₀.natDegree < (minpoly ℂ S).natDegree := by
    rw [hmin, ← hq_mul, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero s) hq_ne,
      Polynomial.natDegree_X_sub_C]; omega
  have haev_ne : Polynomial.aeval S q₀ ≠ 0 := fun haev0 ↦
    not_le_of_gt hdeg_lt (Polynomial.natDegree_le_of_dvd (minpoly.dvd ℂ S haev0) hq_ne)
  obtain ⟨j, hj⟩ : ∃ j : ν, (Polynomial.aeval S q₀) *ᵥ Pi.single j 1 ≠ 0 := by
    by_contra hall; push Not at hall; apply haev_ne
    ext i j; simpa [Matrix.mulVec_single] using congrFun (hall j) i
  let v : ν → ℂ := (Polynomial.aeval S p₀) *ᵥ Pi.single j 1
  have hv_k : ((s • (1 : Matrix ν ν ℂ) - S) ^ k) *ᵥ v =
      (-1 : ℂ) ^ k • ((Polynomial.aeval S q₀) *ᵥ Pi.single j 1) := by
    dsimp [v, q₀]; rw [smul_one_sub_pow, Matrix.smul_mulVec, Matrix.mulVec_mulVec, ← map_mul]
  have hv_succ : ((s • (1 : Matrix ν ν ℂ) - S) ^ (k + 1)) *ᵥ v = 0 := by
    have h1 : (X - C s) ^ (k + 1) * p₀ = S.charpoly := by rw [pow_succ', mul_assoc]; exact hq_mul
    dsimp [v]; rw [smul_one_sub_pow, Matrix.smul_mulVec, Matrix.mulVec_mulVec, ← map_mul, h1,
      Matrix.aeval_self_charpoly, Matrix.zero_mulVec, smul_zero]
  refine ⟨v, hv_succ, fun h0 ↦ ?_⟩
  let w : ν → ℂ := ((s • (1 : Matrix ν ν ℂ) - S) ^ k) *ᵥ v
  have hw_ne : w ≠ 0 := by
    dsimp [w]; rw [hv_k]; exact smul_ne_zero (pow_ne_zero k (by norm_num)) hj
  have hSw : S *ᵥ w = s • w := by
    have hNw : (s • (1 : Matrix ν ν ℂ) - S) *ᵥ w = 0 := by
      dsimp [w]; rw [Matrix.mulVec_mulVec, ← pow_succ', hv_succ]
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hNw
    exact hNw.symm
  apply Matrix.isObservable_iff_pbh.mp hobs s w hw_ne hSw
  ext r; rw [Fin.eq_zero r, Pi.zero_apply, Matrix.mulVec_mulVec]; exact h0

section Theorem1SISO
variable {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]

/-- **Theorem 1, Part 1 (`\label{thm:Moments}`)**: right Sylvester characterization of moments at
`matrixSpectrum S` (without requiring `IsUnit M`). -/
theorem secondOrderMomentsEqAtSpectrum_iff_right_eq {ν : Type*} [Fintype ν] [DecidableEq ν]
    {sys₁ : SecondOrderSystem n₁ (Fin 1) (Fin 1) ℂ} {sys₂ : SecondOrderSystem n₂ (Fin 1) (Fin 1) ℂ}
    {S : Matrix ν ν ℂ} {L : Matrix (Fin 1) ν ℂ} {Pi₁ : Matrix n₁ ν ℂ} {Pi₂ : Matrix n₂ ν ℂ}
    (hobs : Matrix.IsObservable S L) (hdisj₁ : Disjoint (matrixSpectrum S) sys₁.poleSet)
    (hdisj₂ : Disjoint (matrixSpectrum S) sys₂.poleSet)
    (hSylv₁ : sys₁.IsRightSecondOrderSylvester S L Pi₁)
    (hSylv₂ : sys₂.IsRightSecondOrderSylvester S L Pi₂) :
    SecondOrderMomentsEqAtSpectrum sys₁ sys₂ S ↔
      sys₁.Cp * Pi₁ + sys₁.Cv * Pi₁ * S = sys₂.Cp * Pi₂ + sys₂.Cv * Pi₂ * S := by
  constructor
  · intro hmom
    let Diff := (sys₁.Cp * Pi₁ + sys₁.Cv * Pi₁ * S) - (sys₂.Cp * Pi₂ + sys₂.Cv * Pi₂ * S)
    have hD_ker : ⊤ ≤ LinearMap.ker Diff.mulVecLin := by
      rw [← Module.End.iSup_maxGenEigenspace_eq_top S.toLin']
      refine iSup_le fun s v hv ↦ ?_
      have hv0 := pow_rootMult_mulVec_eq_zero_of_mem_maxGenEigenspace hv
      by_cases hs : s ∈ matrixSpectrum S
      · ext r; rw [Fin.eq_zero r]
        simp only [Diff, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Pi.sub_apply, Pi.zero_apply,
          sub_eq_zero]
        rw [mulVec_output_rightSylvester_siso_of_pow_eq_zero hSylv₁
            (Set.disjoint_left.mp hdisj₁ hs) hv0,
          mulVec_output_rightSylvester_siso_of_pow_eq_zero hSylv₂
            (Set.disjoint_left.mp hdisj₂ hs) hv0]
        exact Finset.sum_congr rfl fun k hk ↦ by rw [hmom s hs k (Finset.mem_range.mp hk)]
      · rw [Polynomial.rootMultiplicity_eq_zero (mt mem_matrixSpectrum_iff_isRoot_charpoly.mpr hs),
          pow_zero, Matrix.one_mulVec] at hv0; rw [hv0]; exact zero_mem _
    ext r j; rw [Fin.eq_zero r]
    have hDj : Diff 0 j = 0 := by
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using
        congrFun (hD_ker (Submodule.mem_top : Pi.single j 1 ∈ ⊤)) 0
    exact sub_eq_zero.mp (by simpa only [Diff, Matrix.sub_apply] using hDj)
  · intro heq s hs k hk
    induction k using Nat.strongRecOn with
    | ind k ih =>
      obtain ⟨v, hv_zero, hv_Lne⟩ := exists_jordan_vec_of_isObservable hobs hk
      have hsum : ∑ j ∈ Finset.range (k + 1),
          sys₁.complexMoment j s * ((L * (s • (1 : Matrix ν ν ℂ) - S) ^ j) *ᵥ v) 0 =
        ∑ j ∈ Finset.range (k + 1),
          sys₂.complexMoment j s * ((L * (s • (1 : Matrix ν ν ℂ) - S) ^ j) *ᵥ v) 0 := by
        rw [← mulVec_output_rightSylvester_siso_of_pow_eq_zero hSylv₁
            (Set.disjoint_left.mp hdisj₁ hs) hv_zero,
          ← mulVec_output_rightSylvester_siso_of_pow_eq_zero hSylv₂
            (Set.disjoint_left.mp hdisj₂ hs) hv_zero, heq]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, show
        ∑ j ∈ Finset.range k,
          sys₁.complexMoment j s * ((L * (s • (1 : Matrix ν ν ℂ) - S) ^ j) *ᵥ v) 0 =
        ∑ j ∈ Finset.range k,
          sys₂.complexMoment j s * ((L * (s • (1 : Matrix ν ν ℂ) - S) ^ j) *ᵥ v) 0 from
        Finset.sum_congr rfl fun j hj ↦ by
          have hjk := Finset.mem_range.mp hj; rw [ih j hjk (hjk.trans hk)]] at hsum
      exact mul_right_cancel₀ hv_Lne (add_left_cancel hsum)

/-- **Theorem 1, Part 2 (`\label{thm:Moments}`)**: left Sylvester characterization of moments at
`matrixSpectrum Q` (without requiring `IsUnit M`). -/
theorem secondOrderMomentsEqAtSpectrum_iff_left_eq {ν : Type*} [Fintype ν] [DecidableEq ν]
    {sys₁ : SecondOrderSystem n₁ (Fin 1) (Fin 1) ℂ} {sys₂ : SecondOrderSystem n₂ (Fin 1) (Fin 1) ℂ}
    {Q : Matrix ν ν ℂ} {R : Matrix ν (Fin 1) ℂ} {Ups₁ : Matrix ν n₁ ℂ} {Ups₂ : Matrix ν n₂ ℂ}
    (hctrl : Matrix.IsControllable Q R) (hdisj₁ : Disjoint (matrixSpectrum Q) sys₁.poleSet)
    (hdisj₂ : Disjoint (matrixSpectrum Q) sys₂.poleSet)
    (hSylv₁ : sys₁.IsLeftSecondOrderSylvester Q R Ups₁)
    (hSylv₂ : sys₂.IsLeftSecondOrderSylvester Q R Ups₂) :
    SecondOrderMomentsEqAtSpectrum sys₁ sys₂ Q ↔ Ups₁ * sys₁.B = Ups₂ * sys₂.B := by
  have hobsT := Matrix.isControllable_iff_isObservable_transpose_field.mp hctrl
  have hcharT : Qᵀ.charpoly = Q.charpoly := Matrix.charpoly_transpose Q
  have hTpow : ∀ (s : ℂ) (j : ℕ),
      (s • (1 : Matrix ν ν ℂ) - Qᵀ) ^ j = ((s • (1 : Matrix ν ν ℂ) - Q) ^ j)ᵀ := fun s j ↦ by
    rw [Matrix.transpose_pow, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one]
  constructor
  · intro hmom
    let Diff : Matrix ν (Fin 1) ℂ := Ups₁ * sys₁.B - Ups₂ * sys₂.B
    have hD_ker : ⊤ ≤ LinearMap.ker Diffᵀ.mulVecLin := by
      rw [← Module.End.iSup_maxGenEigenspace_eq_top Qᵀ.toLin']
      refine iSup_le fun s w hw ↦ ?_
      have hw0 := pow_rootMult_mulVec_eq_zero_of_mem_maxGenEigenspace hw; rw [hcharT] at hw0
      by_cases hs : s ∈ matrixSpectrum Q
      · have hw' : w ᵥ* ((s • (1 : Matrix ν ν ℂ) - Q) ^ (Q.charpoly.rootMultiplicity s)) = 0 := by
          rwa [hTpow, Matrix.mulVec_transpose] at hw0
        ext r; rw [Fin.eq_zero r]
        simp only [Diff, Matrix.mulVecLin_apply, Matrix.mulVec_transpose, Matrix.vecMul_sub,
          Pi.sub_apply, Pi.zero_apply, sub_eq_zero]
        rw [vecMul_output_leftSylvester_siso_of_pow_eq_zero hSylv₁
            (Set.disjoint_left.mp hdisj₁ hs) hw',
          vecMul_output_leftSylvester_siso_of_pow_eq_zero hSylv₂
            (Set.disjoint_left.mp hdisj₂ hs) hw']
        exact Finset.sum_congr rfl fun k hk ↦ by rw [hmom s hs k (Finset.mem_range.mp hk)]
      · rw [Polynomial.rootMultiplicity_eq_zero (mt mem_matrixSpectrum_iff_isRoot_charpoly.mpr hs),
          pow_zero, Matrix.one_mulVec] at hw0; rw [hw0]; exact zero_mem _
    ext i r; rw [Fin.eq_zero r]
    have hDi : Diff i 0 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using
        congrFun (hD_ker (Submodule.mem_top : Pi.single i 1 ∈ ⊤)) 0
    exact sub_eq_zero.mp (by simpa only [Diff, Matrix.sub_apply] using hDi)
  · intro heq s hs k hk
    induction k using Nat.strongRecOn with
    | ind k ih =>
      obtain ⟨w, hw_zero, hw_Rne⟩ := exists_jordan_vec_of_isObservable hobsT (hcharT.symm ▸ hk)
      have hw' : w ᵥ* ((s • (1 : Matrix ν ν ℂ) - Q) ^ (k + 1)) = 0 := by
        rwa [hTpow s (k + 1), Matrix.mulVec_transpose] at hw_zero
      have hRne' : (w ᵥ* ((s • (1 : Matrix ν ν ℂ) - Q) ^ k * R)) 0 ≠ 0 := by
        rwa [hTpow s k, ← Matrix.transpose_mul, Matrix.mulVec_transpose] at hw_Rne
      have hsum : ∑ j ∈ Finset.range (k + 1),
          sys₁.complexMoment j s * (w ᵥ* ((s • (1 : Matrix ν ν ℂ) - Q) ^ j * R)) 0 =
        ∑ j ∈ Finset.range (k + 1),
          sys₂.complexMoment j s * (w ᵥ* ((s • (1 : Matrix ν ν ℂ) - Q) ^ j * R)) 0 := by
        rw [← vecMul_output_leftSylvester_siso_of_pow_eq_zero hSylv₁
            (Set.disjoint_left.mp hdisj₁ hs) hw',
          ← vecMul_output_leftSylvester_siso_of_pow_eq_zero hSylv₂
            (Set.disjoint_left.mp hdisj₂ hs) hw', heq]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, show
        ∑ j ∈ Finset.range k,
          sys₁.complexMoment j s * (w ᵥ* ((s • (1 : Matrix ν ν ℂ) - Q) ^ j * R)) 0 =
        ∑ j ∈ Finset.range k,
          sys₂.complexMoment j s * (w ᵥ* ((s • (1 : Matrix ν ν ℂ) - Q) ^ j * R)) 0 from
        Finset.sum_congr rfl fun j hj ↦ by
          have hjk := Finset.mem_range.mp hj; rw [ih j hjk (hjk.trans hk)]] at hsum
      exact mul_right_cancel₀ hRne' (add_left_cancel hsum)

/-- **Lemma 2, Part 1 (`\label{lem:2Omoments2}`, `\eqref{eq:Sylv_k}`)**. -/
theorem momentsEq_singlePoint_iff_right_eq {ν : ℕ}
    {sys₁ : SecondOrderSystem n₁ (Fin 1) (Fin 1) ℂ} {sys₂ : SecondOrderSystem n₂ (Fin 1) (Fin 1) ℂ}
    {S : Matrix (Fin (ν + 1)) (Fin (ν + 1)) ℂ} {L : Matrix (Fin 1) (Fin (ν + 1)) ℂ}
    {Pi₁ : Matrix n₁ (Fin (ν + 1)) ℂ} {Pi₂ : Matrix n₂ (Fin (ν + 1)) ℂ} {s_star : ℂ}
    (hobs : Matrix.IsObservable S L)
    (hchar : S.charpoly = (Polynomial.X - Polynomial.C s_star) ^ (ν + 1))
    (hs₁ : s_star ∉ sys₁.poleSet) (hs₂ : s_star ∉ sys₂.poleSet)
    (hSylv₁ : sys₁.IsRightSecondOrderSylvester S L Pi₁)
    (hSylv₂ : sys₂.IsRightSecondOrderSylvester S L Pi₂) :
    (∀ k ≤ ν, sys₁.complexMoment k s_star = sys₂.complexMoment k s_star) ↔
      sys₁.Cp * Pi₁ + sys₁.Cv * Pi₁ * S = sys₂.Cp * Pi₂ + sys₂.Cv * Pi₂ * S := by
  have hspec : matrixSpectrum S = {s_star} := by
    ext s; rw [mem_matrixSpectrum_iff_isRoot_charpoly, hchar, Polynomial.IsRoot.def,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      pow_eq_zero_iff (Nat.succ_ne_zero ν), sub_eq_zero, Set.mem_singleton_iff]
  rw [← secondOrderMomentsEqAtSpectrum_iff_right_eq hobs (by rw [hspec]; simpa using hs₁)
    (by rw [hspec]; simpa using hs₂) hSylv₁ hSylv₂, secondOrderMomentsEqAtSpectrum_iff]
  simp only [hspec, Set.mem_singleton_iff, forall_eq, hchar,
    Polynomial.rootMultiplicity_X_sub_C_pow, Nat.lt_succ_iff]

/-- **Lemma 2, Part 2 (`\label{lem:2Omoments2}`, `\eqref{eq:Sylv_k2}`)**. -/
theorem momentsEq_singlePoint_iff_left_eq {ν : ℕ}
    {sys₁ : SecondOrderSystem n₁ (Fin 1) (Fin 1) ℂ} {sys₂ : SecondOrderSystem n₂ (Fin 1) (Fin 1) ℂ}
    {Q : Matrix (Fin (ν + 1)) (Fin (ν + 1)) ℂ} {R : Matrix (Fin (ν + 1)) (Fin 1) ℂ}
    {Ups₁ : Matrix (Fin (ν + 1)) n₁ ℂ} {Ups₂ : Matrix (Fin (ν + 1)) n₂ ℂ} {z_star : ℂ}
    (hctrl : Matrix.IsControllable Q R)
    (hchar : Q.charpoly = (Polynomial.X - Polynomial.C z_star) ^ (ν + 1))
    (hz₁ : z_star ∉ sys₁.poleSet) (hz₂ : z_star ∉ sys₂.poleSet)
    (hSylv₁ : sys₁.IsLeftSecondOrderSylvester Q R Ups₁)
    (hSylv₂ : sys₂.IsLeftSecondOrderSylvester Q R Ups₂) :
    (∀ k ≤ ν, sys₁.complexMoment k z_star = sys₂.complexMoment k z_star) ↔
      Ups₁ * sys₁.B = Ups₂ * sys₂.B := by
  have hspec : matrixSpectrum Q = {z_star} := by
    ext s; rw [mem_matrixSpectrum_iff_isRoot_charpoly, hchar, Polynomial.IsRoot.def,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      pow_eq_zero_iff (Nat.succ_ne_zero ν), sub_eq_zero, Set.mem_singleton_iff]
  rw [← secondOrderMomentsEqAtSpectrum_iff_left_eq hctrl (by rw [hspec]; simpa using hz₁)
    (by rw [hspec]; simpa using hz₂) hSylv₁ hSylv₂, secondOrderMomentsEqAtSpectrum_iff]
  simp only [hspec, Set.mem_singleton_iff, forall_eq, hchar,
    Polynomial.rootMultiplicity_X_sub_C_pow, Nat.lt_succ_iff]

end Theorem1SISO

/-! #### Proposition 3 (`\label{pro:family}`) and Reduced Families (`\eqref{sys:2orG}`–`H`) -/

section ReducedFamiliesSISO
variable {n ν : Type*} [Fintype n] [DecidableEq n] [Fintype ν] [DecidableEq ν]

/-- **Proposition 3, Part 1 (`\label{pro:family}`, `\eqref{eq:MM2O}`–`\eqref{eq:Sylv-F}`)**. -/
theorem secondOrderMomentsEqAtSpectrum_reduced_right_iff
    {sys : SecondOrderSystem n (Fin 1) (Fin 1) ℂ} {sysRed : SecondOrderSystem ν (Fin 1) (Fin 1) ℂ}
    {S : Matrix ν ν ℂ} {L : Matrix (Fin 1) ν ℂ} {PiMat : Matrix n ν ℂ} {P : Matrix ν ν ℂ}
    (hobs : Matrix.IsObservable S L) (hdisj : Disjoint (matrixSpectrum S) sys.poleSet)
    (hdisjRed : Disjoint (matrixSpectrum S) sysRed.poleSet)
    (hSylv : sys.IsRightSecondOrderSylvester S L PiMat)
    (hSylvRed : sysRed.IsRightSecondOrderSylvester S L P) :
    SecondOrderMomentsEqAtSpectrum sysRed sys S ↔
      sys.Cp * PiMat + sys.Cv * PiMat * S = sysRed.Cp * P + sysRed.Cv * P * S := by
  rw [secondOrderMomentsEqAtSpectrum_iff_right_eq hobs hdisjRed hdisj hSylvRed hSylv, eq_comm]

/-- **Proposition 3, Part 2 (`\label{pro:family}`, `\eqref{eq:MM2O2}`–`\eqref{eq:Sylv-F2}`)**. -/
theorem secondOrderMomentsEqAtSpectrum_reduced_left_iff
    {sys : SecondOrderSystem n (Fin 1) (Fin 1) ℂ} {sysRed : SecondOrderSystem ν (Fin 1) (Fin 1) ℂ}
    {Q : Matrix ν ν ℂ} {R : Matrix ν (Fin 1) ℂ} {UpsMat : Matrix ν n ℂ} {P : Matrix ν ν ℂ}
    (hctrl : Matrix.IsControllable Q R) (hdisj : Disjoint (matrixSpectrum Q) sys.poleSet)
    (hdisjRed : Disjoint (matrixSpectrum Q) sysRed.poleSet)
    (hSylv : sys.IsLeftSecondOrderSylvester Q R UpsMat)
    (hSylvRed : sysRed.IsLeftSecondOrderSylvester Q R P) :
    SecondOrderMomentsEqAtSpectrum sysRed sys Q ↔ UpsMat * sys.B = P * sysRed.B := by
  rw [secondOrderMomentsEqAtSpectrum_iff_left_eq hctrl hdisjRed hdisj hSylvRed hSylv, eq_comm]

end ReducedFamiliesSISO

/-- `P = 1` solves the right second-order Sylvester equation for `sys.reducedFamilyG`
(`\eqref{sys:2orG}`). -/
theorem isRightSecondOrderSylvester_reducedFamilyG_one {n p q ν 𝕜 : Type*} [Fintype n] [Fintype p]
    [Fintype ν] [DecidableEq ν] [CommRing 𝕜] (sys : SecondOrderSystem n p q 𝕜) (S : Matrix ν ν 𝕜)
    (L : Matrix p ν 𝕜) (PiMat : Matrix n ν 𝕜) (F₂ F₁ : Matrix ν ν 𝕜) (G : Matrix ν p 𝕜)
    (H₁ : Matrix q ν 𝕜) :
    (sys.reducedFamilyG S L PiMat F₂ F₁ G H₁).IsRightSecondOrderSylvester S L 1 := by
  rw [SecondOrderSystem.isRightSecondOrderSylvester_iff, SecondOrderSystem.reducedFamilyG_M,
    SecondOrderSystem.reducedFamilyG_D, SecondOrderSystem.reducedFamilyG_K,
    SecondOrderSystem.reducedFamilyG_B, Matrix.mul_one, Matrix.mul_one, Matrix.mul_one]; abel

/-- **Moment matching of the parameterized reduced family `Σ̂_G` (`\eqref{sys:2orG}`)**. -/
theorem secondOrderMomentsEqAtSpectrum_reducedFamilyG {n ν : Type*} [Fintype n] [DecidableEq n]
    [Fintype ν] [DecidableEq ν] {sys : SecondOrderSystem n (Fin 1) (Fin 1) ℂ}
    {S : Matrix ν ν ℂ} {L : Matrix (Fin 1) ν ℂ} {PiMat : Matrix n ν ℂ} (F₂ F₁ : Matrix ν ν ℂ)
    (G : Matrix ν (Fin 1) ℂ) (H₁ : Matrix (Fin 1) ν ℂ) (hobs : Matrix.IsObservable S L)
    (hdisj : Disjoint (matrixSpectrum S) sys.poleSet)
    (hdisjRed : Disjoint (matrixSpectrum S) (sys.reducedFamilyG S L PiMat F₂ F₁ G H₁).poleSet)
    (hSylv : sys.IsRightSecondOrderSylvester S L PiMat) :
    SecondOrderMomentsEqAtSpectrum (sys.reducedFamilyG S L PiMat F₂ F₁ G H₁) sys S := by
  rw [secondOrderMomentsEqAtSpectrum_reduced_right_iff hobs hdisj hdisjRed hSylv
    (isRightSecondOrderSylvester_reducedFamilyG_one sys S L PiMat F₂ F₁ G H₁),
    SecondOrderSystem.reducedFamilyG_Cp, SecondOrderSystem.reducedFamilyG_Cv,
    Matrix.mul_one, Matrix.mul_one]; abel

/-- **MIMO right tangential matching of `Σ̂_G` for diagonal `S = Matrix.diagonal s_right`**. -/
theorem transferFun_reducedFamilyG_mulVec_col {n p q ν : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [Fintype ν] [DecidableEq ν] {sys : SecondOrderSystem n p q ℂ} {s_right : ν → ℂ}
    {L : Matrix p ν ℂ} {PiMat : Matrix n ν ℂ} (F₂ F₁ : Matrix ν ν ℂ) (G : Matrix ν p ℂ)
    (H₁ : Matrix q ν ℂ) (hSylv : sys.IsRightSecondOrderSylvester (Matrix.diagonal s_right) L PiMat)
    {i : ν} (hi : s_right i ∉ sys.poleSet)
    (hiRed :
      s_right i ∉ (sys.reducedFamilyG (Matrix.diagonal s_right) L PiMat F₂ F₁ G H₁).poleSet) :
    (sys.reducedFamilyG (Matrix.diagonal s_right) L PiMat F₂ F₁ G H₁).transferFun (s_right i) *ᵥ
        (fun c : p ↦ L c i) = sys.transferFun (s_right i) *ᵥ (fun c : p ↦ L c i) := by
  have h1 := col_output_rightSylvester_diagonal
    (isRightSecondOrderSylvester_reducedFamilyG_one sys (Matrix.diagonal s_right) L PiMat F₂ F₁ G
      H₁) hiRed
  have h2 := col_output_rightSylvester_diagonal hSylv hi
  rw [SecondOrderSystem.matrixMoment_zero] at h1 h2
  rw [← h1, ← h2, SecondOrderSystem.reducedFamilyG_Cp, SecondOrderSystem.reducedFamilyG_Cv,
    Matrix.mul_one, Matrix.mul_one, sub_add_cancel]

/-- `P = 1` solves the left second-order Sylvester equation for `sys.reducedFamilyH`
(`\eqref{sys:2orH}`). -/
theorem isLeftSecondOrderSylvester_reducedFamilyH_one {n p q ν 𝕜 : Type*} [Fintype n] [Fintype q]
    [Fintype ν] [DecidableEq ν] [CommRing 𝕜] (sys : SecondOrderSystem n p q 𝕜) (Q : Matrix ν ν 𝕜)
    (R : Matrix ν q 𝕜) (UpsMat : Matrix ν n 𝕜) (F₂ F₁ : Matrix ν ν 𝕜) (H₀ H₁ : Matrix q ν 𝕜) :
    (sys.reducedFamilyH Q R UpsMat F₂ F₁ H₀ H₁).IsLeftSecondOrderSylvester Q R 1 := by
  rw [SecondOrderSystem.isLeftSecondOrderSylvester_iff, SecondOrderSystem.reducedFamilyH_M,
    SecondOrderSystem.reducedFamilyH_D, SecondOrderSystem.reducedFamilyH_K,
    SecondOrderSystem.reducedFamilyH_Cp, SecondOrderSystem.reducedFamilyH_Cv,
    Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]; abel

/-- **Moment matching of the parameterized reduced family `Σ̂_H` (`\eqref{sys:2orH}`)**. -/
theorem secondOrderMomentsEqAtSpectrum_reducedFamilyH {n ν : Type*} [Fintype n] [DecidableEq n]
    [Fintype ν] [DecidableEq ν] {sys : SecondOrderSystem n (Fin 1) (Fin 1) ℂ}
    {Q : Matrix ν ν ℂ} {R : Matrix ν (Fin 1) ℂ} {UpsMat : Matrix ν n ℂ} (F₂ F₁ : Matrix ν ν ℂ)
    (H₀ H₁ : Matrix (Fin 1) ν ℂ) (hctrl : Matrix.IsControllable Q R)
    (hdisj : Disjoint (matrixSpectrum Q) sys.poleSet)
    (hdisjRed : Disjoint (matrixSpectrum Q) (sys.reducedFamilyH Q R UpsMat F₂ F₁ H₀ H₁).poleSet)
    (hSylv : sys.IsLeftSecondOrderSylvester Q R UpsMat) :
    SecondOrderMomentsEqAtSpectrum (sys.reducedFamilyH Q R UpsMat F₂ F₁ H₀ H₁) sys Q := by
  rw [secondOrderMomentsEqAtSpectrum_reduced_left_iff hctrl hdisj hdisjRed hSylv
    (isLeftSecondOrderSylvester_reducedFamilyH_one sys Q R UpsMat F₂ F₁ H₀ H₁),
    SecondOrderSystem.reducedFamilyH_B, Matrix.one_mul]

/-- **MIMO left tangential matching of `Σ̂_H` for diagonal `Q = Matrix.diagonal s_left`**. -/
theorem vecMul_transferFun_reducedFamilyH_row {n p q ν : Type*} [Fintype n] [DecidableEq n]
    [Fintype q] [Fintype ν] [DecidableEq ν] {sys : SecondOrderSystem n p q ℂ} {s_left : ν → ℂ}
    {R : Matrix ν q ℂ} {UpsMat : Matrix ν n ℂ} (F₂ F₁ : Matrix ν ν ℂ) (H₀ H₁ : Matrix q ν ℂ)
    (hSylv : sys.IsLeftSecondOrderSylvester (Matrix.diagonal s_left) R UpsMat) {i : ν}
    (hi : s_left i ∉ sys.poleSet)
    (hiRed :
      s_left i ∉ (sys.reducedFamilyH (Matrix.diagonal s_left) R UpsMat F₂ F₁ H₀ H₁).poleSet) :
    (fun r : q ↦ R i r) ᵥ*
        (sys.reducedFamilyH (Matrix.diagonal s_left) R UpsMat F₂ F₁ H₀ H₁).transferFun (s_left i) =
      (fun r : q ↦ R i r) ᵥ* sys.transferFun (s_left i) := by
  have h1 := row_output_leftSylvester_diagonal
    (isLeftSecondOrderSylvester_reducedFamilyH_one sys (Matrix.diagonal s_left) R UpsMat F₂ F₁ H₀
      H₁) hiRed
  have h2 := row_output_leftSylvester_diagonal hSylv hi
  rw [SecondOrderSystem.matrixMoment_zero] at h1 h2
  rw [← h1, ← h2, SecondOrderSystem.reducedFamilyH_B, Matrix.one_mul]

end MomentsAndTheorem1

/-! ### 5. Concrete `Fin 2` → `Fin 1` Non-Vacuity Witness -/

/-- Non-vacuity sanity check on a concrete `Fin 2` → `Fin 1` second-order SISO reduction. -/
theorem exists_fin2_to_fin1_reducedFamily_witness :
    ∃ (sys : SecondOrderSystem (Fin 2) (Fin 1) (Fin 1) ℂ)
      (S Q : Matrix (Fin 1) (Fin 1) ℂ) (L R : Matrix (Fin 1) (Fin 1) ℂ)
      (PiMat : Matrix (Fin 2) (Fin 1) ℂ) (UpsMat : Matrix (Fin 1) (Fin 2) ℂ),
      Matrix.IsObservable S L ∧ Matrix.IsControllable Q R ∧
      Disjoint (matrixSpectrum S) sys.poleSet ∧ Disjoint (matrixSpectrum Q) sys.poleSet ∧
      sys.IsRightSecondOrderSylvester S L PiMat ∧ sys.IsLeftSecondOrderSylvester Q R UpsMat ∧
      Disjoint (matrixSpectrum S) (sys.reducedFamilyG S L PiMat 1 2 1 0).poleSet ∧
      Disjoint (matrixSpectrum Q) (sys.reducedFamilyH Q R UpsMat 1 2 1 0).poleSet ∧
      SecondOrderMomentsEqAtSpectrum (sys.reducedFamilyG S L PiMat 1 2 1 0) sys S ∧
      SecondOrderMomentsEqAtSpectrum (sys.reducedFamilyH Q R UpsMat 1 2 1 0) sys Q := by
  let sys : SecondOrderSystem (Fin 2) (Fin 1) (Fin 1) ℂ :=
    { M := 1, D := Matrix.diagonal ![2, 4], K := Matrix.diagonal ![1, 3]
      B := Matrix.of ![![1], ![1]], Cp := Matrix.of ![![1, 0]], Cv := Matrix.of ![![0, 1]] }
  let S : Matrix (Fin 1) (Fin 1) ℂ := 1
  let Q : Matrix (Fin 1) (Fin 1) ℂ := (2 : ℂ) • 1
  let L : Matrix (Fin 1) (Fin 1) ℂ := 1
  let PiMat : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![1 / 4], ![1 / 8]]
  let UpsMat : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of ![![1 / 9, 2 / 15]]
  have hobs : Matrix.IsObservable S L := Matrix.isObservable_iff_pbh.mpr fun _ v hv _ hLv ↦
    hv (by simpa [L] using hLv)
  have hctrl : Matrix.IsControllable Q L :=
    Matrix.isControllable_iff_isObservable_transpose_field.mpr <|
      Matrix.isObservable_iff_pbh.mpr fun _ v hv _ hLv ↦ hv (by simpa [L] using hLv)
  have hspecS : matrixSpectrum S = {1} := by ext s; simp [S, mem_matrixSpectrum_iff, sub_eq_zero]
  have hspecQ : matrixSpectrum Q = {2} := by ext s; simp [Q, mem_matrixSpectrum_iff, sub_eq_zero]
  have h1_sys : (1 : ℂ) ∉ sys.poleSet := by
    rw [SecondOrderSystem.mem_poleSet_iff, show Matrix.quadPencilEval sys.M sys.D sys.K 1 =
        Matrix.diagonal ![4, 8] by
      ext i j; fin_cases i <;> fin_cases j <;> simp [sys, Matrix.quadPencilEval_apply] <;> norm_num,
      Matrix.det_diagonal, Fin.prod_univ_two]; norm_num
  have h2_sys : (2 : ℂ) ∉ sys.poleSet := by
    rw [SecondOrderSystem.mem_poleSet_iff, show Matrix.quadPencilEval sys.M sys.D sys.K 2 =
        Matrix.diagonal ![9, 15] by
      ext i j; fin_cases i <;> fin_cases j <;> simp [sys, Matrix.quadPencilEval_apply] <;> norm_num,
      Matrix.det_diagonal, Fin.prod_univ_two]; norm_num
  have hdisjS : Disjoint (matrixSpectrum S) sys.poleSet := by rw [hspecS]; simpa using h1_sys
  have hdisjQ : Disjoint (matrixSpectrum Q) sys.poleSet := by rw [hspecQ]; simpa using h2_sys
  have hSylvR : sys.IsRightSecondOrderSylvester S L PiMat := by
    rw [SecondOrderSystem.isRightSecondOrderSylvester_iff]
    ext i j; fin_cases i <;> fin_cases j <;> (simp [sys, S, L, PiMat]; norm_num)
  have hSylvL : sys.IsLeftSecondOrderSylvester Q L UpsMat := by
    rw [SecondOrderSystem.isLeftSecondOrderSylvester_iff]; ext i j; fin_cases i; fin_cases j <;>
      · simp only [sys, Q, L, UpsMat, sq, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply,
          Matrix.one_apply, Matrix.diagonal_apply, Matrix.of_apply, Fin.sum_univ_two,
          Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Matrix.cons_val', Matrix.empty_val', smul_eq_mul, ↓reduceIte,
          Fin.zero_eta, Fin.mk_one, Fin.reduceEq]
        norm_num
  have hdisjG : Disjoint (matrixSpectrum S) (sys.reducedFamilyG S L PiMat 1 2 1 0).poleSet := by
    rw [hspecS, Set.disjoint_singleton_left, SecondOrderSystem.mem_poleSet_iff,
      SecondOrderSystem.reducedFamilyG_M, SecondOrderSystem.reducedFamilyG_D,
      SecondOrderSystem.reducedFamilyG_K, Matrix.det_fin_one, Matrix.quadPencilEval_apply]
    simp [S, L]
  have hdisjH : Disjoint (matrixSpectrum Q) (sys.reducedFamilyH Q L UpsMat 1 2 1 0).poleSet := by
    rw [hspecQ, Set.disjoint_singleton_left, SecondOrderSystem.mem_poleSet_iff,
      SecondOrderSystem.reducedFamilyH_M, SecondOrderSystem.reducedFamilyH_D,
      SecondOrderSystem.reducedFamilyH_K, Matrix.det_fin_one, Matrix.quadPencilEval_apply]
    simp [Q, L, sq]
  exact ⟨sys, S, Q, L, L, PiMat, UpsMat, hobs, hctrl, hdisjS, hdisjQ, hSylvR, hSylvL, hdisjG,
    hdisjH, secondOrderMomentsEqAtSpectrum_reducedFamilyG 1 2 1 0 hobs hdisjS hdisjG hSylvR,
    secondOrderMomentsEqAtSpectrum_reducedFamilyH 1 2 1 0 hctrl hdisjQ hdisjH hSylvL⟩

end Papers.arxiv_2305_01254
