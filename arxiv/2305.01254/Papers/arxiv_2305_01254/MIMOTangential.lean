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

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Tangential Moment Matching and Bitangential Hermite Interpolation for MIMO Second-Order Systems

Formalizes Section V (`Towards Moment Matching for MIMO Second-Order Systems`,
`main_V05arXiv_ExtendedVersion.tex`, lines 1063–1514) of `arXiv:2305.01254v3`:

1. **Definition 3 (Tangential MIMO Moments)**:
   `SecondOrderSystem.rightTangentialMoment` and `SecondOrderSystem.leftTangentialMoment`.
2. **Lemma 3 (Tangential Sylvester Identities)** (Eqs. (43a)–(43b), (44)–(45)):
   `rightTangentialMoment_zero_of_eigenvector` and
   `leftTangentialMoment_zero_of_leftEigenvector` (generalized to any right/left eigenvector
   without assuming global diagonalizability).
3. **Remark 4 (Real Realizations for Conjugate Data)**:
   similarity invariance of right/left second-order Sylvester equations
   (`isRightSecondOrderSylvester_conj`, `isLeftSecondOrderSylvester_conj`) and complex
   diagonalization of the real `2 × 2` conjugate block (`realConjugateBlock_conj_diagonal`).
4. **Theorem 7 (MIMO Second-Order Sylvester Solvability and Tangential Moments)**:
   `mimo_sylvester_existsUnique_and_tangential` (without requiring `IsUnit sys.M`).
5. **Proposition 8 (One-Sided MIMO Tangential Moment Matching)** (Eqs. (46)–(52)) and
   **Two-Sided MIMO Projection** (Eqs. (53)–(54)):
   `MatchesRightTangentialData`, `MatchesLeftTangentialData`,
   `matchesRightTangentialData_iff_output_eq_of_diagonalizable`,
   `matchesLeftTangentialData_iff_input_eq_of_diagonalizable`,
   `matchesRightTangentialData_reducedFamilyG`, `matchesLeftTangentialData_reducedFamilyH`,
   and `twoSidedReduced_matches_mimo_tangential`.
6. **Proposition 9 (MIMO Two-Sided Signal-Generator Interconnection)** (Eqs. (55)–(56)):
   `mimo_twoSidedInterconnection_hasDerivAt`.
7. **Theorem 8 (Bitangential Hermite Interpolation)** (Eqs. (57)–(58)):
   `SecondOrderSystem.derivTransferFun`, `mimo_bitangential_hermite_twoSidedReducedG`,
   `mimo_bitangential_hermite_twoSidedReducedH`, and the conjugate-transpose form
   `mimo_bitangential_hermite_star`, valid for arbitrary position and velocity outputs `(C_p, C_v)`.
8. **Joint MIMO `Fin 3 → Fin 2` non-vacuity witness** (`p = Fin 2`, `q = Fin 2`, nonzero `C_v`):
   `exists_mimo_hermite_fin3_to_fin2_witness`.

## Main declarations

- `Papers.«arxiv-2305.01254».SecondOrderSystem.rightTangentialMoment`,
  `Papers.«arxiv-2305.01254».SecondOrderSystem.leftTangentialMoment`,
  `Papers.«arxiv-2305.01254».SecondOrderSystem.derivTransferFun`.
- `Papers.«arxiv-2305.01254».rightTangentialMoment_zero_of_eigenvector`,
  `Papers.«arxiv-2305.01254».leftTangentialMoment_zero_of_leftEigenvector`,
  `Papers.«arxiv-2305.01254».leftTangentialMoment_zero_of_star_leftEigenvector`.
- `Papers.«arxiv-2305.01254».isRightSecondOrderSylvester_conj`,
  `Papers.«arxiv-2305.01254».isLeftSecondOrderSylvester_conj`,
  `Papers.«arxiv-2305.01254».realConjugateBlock_conj_diagonal`.
- `Papers.«arxiv-2305.01254».mimo_sylvester_existsUnique_and_tangential`.
- `Papers.«arxiv-2305.01254».IsMatrixDiagonalizable`,
  `Papers.«arxiv-2305.01254».MatchesRightTangentialData`,
  `Papers.«arxiv-2305.01254».MatchesLeftTangentialData`,
  `Papers.«arxiv-2305.01254».matchesRightTangentialData_iff_output_eq_of_diagonalizable`,
  `Papers.«arxiv-2305.01254».matchesLeftTangentialData_iff_input_eq_of_diagonalizable`,
  `Papers.«arxiv-2305.01254».matchesRightTangentialData_reducedFamilyG`,
  `Papers.«arxiv-2305.01254».matchesLeftTangentialData_reducedFamilyH`,
  `Papers.«arxiv-2305.01254».twoSidedReduced_matches_mimo_tangential`.
- `Papers.«arxiv-2305.01254».mimo_twoSidedInterconnection_hasDerivAt`.
- `Papers.«arxiv-2305.01254».mimo_bitangential_hermite_twoSidedReducedG`,
  `Papers.«arxiv-2305.01254».mimo_bitangential_hermite_twoSidedReducedH`,
  `Papers.«arxiv-2305.01254».mimo_bitangential_hermite_star`,
  `Papers.«arxiv-2305.01254».exists_mimo_hermite_fin3_to_fin2_witness`.

## Source correspondence

Corresponds to `main_V05arXiv_ExtendedVersion.tex`
(`arXiv:2305.01254v3`), Section V (`lines 1063–1514`): Definition 3, Lemma 3, Remark 4,
Theorem 7, Proposition 8, Proposition 9, and Theorem 8.

## Formalization notes

- Theorem 7 (`line 1150`) assumes `M` nonsingular, whereas `existsUnique_rightSecondOrderSylvester`
  and `existsUnique_leftSecondOrderSylvester` establish unique solvability under
  `σ(S) ∩ Ω = ∅` and `σ(Q) ∩ Ω = ∅` without requiring `IsUnit M`.
- Proposition 8 (`lines 1223–1266`) relies on the standing disjointness `σ(S) ∩ Ω = ∅` /
  `σ(Q) ∩ Ω = ∅` and diagonalizability of `S` and `Q` from Lemma 3 (`line 1104`) for the forward
  necessity direction; sufficiency holds for arbitrary `S` and `Q`.
-/

public section

namespace Papers.arxiv_2305_01254

open scoped Matrix

/-! ### 1. Definition 3: Tangential MIMO Moments and Transfer Derivative Matrix -/

section TangentialMomentDefs

variable {n p q : Type*} [Fintype n] [DecidableEq n]

/-- **Definition 3 (Right tangential `k`-th moment, `main_V05arXiv_ExtendedVersion.tex`,
lines 1074–1085)**: `η_k^r(s_*, ℓ) = ((-1)^k / k!) (d^k W / ds^k)(s_*) ℓ`. -/
noncomputable def SecondOrderSystem.rightTangentialMoment [Fintype p]
    (sys : SecondOrderSystem n p q ℂ) (k : ℕ) (s : ℂ) (ℓ : p → ℂ) : q → ℂ :=
  sys.matrixMoment k s *ᵥ ℓ

/-- Definitional unfolding of `SecondOrderSystem.rightTangentialMoment`. -/
theorem SecondOrderSystem.rightTangentialMoment_def [Fintype p]
    (sys : SecondOrderSystem n p q ℂ) (k : ℕ) (s : ℂ) (ℓ : p → ℂ) :
    sys.rightTangentialMoment k s ℓ = sys.matrixMoment k s *ᵥ ℓ := by rfl

/-- Zeroth-order right tangential moment equals `W(s) ℓ`. -/
@[simp, grind =]
theorem SecondOrderSystem.rightTangentialMoment_zero [Fintype p]
    (sys : SecondOrderSystem n p q ℂ) (s : ℂ) (ℓ : p → ℂ) :
    sys.rightTangentialMoment 0 s ℓ = sys.transferFun s *ᵥ ℓ := by
  rw [SecondOrderSystem.rightTangentialMoment_def, SecondOrderSystem.matrixMoment_zero]

/-- **Definition 3 (Left tangential `k`-th moment, `main_V05arXiv_ExtendedVersion.tex:1074–1085`)**:
`η_k^l(s_*, ρ) = ((-1)^k / k!) ρ^* (d^k W / ds^k)(s_*)`. -/
noncomputable def SecondOrderSystem.leftTangentialMoment [Fintype q]
    (sys : SecondOrderSystem n p q ℂ) (k : ℕ) (s : ℂ) (ρ : q → ℂ) : p → ℂ :=
  (star ρ) ᵥ* sys.matrixMoment k s

/-- Definitional unfolding of `SecondOrderSystem.leftTangentialMoment`. -/
theorem SecondOrderSystem.leftTangentialMoment_def [Fintype q]
    (sys : SecondOrderSystem n p q ℂ) (k : ℕ) (s : ℂ) (ρ : q → ℂ) :
    sys.leftTangentialMoment k s ρ = (star ρ) ᵥ* sys.matrixMoment k s := by rfl

/-- Zeroth-order left tangential moment equals `ρ^* W(s)`. -/
@[simp, grind =]
theorem SecondOrderSystem.leftTangentialMoment_zero [Fintype q]
    (sys : SecondOrderSystem n p q ℂ) (s : ℂ) (ρ : q → ℂ) :
    sys.leftTangentialMoment 0 s ρ = (star ρ) ᵥ* sys.transferFun s := by
  rw [SecondOrderSystem.leftTangentialMoment_def, SecondOrderSystem.matrixMoment_zero]

/-- Entrywise first derivative `W'(s)` of the MIMO transfer matrix `sys.transferFun`. -/
noncomputable def SecondOrderSystem.derivTransferFun
    (sys : SecondOrderSystem n p q ℂ) (s : ℂ) : Matrix q p ℂ :=
  Matrix.of fun row col ↦ deriv (fun z : ℂ ↦ sys.transferFun z row col) s

/-- Definitional unfolding of `SecondOrderSystem.derivTransferFun`. -/
theorem SecondOrderSystem.derivTransferFun_def
    (sys : SecondOrderSystem n p q ℂ) (s : ℂ) :
    sys.derivTransferFun s =
      Matrix.of fun row col ↦ deriv (fun z : ℂ ↦ sys.transferFun z row col) s := by rfl

/-- Entry evaluation of `SecondOrderSystem.derivTransferFun`. -/
@[simp, grind =]
theorem SecondOrderSystem.derivTransferFun_apply
    (sys : SecondOrderSystem n p q ℂ) (s : ℂ) (row : q) (col : p) :
    sys.derivTransferFun s row col = deriv (fun z : ℂ ↦ sys.transferFun z row col) s := by rfl

/-- Closed-form matrix formula for `sys.derivTransferFun s` away from `sys.poleSet`
(Eq. at `main_V05arXiv_ExtendedVersion.tex:1441`):
`W'(s) = C_v P(s)⁻¹ B - (C_p + s C_v) P(s)⁻¹ (2 s M + D) P(s)⁻¹ B`. -/
theorem SecondOrderSystem.derivTransferFun_eq
    (sys : SecondOrderSystem n p q ℂ) {s : ℂ} (hs : s ∉ sys.poleSet) :
    sys.derivTransferFun s =
      (sys.Cv * (Matrix.quadPencilEval sys.M sys.D sys.K s)⁻¹ -
        (sys.Cp + s • sys.Cv) * (Matrix.quadPencilEval sys.M sys.D sys.K s)⁻¹ *
          ((2 : ℂ) • s • sys.M + sys.D) *
          (Matrix.quadPencilEval sys.M sys.D sys.K s)⁻¹) * sys.B := by
  ext row col
  exact sys.deriv_transferFun_apply hs row col

end TangentialMomentDefs

/-! ### 2. Lemma 3, Remark 4, and Theorem 7: MIMO Sylvester Tangential Identities -/

section MIMOSylvesterTangential

variable {n p q ν : Type*} [Fintype n] [Fintype ν] [DecidableEq ν]

/-- **Right eigenvector resolvent identity**: if `PiMat` solves (43a), `S *ᵥ v = s • v`, and
`s ∉ sys.poleSet`, then `P(s)⁻¹ *ᵥ (B *ᵥ (L *ᵥ v)) = PiMat *ᵥ v`. -/
theorem quadPencilEval_inv_mulVec_B_mulVec_of_eigenvector [DecidableEq n] [Fintype p]
    {sys : SecondOrderSystem n p q ℂ} {S : Matrix ν ν ℂ} {L : Matrix p ν ℂ} {PiMat : Matrix n ν ℂ}
    (hSylvR : sys.IsRightSecondOrderSylvester S L PiMat)
    {s : ℂ} (hs : s ∉ sys.poleSet) {v : ν → ℂ} (hv : S *ᵥ v = s • v) :
    (Matrix.quadPencilEval sys.M sys.D sys.K s)⁻¹ *ᵥ (sys.B *ᵥ (L *ᵥ v)) = PiMat *ᵥ v := by
  have hQ_det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (SecondOrderSystem.notMem_poleSet_iff_isUnit.mp hs)
  have hv2 : S ^ 2 *ᵥ v = s ^ 2 • v := by
    rw [sq, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, hv, smul_smul, sq]
  have hP : Matrix.quadPencilEval sys.M sys.D sys.K s *ᵥ (PiMat *ᵥ v) = sys.B *ᵥ (L *ᵥ v) := by
    have hR := congrArg (· *ᵥ v) (SecondOrderSystem.isRightSecondOrderSylvester_iff.mp hSylvR)
    simp only [Matrix.add_mulVec] at hR
    rw [Matrix.quadPencilEval_def, Matrix.add_mulVec, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.smul_mulVec]
    rw [← Matrix.mulVec_mulVec v (sys.M * PiMat) (S ^ 2), hv2, Matrix.mulVec_smul,
      ← Matrix.mulVec_mulVec v (sys.D * PiMat) S, hv, Matrix.mulVec_smul] at hR
    simpa only [Matrix.mulVec_mulVec] using hR
  calc
    (Matrix.quadPencilEval sys.M sys.D sys.K s)⁻¹ *ᵥ (sys.B *ᵥ (L *ᵥ v))
        = (Matrix.quadPencilEval sys.M sys.D sys.K s)⁻¹ *ᵥ
            (Matrix.quadPencilEval sys.M sys.D sys.K s *ᵥ (PiMat *ᵥ v)) := by rw [hP]
    _ = ((Matrix.quadPencilEval sys.M sys.D sys.K s)⁻¹ *
          Matrix.quadPencilEval sys.M sys.D sys.K s) *ᵥ (PiMat *ᵥ v) := by
        rw [Matrix.mulVec_mulVec]
    _ = PiMat *ᵥ v := by rw [Matrix.nonsing_inv_mul _ hQ_det, Matrix.one_mulVec]

/-- **Lemma 3, Part 1 (Eq. (44), `main_V05arXiv_ExtendedVersion.tex:1102–1134`)**:
for any right eigenvector `S *ᵥ v = s • v` with `s ∉ sys.poleSet` and `PiMat` solving (43a),
`W(s) (L v) = (C_0 Π + C_1 Π S) v`. -/
theorem rightTangentialMoment_zero_of_eigenvector [DecidableEq n] [Fintype p]
    {sys : SecondOrderSystem n p q ℂ} {S : Matrix ν ν ℂ} {L : Matrix p ν ℂ} {PiMat : Matrix n ν ℂ}
    (hSylvR : sys.IsRightSecondOrderSylvester S L PiMat)
    {s : ℂ} (hs : s ∉ sys.poleSet) {v : ν → ℂ} (hv : S *ᵥ v = s • v) :
    sys.transferFun s *ᵥ (L *ᵥ v) = (sys.Cp * PiMat + sys.Cv * PiMat * S) *ᵥ v := by
  have hinv := quadPencilEval_inv_mulVec_B_mulVec_of_eigenvector hSylvR hs hv
  rw [SecondOrderSystem.transferFun_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, hinv, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec v (sys.Cv * PiMat) S, hv, Matrix.mulVec_smul]

/-- **Left eigenvector resolvent identity**: if `UpsMat` solves (43b), `u ᵥ* Q = μ • u`, and
`μ ∉ sys.poleSet`, then `((u ᵥ* R) ᵥ* (C_0 + μ C_1)) ᵥ* P(μ)⁻¹ = u ᵥ* UpsMat`. -/
theorem vecMul_output_quadPencilEval_inv_of_leftEigenvector [DecidableEq n] [Fintype q]
    {sys : SecondOrderSystem n p q ℂ} {Q : Matrix ν ν ℂ} {R : Matrix ν q ℂ} {UpsMat : Matrix ν n ℂ}
    (hSylvL : sys.IsLeftSecondOrderSylvester Q R UpsMat)
    {μ : ℂ} (hμ : μ ∉ sys.poleSet) {u : ν → ℂ} (hu : u ᵥ* Q = μ • u) :
    ((u ᵥ* R) ᵥ* (sys.Cp + μ • sys.Cv)) ᵥ* (Matrix.quadPencilEval sys.M sys.D sys.K μ)⁻¹ =
      u ᵥ* UpsMat := by
  have hQ_det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (SecondOrderSystem.notMem_poleSet_iff_isUnit.mp hμ)
  have hu2 : u ᵥ* Q ^ 2 = μ ^ 2 • u := by
    rw [sq, ← Matrix.vecMul_vecMul, hu, Matrix.smul_vecMul, hu, smul_smul, sq]
  have hP : (u ᵥ* UpsMat) ᵥ* Matrix.quadPencilEval sys.M sys.D sys.K μ =
      (u ᵥ* R) ᵥ* (sys.Cp + μ • sys.Cv) := by
    have hL := congrArg (u ᵥ* ·) (SecondOrderSystem.isLeftSecondOrderSylvester_iff.mp hSylvL)
    simp only [Matrix.vecMul_add] at hL
    have h1 : u ᵥ* (Q ^ 2 * UpsMat * sys.M) = μ ^ 2 • ((u ᵥ* UpsMat) ᵥ* sys.M) := by
      rw [Matrix.mul_assoc (Q ^ 2), ← Matrix.vecMul_vecMul, hu2, Matrix.smul_vecMul,
        ← Matrix.vecMul_vecMul]
    have h2 : u ᵥ* (Q * UpsMat * sys.D) = μ • ((u ᵥ* UpsMat) ᵥ* sys.D) := by
      rw [Matrix.mul_assoc Q, ← Matrix.vecMul_vecMul, hu, Matrix.smul_vecMul,
        ← Matrix.vecMul_vecMul]
    have h3 : u ᵥ* (Q * R * sys.Cv) = μ • ((u ᵥ* R) ᵥ* sys.Cv) := by
      rw [Matrix.mul_assoc Q, ← Matrix.vecMul_vecMul, hu, Matrix.smul_vecMul,
        ← Matrix.vecMul_vecMul]
    rw [h1, h2, h3, ← Matrix.vecMul_vecMul u UpsMat sys.K, ← Matrix.vecMul_vecMul u R sys.Cp] at hL
    rw [Matrix.quadPencilEval_def, Matrix.vecMul_add, Matrix.vecMul_add, Matrix.vecMul_smul,
      Matrix.vecMul_smul, Matrix.vecMul_add, Matrix.vecMul_smul]
    exact hL
  calc
    ((u ᵥ* R) ᵥ* (sys.Cp + μ • sys.Cv)) ᵥ* (Matrix.quadPencilEval sys.M sys.D sys.K μ)⁻¹
        = ((u ᵥ* UpsMat) ᵥ* Matrix.quadPencilEval sys.M sys.D sys.K μ) ᵥ*
            (Matrix.quadPencilEval sys.M sys.D sys.K μ)⁻¹ := by rw [hP]
    _ = (u ᵥ* UpsMat) ᵥ* (Matrix.quadPencilEval sys.M sys.D sys.K μ *
          (Matrix.quadPencilEval sys.M sys.D sys.K μ)⁻¹) := by rw [Matrix.vecMul_vecMul]
    _ = u ᵥ* UpsMat := by rw [Matrix.mul_nonsing_inv _ hQ_det, Matrix.vecMul_one]

/-- **Lemma 3, Part 2 (Eq. (45), `main_V05arXiv_ExtendedVersion.tex:1102–1134`)**:
for any left eigenvector `u ᵥ* Q = μ • u` with `μ ∉ sys.poleSet` and `UpsMat` solving (43b),
`(u ᵥ* R) ᵥ* W(μ) = u ᵥ* (Υ B)`. -/
theorem leftTangentialMoment_zero_of_leftEigenvector [DecidableEq n] [Fintype q]
    {sys : SecondOrderSystem n p q ℂ} {Q : Matrix ν ν ℂ} {R : Matrix ν q ℂ} {UpsMat : Matrix ν n ℂ}
    (hSylvL : sys.IsLeftSecondOrderSylvester Q R UpsMat)
    {μ : ℂ} (hμ : μ ∉ sys.poleSet) {u : ν → ℂ} (hu : u ᵥ* Q = μ • u) :
    (u ᵥ* R) ᵥ* sys.transferFun μ = u ᵥ* (UpsMat * sys.B) := by
  have hinv := vecMul_output_quadPencilEval_inv_of_leftEigenvector hSylvL hμ hu
  rw [SecondOrderSystem.transferFun_def, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul,
    hinv, Matrix.vecMul_vecMul]

/-- Conjugate-transpose form of Lemma 3 Part 2 (`w^* Q = μ w^*`, `ρ^* = w^* R`). -/
theorem leftTangentialMoment_zero_of_star_leftEigenvector [DecidableEq n] [Fintype q]
    {sys : SecondOrderSystem n p q ℂ} {Q : Matrix ν ν ℂ} {R : Matrix ν q ℂ} {UpsMat : Matrix ν n ℂ}
    (hSylvL : sys.IsLeftSecondOrderSylvester Q R UpsMat)
    {μ : ℂ} (hμ : μ ∉ sys.poleSet) {w : ν → ℂ} (hw : (star w) ᵥ* Q = μ • star w) :
    ((star w) ᵥ* R) ᵥ* sys.transferFun μ = (star w) ᵥ* (UpsMat * sys.B) :=
  leftTangentialMoment_zero_of_leftEigenvector hSylvL hμ hw

/-- **Remark 4 (Similarity invariance of right second-order Sylvester equations)**:
under an invertible change of basis `T`, transforming `(S, L, Π)` to `(T S T⁻¹, L T⁻¹, Π T⁻¹)`
preserves the right Sylvester equation and all right tangential moments. -/
theorem isRightSecondOrderSylvester_conj [Fintype p] {𝕜 : Type*} [CommRing 𝕜]
    {sys : SecondOrderSystem n p q 𝕜} {S : Matrix ν ν 𝕜} {L : Matrix p ν 𝕜} {PiMat : Matrix n ν 𝕜}
    (T : Matrix ν ν 𝕜) (hT : IsUnit T)
    (hSylvR : sys.IsRightSecondOrderSylvester S L PiMat) :
    sys.IsRightSecondOrderSylvester (T * S * T⁻¹) (L * T⁻¹) (PiMat * T⁻¹) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hT
  have hsq : (T * S * T⁻¹) ^ 2 = T * S ^ 2 * T⁻¹ := by
    rw [sq, sq]
    calc
      (T * S * T⁻¹) * (T * S * T⁻¹) = T * S * (T⁻¹ * T) * S * T⁻¹ := by simp only [Matrix.mul_assoc]
      _ = T * (S * S) * T⁻¹ := by
        rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [SecondOrderSystem.isRightSecondOrderSylvester_iff, hsq]
  have h1 := congrArg (· * T⁻¹) (SecondOrderSystem.isRightSecondOrderSylvester_iff.mp hSylvR)
  calc
    sys.M * (PiMat * T⁻¹) * (T * S ^ 2 * T⁻¹) + sys.D * (PiMat * T⁻¹) * (T * S * T⁻¹) +
        sys.K * (PiMat * T⁻¹)
        = sys.M * (PiMat * (T⁻¹ * T) * S ^ 2 * T⁻¹) + sys.D * (PiMat * (T⁻¹ * T) * S * T⁻¹) +
            sys.K * PiMat * T⁻¹ := by simp only [Matrix.mul_assoc]
    _ = (sys.M * PiMat * S ^ 2 + sys.D * PiMat * S + sys.K * PiMat) * T⁻¹ := by
        rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]
        simp only [Matrix.add_mul, Matrix.mul_assoc]
    _ = sys.B * (L * T⁻¹) := by rw [h1, Matrix.mul_assoc]

/-- **Remark 4 (Similarity invariance of left second-order Sylvester equations)**:
under an invertible change of basis `T`, transforming `(Q, R, Υ)` to `(T Q T⁻¹, T R, T Υ)`
preserves the left Sylvester equation and all left tangential moments. -/
theorem isLeftSecondOrderSylvester_conj [Fintype q] {𝕜 : Type*} [CommRing 𝕜]
    {sys : SecondOrderSystem n p q 𝕜} {Q : Matrix ν ν 𝕜} {R : Matrix ν q 𝕜} {UpsMat : Matrix ν n 𝕜}
    (T : Matrix ν ν 𝕜) (hT : IsUnit T)
    (hSylvL : sys.IsLeftSecondOrderSylvester Q R UpsMat) :
    sys.IsLeftSecondOrderSylvester (T * Q * T⁻¹) (T * R) (T * UpsMat) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hT
  have hsq : (T * Q * T⁻¹) ^ 2 = T * Q ^ 2 * T⁻¹ := by
    rw [sq, sq]
    calc
      (T * Q * T⁻¹) * (T * Q * T⁻¹) = T * Q * (T⁻¹ * T) * Q * T⁻¹ := by simp only [Matrix.mul_assoc]
      _ = T * (Q * Q) * T⁻¹ := by
        rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [SecondOrderSystem.isLeftSecondOrderSylvester_iff, hsq]
  have h1 := congrArg (T * ·) (SecondOrderSystem.isLeftSecondOrderSylvester_iff.mp hSylvL)
  calc
    (T * Q ^ 2 * T⁻¹) * (T * UpsMat) * sys.M + (T * Q * T⁻¹) * (T * UpsMat) * sys.D +
        T * UpsMat * sys.K
        = T * Q ^ 2 * (T⁻¹ * T) * UpsMat * sys.M + T * Q * (T⁻¹ * T) * UpsMat * sys.D +
            T * UpsMat * sys.K := by simp only [Matrix.mul_assoc]
    _ = T * (Q ^ 2 * UpsMat * sys.M + Q * UpsMat * sys.D + UpsMat * sys.K) := by
        rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]
        simp only [Matrix.mul_add, Matrix.mul_assoc, Matrix.one_mul]
    _ = T * R * sys.Cp + (T * Q * T⁻¹) * (T * R) * sys.Cv := by
        rw [h1]
        have h2 : (T * Q * T⁻¹) * (T * R) * sys.Cv = T * (Q * R * sys.Cv) := by
          calc
            (T * Q * T⁻¹) * (T * R) * sys.Cv = T * Q * (T⁻¹ * T) * R * sys.Cv := by
              simp only [Matrix.mul_assoc]
            _ = T * (Q * R * sys.Cv) := by
              rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        rw [h2, Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_assoc]

/-- **Remark 4 (`main_V05arXiv_ExtendedVersion.tex:1136–1146`)**: the real `2 × 2` block
`[[a, b], [-b, a]]` is similar over `ℂ` to `diag(a + b i, a - b i)`. -/
theorem realConjugateBlock_conj_diagonal (a b : ℝ) :
    let J : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(a : ℂ), (b : ℂ)], ![-(b : ℂ), (a : ℂ)]]
    let T : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 1], ![Complex.I, -Complex.I]]
    let Tinv : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of ![![(1 : ℂ) / 2, -Complex.I / 2], ![(1 : ℂ) / 2, Complex.I / 2]]
    T * Tinv = 1 ∧ Tinv * T = 1 ∧
      Tinv * J * T = Matrix.diagonal ![(a : ℂ) + (b : ℂ) * Complex.I,
        (a : ℂ) - (b : ℂ) * Complex.I] := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf; simp [Complex.I_sq]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [Complex.I_sq] <;> norm_num
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

/-- **Theorem 7 (`main_V05arXiv_ExtendedVersion.tex:1148–1157`)**:
if `σ(S) ∩ Ω = ∅` and `σ(Q) ∩ Ω = ∅`, then the MIMO right and left second-order Sylvester equations
(43a)–(43b) admit unique solutions `Π` and `Υ` (even without assuming `M` nonsingular), and these
solutions characterize all zeroth-order right and left tangential moments via (44)–(45). -/
theorem mimo_sylvester_existsUnique_and_tangential [DecidableEq n] [Fintype p] [Fintype q]
    (sys : SecondOrderSystem n p q ℂ) (S Q : Matrix ν ν ℂ)
    (L : Matrix p ν ℂ) (R : Matrix ν q ℂ)
    (hdisjS : Disjoint (matrixSpectrum S) sys.poleSet)
    (hdisjQ : Disjoint (matrixSpectrum Q) sys.poleSet) :
    (∃! PiMat : Matrix n ν ℂ, sys.IsRightSecondOrderSylvester S L PiMat) ∧
    (∃! UpsMat : Matrix ν n ℂ, sys.IsLeftSecondOrderSylvester Q R UpsMat) ∧
    (∀ PiMat, sys.IsRightSecondOrderSylvester S L PiMat →
      ∀ s v, v ≠ 0 → S *ᵥ v = s • v →
        sys.transferFun s *ᵥ (L *ᵥ v) = (sys.Cp * PiMat + sys.Cv * PiMat * S) *ᵥ v) ∧
    (∀ UpsMat, sys.IsLeftSecondOrderSylvester Q R UpsMat →
      ∀ μ u, u ≠ 0 → u ᵥ* Q = μ • u →
        (u ᵥ* R) ᵥ* sys.transferFun μ = u ᵥ* (UpsMat * sys.B)) := by
  refine ⟨existsUnique_rightSecondOrderSylvester sys S L hdisjS,
    existsUnique_leftSecondOrderSylvester sys Q R hdisjQ, ?_, ?_⟩
  · intro PiMat hSylvR s v hv hSv
    have hs_spec : s ∈ matrixSpectrum S := by
      rw [mem_matrixSpectrum_iff, ← Matrix.exists_mulVec_eq_zero_iff]
      refine ⟨v, hv, ?_⟩
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hSv, sub_self]
    exact rightTangentialMoment_zero_of_eigenvector hSylvR
      (Set.disjoint_left.mp hdisjS hs_spec) hSv
  · intro UpsMat hSylvL μ u hu huQ
    have hμ_spec : μ ∈ matrixSpectrum Q := by
      rw [mem_matrixSpectrum_iff, ← Matrix.det_transpose, Matrix.transpose_sub,
        Matrix.transpose_smul, Matrix.transpose_one, ← Matrix.exists_mulVec_eq_zero_iff]
      refine ⟨u, hu, ?_⟩
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_transpose,
        huQ, sub_self]
    exact leftTangentialMoment_zero_of_leftEigenvector hSylvL
      (Set.disjoint_left.mp hdisjQ hμ_spec) huQ

end MIMOSylvesterTangential

/-! ### 3. Proposition 8 and One-Sided / Two-Sided MIMO Families -/

section MIMOOneAndTwoSided

variable {n n' p q ν : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  [Fintype ν]

/-- Diagonalizability over `ℂ`: existence of an invertible eigenvector matrix `V` and diagonal
eigenvalue matrix `Matrix.diagonal d` with `A * V = V * Matrix.diagonal d`. -/
def IsMatrixDiagonalizable [DecidableEq ν] (A : Matrix ν ν ℂ) : Prop :=
  ∃ (V : Matrix ν ν ℂ) (d : ν → ℂ), IsUnit V ∧ A * V = V * Matrix.diagonal d

/-- Definitional unfolding of `IsMatrixDiagonalizable`. -/
theorem isMatrixDiagonalizable_def [DecidableEq ν] (A : Matrix ν ν ℂ) :
    IsMatrixDiagonalizable A =
      (∃ (V : Matrix ν ν ℂ) (d : ν → ℂ), IsUnit V ∧ A * V = V * Matrix.diagonal d) := by rfl

/-- Right tangential moment matching at every eigenvector of `S` (`W_red(s) (L v) = W(s) (L v)`). -/
def MatchesRightTangentialData [Fintype p] (red : SecondOrderSystem n' p q ℂ)
    (sys : SecondOrderSystem n p q ℂ) (S : Matrix ν ν ℂ) (L : Matrix p ν ℂ) : Prop :=
  ∀ s v, v ≠ 0 → S *ᵥ v = s • v → red.transferFun s *ᵥ (L *ᵥ v) = sys.transferFun s *ᵥ (L *ᵥ v)

/-- Definitional unfolding of `MatchesRightTangentialData`. -/
theorem matchesRightTangentialData_def [Fintype p] (red : SecondOrderSystem n' p q ℂ)
    (sys : SecondOrderSystem n p q ℂ) (S : Matrix ν ν ℂ) (L : Matrix p ν ℂ) :
    MatchesRightTangentialData red sys S L =
      (∀ s v, v ≠ 0 → S *ᵥ v = s • v →
        red.transferFun s *ᵥ (L *ᵥ v) = sys.transferFun s *ᵥ (L *ᵥ v)) := by rfl

/-- Left tangential moment matching at every left eigenvector of `Q`
(`(u ᵥ* R) ᵥ* W_red(μ) = (u ᵥ* R) ᵥ* W(μ)`). -/
def MatchesLeftTangentialData [Fintype q] (red : SecondOrderSystem n' p q ℂ)
    (sys : SecondOrderSystem n p q ℂ) (Q : Matrix ν ν ℂ) (R : Matrix ν q ℂ) : Prop :=
  ∀ μ u, u ≠ 0 → u ᵥ* Q = μ • u →
    (u ᵥ* R) ᵥ* red.transferFun μ = (u ᵥ* R) ᵥ* sys.transferFun μ

/-- Definitional unfolding of `MatchesLeftTangentialData`. -/
theorem matchesLeftTangentialData_def [Fintype q] (red : SecondOrderSystem n' p q ℂ)
    (sys : SecondOrderSystem n p q ℂ) (Q : Matrix ν ν ℂ) (R : Matrix ν q ℂ) :
    MatchesLeftTangentialData red sys Q R =
      (∀ μ u, u ≠ 0 → u ᵥ* Q = μ • u →
        (u ᵥ* R) ᵥ* red.transferFun μ = (u ᵥ* R) ᵥ* sys.transferFun μ) := by rfl

/-- **Proposition 8, Part 1 sufficiency (unconditional for any `S`)**:
if `PiMat` and `Pr` solve the right Sylvester equations (43a) and (48), `σ(S)` avoids both
`sys.poleSet` and `red.poleSet`, and `C_0 Π + C_1 Π S = H_0 P_r + H_1 P_r S` (Eq. (47)), then
`red` matches all right tangential moments encoded by `(S, L)`. -/
theorem matchesRightTangentialData_of_output_eq [Fintype p] [DecidableEq ν]
    {red : SecondOrderSystem n' p q ℂ} {sys : SecondOrderSystem n p q ℂ}
    {S : Matrix ν ν ℂ} {L : Matrix p ν ℂ} {PiMat : Matrix n ν ℂ} {Pr : Matrix n' ν ℂ}
    (hdisj : Disjoint (matrixSpectrum S) sys.poleSet)
    (hdisj_red : Disjoint (matrixSpectrum S) red.poleSet)
    (hSylvR : sys.IsRightSecondOrderSylvester S L PiMat)
    (hSylvRed : red.IsRightSecondOrderSylvester S L Pr)
    (hout : sys.Cp * PiMat + sys.Cv * PiMat * S = red.Cp * Pr + red.Cv * Pr * S) :
    MatchesRightTangentialData red sys S L := by
  intro s v hv hSv
  have hs_spec : s ∈ matrixSpectrum S := by
    rw [mem_matrixSpectrum_iff, ← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨v, hv, ?_⟩
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hSv, sub_self]
  rw [rightTangentialMoment_zero_of_eigenvector hSylvRed
      (Set.disjoint_left.mp hdisj_red hs_spec) hSv,
    rightTangentialMoment_zero_of_eigenvector hSylvR
      (Set.disjoint_left.mp hdisj hs_spec) hSv, hout]

/-- **Proposition 8, Part 1 (`main_V05arXiv_ExtendedVersion.tex:1223–1266`, Eqs. (47)–(48))**:
for diagonalizable `S` with `σ(S)` disjoint from `sys.poleSet` and `red.poleSet`, `red` matches
the right tangential moments encoded by `(S, L)` if and only if
`C_0 Π + C_1 Π S = H_0 P_r + H_1 P_r S`. -/
theorem matchesRightTangentialData_iff_output_eq_of_diagonalizable [Fintype p] [DecidableEq ν]
    {red : SecondOrderSystem n' p q ℂ} {sys : SecondOrderSystem n p q ℂ}
    {S : Matrix ν ν ℂ} {L : Matrix p ν ℂ} {PiMat : Matrix n ν ℂ} {Pr : Matrix n' ν ℂ}
    (hdiag : IsMatrixDiagonalizable S)
    (hdisj : Disjoint (matrixSpectrum S) sys.poleSet)
    (hdisj_red : Disjoint (matrixSpectrum S) red.poleSet)
    (hSylvR : sys.IsRightSecondOrderSylvester S L PiMat)
    (hSylvRed : red.IsRightSecondOrderSylvester S L Pr) :
    MatchesRightTangentialData red sys S L ↔
      sys.Cp * PiMat + sys.Cv * PiMat * S = red.Cp * Pr + red.Cv * Pr * S := by
  refine ⟨fun hmatch ↦ ?_, matchesRightTangentialData_of_output_eq hdisj hdisj_red hSylvR hSylvRed⟩
  obtain ⟨V, d, hV_unit, hSV⟩ := hdiag
  have hV_det := (Matrix.isUnit_iff_isUnit_det _).mp hV_unit
  have hcol_eq : (sys.Cp * PiMat + sys.Cv * PiMat * S) * V =
      (red.Cp * Pr + red.Cv * Pr * S) * V := by
    ext r j
    let v : ν → ℂ := fun k ↦ V k j
    have hv_ne : v ≠ 0 := by
      intro hv0
      have hdet0 : V.det = 0 := Matrix.det_eq_zero_of_column_eq_zero j fun k ↦ congrFun hv0 k
      exact isUnit_iff_ne_zero.mp hV_det hdet0
    have hSv : S *ᵥ v = d j • v := by
      ext k
      have h := congrFun (congrFun hSV k) j
      rw [Matrix.mul_diagonal] at h
      simpa only [v, Matrix.mul_apply, Matrix.mulVec, dotProduct,
        Pi.smul_apply, smul_eq_mul, mul_comm (d j)] using h
    have hs_spec : d j ∈ matrixSpectrum S := by
      rw [mem_matrixSpectrum_iff, ← Matrix.exists_mulVec_eq_zero_iff]
      refine ⟨v, hv_ne, ?_⟩
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hSv, sub_self]
    have h1 := rightTangentialMoment_zero_of_eigenvector hSylvR
      (Set.disjoint_left.mp hdisj hs_spec) hSv
    have h2 := rightTangentialMoment_zero_of_eigenvector hSylvRed
      (Set.disjoint_left.mp hdisj_red hs_spec) hSv
    have h3 := hmatch (d j) v hv_ne hSv
    have hvec : (sys.Cp * PiMat + sys.Cv * PiMat * S) *ᵥ v =
        (red.Cp * Pr + red.Cv * Pr * S) *ᵥ v := by
      rw [← h1, ← h2, h3]
    have hr := congrFun hvec r
    simpa only [v, Matrix.mul_apply, Matrix.mulVec, dotProduct] using hr
  have hmul := congrArg (· * V⁻¹) hcol_eq
  simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hV_det, Matrix.mul_one] using hmul

/-- **Proposition 8, Part 2 sufficiency (unconditional for any `Q`)**:
if `UpsMat` and `Pl` solve the left Sylvester equations (43b) and (50), `σ(Q)` avoids both
`sys.poleSet` and `red.poleSet`, and `Υ B = P_l G` (Eq. (49)), then `red` matches all left
tangential moments encoded by `(Q, R)`. -/
theorem matchesLeftTangentialData_of_input_eq [Fintype q] [DecidableEq ν]
    {red : SecondOrderSystem n' p q ℂ} {sys : SecondOrderSystem n p q ℂ}
    {Q : Matrix ν ν ℂ} {R : Matrix ν q ℂ} {UpsMat : Matrix ν n ℂ} {Pl : Matrix ν n' ℂ}
    (hdisj : Disjoint (matrixSpectrum Q) sys.poleSet)
    (hdisj_red : Disjoint (matrixSpectrum Q) red.poleSet)
    (hSylvL : sys.IsLeftSecondOrderSylvester Q R UpsMat)
    (hSylvRed : red.IsLeftSecondOrderSylvester Q R Pl)
    (hin : UpsMat * sys.B = Pl * red.B) :
    MatchesLeftTangentialData red sys Q R := by
  intro μ u hu huQ
  have hμ_spec : μ ∈ matrixSpectrum Q := by
    rw [mem_matrixSpectrum_iff, ← Matrix.det_transpose, Matrix.transpose_sub,
      Matrix.transpose_smul, Matrix.transpose_one, ← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨u, hu, ?_⟩
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_transpose,
      huQ, sub_self]
  rw [leftTangentialMoment_zero_of_leftEigenvector hSylvRed
      (Set.disjoint_left.mp hdisj_red hμ_spec) huQ,
    leftTangentialMoment_zero_of_leftEigenvector hSylvL
      (Set.disjoint_left.mp hdisj hμ_spec) huQ,
    hin]

/-- **Proposition 8, Part 2 (`main_V05arXiv_ExtendedVersion.tex:1223–1266`, Eqs. (49)–(50))**:
for diagonalizable `Q` with `σ(Q)` disjoint from `sys.poleSet` and `red.poleSet`, `red` matches
the left tangential moments encoded by `(Q, R)` if and only if `Υ B = P_l G`. -/
theorem matchesLeftTangentialData_iff_input_eq_of_diagonalizable [Fintype q] [DecidableEq ν]
    {red : SecondOrderSystem n' p q ℂ} {sys : SecondOrderSystem n p q ℂ}
    {Q : Matrix ν ν ℂ} {R : Matrix ν q ℂ} {UpsMat : Matrix ν n ℂ} {Pl : Matrix ν n' ℂ}
    (hdiag : IsMatrixDiagonalizable Q)
    (hdisj : Disjoint (matrixSpectrum Q) sys.poleSet)
    (hdisj_red : Disjoint (matrixSpectrum Q) red.poleSet)
    (hSylvL : sys.IsLeftSecondOrderSylvester Q R UpsMat)
    (hSylvRed : red.IsLeftSecondOrderSylvester Q R Pl) :
    MatchesLeftTangentialData red sys Q R ↔ UpsMat * sys.B = Pl * red.B := by
  refine ⟨fun hmatch ↦ ?_, matchesLeftTangentialData_of_input_eq hdisj hdisj_red hSylvL hSylvRed⟩
  obtain ⟨V, d, hV_unit, hQV⟩ := hdiag
  have hV_det := (Matrix.isUnit_iff_isUnit_det _).mp hV_unit
  have hVinvQ : V⁻¹ * Q = Matrix.diagonal d * V⁻¹ := by
    calc
      V⁻¹ * Q = V⁻¹ * Q * (V * V⁻¹) := by rw [Matrix.mul_nonsing_inv _ hV_det, Matrix.mul_one]
      _ = V⁻¹ * (Q * V) * V⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (V⁻¹ * V) * Matrix.diagonal d * V⁻¹ := by rw [hQV]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal d * V⁻¹ := by rw [Matrix.nonsing_inv_mul _ hV_det, Matrix.one_mul]
  have hrow_eq : V⁻¹ * (UpsMat * sys.B) = V⁻¹ * (Pl * red.B) := by
    ext i c
    let u : ν → ℂ := fun k ↦ V⁻¹ i k
    have hu_ne : u ≠ 0 := by
      intro hu0
      have hdet0 : V⁻¹.det = 0 := Matrix.det_eq_zero_of_row_eq_zero i fun k ↦ congrFun hu0 k
      have h1 : (V⁻¹ * V).det = 1 := by rw [Matrix.nonsing_inv_mul _ hV_det, Matrix.det_one]
      rw [Matrix.det_mul, hdet0, zero_mul] at h1
      exact zero_ne_one h1
    have huQ : u ᵥ* Q = d i • u := by
      ext k
      have h := congrFun (congrFun hVinvQ i) k
      rw [Matrix.diagonal_mul] at h
      simpa only [u, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Pi.smul_apply, smul_eq_mul] using h
    have hμ_spec : d i ∈ matrixSpectrum Q := by
      rw [mem_matrixSpectrum_iff, ← Matrix.det_transpose, Matrix.transpose_sub,
        Matrix.transpose_smul, Matrix.transpose_one, ← Matrix.exists_mulVec_eq_zero_iff]
      refine ⟨u, hu_ne, ?_⟩
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_transpose,
        huQ, sub_self]
    have h1 := leftTangentialMoment_zero_of_leftEigenvector hSylvL
      (Set.disjoint_left.mp hdisj hμ_spec) huQ
    have h2 := leftTangentialMoment_zero_of_leftEigenvector hSylvRed
      (Set.disjoint_left.mp hdisj_red hμ_spec) huQ
    have h3 := hmatch (d i) u hu_ne huQ
    have hvec : u ᵥ* (UpsMat * sys.B) = u ᵥ* (Pl * red.B) := by rw [← h1, ← h2, h3]
    have hc := congrFun hvec c
    simpa only [u, Matrix.mul_apply, Matrix.vecMul, dotProduct] using hc
  have hmul := congrArg (V * ·) hrow_eq
  simpa only [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hV_det, Matrix.one_mul] using hmul

/-- The MIMO right-interpolating family `Σ̂_G^MIMO` (Eq. (51)) matches all right tangential data
encoded by `(S, L)` whenever `σ(S)` avoids `sys.poleSet` and `red.poleSet`. -/
theorem matchesRightTangentialData_reducedFamilyG [Fintype p] [DecidableEq ν]
    {sys : SecondOrderSystem n p q ℂ} {S : Matrix ν ν ℂ} {L : Matrix p ν ℂ} {PiMat : Matrix n ν ℂ}
    (F₂ F₁ : Matrix ν ν ℂ) (G : Matrix ν p ℂ) (H₁ : Matrix q ν ℂ)
    (hdisj : Disjoint (matrixSpectrum S) sys.poleSet)
    (hdisj_red : Disjoint (matrixSpectrum S) (sys.reducedFamilyG S L PiMat F₂ F₁ G H₁).poleSet)
    (hSylvR : sys.IsRightSecondOrderSylvester S L PiMat) :
    MatchesRightTangentialData (sys.reducedFamilyG S L PiMat F₂ F₁ G H₁) sys S L :=
  matchesRightTangentialData_of_output_eq hdisj hdisj_red hSylvR
    (isRightSecondOrderSylvester_reducedFamilyG_one sys S L PiMat F₂ F₁ G H₁)
    (by simp only [SecondOrderSystem.reducedFamilyG_Cp, SecondOrderSystem.reducedFamilyG_Cv,
          Matrix.mul_one, sub_add_cancel])

/-- The MIMO left-interpolating family `Σ̂_H^MIMO` (Eq. (52)) matches all left tangential data
encoded by `(Q, R)` whenever `σ(Q)` avoids `sys.poleSet` and `red.poleSet`. -/
theorem matchesLeftTangentialData_reducedFamilyH [Fintype q] [DecidableEq ν]
    {sys : SecondOrderSystem n p q ℂ} {Q : Matrix ν ν ℂ} {R : Matrix ν q ℂ} {UpsMat : Matrix ν n ℂ}
    (F₂ F₁ : Matrix ν ν ℂ) (H₀ H₁ : Matrix q ν ℂ)
    (hdisj : Disjoint (matrixSpectrum Q) sys.poleSet)
    (hdisj_red : Disjoint (matrixSpectrum Q) (sys.reducedFamilyH Q R UpsMat F₂ F₁ H₀ H₁).poleSet)
    (hSylvL : sys.IsLeftSecondOrderSylvester Q R UpsMat) :
    MatchesLeftTangentialData (sys.reducedFamilyH Q R UpsMat F₂ F₁ H₀ H₁) sys Q R :=
  matchesLeftTangentialData_of_input_eq hdisj hdisj_red hSylvL
    (isLeftSecondOrderSylvester_reducedFamilyH_one sys Q R UpsMat F₂ F₁ H₀ H₁)
    (by simp only [SecondOrderSystem.reducedFamilyH_B, Matrix.one_mul])

/-- **Section V-B Two-Sided MIMO Petrov–Galerkin Realizations (Eqs. (53)–(54))**:
both `twoSidedReducedG` and `twoSidedReducedH` are coordinate-equivalent via `T = Υ Π` and
simultaneously match all right tangential data at `σ(S)` and left tangential data at `σ(Q)`. -/
theorem twoSidedReduced_matches_mimo_tangential [Fintype p] [Fintype q] [DecidableEq ν]
    {sys : SecondOrderSystem n p q ℂ} {S Q : Matrix ν ν ℂ}
    {L : Matrix p ν ℂ} {R : Matrix ν q ℂ} {PiMat : Matrix n ν ℂ} {UpsMat : Matrix ν n ℂ}
    (hSylvR : sys.IsRightSecondOrderSylvester S L PiMat)
    (hSylvL : sys.IsLeftSecondOrderSylvester Q R UpsMat)
    (hUP : IsUnit (UpsMat * PiMat))
    (hdisjS : Disjoint (matrixSpectrum S) sys.poleSet)
    (hdisjQ : Disjoint (matrixSpectrum Q) sys.poleSet)
    (hdisjS_red : Disjoint (matrixSpectrum S) (twoSidedReducedG sys PiMat UpsMat).poleSet)
    (hdisjQ_red : Disjoint (matrixSpectrum Q) (twoSidedReducedG sys PiMat UpsMat).poleSet) :
    let redG := twoSidedReducedG sys PiMat UpsMat
    let redH := twoSidedReducedH sys PiMat UpsMat
    IsCoordinateEquivalent redG redH ∧
      MatchesRightTangentialData redG sys S L ∧ MatchesLeftTangentialData redG sys Q R ∧
      MatchesRightTangentialData redH sys S L ∧ MatchesLeftTangentialData redH sys Q R := by
  intro redG redH
  have heq := twoSidedReducedG_isCoordinateEquivalent_twoSidedReducedH sys PiMat UpsMat hUP
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hUP
  have hG_fam := twoSidedReducedG_eq_reducedFamilyG UpsMat hSylvR
  have hGS : MatchesRightTangentialData redG sys S L := by
    rw [show redG = _ from hG_fam]
    exact matchesRightTangentialData_reducedFamilyG _ _ _ _ hdisjS (by rwa [← hG_fam]) hSylvR
  have hGQ : MatchesLeftTangentialData redG sys Q R :=
    matchesLeftTangentialData_of_input_eq hdisjQ hdisjQ_red hSylvL
      (isLeftSecondOrderSylvester_twoSidedReducedG PiMat hUP hSylvL) (by
        dsimp only [redG]
        rw [twoSidedReducedG_B,
          ← Matrix.mul_assoc (UpsMat * PiMat) ((UpsMat * PiMat)⁻¹ * UpsMat) sys.B,
          ← Matrix.mul_assoc (UpsMat * PiMat) (UpsMat * PiMat)⁻¹ UpsMat,
          Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul])
  have htf := heq.poleSet_and_transferFun_eq.2
  have hHS : MatchesRightTangentialData redH sys S L := fun s v hv hSv ↦ by
    rw [htf s]; exact hGS s v hv hSv
  have hHQ : MatchesLeftTangentialData redH sys Q R := fun μ u hu huQ ↦ by
    rw [htf μ]; exact hGQ μ u hu huQ
  exact ⟨heq, hGS, hGQ, hHS, hHQ⟩

end MIMOOneAndTwoSided

/-! ### 4. Proposition 9 (MIMO Interconnection) and Theorem 8 (Bitangential Hermite) -/

section MIMOInterconnectionAndHermite

/-- **Proposition 9 (`main_V05arXiv_ExtendedVersion.tex:1364–1397`, Eqs. (55)–(56))**:
MIMO two-sided signal-generator interconnection yields `d'(t) = Q d(t) + Υ B L ω(t)` on the
invariant manifold `x = Π ω` for arbitrary input/output dimensions `(p, q)`. -/
theorem mimo_twoSidedInterconnection_hasDerivAt {n p q ν : Type*}
    [Fintype n] [Fintype p] [Fintype q] [Fintype ν] [DecidableEq ν]
    {sys : SecondOrderSystem n p q ℝ} {S Q : Matrix ν ν ℝ} {L : Matrix p ν ℝ} {R : Matrix ν q ℝ}
    {PiMat : Matrix n ν ℝ} {UpsMat : Matrix ν n ℝ}
    (hSylvR : sys.IsRightSecondOrderSylvester S L PiMat)
    (hSylvL : sys.IsLeftSecondOrderSylvester Q R UpsMat)
    {ω varpi : ℝ → ν → ℝ}
    (hω : ∀ t, HasDerivAt ω (S *ᵥ ω t) t)
    (hvarpi : ∀ t, HasDerivAt varpi
      (Q *ᵥ varpi t + R *ᵥ (sys.Cp *ᵥ (PiMat *ᵥ ω t) + sys.Cv *ᵥ (PiMat *ᵥ (S *ᵥ ω t)))) t)
    (t : ℝ) :
    let x : ℝ → n → ℝ := fun s ↦ PiMat *ᵥ ω s
    let x' : ℝ → n → ℝ := fun s ↦ PiMat *ᵥ (S *ᵥ ω s)
    let d : ℝ → ν → ℝ := fun s ↦
      varpi s + (Q * UpsMat * sys.M + UpsMat * sys.D - R * sys.Cv) *ᵥ x s +
        (UpsMat * sys.M) *ᵥ x' s
    HasDerivAt d (Q *ᵥ d t + (UpsMat * sys.B * L) *ᵥ ω t) t :=
  twoSidedInterconnection_hasDerivAt hSylvR hSylvL hω hvarpi t

/-- **Theorem 8 (Bitangential Hermite Interpolation, `main_V05arXiv_ExtendedVersion.tex:1404–1454`,
Eqs. (57)–(58))**: for `red = twoSidedReducedG sys PiMat UpsMat` with arbitrary `(C_p, C_v)`, if
`s` is a shared interpolation point with `S *ᵥ v = s • v` and `u ᵥ* Q = s • u` avoiding both
`sys.poleSet` and `red.poleSet`, then with `ℓ = L *ᵥ v` and `ρ = u ᵥ* R`:
1. `red.transferFun s *ᵥ ℓ = sys.transferFun s *ᵥ ℓ`,
2. `ρ ᵥ* red.transferFun s = ρ ᵥ* sys.transferFun s`,
3. `ρ ⬝ᵥ (red.derivTransferFun s *ᵥ ℓ) = ρ ⬝ᵥ (sys.derivTransferFun s *ᵥ ℓ)`. -/
theorem mimo_bitangential_hermite_twoSidedReducedG {n p q ν : Type*}
    [Fintype n] [DecidableEq n] [Fintype p] [Fintype q] [Fintype ν] [DecidableEq ν]
    {sys : SecondOrderSystem n p q ℂ} {S Q : Matrix ν ν ℂ}
    {L : Matrix p ν ℂ} {R : Matrix ν q ℂ} {PiMat : Matrix n ν ℂ} {UpsMat : Matrix ν n ℂ}
    (hSylvR : sys.IsRightSecondOrderSylvester S L PiMat)
    (hSylvL : sys.IsLeftSecondOrderSylvester Q R UpsMat)
    (hUP : IsUnit (UpsMat * PiMat))
    {s : ℂ} {v u : ν → ℂ} (hv : S *ᵥ v = s • v) (hu : u ᵥ* Q = s • u)
    (hs_sys : s ∉ sys.poleSet)
    (hs_red : s ∉ (twoSidedReducedG sys PiMat UpsMat).poleSet) :
    let red := twoSidedReducedG sys PiMat UpsMat
    let ℓ := L *ᵥ v
    let ρ := u ᵥ* R
    red.transferFun s *ᵥ ℓ = sys.transferFun s *ᵥ ℓ ∧
      ρ ᵥ* red.transferFun s = ρ ᵥ* sys.transferFun s ∧
      ρ ⬝ᵥ (red.derivTransferFun s *ᵥ ℓ) = ρ ⬝ᵥ (sys.derivTransferFun s *ᵥ ℓ) := by
  intro red ℓ ρ
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hUP
  have hSylvR_red : red.IsRightSecondOrderSylvester S L (1 : Matrix ν ν ℂ) := by
    dsimp only [red]
    rw [twoSidedReducedG_eq_reducedFamilyG UpsMat hSylvR]
    exact isRightSecondOrderSylvester_reducedFamilyG_one sys S L PiMat _ _ _ _
  have hSylvL_red : red.IsLeftSecondOrderSylvester Q R (UpsMat * PiMat) :=
    isLeftSecondOrderSylvester_twoSidedReducedG PiMat hUP hSylvL
  have hright_val : red.transferFun s *ᵥ ℓ = sys.transferFun s *ᵥ ℓ := by
    rw [rightTangentialMoment_zero_of_eigenvector hSylvR_red hs_red hv,
      rightTangentialMoment_zero_of_eigenvector hSylvR hs_sys hv]
    simp only [red, twoSidedReducedG_Cp, twoSidedReducedG_Cv, Matrix.mul_one]
  have hleft_val : ρ ᵥ* red.transferFun s = ρ ᵥ* sys.transferFun s := by
    rw [leftTangentialMoment_zero_of_leftEigenvector hSylvL_red hs_red hu,
      leftTangentialMoment_zero_of_leftEigenvector hSylvL hs_sys hu]
    have hTB : (UpsMat * PiMat) * red.B = UpsMat * sys.B := by
      simp only [red, twoSidedReducedG_B, ← Matrix.mul_assoc (UpsMat * PiMat)
        ((UpsMat * PiMat)⁻¹ * UpsMat), ← Matrix.mul_assoc (UpsMat * PiMat) (UpsMat * PiMat)⁻¹,
        Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
    rw [hTB]
  have hsys_R := quadPencilEval_inv_mulVec_B_mulVec_of_eigenvector hSylvR hs_sys hv
  have hsys_L := vecMul_output_quadPencilEval_inv_of_leftEigenvector hSylvL hs_sys hu
  have hred_R := quadPencilEval_inv_mulVec_B_mulVec_of_eigenvector hSylvR_red hs_red hv
  have hred_L := vecMul_output_quadPencilEval_inv_of_leftEigenvector hSylvL_red hs_red hu
  have hsys_deriv : ρ ⬝ᵥ (sys.derivTransferFun s *ᵥ ℓ) =
      ρ ⬝ᵥ (sys.Cv *ᵥ (PiMat *ᵥ v)) -
        (u ᵥ* UpsMat) ⬝ᵥ (((2 : ℂ) • s • sys.M + sys.D) *ᵥ (PiMat *ᵥ v)) := by
    rw [sys.derivTransferFun_eq hs_sys, Matrix.sub_mul, Matrix.sub_mulVec, dotProduct_sub]
    congr 1
    · rw [Matrix.mul_assoc sys.Cv, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hsys_R]
    · have hassoc : ((sys.Cp + s • sys.Cv) * (Matrix.quadPencilEval sys.M sys.D sys.K s)⁻¹ *
          ((2 : ℂ) • s • sys.M + sys.D) *
          (Matrix.quadPencilEval sys.M sys.D sys.K s)⁻¹ * sys.B) *ᵥ ℓ =
          ((sys.Cp + s • sys.Cv) * (Matrix.quadPencilEval sys.M sys.D sys.K s)⁻¹) *ᵥ
            (((2 : ℂ) • s • sys.M + sys.D) *ᵥ
              ((Matrix.quadPencilEval sys.M sys.D sys.K s)⁻¹ *ᵥ (sys.B *ᵥ ℓ))) := by
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [hassoc, hsys_R, Matrix.dotProduct_mulVec, ← Matrix.vecMul_vecMul, hsys_L]
  have hred_deriv : ρ ⬝ᵥ (red.derivTransferFun s *ᵥ ℓ) =
      ρ ⬝ᵥ (sys.Cv *ᵥ (PiMat *ᵥ v)) -
        (u ᵥ* UpsMat) ⬝ᵥ (((2 : ℂ) • s • sys.M + sys.D) *ᵥ (PiMat *ᵥ v)) := by
    rw [red.derivTransferFun_eq hs_red, Matrix.sub_mul, Matrix.sub_mulVec, dotProduct_sub]
    congr 1
    · rw [Matrix.mul_assoc red.Cv, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hred_R,
        Matrix.one_mulVec, twoSidedReducedG_Cv, Matrix.mulVec_mulVec]
    · have hassoc : ((red.Cp + s • red.Cv) * (Matrix.quadPencilEval red.M red.D red.K s)⁻¹ *
          ((2 : ℂ) • s • red.M + red.D) *
          (Matrix.quadPencilEval red.M red.D red.K s)⁻¹ * red.B) *ᵥ ℓ =
          ((red.Cp + s • red.Cv) * (Matrix.quadPencilEval red.M red.D red.K s)⁻¹) *ᵥ
            (((2 : ℂ) • s • red.M + red.D) *ᵥ
              ((Matrix.quadPencilEval red.M red.D red.K s)⁻¹ *ᵥ (red.B *ᵥ ℓ))) := by
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [hassoc, hred_R, Matrix.one_mulVec, Matrix.dotProduct_mulVec, ← Matrix.vecMul_vecMul,
        hred_L]
      have hP' : (UpsMat * PiMat) * ((2 : ℂ) • s • red.M + red.D) =
          UpsMat * ((2 : ℂ) • s • sys.M + sys.D) * PiMat := by
        simp only [red, twoSidedReducedG_M, twoSidedReducedG_D, Matrix.mul_add, Matrix.add_mul,
          Matrix.mul_smul, Matrix.smul_mul]
        have hM : (UpsMat * PiMat) * ((UpsMat * PiMat)⁻¹ * UpsMat * sys.M * PiMat) =
            UpsMat * sys.M * PiMat := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
            Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
        have hD : (UpsMat * PiMat) * ((UpsMat * PiMat)⁻¹ * UpsMat * sys.D * PiMat) =
            UpsMat * sys.D * PiMat := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
            Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
        rw [hM, hD]
      calc
        (u ᵥ* (UpsMat * PiMat)) ⬝ᵥ (((2 : ℂ) • s • red.M + red.D) *ᵥ v)
            = u ⬝ᵥ (((UpsMat * PiMat) * ((2 : ℂ) • s • red.M + red.D)) *ᵥ v) := by
              rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec]
        _ = u ⬝ᵥ ((UpsMat * ((2 : ℂ) • s • sys.M + sys.D) * PiMat) *ᵥ v) := by rw [hP']
        _ = (u ᵥ* UpsMat) ⬝ᵥ (((2 : ℂ) • s • sys.M + sys.D) *ᵥ (PiMat *ᵥ v)) := by
              rw [Matrix.mul_assoc UpsMat, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
                Matrix.dotProduct_mulVec]
  exact ⟨hright_val, hleft_val, hred_deriv.trans hsys_deriv.symm⟩

/-- **Theorem 8 (left-projected realization `twoSidedReducedH`, Eq. (54))**:
coordinate equivalence transfers bitangential Hermite interpolation directly to
`twoSidedReducedH`. -/
theorem mimo_bitangential_hermite_twoSidedReducedH {n p q ν : Type*}
    [Fintype n] [DecidableEq n] [Fintype p] [Fintype q] [Fintype ν] [DecidableEq ν]
    {sys : SecondOrderSystem n p q ℂ} {S Q : Matrix ν ν ℂ}
    {L : Matrix p ν ℂ} {R : Matrix ν q ℂ} {PiMat : Matrix n ν ℂ} {UpsMat : Matrix ν n ℂ}
    (hSylvR : sys.IsRightSecondOrderSylvester S L PiMat)
    (hSylvL : sys.IsLeftSecondOrderSylvester Q R UpsMat)
    (hUP : IsUnit (UpsMat * PiMat))
    {s : ℂ} {v u : ν → ℂ} (hv : S *ᵥ v = s • v) (hu : u ᵥ* Q = s • u)
    (hs_sys : s ∉ sys.poleSet)
    (hs_red : s ∉ (twoSidedReducedG sys PiMat UpsMat).poleSet) :
    let red := twoSidedReducedH sys PiMat UpsMat
    let ℓ := L *ᵥ v
    let ρ := u ᵥ* R
    red.transferFun s *ᵥ ℓ = sys.transferFun s *ᵥ ℓ ∧
      ρ ᵥ* red.transferFun s = ρ ᵥ* sys.transferFun s ∧
      ρ ⬝ᵥ (red.derivTransferFun s *ᵥ ℓ) = ρ ⬝ᵥ (sys.derivTransferFun s *ᵥ ℓ) := by
  have heq := twoSidedReducedG_isCoordinateEquivalent_twoSidedReducedH sys PiMat UpsMat hUP
  have htf := heq.poleSet_and_transferFun_eq.2
  have hG := mimo_bitangential_hermite_twoSidedReducedG hSylvR hSylvL hUP hv hu hs_sys hs_red
  have hderiv_eq : (twoSidedReducedH sys PiMat UpsMat).derivTransferFun s =
      (twoSidedReducedG sys PiMat UpsMat).derivTransferFun s := by
    ext row col
    simp only [SecondOrderSystem.derivTransferFun_apply]
    congr 1
    exact funext fun z ↦ congrFun (congrFun (htf z) row) col
  exact ⟨by rw [htf s]; exact hG.1, by rw [htf s]; exact hG.2.1, by rw [hderiv_eq]; exact hG.2.2⟩

/-- Conjugate-transpose notation wrapper for **Theorem 8** (`w^* Q = s w^*`, `ρ^* = w^* R`). -/
theorem mimo_bitangential_hermite_star {n p q ν : Type*}
    [Fintype n] [DecidableEq n] [Fintype p] [Fintype q] [Fintype ν] [DecidableEq ν]
    {sys : SecondOrderSystem n p q ℂ} {S Q : Matrix ν ν ℂ}
    {L : Matrix p ν ℂ} {R : Matrix ν q ℂ} {PiMat : Matrix n ν ℂ} {UpsMat : Matrix ν n ℂ}
    (hSylvR : sys.IsRightSecondOrderSylvester S L PiMat)
    (hSylvL : sys.IsLeftSecondOrderSylvester Q R UpsMat)
    (hUP : IsUnit (UpsMat * PiMat))
    {s : ℂ} {v w : ν → ℂ} (hv : S *ᵥ v = s • v) (hw : (star w) ᵥ* Q = s • star w)
    (hs_sys : s ∉ sys.poleSet)
    (hs_red : s ∉ (twoSidedReducedG sys PiMat UpsMat).poleSet) :
    let red := twoSidedReducedG sys PiMat UpsMat
    let ℓ := L *ᵥ v
    let ρstar := (star w) ᵥ* R
    red.transferFun s *ᵥ ℓ = sys.transferFun s *ᵥ ℓ ∧
      ρstar ᵥ* red.transferFun s = ρstar ᵥ* sys.transferFun s ∧
      ρstar ⬝ᵥ (red.derivTransferFun s *ᵥ ℓ) = ρstar ⬝ᵥ (sys.derivTransferFun s *ᵥ ℓ) :=
  mimo_bitangential_hermite_twoSidedReducedG hSylvR hSylvL hUP hv hw hs_sys hs_red

end MIMOInterconnectionAndHermite

/-! ### 5. Joint MIMO `Fin 3 → Fin 2` Non-Vacuity Witness (Lemma 3, Thm 7, Prop 8, Thm 8) -/

section MIMONonVacuity

/-- Joint non-vacuity witness for Section V (**Lemma 3, Theorem 7, Proposition 8, Theorem 8**)
on a genuine `p = 2`, `q = 2`, `n = 3 → ν = 2` MIMO second-order system with nonzero velocity
output `C_v`, `S = diag(0, 1)`, `Q = diag(0, 2)`, shared point `s = 0`, matching right tangential
values at `{0, 1}`, left tangential values at `{0, 2}`, and bitangential derivative
`ρ_0^* W'(0) ℓ_0` at `s = 0`. -/
theorem exists_mimo_hermite_fin3_to_fin2_witness :
    ∃ (sys : SecondOrderSystem (Fin 3) (Fin 2) (Fin 2) ℂ)
      (S Q L R : Matrix (Fin 2) (Fin 2) ℂ)
      (PiMat : Matrix (Fin 3) (Fin 2) ℂ) (UpsMat : Matrix (Fin 2) (Fin 3) ℂ),
      let redG := twoSidedReducedG sys PiMat UpsMat
      let redH := twoSidedReducedH sys PiMat UpsMat
      let v₀ : Fin 2 → ℂ := ![1, 0]
      sys.Cv ≠ 0 ∧
      IsMatrixDiagonalizable S ∧ IsMatrixDiagonalizable Q ∧
      Disjoint (matrixSpectrum S) sys.poleSet ∧ Disjoint (matrixSpectrum Q) sys.poleSet ∧
      Disjoint (matrixSpectrum S) redG.poleSet ∧ Disjoint (matrixSpectrum Q) redG.poleSet ∧
      sys.IsRightSecondOrderSylvester S L PiMat ∧ sys.IsLeftSecondOrderSylvester Q R UpsMat ∧
      IsUnit (UpsMat * PiMat) ∧
      MatchesRightTangentialData redG sys S L ∧ MatchesLeftTangentialData redG sys Q R ∧
      MatchesRightTangentialData redH sys S L ∧ MatchesLeftTangentialData redH sys Q R ∧
      (v₀ ᵥ* R) ⬝ᵥ (redG.derivTransferFun 0 *ᵥ (L *ᵥ v₀)) =
        (v₀ ᵥ* R) ⬝ᵥ (sys.derivTransferFun 0 *ᵥ (L *ᵥ v₀)) := by
  let sys : SecondOrderSystem (Fin 3) (Fin 2) (Fin 2) ℂ :=
    { M := 1, D := Matrix.diagonal ![2, 4, 6], K := Matrix.diagonal ![1, 3, 5]
      B := Matrix.of ![![1, 0], ![0, 1], ![1, 1]]
      Cp := Matrix.of ![![1, 0, 1], ![0, 1, 0]]
      Cv := Matrix.of ![![0, 1, 0], ![1, 0, 1]] }
  let S : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![0, 1]
  let Q : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![0, 2]
  let L : Matrix (Fin 2) (Fin 2) ℂ := 1
  let R : Matrix (Fin 2) (Fin 2) ℂ := 1
  let PiMat : Matrix (Fin 3) (Fin 2) ℂ := Matrix.of ![![1, 0], ![0, 1 / 8], ![1 / 5, 1 / 12]]
  let UpsMat : Matrix (Fin 2) (Fin 3) ℂ :=
    Matrix.of ![![1, 0, 1 / 5], ![2 / 9, 1 / 15, 2 / 21]]
  have hCv_ne : sys.Cv ≠ 0 := by
    intro h0
    have h01 := congrFun (congrFun h0 0) 1
    simp [sys] at h01
  have hdiagS : IsMatrixDiagonalizable S :=
    ⟨1, ![0, 1], isUnit_one, by simp [S]⟩
  have hdiagQ : IsMatrixDiagonalizable Q :=
    ⟨1, ![0, 2], isUnit_one, by simp [Q]⟩
  have hspecS : matrixSpectrum S = {0, 1} := by
    rw [matrixSpectrum_diagonal]; ext z; simp; tauto
  have hspecQ : matrixSpectrum Q = {0, 2} := by
    rw [matrixSpectrum_diagonal]; ext z; simp; tauto
  have hsys_pole : ∀ s : ℂ, s ∈ ({0, 1, 2} : Set ℂ) → s ∉ sys.poleSet := fun s hs ↦ by
    rw [SecondOrderSystem.mem_poleSet_iff,
      show Matrix.quadPencilEval sys.M sys.D sys.K s =
          Matrix.diagonal ![s ^ 2 + 2 * s + 1, s ^ 2 + 4 * s + 3, s ^ 2 + 6 * s + 5] by
        ext i j; fin_cases i <;> fin_cases j <;> simp [sys] <;> ring,
      Matrix.det_diagonal, Fin.prod_univ_three]
    rcases hs with rfl | rfl | rfl <;> norm_num
  have hdisjS : Disjoint (matrixSpectrum S) sys.poleSet := by
    rw [hspecS, Set.disjoint_left]
    rintro z (rfl | rfl)
    · exact hsys_pole 0 (by simp)
    · exact hsys_pole 1 (by simp)
  have hdisjQ : Disjoint (matrixSpectrum Q) sys.poleSet := by
    rw [hspecQ, Set.disjoint_left]
    rintro z (rfl | rfl)
    · exact hsys_pole 0 (by simp)
    · exact hsys_pole 2 (by simp)
  have hSylvR : sys.IsRightSecondOrderSylvester S L PiMat := by
    rw [SecondOrderSystem.isRightSecondOrderSylvester_iff]
    ext i j; fin_cases i <;> fin_cases j <;>
      · simp only [sys, S, L, PiMat, sq, Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply,
          Matrix.diagonal_apply, Matrix.of_apply, Fin.sum_univ_three, Fin.sum_univ_two,
          Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          ↓reduceIte, Fin.reduceEq]
        norm_num
  have hSylvL : sys.IsLeftSecondOrderSylvester Q R UpsMat := by
    rw [SecondOrderSystem.isLeftSecondOrderSylvester_iff]
    ext i j; fin_cases i <;> fin_cases j <;>
      · simp only [sys, Q, R, UpsMat, sq, Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply,
          Matrix.diagonal_apply, Matrix.of_apply, Fin.sum_univ_three, Fin.sum_univ_two,
          Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          ↓reduceIte, Fin.reduceEq]
        norm_num
  have hT_eq : UpsMat * PiMat = Matrix.of ![![26 / 25, 1 / 60], ![76 / 315, 41 / 2520]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      · simp only [UpsMat, PiMat, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_three,
          Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
        norm_num
  let Tinv : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of ![![3075 / 2438, -1575 / 1219], ![-22800 / 1219, 98280 / 1219]]
  have hT_mul : (UpsMat * PiMat) * Tinv = 1 := by
    rw [hT_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      · simp only [Tinv, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, Fin.sum_univ_two,
          Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte]
        norm_num
  have hT_inv_mul : Tinv * (UpsMat * PiMat) = 1 := by
    rw [hT_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      · simp only [Tinv, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, Fin.sum_univ_two,
          Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte]
        norm_num
  have hUP : IsUnit (UpsMat * PiMat) := ⟨⟨UpsMat * PiMat, Tinv, hT_mul, hT_inv_mul⟩, rfl⟩
  have hTinv_eq : (UpsMat * PiMat)⁻¹ = Tinv := Matrix.inv_eq_right_inv hT_mul
  have hred_pole : ∀ s : ℂ, s ∈ ({0, 1, 2} : Set ℂ) →
      s ∉ (twoSidedReducedG sys PiMat UpsMat).poleSet := fun s hs ↦ by
    rw [SecondOrderSystem.mem_poleSet_iff, Matrix.det_fin_two]
    simp only [Matrix.quadPencilEval_apply, twoSidedReducedG_M, twoSidedReducedG_D,
      twoSidedReducedG_K, hTinv_eq, Tinv, sys, PiMat, UpsMat, Matrix.mul_apply,
      Matrix.diagonal_apply, Matrix.one_apply, Matrix.of_apply, Fin.sum_univ_three,
      Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, ↓reduceIte, Fin.reduceEq]
    rcases hs with rfl | rfl | rfl <;> norm_num
  have hdisjS_red : Disjoint (matrixSpectrum S) (twoSidedReducedG sys PiMat UpsMat).poleSet := by
    rw [hspecS, Set.disjoint_left]
    rintro z (rfl | rfl)
    · exact hred_pole 0 (by simp)
    · exact hred_pole 1 (by simp)
  have hdisjQ_red : Disjoint (matrixSpectrum Q) (twoSidedReducedG sys PiMat UpsMat).poleSet := by
    rw [hspecQ, Set.disjoint_left]
    rintro z (rfl | rfl)
    · exact hred_pole 0 (by simp)
    · exact hred_pole 2 (by simp)
  obtain ⟨_, hGS, hGQ, hHS, hHQ⟩ := twoSidedReduced_matches_mimo_tangential
    hSylvR hSylvL hUP hdisjS hdisjQ hdisjS_red hdisjQ_red
  let v₀ : Fin 2 → ℂ := ![1, 0]
  have hv₀ : S *ᵥ v₀ = (0 : ℂ) • v₀ := by
    ext i; fin_cases i <;> simp [S, v₀, Matrix.mulVec, dotProduct]
  have hu₀ : v₀ ᵥ* Q = (0 : ℂ) • v₀ := by
    ext i; fin_cases i <;> simp [Q, v₀, Matrix.vecMul, dotProduct]
  have hHerm := mimo_bitangential_hermite_twoSidedReducedG hSylvR hSylvL hUP hv₀ hu₀
    (hsys_pole 0 (by simp)) (hred_pole 0 (by simp))
  exact ⟨sys, S, Q, L, R, PiMat, UpsMat, hCv_ne, hdiagS, hdiagQ, hdisjS, hdisjQ,
    hdisjS_red, hdisjQ_red, hSylvR, hSylvL, hUP, hGS, hGQ, hHS, hHQ, hHerm.2.2⟩

end MIMONonVacuity

end Papers.arxiv_2305_01254
