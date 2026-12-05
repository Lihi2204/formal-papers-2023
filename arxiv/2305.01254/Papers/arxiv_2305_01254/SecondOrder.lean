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

public import PaperLib.LinearAlgebra.Matrix.QuadraticPencil
public import Papers.arxiv_2305_01254.Preliminaries

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Second-Order LTI System Carriers, Quadratic Pencils, Companion Linearization, and Moments

This module formalizes the canonical algebraic and analytic carriers for second-order linear
time-invariant (LTI) systems `M x'' + D x' + K x = B u`, `y = C_p x + C_v x'`:

1. **Second-order system structure and scalar coercion**: `SecondOrderSystem n p q 𝕜`,
   `SecondOrderSystem.map`, and `SecondOrderSystem.toComplex`.
2. **Quadratic matrix pencil, regularity, and poles**: `IsRegularPencil` and
   `SecondOrderSystem.poleSet` over canonical `Matrix.quadPencilEval`, with `_def` and
   `@[simp, grind =]` APIs.
3. **Companion linearization (`\eqref{eq:Sylv1o1}`)**: `SecondOrderSystem.companionMatrix`,
   `SecondOrderSystem.companionB`, `SecondOrderSystem.companionC`, and the determinant
   factorization `SecondOrderSystem.det_sub_companionMatrix` via `Matrix.det_quadPencilLinearize`
   proving `det (s • 1 - A_c) = det M⁻¹ * det (s² M + s D + K)`, together with
   `SecondOrderSystem.matrixSpectrum_companionMatrix`, `SecondOrderSystem.inv_sub_companionMatrix`,
   and `SecondOrderSystem.isAsymptoticallyStable_toComplex_iff_hurwitz`.
4. **Transfer functions and moments (`\eqref{Omega}`, Definition 2 `\label{def:moments}`)**:
   `SecondOrderSystem.moment`, `SecondOrderSystem.complexMoment`,
   `SecondOrderSystem.matrixMoment`,
   `SecondOrderSystem.transferFun_eq_companion_pencilTransfer`,
   `SecondOrderSystem.moment_eq_companion_resolvent_pow`, and `ContDiffAt ℂ ⊤` smoothness away from
   `poleSet`.
5. **Second-order Sylvester equations and parameterized reduced model families
   (`\eqref{eq:Sylv1}`, `\eqref{eq:Sylv2}`, `\eqref{sys:2orG}`, `\eqref{sys:2orH}`)**:
   `SecondOrderSystem.IsRightSecondOrderSylvester`, `SecondOrderSystem.IsLeftSecondOrderSylvester`,
   `SecondOrderSystem.reducedFamilyG`, and `SecondOrderSystem.reducedFamilyH`.
6. **Non-vacuity sanity check**: explicit `Fin 2` asymptotically stable SISO witness.

## Main declarations

- `Papers.«arxiv-2305.01254».SecondOrderSystem`, `Papers.«arxiv-2305.01254».IsRegularPencil`.
- `Papers.«arxiv-2305.01254».SecondOrderSystem.poleSet`,
  `Papers.«arxiv-2305.01254».SecondOrderSystem.companionMatrix`,
  `Papers.«arxiv-2305.01254».SecondOrderSystem.det_sub_companionMatrix`,
  `Papers.«arxiv-2305.01254».SecondOrderSystem.inv_sub_companionMatrix`,
  `Papers.«arxiv-2305.01254».SecondOrderSystem.matrixSpectrum_companionMatrix`.
- `Papers.«arxiv-2305.01254».SecondOrderSystem.IsAsymptoticallyStable`,
  `Papers.«arxiv-2305.01254».SecondOrderSystem.isAsymptoticallyStable_toComplex_iff_hurwitz`.
- `Papers.«arxiv-2305.01254».SecondOrderSystem.transferFun`,
  `Papers.«arxiv-2305.01254».SecondOrderSystem.moment`,
  `Papers.«arxiv-2305.01254».SecondOrderSystem.complexMoment`,
  `Papers.«arxiv-2305.01254».SecondOrderSystem.matrixMoment`,
  `Papers.«arxiv-2305.01254».SecondOrderSystem.transferFun_eq_companion_pencilTransfer`,
  `Papers.«arxiv-2305.01254».SecondOrderSystem.moment_eq_companion_resolvent_pow`,
  `Papers.«arxiv-2305.01254».SecondOrderSystem.contDiffAt_transferFun`.
- `Papers.«arxiv-2305.01254».SecondOrderSystem.IsRightSecondOrderSylvester`,
  `Papers.«arxiv-2305.01254».SecondOrderSystem.IsLeftSecondOrderSylvester`,
  `Papers.«arxiv-2305.01254».SecondOrderSystem.reducedFamilyG`,
  `Papers.«arxiv-2305.01254».SecondOrderSystem.reducedFamilyH`,
  `Papers.«arxiv-2305.01254».exists_secondOrderSystem_fin2_witnesses`.

## Source correspondence

Corresponds to `main_V05arXiv_ExtendedVersion.tex`
(`arXiv:2305.01254v3`), Section I and Section III-A/III-B: Eqs. (1)–(2), Definition 2, Eq. (9),
Eqs. (13)–(15), companion linearization, and reduced model families (17) and (18).

## Formalization notes

None for the definitions and identities formalized here (`det_sub_companionMatrix` holds under
`IsUnit M`, whereas `QuadResolvent.lean` proves unique Sylvester solvability without assuming
`IsUnit M`).
-/

public section

namespace Papers.arxiv_2305_01254

open scoped Matrix ContDiff Topology

/-! ### 1. Second-Order LTI System Carrier and Quadratic Matrix Pencil -/

/-- A linear time-invariant second-order system `(M, D, K, B, C_p, C_v)` over a scalar ring `𝕜`
modeling `M x'' + D x' + K x = B u`, `y = C_p x + C_v x'` (`\eqref{sys:2o}`). -/
@[ext]
structure SecondOrderSystem (n p q 𝕜 : Type*) where
  /-- Mass / inertia matrix `M ∈ 𝕜^{n × n}`. -/
  M : Matrix n n 𝕜
  /-- Damping matrix `D ∈ 𝕜^{n × n}`. -/
  D : Matrix n n 𝕜
  /-- Stiffness matrix `K ∈ 𝕜^{n × n}`. -/
  K : Matrix n n 𝕜
  /-- Input matrix `B ∈ 𝕜^{n × p}`. -/
  B : Matrix n p 𝕜
  /-- Position output matrix `C_p ∈ 𝕜^{q × n}`. -/
  Cp : Matrix q n 𝕜
  /-- Velocity output matrix `C_v ∈ 𝕜^{q × n}`. -/
  Cv : Matrix q n 𝕜

namespace SecondOrderSystem

/-- Map all matrices of a `SecondOrderSystem` through a ring homomorphism `f : 𝕜 →+* 𝕜'`. -/
def map {n p q 𝕜 𝕜' : Type*} [NonAssocSemiring 𝕜] [NonAssocSemiring 𝕜'] (f : 𝕜 →+* 𝕜')
    (sys : SecondOrderSystem n p q 𝕜) : SecondOrderSystem n p q 𝕜' where
  M := sys.M.map f
  D := sys.D.map f
  K := sys.K.map f
  B := sys.B.map f
  Cp := sys.Cp.map f
  Cv := sys.Cv.map f

@[simp, grind =]
theorem map_M {n p q 𝕜 𝕜' : Type*} [NonAssocSemiring 𝕜] [NonAssocSemiring 𝕜'] (f : 𝕜 →+* 𝕜')
    (sys : SecondOrderSystem n p q 𝕜) : (sys.map f).M = sys.M.map f := by rfl

@[simp, grind =]
theorem map_D {n p q 𝕜 𝕜' : Type*} [NonAssocSemiring 𝕜] [NonAssocSemiring 𝕜'] (f : 𝕜 →+* 𝕜')
    (sys : SecondOrderSystem n p q 𝕜) : (sys.map f).D = sys.D.map f := by rfl

@[simp, grind =]
theorem map_K {n p q 𝕜 𝕜' : Type*} [NonAssocSemiring 𝕜] [NonAssocSemiring 𝕜'] (f : 𝕜 →+* 𝕜')
    (sys : SecondOrderSystem n p q 𝕜) : (sys.map f).K = sys.K.map f := by rfl

@[simp, grind =]
theorem map_B {n p q 𝕜 𝕜' : Type*} [NonAssocSemiring 𝕜] [NonAssocSemiring 𝕜'] (f : 𝕜 →+* 𝕜')
    (sys : SecondOrderSystem n p q 𝕜) : (sys.map f).B = sys.B.map f := by rfl

@[simp, grind =]
theorem map_Cp {n p q 𝕜 𝕜' : Type*} [NonAssocSemiring 𝕜] [NonAssocSemiring 𝕜'] (f : 𝕜 →+* 𝕜')
    (sys : SecondOrderSystem n p q 𝕜) : (sys.map f).Cp = sys.Cp.map f := by rfl

@[simp, grind =]
theorem map_Cv {n p q 𝕜 𝕜' : Type*} [NonAssocSemiring 𝕜] [NonAssocSemiring 𝕜'] (f : 𝕜 →+* 𝕜')
    (sys : SecondOrderSystem n p q 𝕜) : (sys.map f).Cv = sys.Cv.map f := by rfl

/-- Complexification of a real second-order LTI system via `Complex.ofRealHom`. -/
abbrev toComplex {n p q : Type*} (sys : SecondOrderSystem n p q ℝ) :
    SecondOrderSystem n p q ℂ :=
  sys.map Complex.ofRealHom

end SecondOrderSystem

/-- A matrix triple `(M, D, K)` forms a **regular quadratic pencil** if `det (s^2 M + s D + K)` is
not identically zero on `ℂ` (in particular, true whenever `IsUnit M`). -/
def IsRegularPencil {n : Type*} [Fintype n] [DecidableEq n] (M D K : Matrix n n ℂ) : Prop :=
  ∃ s : ℂ, IsUnit (Matrix.quadPencilEval M D K s)

/-- Definitional unfolding of `IsRegularPencil`. -/
theorem isRegularPencil_def {n : Type*} [Fintype n] [DecidableEq n] (M D K : Matrix n n ℂ) :
    IsRegularPencil M D K = (∃ s : ℂ, IsUnit (Matrix.quadPencilEval M D K s)) := by rfl

/-- Characterization of `IsRegularPencil`. -/
@[simp, grind =]
theorem isRegularPencil_iff {n : Type*} [Fintype n] [DecidableEq n] {M D K : Matrix n n ℂ} :
    IsRegularPencil M D K ↔ ∃ s : ℂ, IsUnit (Matrix.quadPencilEval M D K s) := by rfl

namespace SecondOrderSystem

section CompanionOutputs

/-- Companion output matrix `[C_p, C_v] : Matrix q (n ⊕ n) 𝕜`. -/
def companionC {n p q 𝕜 : Type*} (sys : SecondOrderSystem n p q 𝕜) : Matrix q (n ⊕ n) 𝕜 :=
  Matrix.fromCols sys.Cp sys.Cv

@[simp, grind =]
theorem companionC_def {n p q 𝕜 : Type*} (sys : SecondOrderSystem n p q 𝕜) :
    sys.companionC = Matrix.fromCols sys.Cp sys.Cv := by rfl

end CompanionOutputs

section CompanionAndPoles

variable {n p q 𝕜 : Type*} [Fintype n] [DecidableEq n]

/-- Complex pole set `{s ∈ ℂ | det (s^2 M + s D + K) = 0}` of a complex second-order system. -/
def poleSet (sys : SecondOrderSystem n p q ℂ) : Set ℂ :=
  {s : ℂ | (Matrix.quadPencilEval sys.M sys.D sys.K s).det = 0}

/-- Definitional unfolding of `poleSet`. -/
theorem poleSet_def (sys : SecondOrderSystem n p q ℂ) :
    sys.poleSet = {s : ℂ | (Matrix.quadPencilEval sys.M sys.D sys.K s).det = 0} := by rfl

/-- Membership in `sys.poleSet` holds iff `det (s^2 M + s D + K) = 0`. -/
@[simp, grind =]
theorem mem_poleSet_iff {sys : SecondOrderSystem n p q ℂ} {s : ℂ} :
    s ∈ sys.poleSet ↔ (Matrix.quadPencilEval sys.M sys.D sys.K s).det = 0 := by rfl

/-- A scalar `s : ℂ` avoids `sys.poleSet` iff `Matrix.quadPencilEval sys.M sys.D sys.K s` is a
unit. -/
theorem notMem_poleSet_iff_isUnit {sys : SecondOrderSystem n p q ℂ} {s : ℂ} :
    s ∉ sys.poleSet ↔ IsUnit (Matrix.quadPencilEval sys.M sys.D sys.K s) := by
  rw [mem_poleSet_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-- Companion state matrix `[[0, I], [-M⁻¹ K, -M⁻¹ D]] : Matrix (n ⊕ n) (n ⊕ n) 𝕜` of a
second-order system over a commutative ring `𝕜` (`\eqref{eq:Sylv1o1}`). -/
noncomputable def companionMatrix [CommRing 𝕜] (sys : SecondOrderSystem n p q 𝕜) :
    Matrix (n ⊕ n) (n ⊕ n) 𝕜 :=
  Matrix.fromBlocks 0 1 (-(sys.M⁻¹ * sys.K)) (-(sys.M⁻¹ * sys.D))

/-- Companion input matrix `[[0], [M⁻¹ B]] : Matrix (n ⊕ n) p 𝕜`. -/
noncomputable def companionB [CommRing 𝕜] (sys : SecondOrderSystem n p q 𝕜) :
    Matrix (n ⊕ n) p 𝕜 :=
  Matrix.fromRows 0 (sys.M⁻¹ * sys.B)

@[simp, grind =]
theorem companionMatrix_def [CommRing 𝕜] (sys : SecondOrderSystem n p q 𝕜) :
    sys.companionMatrix = Matrix.fromBlocks 0 1 (-(sys.M⁻¹ * sys.K)) (-(sys.M⁻¹ * sys.D)) := by rfl

@[simp, grind =]
theorem companionB_def [CommRing 𝕜] (sys : SecondOrderSystem n p q 𝕜) :
    sys.companionB = Matrix.fromRows 0 (sys.M⁻¹ * sys.B) := by rfl

private lemma fromBlocks_sub_companionMatrix [CommRing 𝕜] (sys : SecondOrderSystem n p q 𝕜)
    (s : 𝕜) :
    s • (1 : Matrix (n ⊕ n) (n ⊕ n) 𝕜) - sys.companionMatrix =
      Matrix.fromBlocks (s • (1 : Matrix n n 𝕜)) (-1)
        (sys.M⁻¹ * sys.K) (s • (1 : Matrix n n 𝕜) + sys.M⁻¹ * sys.D) := by
  rw [companionMatrix_def, ← Matrix.fromBlocks_one]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]

/-- **Determinant identity for the companion linearization**: whenever `IsUnit sys.M` over a
commutative ring `𝕜`,
`(s • 1 - sys.companionMatrix).det = sys.M⁻¹.det * (Matrix.quadPencilEval sys.M sys.D sys.K s).det`,
proved directly from `Matrix.det_quadPencilLinearize`. -/
theorem det_sub_companionMatrix [CommRing 𝕜] (sys : SecondOrderSystem n p q 𝕜)
    (hM : IsUnit sys.M) (s : 𝕜) :
    (s • (1 : Matrix (n ⊕ n) (n ⊕ n) 𝕜) - sys.companionMatrix).det =
      sys.M⁻¹.det * (Matrix.quadPencilEval sys.M sys.D sys.K s).det := by
  have hMdet : IsUnit sys.M.det := (Matrix.isUnit_iff_isUnit_det _).mp hM
  let e : n ⊕ n ≃ n ⊕ n := Equiv.sumComm n n
  have hre : (s • (1 : Matrix (n ⊕ n) (n ⊕ n) 𝕜) - sys.companionMatrix).reindex e e =
      (Matrix.quadPencilCompanionB sys.M)⁻¹ *
        Matrix.quadPencilLinearize sys.M sys.D sys.K s := by
    rw [fromBlocks_sub_companionMatrix, Matrix.inv_quadPencilCompanionB hM,
      Matrix.quadPencilLinearize_eq_fromBlocks, Matrix.fromBlocks_multiply]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [e, Equiv.sumComm, Matrix.mul_add, Matrix.nonsing_inv_mul _ hMdet, add_comm]
  calc
    (s • (1 : Matrix (n ⊕ n) (n ⊕ n) 𝕜) - sys.companionMatrix).det
        = ((s • (1 : Matrix (n ⊕ n) (n ⊕ n) 𝕜) - sys.companionMatrix).reindex e e).det :=
          (Matrix.det_reindex_self e _).symm
    _ = ((Matrix.quadPencilCompanionB sys.M)⁻¹).det *
          (Matrix.quadPencilLinearize sys.M sys.D sys.K s).det := by
          rw [hre, Matrix.det_mul]
    _ = sys.M⁻¹.det * (Matrix.quadPencilEval sys.M sys.D sys.K s).det := by
          rw [Matrix.inv_quadPencilCompanionB hM, Matrix.det_fromBlocks_zero₂₁,
            Matrix.det_one, mul_one, Matrix.det_quadPencilLinearize]

/-- Under `IsUnit sys.M`, the complex spectrum of `sys.companionMatrix` equals `sys.poleSet`. -/
theorem matrixSpectrum_companionMatrix (sys : SecondOrderSystem n p q ℂ) (hM : IsUnit sys.M) :
    matrixSpectrum sys.companionMatrix = sys.poleSet := by
  ext s
  have hMdet : IsUnit sys.M.det := (Matrix.isUnit_iff_isUnit_det _).mp hM
  have hMinv_ne : sys.M⁻¹.det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero (isUnit_iff_ne_zero.mp hMdet)
  rw [mem_matrixSpectrum_iff, sys.det_sub_companionMatrix hM s, mul_eq_zero]
  exact ⟨fun h ↦ h.resolve_left hMinv_ne, fun h ↦ Or.inr h⟩

/-- A second-order system over `ℂ` is **asymptotically stable** (`IsAsymptoticallyStable`) if
every pole `s ∈ sys.poleSet` lies in the open left half-plane (`s.re < 0`). -/
def IsAsymptoticallyStable (sys : SecondOrderSystem n p q ℂ) : Prop :=
  ∀ s ∈ sys.poleSet, s.re < 0

/-- Definitional unfolding of `IsAsymptoticallyStable`. -/
theorem isAsymptoticallyStable_def (sys : SecondOrderSystem n p q ℂ) :
    sys.IsAsymptoticallyStable = (∀ s ∈ sys.poleSet, s.re < 0) := by rfl

@[simp, grind =]
theorem isAsymptoticallyStable_iff {sys : SecondOrderSystem n p q ℂ} :
    sys.IsAsymptoticallyStable ↔ ∀ s ∈ sys.poleSet, s.re < 0 := by rfl

/-- Under `IsUnit sys.M`, asymptotic stability of a complex second-order system is equivalent to
Hurwitz stability (`Matrix.IsHurwitzPencil 1 sys.companionMatrix`) of its companion matrix. -/
theorem isAsymptoticallyStable_iff_hurwitz (sys : SecondOrderSystem n p q ℂ) (hM : IsUnit sys.M) :
    sys.IsAsymptoticallyStable ↔ Matrix.IsHurwitzPencil 1 sys.companionMatrix := by
  rw [Matrix.isHurwitzPencil_iff, isAsymptoticallyStable_iff]
  refine ⟨fun h ↦ ⟨isUnit_one, fun s hs ↦ ?_⟩, fun ⟨_, h⟩ s hs ↦ ?_⟩
  · have hnot : s ∉ sys.poleSet := fun hmem ↦ (h s hmem).not_ge hs
    rw [← sys.matrixSpectrum_companionMatrix hM] at hnot
    have hu := notMem_matrixSpectrum_iff_isUnit.mp hnot
    simpa [Matrix.smul_one_eq_diagonal] using hu
  · by_contra hle; push Not at hle
    have hu := h s hle
    rw [← sys.matrixSpectrum_companionMatrix hM] at hs
    have hdet0 : (s • (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ) - sys.companionMatrix).det = 0 :=
      mem_matrixSpectrum_iff.mp hs
    have hdetu : IsUnit (s • (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ) - sys.companionMatrix).det := by
      rw [← Matrix.isUnit_iff_isUnit_det]
      simpa [Matrix.smul_one_eq_diagonal] using hu
    exact (isUnit_iff_ne_zero.mp hdetu) hdet0

/-- Under `IsUnit sys.M`, asymptotic stability of `sys.toComplex` for a real second-order system
is equivalent to Hurwitz stability of `sys.toComplex.companionMatrix`. -/
theorem isAsymptoticallyStable_toComplex_iff_hurwitz (sys : SecondOrderSystem n p q ℝ)
    (hM : IsUnit sys.M) :
    sys.toComplex.IsAsymptoticallyStable ↔
      Matrix.IsHurwitzPencil 1 sys.toComplex.companionMatrix := by
  apply isAsymptoticallyStable_iff_hurwitz
  rw [Matrix.isUnit_iff_isUnit_det] at hM ⊢
  have hdet : (sys.toComplex.M).det = Complex.ofReal sys.M.det := by
    change (Complex.ofRealHom.mapMatrix sys.M).det = Complex.ofRealHom sys.M.det
    exact (RingHom.map_det Complex.ofRealHom sys.M).symm
  rw [hdet]
  exact hM.map Complex.ofRealHom

end CompanionAndPoles

section TransferAndMoment

variable {n p q 𝕜 : Type*} [Fintype n] [DecidableEq n]

/-- Transfer function `W(s) = (C_p + s • C_v) * (s^2 M + s D + K)⁻¹ * B` (`\eqref{Omega}`) of a
second-order LTI system over a commutative ring `𝕜`. -/
noncomputable def transferFun [CommRing 𝕜] (sys : SecondOrderSystem n p q 𝕜) (s : 𝕜) :
    Matrix q p 𝕜 :=
  (sys.Cp + s • sys.Cv) * (Matrix.quadPencilEval sys.M sys.D sys.K s)⁻¹ * sys.B

/-- Definitional unfolding of `SecondOrderSystem.transferFun`. -/
theorem transferFun_def [CommRing 𝕜] (sys : SecondOrderSystem n p q 𝕜) (s : 𝕜) :
    sys.transferFun s =
      (sys.Cp + s • sys.Cv) * (Matrix.quadPencilEval sys.M sys.D sys.K s)⁻¹ * sys.B := by
  rfl

/-- Entrywise evaluation of `SecondOrderSystem.transferFun`. -/
@[simp, grind =]
theorem transferFun_apply [CommRing 𝕜] (sys : SecondOrderSystem n p q 𝕜) (s : 𝕜)
    (i : q) (j : p) :
    sys.transferFun s i j =
      ((sys.Cp + s • sys.Cv) * (Matrix.quadPencilEval sys.M sys.D sys.K s)⁻¹ * sys.B) i j := by
  rfl

/-- Exact inverse formula for `s • 1 - sys.companionMatrix` when both `sys.M` and
`Matrix.quadPencilEval sys.M sys.D sys.K s` are invertible. -/
theorem inv_sub_companionMatrix [CommRing 𝕜] (sys : SecondOrderSystem n p q 𝕜)
    (hM : IsUnit sys.M) {s : 𝕜} (hQ : IsUnit (Matrix.quadPencilEval sys.M sys.D sys.K s)) :
    (s • (1 : Matrix (n ⊕ n) (n ⊕ n) 𝕜) - sys.companionMatrix)⁻¹ =
      let Qinv := (Matrix.quadPencilEval sys.M sys.D sys.K s)⁻¹
      Matrix.fromBlocks
        (Qinv * (s • sys.M + sys.D)) (Qinv * sys.M)
        (-(Qinv * sys.K)) (s • (Qinv * sys.M)) := by
  have hMdet := (Matrix.isUnit_iff_isUnit_det _).mp hM
  have hQdet := (Matrix.isUnit_iff_isUnit_det _).mp hQ
  dsimp only
  refine Matrix.inv_eq_right_inv
    (A := s • (1 : Matrix (n ⊕ n) (n ⊕ n) 𝕜) - sys.companionMatrix) ?_
  let Q := Matrix.quadPencilEval sys.M sys.D sys.K s
  have hQ_eq : Q = s ^ 2 • sys.M + s • sys.D + sys.K := Matrix.quadPencilEval_def _ _ _ _
  have hQinv_mul : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul _ hQdet
  have hmul_Qinv : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv _ hQdet
  have hK_eq : sys.K = Q - (s ^ 2 • sys.M + s • sys.D) := by rw [hQ_eq]; abel
  have hsmul : s ^ 2 • sys.M + s • sys.D = s • (s • sys.M + sys.D) := by
    rw [smul_add, smul_smul, sq]
  rw [fromBlocks_sub_companionMatrix, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  congr 1
  · calc
      s • (1 : Matrix n n 𝕜) * (Q⁻¹ * (s • sys.M + sys.D)) + (-1) * -(Q⁻¹ * sys.K)
          = Q⁻¹ * (s ^ 2 • sys.M + s • sys.D + sys.K) := by
            simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.neg_mul, neg_neg, Matrix.mul_add,
              Matrix.mul_smul, sq, smul_smul]
      _ = Q⁻¹ * Q := by rw [hQ_eq]
      _ = 1 := hQinv_mul
  · ext i j
    simp
  · calc
      sys.M⁻¹ * sys.K * (Q⁻¹ * (s • sys.M + sys.D)) +
          (s • (1 : Matrix n n 𝕜) + sys.M⁻¹ * sys.D) * -(Q⁻¹ * sys.K)
          = sys.M⁻¹ * (sys.K * Q⁻¹ * (s • sys.M + sys.D) -
              (s • sys.M + sys.D) * Q⁻¹ * sys.K) := by
            simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_neg,
              Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc sys.M⁻¹ sys.M, Matrix.nonsing_inv_mul _ hMdet, Matrix.one_mul]
            abel
      _ = 0 := by
            have h1 : sys.K * Q⁻¹ * (s • sys.M + sys.D) =
                (s • sys.M + sys.D) - (s ^ 2 • sys.M + s • sys.D) * Q⁻¹ * (s • sys.M + sys.D) := by
              rw [hK_eq, Matrix.sub_mul, Matrix.sub_mul, hmul_Qinv, Matrix.one_mul]
            have h2 : (s • sys.M + sys.D) * Q⁻¹ * sys.K =
                (s • sys.M + sys.D) - (s • sys.M + sys.D) * Q⁻¹ * (s ^ 2 • sys.M + s • sys.D) := by
              rw [hK_eq, Matrix.mul_sub, Matrix.mul_assoc _ Q⁻¹ Q, hQinv_mul, Matrix.mul_one]
            rw [h1, h2, hsmul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc,
              sub_self, Matrix.mul_zero]
  · calc
      sys.M⁻¹ * sys.K * (Q⁻¹ * sys.M) +
          (s • (1 : Matrix n n 𝕜) + sys.M⁻¹ * sys.D) * (s • (Q⁻¹ * sys.M))
          = sys.M⁻¹ * ((s ^ 2 • sys.M + s • sys.D + sys.K) * Q⁻¹ * sys.M) := by
            simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_add,
              Matrix.mul_smul, Matrix.mul_assoc, sq]
            rw [← Matrix.mul_assoc sys.M⁻¹ sys.M, Matrix.nonsing_inv_mul _ hMdet, Matrix.one_mul,
              smul_add, smul_smul]
            abel
      _ = sys.M⁻¹ * (Q * Q⁻¹ * sys.M) := by rw [hQ_eq]
      _ = 1 := by rw [hmul_Qinv, Matrix.one_mul, Matrix.nonsing_inv_mul _ hMdet]

/-- Exact equivalence between `sys.transferFun s` and the companion first-order transfer function
`Matrix.pencilTransfer 1 sys.companionMatrix sys.companionB sys.companionC s` whenever `sys.M` and
`Matrix.quadPencilEval sys.M sys.D sys.K s` are invertible. -/
theorem transferFun_eq_companion_pencilTransfer [CommRing 𝕜]
    (sys : SecondOrderSystem n p q 𝕜) (hM : IsUnit sys.M) {s : 𝕜}
    (hQ : IsUnit (Matrix.quadPencilEval sys.M sys.D sys.K s)) :
    sys.transferFun s =
      Matrix.pencilTransfer 1 sys.companionMatrix sys.companionB sys.companionC s := by
  have hMdet := (Matrix.isUnit_iff_isUnit_det _).mp hM
  rw [Matrix.pencilTransfer_def, sys.inv_sub_companionMatrix hM hQ, companionB_def, companionC_def]
  have hR : Matrix.fromBlocks
      ((Matrix.quadPencilEval sys.M sys.D sys.K s)⁻¹ * (s • sys.M + sys.D))
      ((Matrix.quadPencilEval sys.M sys.D sys.K s)⁻¹ * sys.M)
      (-((Matrix.quadPencilEval sys.M sys.D sys.K s)⁻¹ * sys.K))
      (s • ((Matrix.quadPencilEval sys.M sys.D sys.K s)⁻¹ * sys.M)) *
      Matrix.fromRows (0 : Matrix n p 𝕜) (sys.M⁻¹ * sys.B) =
      Matrix.fromRows ((Matrix.quadPencilEval sys.M sys.D sys.K s)⁻¹ * sys.B)
        (s • ((Matrix.quadPencilEval sys.M sys.D sys.K s)⁻¹ * sys.B)) := by
    rw [Matrix.fromBlocks_mul_fromRows, Matrix.mul_zero, zero_add, Matrix.mul_zero, zero_add]
    congr 1
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc sys.M, Matrix.mul_nonsing_inv _ hMdet,
        Matrix.one_mul]
    · rw [Matrix.smul_mul, Matrix.mul_assoc, ← Matrix.mul_assoc sys.M,
        Matrix.mul_nonsing_inv _ hMdet, Matrix.one_mul]
  rw [Matrix.mul_assoc, hR, Matrix.fromCols_mul_fromRows, transferFun_def]
  rw [Matrix.add_mul, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.smul_mul]
  simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc]

/-- The `k`-th moment of a real SISO second-order system at `s₁ ∈ ℝ`:
`η_k(s₁) = ((-1)^k / k!) * (d^k / ds^k W(s))|_{s = s₁}` (`\label{def:moments}`). -/
noncomputable def moment (sys : SecondOrderSystem n (Fin 1) (Fin 1) ℝ) (k : ℕ) (s₁ : ℝ) : ℝ :=
  ((-1 : ℝ) ^ k / (k.factorial : ℝ)) * iteratedDeriv k (fun s : ℝ ↦ sys.transferFun s 0 0) s₁

/-- The `k`-th moment of a complex second-order SISO system at `s₁ ∈ ℂ`:
`η_k(s₁) = ((-1)^k / k!) * (d^k / ds^k W(s))|_{s = s₁}` (`\label{def:moments}`). -/
noncomputable def complexMoment (sys : SecondOrderSystem n (Fin 1) (Fin 1) ℂ)
    (k : ℕ) (s₁ : ℂ) : ℂ :=
  ((-1 : ℂ) ^ k / (k.factorial : ℂ)) * iteratedDeriv k (fun s : ℂ ↦ sys.transferFun s 0 0) s₁

theorem moment_def (sys : SecondOrderSystem n (Fin 1) (Fin 1) ℝ) (k : ℕ) (s₁ : ℝ) :
    sys.moment k s₁ =
      ((-1 : ℝ) ^ k / (k.factorial : ℝ)) *
        iteratedDeriv k (fun s : ℝ ↦ sys.transferFun s 0 0) s₁ := by rfl

theorem complexMoment_def (sys : SecondOrderSystem n (Fin 1) (Fin 1) ℂ) (k : ℕ) (s₁ : ℂ) :
    sys.complexMoment k s₁ =
      ((-1 : ℂ) ^ k / (k.factorial : ℂ)) *
        iteratedDeriv k (fun s : ℂ ↦ sys.transferFun s 0 0) s₁ := by rfl

@[simp, grind =]
theorem moment_zero (sys : SecondOrderSystem n (Fin 1) (Fin 1) ℝ) (s₁ : ℝ) :
    sys.moment 0 s₁ = sys.transferFun s₁ 0 0 := by
  simp [moment_def]

@[simp, grind =]
theorem complexMoment_zero (sys : SecondOrderSystem n (Fin 1) (Fin 1) ℂ) (s₁ : ℂ) :
    sys.complexMoment 0 s₁ = sys.transferFun s₁ 0 0 := by
  simp [complexMoment_def]

private lemma isOpen_not_mem_poleSet (sys : SecondOrderSystem n p q ℂ) :
    IsOpen {s : ℂ | s ∉ sys.poleSet} := by
  have hcont : Continuous (fun s : ℂ ↦ (Matrix.quadPencilEval sys.M sys.D sys.K s).det) := by
    simp only [Matrix.quadPencilEval_def]; fun_prop
  have heq : {s : ℂ | s ∉ sys.poleSet} =
      (fun s : ℂ ↦ (Matrix.quadPencilEval sys.M sys.D sys.K s).det) ⁻¹' {0}ᶜ := by
    ext s; simp [poleSet_def]
  rw [heq]; exact isOpen_compl_singleton.preimage hcont

private lemma isOpen_isUnit_quadPencil_real (sys : SecondOrderSystem n p q ℝ) :
    IsOpen {s : ℝ | IsUnit (Matrix.quadPencilEval sys.M sys.D sys.K s)} := by
  have hcont : Continuous (fun s : ℝ ↦ (Matrix.quadPencilEval sys.M sys.D sys.K s).det) := by
    simp only [Matrix.quadPencilEval_def]; fun_prop
  have heq : {s : ℝ | IsUnit (Matrix.quadPencilEval sys.M sys.D sys.K s)} =
      (fun s : ℝ ↦ (Matrix.quadPencilEval sys.M sys.D sys.K s).det) ⁻¹' {0}ᶜ := by
    ext s; simp [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  rw [heq]; exact isOpen_compl_singleton.preimage hcont

/-- Equality of real second-order SISO moments with companion first-order moments at any non-pole
`s₁ : ℝ` (when `IsUnit sys.M` and `IsUnit (Matrix.quadPencilEval sys.M sys.D sys.K s₁)`). -/
theorem moment_eq_companion_firstOrderMoment (sys : SecondOrderSystem n (Fin 1) (Fin 1) ℝ)
    (hM : IsUnit sys.M) (k : ℕ)
    {s₁ : ℝ} (hs₁ : IsUnit (Matrix.quadPencilEval sys.M sys.D sys.K s₁)) :
    sys.moment k s₁ =
      firstOrderSISOMoment sys.companionMatrix sys.companionB sys.companionC k s₁ := by
  rw [moment_def, firstOrderSISOMoment_def]
  congr 1
  refine Filter.EventuallyEq.iteratedDeriv_eq (n := k)
    (Filter.eventually_of_mem ((isOpen_isUnit_quadPencil_real sys).mem_nhds hs₁) fun z hz ↦ ?_)
  exact congrFun (congrFun (sys.transferFun_eq_companion_pencilTransfer hM hz) 0) 0

/-- Equality of complex second-order SISO moments with companion first-order moments at any
non-pole `s₁ ∉ sys.poleSet` (when `IsUnit sys.M`). -/
theorem complexMoment_eq_companion_firstOrderMoment
    (sys : SecondOrderSystem n (Fin 1) (Fin 1) ℂ) (hM : IsUnit sys.M) (k : ℕ)
    {s₁ : ℂ} (hs₁ : s₁ ∉ sys.poleSet) :
    sys.complexMoment k s₁ =
      firstOrderComplexSISOMoment sys.companionMatrix sys.companionB sys.companionC k s₁ := by
  rw [complexMoment_def, firstOrderComplexSISOMoment_def]
  congr 1
  refine Filter.EventuallyEq.iteratedDeriv_eq (n := k)
    (Filter.eventually_of_mem ((isOpen_not_mem_poleSet sys).mem_nhds hs₁) fun z hz ↦ ?_)
  exact congrFun (congrFun
    (sys.transferFun_eq_companion_pencilTransfer hM (notMem_poleSet_iff_isUnit.mp hz)) 0) 0

/-- Companion resolvent-power formula for `SecondOrderSystem.moment` at any regular real `s₁`. -/
theorem moment_eq_companion_resolvent_pow (sys : SecondOrderSystem n (Fin 1) (Fin 1) ℝ)
    (hM : IsUnit sys.M) (k : ℕ)
    {s₁ : ℝ} (hs₁ : IsUnit (Matrix.quadPencilEval sys.M sys.D sys.K s₁)) :
    sys.moment k s₁ =
      (sys.companionC *
        ((s₁ • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ) - sys.companionMatrix)⁻¹) ^ (k + 1) *
        sys.companionB) 0 0 := by
  have hAc : IsUnit (s₁ • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ) - sys.companionMatrix) := by
    rw [Matrix.isUnit_iff_isUnit_det, sys.det_sub_companionMatrix hM s₁]
    have hQdet := (Matrix.isUnit_iff_isUnit_det _).mp hs₁
    have hMinv : IsUnit sys.M⁻¹.det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_nonsing_inv_iff.mpr hM)
    exact hMinv.mul hQdet
  rw [sys.moment_eq_companion_firstOrderMoment hM k hs₁,
    firstOrderSISOMoment_eq_resolvent_pow _ _ _ k hAc]

/-- Companion resolvent-power formula for `SecondOrderSystem.complexMoment` at any `s₁ ∉ poleSet`.
-/
theorem complexMoment_eq_companion_resolvent_pow
    (sys : SecondOrderSystem n (Fin 1) (Fin 1) ℂ) (hM : IsUnit sys.M) (k : ℕ)
    {s₁ : ℂ} (hs₁ : s₁ ∉ sys.poleSet) :
    sys.complexMoment k s₁ =
      (sys.companionC *
        ((s₁ • (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ) - sys.companionMatrix)⁻¹) ^ (k + 1) *
        sys.companionB) 0 0 := by
  have hAc : IsUnit (s₁ • (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ) - sys.companionMatrix) := by
    rw [← notMem_matrixSpectrum_iff_isUnit, sys.matrixSpectrum_companionMatrix hM]
    exact hs₁
  rw [sys.complexMoment_eq_companion_firstOrderMoment hM k hs₁,
    firstOrderComplexSISOMoment_eq_resolvent_pow _ _ _ k hAc]

/-- Entrywise smoothness (`ContDiffAt ℂ ⊤`) of `sys.transferFun` away from `sys.poleSet` (when
`IsUnit sys.M`). -/
theorem contDiffAt_transferFun (sys : SecondOrderSystem n p q ℂ) (hM : IsUnit sys.M)
    {s : ℂ} (hs : s ∉ sys.poleSet) (i : q) (j : p) :
    ContDiffAt ℂ ⊤ (fun z : ℂ ↦ sys.transferFun z i j) s := by
  have hAc : IsUnit (s • (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ) - sys.companionMatrix) := by
    rw [← notMem_matrixSpectrum_iff_isUnit, sys.matrixSpectrum_companionMatrix hM]; exact hs
  have hcd : ContDiffAt ℂ ⊤
      (fun z : ℂ ↦
        Matrix.pencilTransfer 1 sys.companionMatrix sys.companionB sys.companionC z i j) s := by
    have hexp : (fun z : ℂ ↦
        Matrix.pencilTransfer 1 sys.companionMatrix sys.companionB sys.companionC z i j) =
        fun z : ℂ ↦ ∑ r : n ⊕ n, ∑ c : n ⊕ n,
          sys.companionC i r *
            ((z • (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ) - sys.companionMatrix)⁻¹ r c *
              sys.companionB c j) := by
      ext z; simp only [Matrix.pencilTransfer_apply, Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
    rw [hexp]
    exact ContDiffAt.sum fun r _ ↦ ContDiffAt.sum fun c _ ↦
      contDiffAt_const.mul
        ((contDiffAt_resolvent_apply sys.companionMatrix hAc r c).mul contDiffAt_const)
  refine hcd.congr_of_eventuallyEq
    (Filter.eventually_of_mem ((isOpen_not_mem_poleSet sys).mem_nhds hs) fun z hz ↦ ?_)
  exact congrFun (congrFun
    (sys.transferFun_eq_companion_pencilTransfer hM (notMem_poleSet_iff_isUnit.mp hz)) i) j

/-- General MIMO `k`-th matrix moment of a complex second-order system at `s₁ ∈ ℂ`:
`η_k(s₁) = ((-1)^k / k!) * (d^k / ds^k W(s))|_{s = s₁} ∈ ℂ^{q × p}` (`\label{def:moments}`). -/
noncomputable def matrixMoment (sys : SecondOrderSystem n p q ℂ) (k : ℕ) (s₁ : ℂ) :
    Matrix q p ℂ :=
  Matrix.of fun i j ↦
    ((-1 : ℂ) ^ k / (k.factorial : ℂ)) * iteratedDeriv k (fun s : ℂ ↦ sys.transferFun s i j) s₁

theorem matrixMoment_def (sys : SecondOrderSystem n p q ℂ) (k : ℕ) (s₁ : ℂ) :
    sys.matrixMoment k s₁ =
      Matrix.of fun i j ↦
        ((-1 : ℂ) ^ k / (k.factorial : ℂ)) *
          iteratedDeriv k (fun s : ℂ ↦ sys.transferFun s i j) s₁ := by rfl

@[simp, grind =]
theorem matrixMoment_apply (sys : SecondOrderSystem n p q ℂ) (k : ℕ) (s₁ : ℂ) (i : q) (j : p) :
    sys.matrixMoment k s₁ i j =
      ((-1 : ℂ) ^ k / (k.factorial : ℂ)) *
        iteratedDeriv k (fun s : ℂ ↦ sys.transferFun s i j) s₁ := by rfl

@[simp, grind =]
theorem matrixMoment_zero (sys : SecondOrderSystem n p q ℂ) (s₁ : ℂ) :
    sys.matrixMoment 0 s₁ = sys.transferFun s₁ := by
  ext i j; simp [matrixMoment_apply]

/-- Compatibility between `matrixMoment` and `complexMoment` for SISO systems (`Fin 1 × Fin 1`). -/
theorem matrixMoment_apply_zero_zero (sys : SecondOrderSystem n (Fin 1) (Fin 1) ℂ) (k : ℕ)
    (s₁ : ℂ) :
    sys.matrixMoment k s₁ 0 0 = sys.complexMoment k s₁ := by rfl

end TransferAndMoment

section RightSylvesterAndFamilyG

variable {n p q ν 𝕜 : Type*} [Fintype n] [Fintype p] [Fintype ν] [DecidableEq ν] [CommRing 𝕜]

/-- Right second-order Sylvester equation `M Π S² + D Π S + K Π = B L` (`\eqref{eq:Sylv1}`). -/
def IsRightSecondOrderSylvester (sys : SecondOrderSystem n p q 𝕜) (S : Matrix ν ν 𝕜)
    (L : Matrix p ν 𝕜) (PiMat : Matrix n ν 𝕜) : Prop :=
  sys.M * PiMat * S ^ 2 + sys.D * PiMat * S + sys.K * PiMat = sys.B * L

theorem isRightSecondOrderSylvester_def (sys : SecondOrderSystem n p q 𝕜) (S : Matrix ν ν 𝕜)
    (L : Matrix p ν 𝕜) (PiMat : Matrix n ν 𝕜) :
    sys.IsRightSecondOrderSylvester S L PiMat =
      (sys.M * PiMat * S ^ 2 + sys.D * PiMat * S + sys.K * PiMat = sys.B * L) := by rfl

@[simp, grind =]
theorem isRightSecondOrderSylvester_iff {sys : SecondOrderSystem n p q 𝕜} {S : Matrix ν ν 𝕜}
    {L : Matrix p ν 𝕜} {PiMat : Matrix n ν 𝕜} :
    sys.IsRightSecondOrderSylvester S L PiMat ↔
      sys.M * PiMat * S ^ 2 + sys.D * PiMat * S + sys.K * PiMat = sys.B * L := by rfl

/-- Parameterized reduced-order second-order model `Σ̂_G` (`\eqref{sys:2orG}`) associated with
generator `(S, L)`, Sylvester solution `PiMat`, and free parameter matrices `(F₂, F₁, G, H₁)`. -/
def reducedFamilyG (sys : SecondOrderSystem n p q 𝕜) (S : Matrix ν ν 𝕜) (L : Matrix p ν 𝕜)
    (PiMat : Matrix n ν 𝕜) (F₂ F₁ : Matrix ν ν 𝕜) (G : Matrix ν p 𝕜) (H₁ : Matrix q ν 𝕜) :
    SecondOrderSystem ν p q 𝕜 where
  M := F₂
  D := F₁
  K := G * L - F₂ * S ^ 2 - F₁ * S
  B := G
  Cp := sys.Cp * PiMat + sys.Cv * PiMat * S - H₁ * S
  Cv := H₁

@[simp, grind =]
theorem reducedFamilyG_M (sys : SecondOrderSystem n p q 𝕜) (S : Matrix ν ν 𝕜) (L : Matrix p ν 𝕜)
    (PiMat : Matrix n ν 𝕜) (F₂ F₁ : Matrix ν ν 𝕜) (G : Matrix ν p 𝕜) (H₁ : Matrix q ν 𝕜) :
    (sys.reducedFamilyG S L PiMat F₂ F₁ G H₁).M = F₂ := by rfl

@[simp, grind =]
theorem reducedFamilyG_D (sys : SecondOrderSystem n p q 𝕜) (S : Matrix ν ν 𝕜) (L : Matrix p ν 𝕜)
    (PiMat : Matrix n ν 𝕜) (F₂ F₁ : Matrix ν ν 𝕜) (G : Matrix ν p 𝕜) (H₁ : Matrix q ν 𝕜) :
    (sys.reducedFamilyG S L PiMat F₂ F₁ G H₁).D = F₁ := by rfl

@[simp, grind =]
theorem reducedFamilyG_K (sys : SecondOrderSystem n p q 𝕜) (S : Matrix ν ν 𝕜) (L : Matrix p ν 𝕜)
    (PiMat : Matrix n ν 𝕜) (F₂ F₁ : Matrix ν ν 𝕜) (G : Matrix ν p 𝕜) (H₁ : Matrix q ν 𝕜) :
    (sys.reducedFamilyG S L PiMat F₂ F₁ G H₁).K = G * L - F₂ * S ^ 2 - F₁ * S := by rfl

@[simp, grind =]
theorem reducedFamilyG_B (sys : SecondOrderSystem n p q 𝕜) (S : Matrix ν ν 𝕜) (L : Matrix p ν 𝕜)
    (PiMat : Matrix n ν 𝕜) (F₂ F₁ : Matrix ν ν 𝕜) (G : Matrix ν p 𝕜) (H₁ : Matrix q ν 𝕜) :
    (sys.reducedFamilyG S L PiMat F₂ F₁ G H₁).B = G := by rfl

@[simp, grind =]
theorem reducedFamilyG_Cp (sys : SecondOrderSystem n p q 𝕜) (S : Matrix ν ν 𝕜) (L : Matrix p ν 𝕜)
    (PiMat : Matrix n ν 𝕜) (F₂ F₁ : Matrix ν ν 𝕜) (G : Matrix ν p 𝕜) (H₁ : Matrix q ν 𝕜) :
    (sys.reducedFamilyG S L PiMat F₂ F₁ G H₁).Cp =
      sys.Cp * PiMat + sys.Cv * PiMat * S - H₁ * S := by rfl

@[simp, grind =]
theorem reducedFamilyG_Cv (sys : SecondOrderSystem n p q 𝕜) (S : Matrix ν ν 𝕜) (L : Matrix p ν 𝕜)
    (PiMat : Matrix n ν 𝕜) (F₂ F₁ : Matrix ν ν 𝕜) (G : Matrix ν p 𝕜) (H₁ : Matrix q ν 𝕜) :
    (sys.reducedFamilyG S L PiMat F₂ F₁ G H₁).Cv = H₁ := by rfl

end RightSylvesterAndFamilyG

section LeftSylvesterAndFamilyH

variable {n p q ν 𝕜 : Type*} [Fintype n] [Fintype q] [Fintype ν] [DecidableEq ν] [CommRing 𝕜]

/-- Left second-order Sylvester equation `Q² Υ M + Q Υ D + Υ K = R C_p + Q R C_v`
(`\eqref{eq:Sylv2}`). -/
def IsLeftSecondOrderSylvester (sys : SecondOrderSystem n p q 𝕜) (Q : Matrix ν ν 𝕜)
    (R : Matrix ν q 𝕜) (UpsMat : Matrix ν n 𝕜) : Prop :=
  Q ^ 2 * UpsMat * sys.M + Q * UpsMat * sys.D + UpsMat * sys.K = R * sys.Cp + Q * R * sys.Cv

theorem isLeftSecondOrderSylvester_def (sys : SecondOrderSystem n p q 𝕜) (Q : Matrix ν ν 𝕜)
    (R : Matrix ν q 𝕜) (UpsMat : Matrix ν n 𝕜) :
    sys.IsLeftSecondOrderSylvester Q R UpsMat =
      (Q ^ 2 * UpsMat * sys.M + Q * UpsMat * sys.D + UpsMat * sys.K =
        R * sys.Cp + Q * R * sys.Cv) := by rfl

@[simp, grind =]
theorem isLeftSecondOrderSylvester_iff {sys : SecondOrderSystem n p q 𝕜} {Q : Matrix ν ν 𝕜}
    {R : Matrix ν q 𝕜} {UpsMat : Matrix ν n 𝕜} :
    sys.IsLeftSecondOrderSylvester Q R UpsMat ↔
      Q ^ 2 * UpsMat * sys.M + Q * UpsMat * sys.D + UpsMat * sys.K =
        R * sys.Cp + Q * R * sys.Cv := by rfl

/-- Parameterized reduced-order second-order model `Σ̂_H` (`\eqref{sys:2orH}`) associated with
generator `(Q, R)`, Sylvester solution `UpsMat`, and free parameter matrices `(F₂, F₁, H₀, H₁)`. -/
def reducedFamilyH (sys : SecondOrderSystem n p q 𝕜) (Q : Matrix ν ν 𝕜) (R : Matrix ν q 𝕜)
    (UpsMat : Matrix ν n 𝕜) (F₂ F₁ : Matrix ν ν 𝕜) (H₀ H₁ : Matrix q ν 𝕜) :
    SecondOrderSystem ν p q 𝕜 where
  M := F₂
  D := F₁
  K := R * H₀ + Q * R * H₁ - Q ^ 2 * F₂ - Q * F₁
  B := UpsMat * sys.B
  Cp := H₀
  Cv := H₁

@[simp, grind =]
theorem reducedFamilyH_M (sys : SecondOrderSystem n p q 𝕜) (Q : Matrix ν ν 𝕜) (R : Matrix ν q 𝕜)
    (UpsMat : Matrix ν n 𝕜) (F₂ F₁ : Matrix ν ν 𝕜) (H₀ H₁ : Matrix q ν 𝕜) :
    (sys.reducedFamilyH Q R UpsMat F₂ F₁ H₀ H₁).M = F₂ := by rfl

@[simp, grind =]
theorem reducedFamilyH_D (sys : SecondOrderSystem n p q 𝕜) (Q : Matrix ν ν 𝕜) (R : Matrix ν q 𝕜)
    (UpsMat : Matrix ν n 𝕜) (F₂ F₁ : Matrix ν ν 𝕜) (H₀ H₁ : Matrix q ν 𝕜) :
    (sys.reducedFamilyH Q R UpsMat F₂ F₁ H₀ H₁).D = F₁ := by rfl

@[simp, grind =]
theorem reducedFamilyH_K (sys : SecondOrderSystem n p q 𝕜) (Q : Matrix ν ν 𝕜) (R : Matrix ν q 𝕜)
    (UpsMat : Matrix ν n 𝕜) (F₂ F₁ : Matrix ν ν 𝕜) (H₀ H₁ : Matrix q ν 𝕜) :
    (sys.reducedFamilyH Q R UpsMat F₂ F₁ H₀ H₁).K =
      R * H₀ + Q * R * H₁ - Q ^ 2 * F₂ - Q * F₁ := by rfl

@[simp, grind =]
theorem reducedFamilyH_B (sys : SecondOrderSystem n p q 𝕜) (Q : Matrix ν ν 𝕜) (R : Matrix ν q 𝕜)
    (UpsMat : Matrix ν n 𝕜) (F₂ F₁ : Matrix ν ν 𝕜) (H₀ H₁ : Matrix q ν 𝕜) :
    (sys.reducedFamilyH Q R UpsMat F₂ F₁ H₀ H₁).B = UpsMat * sys.B := by rfl

@[simp, grind =]
theorem reducedFamilyH_Cp (sys : SecondOrderSystem n p q 𝕜) (Q : Matrix ν ν 𝕜) (R : Matrix ν q 𝕜)
    (UpsMat : Matrix ν n 𝕜) (F₂ F₁ : Matrix ν ν 𝕜) (H₀ H₁ : Matrix q ν 𝕜) :
    (sys.reducedFamilyH Q R UpsMat F₂ F₁ H₀ H₁).Cp = H₀ := by rfl

@[simp, grind =]
theorem reducedFamilyH_Cv (sys : SecondOrderSystem n p q 𝕜) (Q : Matrix ν ν 𝕜) (R : Matrix ν q 𝕜)
    (UpsMat : Matrix ν n 𝕜) (F₂ F₁ : Matrix ν ν 𝕜) (H₀ H₁ : Matrix q ν 𝕜) :
    (sys.reducedFamilyH Q R UpsMat F₂ F₁ H₀ H₁).Cv = H₁ := by rfl

end LeftSylvesterAndFamilyH

end SecondOrderSystem

/-! ### 2. Non-Vacuity Witnesses (`Fin 2`) -/

/-- Non-vacuity witness: there exists a concrete real SISO `SecondOrderSystem (Fin 2) (Fin 1)
(Fin 1) ℝ` with invertible mass matrix, Hurwitz/asymptotically stable complexification, and exact
`0`-moment matching its transfer function at `s = 0`. -/
theorem exists_secondOrderSystem_fin2_witnesses :
    ∃ sys : SecondOrderSystem (Fin 2) (Fin 1) (Fin 1) ℝ,
      IsUnit sys.M ∧
      sys.toComplex.IsAsymptoticallyStable ∧
      IsRegularPencil sys.toComplex.M sys.toComplex.D sys.toComplex.K ∧
      sys.moment 0 0 = sys.transferFun 0 0 0 := by
  let sys : SecondOrderSystem (Fin 2) (Fin 1) (Fin 1) ℝ :=
    { M := 1
      D := Matrix.diagonal ![2, 4]
      K := Matrix.diagonal ![1, 3]
      B := Matrix.of ![![1], ![1]]
      Cp := Matrix.of ![![1, 0]]
      Cv := Matrix.of ![![0, 1]] }
  refine ⟨sys, isUnit_one, ?_, ?_, sys.moment_zero 0⟩
  · intro s hs
    rw [SecondOrderSystem.mem_poleSet_iff] at hs
    have hdiag : Matrix.quadPencilEval sys.toComplex.M sys.toComplex.D sys.toComplex.K s =
        Matrix.diagonal (fun i : Fin 2 ↦
          if i = 0 then s ^ 2 + 2 * s + 1 else s ^ 2 + 4 * s + 3) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [sys, Matrix.quadPencilEval_apply] <;> ring
    rw [hdiag, Matrix.det_diagonal, Fin.prod_univ_two] at hs
    simp only [↓reduceIte, Fin.isValue, Fin.one_eq_zero_iff, mul_eq_zero] at hs
    rcases hs with h0 | h1
    · have hfac : s ^ 2 + 2 * s + 1 = (s + 1) ^ 2 := by ring
      rw [hfac, sq_eq_zero_iff] at h0
      have hs_eq : s = -1 := eq_neg_of_add_eq_zero_left h0
      rw [hs_eq]; norm_num
    · have h1' : s ^ 2 + 4 * s + 3 = 0 := by simpa using h1
      have hfac : s ^ 2 + 4 * s + 3 = (s + 1) * (s + 3) := by ring
      rw [hfac, mul_eq_zero] at h1'
      rcases h1' with ha | hb
      · have hs_eq : s = -1 := eq_neg_of_add_eq_zero_left ha
        rw [hs_eq]; norm_num
      · have hs_eq : s = -3 := eq_neg_of_add_eq_zero_left hb
        rw [hs_eq]; norm_num
  · refine ⟨0, ?_⟩
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    have hdet :
        (Matrix.quadPencilEval sys.toComplex.M sys.toComplex.D sys.toComplex.K 0).det = 3 := by
      have h0 : Matrix.quadPencilEval sys.toComplex.M sys.toComplex.D sys.toComplex.K 0 =
          Matrix.diagonal ![1, 3] := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [sys, Matrix.quadPencilEval_apply]
      rw [h0, Matrix.det_diagonal, Fin.prod_univ_two]
      norm_num
    rw [hdet]; norm_num

end Papers.arxiv_2305_01254
