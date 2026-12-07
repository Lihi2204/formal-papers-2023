module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achim Ilchmann, Jonas Kirchhoff, Manuel
   Schaller, "Port-Hamiltonian descriptor systems are relative generically controllable and
   stabilizable", arXiv:2302.05156, https://arxiv.org/abs/2302.05156v2, DOI:
   https://doi.org/10.1007/s00498-024-00392-7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convolution.WeightedMollification
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.FieldTheory.RatFunc.Basic

/-!
# Port-Hamiltonian Descriptor System Classes, Pencils, and Solution Behaviours

This module defines the canonical scalar embedding `[RCLike 𝕜] →ₐ[ℝ] ℂ`, block matrices and
pencils, port-Hamiltonian descriptor system reference sets `Σ_{ℓ,n,m}^{sdH}`, `Σ_{ℓ,n,m}^{dH}`,
and `Σ_{ℓ,n,m}^H`, and the locally integrable solution behaviour `𝔅_{[E, A, B]}` studied in
`arXiv:2302.05156v2` (Ilchmann, Kirchhoff, and Schaller, *Port-Hamiltonian descriptor systems are
relative generically controllable and stabilizable*).

## Main declarations

* `Papers.arxiv_2302_05156.rclikeToComplex`: canonical real-algebra embedding `𝕜 →ₐ[ℝ] ℂ`.
* `Papers.arxiv_2302_05156.blockCols2`, `blockCols3`, `daePencilComplex`, `daePencilPoly`,
  `daePencilRatFunc`, `IsKernelBasisMatrix`: block matrices and pencils for Hautus-type criteria.
* `Papers.arxiv_2302_05156.sigmaSDH`, `sigmaDH`, `sigmaH`: semi-dissipative, dissipative, and
  conservative port-Hamiltonian descriptor system reference sets.
* `Papers.arxiv_2302_05156.daeBehavior`: locally integrable solution behaviour `𝔅_{[E, A, B]}`.

## Source correspondence

* Nomenclature & Section 1 (`eq:pH_DAE`, `eq:the_DAE`)
* Subsection 2.1 (`eq:Sigma-sdH`, `eq:Sigma-dH`, `eq:Sigma-H`)
* Subsection 2.2 (`Def-Prop:Contr`, behaviour `𝔅_{[E, A, B]}`)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_05156

open Matrix MeasureTheory Filter Topology Polynomial
open scoped ComplexOrder ENNReal

/-! ### Canonical Scalar Embedding `[RCLike 𝕜] →ₐ[ℝ] ℂ` -/

/-- Canonical real-algebra homomorphism embedding `[RCLike 𝕜]` into `ℂ` via real and imaginary
parts. Equal to `Complex.ofReal` for `𝕜 = ℝ` and `AlgHom.id ℝ ℂ` for `𝕜 = ℂ`. -/
noncomputable def rclikeToComplex (𝕜 : Type*) [RCLike 𝕜] : 𝕜 →ₐ[ℝ] ℂ where
  toFun z := ⟨RCLike.re z, RCLike.im z⟩
  map_one' := by apply Complex.ext <;> simp
  map_mul' z w := by apply Complex.ext <;> simp
  map_zero' := by apply Complex.ext <;> simp
  map_add' z w := by apply Complex.ext <;> simp
  commutes' r := by apply Complex.ext <;> simp

theorem rclikeToComplex_def (𝕜 : Type*) [RCLike 𝕜] (z : 𝕜) :
    rclikeToComplex 𝕜 z = ⟨RCLike.re z, RCLike.im z⟩ := by
  rfl

@[simp]
lemma rclikeToComplex_re {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) :
    (rclikeToComplex 𝕜 z).re = RCLike.re z := by
  rfl

@[simp]
lemma rclikeToComplex_im {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) :
    (rclikeToComplex 𝕜 z).im = RCLike.im z := by
  rfl

@[simp]
lemma rclikeToComplex_conj {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) :
    rclikeToComplex 𝕜 (starRingEnd 𝕜 z) = starRingEnd ℂ (rclikeToComplex 𝕜 z) := by
  apply Complex.ext <;> simp [rclikeToComplex]

lemma rclikeToComplex_star {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) :
    rclikeToComplex 𝕜 (star z) = star (rclikeToComplex 𝕜 z) := by
  simp

lemma rclikeToComplex_injective (𝕜 : Type*) [RCLike 𝕜] :
    Function.Injective (rclikeToComplex 𝕜) := by
  intro z w h
  exact RCLike.ext (congrArg Complex.re h) (congrArg Complex.im h)

lemma rclikeToComplex_eq_zero {𝕜 : Type*} [RCLike 𝕜] {z : 𝕜} :
    rclikeToComplex 𝕜 z = 0 ↔ z = 0 :=
  map_eq_zero_iff (rclikeToComplex 𝕜) (rclikeToComplex_injective 𝕜)

@[simp]
lemma norm_rclikeToComplex {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) :
    ‖rclikeToComplex 𝕜 z‖ = ‖z‖ := by
  have hsq : ‖rclikeToComplex 𝕜 z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, rclikeToComplex_re, rclikeToComplex_im,
      RCLike.norm_sq_eq_def]
  exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp hsq

@[simp]
lemma rclikeToComplex_complex (z : ℂ) : rclikeToComplex ℂ z = z := by
  apply Complex.ext <;> simp

@[simp]
lemma rclikeToComplex_real (r : ℝ) : rclikeToComplex ℝ r = (r : ℂ) := by
  apply Complex.ext <;> simp

/-! ### Block Matrix & Pencil Constructions -/

/-- Horizontal concatenation `[M₁, M₂]` of an `ℓ × n₁` matrix and an `ℓ × n₂` matrix, indexed on
columns by `Fin (n₁ + n₂)` via `finSumFinEquiv`. -/
def blockCols2 {R : Type*} {ℓ n₁ n₂ : ℕ}
    (M₁ : Matrix (Fin ℓ) (Fin n₁) R) (M₂ : Matrix (Fin ℓ) (Fin n₂) R) :
    Matrix (Fin ℓ) (Fin (n₁ + n₂)) R :=
  (Matrix.fromCols M₁ M₂).submatrix id finSumFinEquiv.symm

theorem blockCols2_def {R : Type*} {ℓ n₁ n₂ : ℕ}
    (M₁ : Matrix (Fin ℓ) (Fin n₁) R) (M₂ : Matrix (Fin ℓ) (Fin n₂) R) :
    blockCols2 M₁ M₂ = (Matrix.fromCols M₁ M₂).submatrix id finSumFinEquiv.symm := by
  rfl

@[simp]
lemma blockCols2_apply_castAdd {R : Type*} {ℓ n₁ n₂ : ℕ}
    (M₁ : Matrix (Fin ℓ) (Fin n₁) R) (M₂ : Matrix (Fin ℓ) (Fin n₂) R)
    (i : Fin ℓ) (j : Fin n₁) :
    blockCols2 M₁ M₂ i (Fin.castAdd n₂ j) = M₁ i j := by
  change (Matrix.fromCols M₁ M₂).submatrix id finSumFinEquiv.symm i
    (finSumFinEquiv (Sum.inl j)) = M₁ i j
  simp

@[simp]
lemma blockCols2_apply_natAdd {R : Type*} {ℓ n₁ n₂ : ℕ}
    (M₁ : Matrix (Fin ℓ) (Fin n₁) R) (M₂ : Matrix (Fin ℓ) (Fin n₂) R)
    (i : Fin ℓ) (j : Fin n₂) :
    blockCols2 M₁ M₂ i (Fin.natAdd n₁ j) = M₂ i j := by
  change (Matrix.fromCols M₁ M₂).submatrix id finSumFinEquiv.symm i
    (finSumFinEquiv (Sum.inr j)) = M₂ i j
  simp

@[simp]
lemma blockCols2_map {R S : Type*} {ℓ n₁ n₂ : ℕ} (f : R → S)
    (M₁ : Matrix (Fin ℓ) (Fin n₁) R) (M₂ : Matrix (Fin ℓ) (Fin n₂) R) :
    (blockCols2 M₁ M₂).map f = blockCols2 (M₁.map f) (M₂.map f) := by
  ext i j
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective j
  cases s <;> simp [blockCols2]

@[simp]
lemma mul_blockCols2 {R : Type*} [Semiring R] {ℓ' ℓ n₁ n₂ : ℕ}
    (P : Matrix (Fin ℓ') (Fin ℓ) R)
    (M₁ : Matrix (Fin ℓ) (Fin n₁) R) (M₂ : Matrix (Fin ℓ) (Fin n₂) R) :
    P * blockCols2 M₁ M₂ = blockCols2 (P * M₁) (P * M₂) := by
  ext i j
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective j
  cases s <;> simp [blockCols2, Matrix.mul_apply]

/-- Horizontal concatenation `[M₁, M₂, M₃]` of three matrices with `ℓ` rows. -/
def blockCols3 {R : Type*} {ℓ n₁ n₂ n₃ : ℕ}
    (M₁ : Matrix (Fin ℓ) (Fin n₁) R) (M₂ : Matrix (Fin ℓ) (Fin n₂) R)
    (M₃ : Matrix (Fin ℓ) (Fin n₃) R) :
    Matrix (Fin ℓ) (Fin (n₁ + n₂ + n₃)) R :=
  blockCols2 (blockCols2 M₁ M₂) M₃

theorem blockCols3_def {R : Type*} {ℓ n₁ n₂ n₃ : ℕ}
    (M₁ : Matrix (Fin ℓ) (Fin n₁) R) (M₂ : Matrix (Fin ℓ) (Fin n₂) R)
    (M₃ : Matrix (Fin ℓ) (Fin n₃) R) :
    blockCols3 M₁ M₂ M₃ = blockCols2 (blockCols2 M₁ M₂) M₃ := by
  rfl

@[simp]
lemma mul_blockCols3 {R : Type*} [Semiring R] {ℓ' ℓ n₁ n₂ n₃ : ℕ}
    (P : Matrix (Fin ℓ') (Fin ℓ) R)
    (M₁ : Matrix (Fin ℓ) (Fin n₁) R) (M₂ : Matrix (Fin ℓ) (Fin n₂) R)
    (M₃ : Matrix (Fin ℓ) (Fin n₃) R) :
    P * blockCols3 M₁ M₂ M₃ = blockCols3 (P * M₁) (P * M₂) (P * M₃) := by
  simp [blockCols3]

/-- Complex Hautus pencil matrix `[z E - A, B] ∈ ℂ^{ℓ × (n + m)}` evaluated at `z ∈ ℂ`. -/
noncomputable def daePencilComplex {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    (E A : Matrix (Fin ℓ) (Fin n) 𝕜) (B : Matrix (Fin ℓ) (Fin m) 𝕜) (z : ℂ) :
    Matrix (Fin ℓ) (Fin (n + m)) ℂ :=
  blockCols2 (z • E.map (rclikeToComplex 𝕜) - A.map (rclikeToComplex 𝕜))
    (B.map (rclikeToComplex 𝕜))

theorem daePencilComplex_def {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    (E A : Matrix (Fin ℓ) (Fin n) 𝕜) (B : Matrix (Fin ℓ) (Fin m) 𝕜) (z : ℂ) :
    daePencilComplex E A B z =
      blockCols2 (z • E.map (rclikeToComplex 𝕜) - A.map (rclikeToComplex 𝕜))
        (B.map (rclikeToComplex 𝕜)) := by
  rfl

/-- Polynomial pencil matrix `[X E - A, B] ∈ 𝕜[X]^{ℓ × (n + m)}`. -/
noncomputable def daePencilPoly {𝕜 : Type*} [CommRing 𝕜] {ℓ n m : ℕ}
    (E A : Matrix (Fin ℓ) (Fin n) 𝕜) (B : Matrix (Fin ℓ) (Fin m) 𝕜) :
    Matrix (Fin ℓ) (Fin (n + m)) 𝕜[X] :=
  blockCols2 ((Polynomial.X : 𝕜[X]) • E.map Polynomial.C - A.map Polynomial.C)
    (B.map Polynomial.C)

theorem daePencilPoly_def {𝕜 : Type*} [CommRing 𝕜] {ℓ n m : ℕ}
    (E A : Matrix (Fin ℓ) (Fin n) 𝕜) (B : Matrix (Fin ℓ) (Fin m) 𝕜) :
    daePencilPoly E A B =
      blockCols2 ((Polynomial.X : 𝕜[X]) • E.map Polynomial.C - A.map Polynomial.C)
        (B.map Polynomial.C) := by
  rfl

/-- Rational-function pencil matrix `[X E - A, B] ∈ 𝕜(X)^{ℓ × (n + m)}`. -/
noncomputable def daePencilRatFunc {𝕜 : Type*} [Field 𝕜] {ℓ n m : ℕ}
    (E A : Matrix (Fin ℓ) (Fin n) 𝕜) (B : Matrix (Fin ℓ) (Fin m) 𝕜) :
    Matrix (Fin ℓ) (Fin (n + m)) (RatFunc 𝕜) :=
  (daePencilPoly E A B).map (algebraMap 𝕜[X] (RatFunc 𝕜))

theorem daePencilRatFunc_def {𝕜 : Type*} [Field 𝕜] {ℓ n m : ℕ}
    (E A : Matrix (Fin ℓ) (Fin n) 𝕜) (B : Matrix (Fin ℓ) (Fin m) 𝕜) :
    daePencilRatFunc E A B = (daePencilPoly E A B).map (algebraMap 𝕜[X] (RatFunc 𝕜)) := by
  rfl

/-- Predicate that `Z ∈ 𝕜^{n × (n - rk E)}` has column space equal to `ker E`. -/
def IsKernelBasisMatrix {𝕜 : Type*} [Field 𝕜] {ℓ n : ℕ}
    (E : Matrix (Fin ℓ) (Fin n) 𝕜) (Z : Matrix (Fin n) (Fin (n - E.rank)) 𝕜) : Prop :=
  LinearMap.range Z.mulVecLin = LinearMap.ker E.mulVecLin

theorem isKernelBasisMatrix_def {𝕜 : Type*} [Field 𝕜] {ℓ n : ℕ}
    (E : Matrix (Fin ℓ) (Fin n) 𝕜) (Z : Matrix (Fin n) (Fin (n - E.rank)) 𝕜) :
    IsKernelBasisMatrix E Z = (LinearMap.range Z.mulVecLin = LinearMap.ker E.mulVecLin) := by
  rfl

@[simp]
lemma isKernelBasisMatrix_iff {𝕜 : Type*} [Field 𝕜] {ℓ n : ℕ}
    (E : Matrix (Fin ℓ) (Fin n) 𝕜) (Z : Matrix (Fin n) (Fin (n - E.rank)) 𝕜) :
    IsKernelBasisMatrix E Z ↔ LinearMap.range Z.mulVecLin = LinearMap.ker E.mulVecLin := by
  rfl

/-- Closed complex right half-plane `ℂ̄₊ = {λ ∈ ℂ | 0 ≤ Re λ}`. -/
def closedRightHalfPlane : Set ℂ :=
  { z : ℂ | 0 ≤ z.re }

theorem closedRightHalfPlane_def : closedRightHalfPlane = { z : ℂ | 0 ≤ z.re } := by
  rfl

@[simp]
lemma mem_closedRightHalfPlane_iff {z : ℂ} : z ∈ closedRightHalfPlane ↔ 0 ≤ z.re := by
  rfl

/-- Open complex right half-plane `int ℂ̄₊ = {λ ∈ ℂ | 0 < Re λ}`. -/
def openRightHalfPlane : Set ℂ :=
  { z : ℂ | 0 < z.re }

theorem openRightHalfPlane_def : openRightHalfPlane = { z : ℂ | 0 < z.re } := by
  rfl

@[simp]
lemma mem_openRightHalfPlane_iff {z : ℂ} : z ∈ openRightHalfPlane ↔ 0 < z.re := by
  rfl

/-! ### Port-Hamiltonian Descriptor System Classes (Subsection 2.1) -/

/-- Unconstrained linear differential-algebraic system space
`Σ_{ℓ,n,m} = 𝕜^{ℓ × n} × 𝕜^{ℓ × n} × 𝕜^{ℓ × m}` of triples `(E, A, B)`. -/
abbrev DAETuple (𝕜 : Type*) (ℓ n m : ℕ) : Type _ :=
  Matrix (Fin ℓ) (Fin n) 𝕜 × Matrix (Fin ℓ) (Fin n) 𝕜 × Matrix (Fin ℓ) (Fin m) 𝕜

/-- Ambient quadruple space `𝕜^{ℓ × n} × 𝕜^{ℓ × ℓ} × 𝕜^{ℓ × n} × 𝕜^{ℓ × m}` of `(E, J, Q, B)` for
conservative port-Hamiltonian descriptor systems. -/
abbrev ConservativePHTuple (𝕜 : Type*) (ℓ n m : ℕ) : Type _ :=
  Matrix (Fin ℓ) (Fin n) 𝕜 × Matrix (Fin ℓ) (Fin ℓ) 𝕜 ×
    Matrix (Fin ℓ) (Fin n) 𝕜 × Matrix (Fin ℓ) (Fin m) 𝕜

/-- Ambient quintuple space `𝕜^{ℓ × n} × 𝕜^{ℓ × ℓ} × 𝕜^{ℓ × ℓ} × 𝕜^{ℓ × n} × 𝕜^{ℓ × m}` of
`(E, J, R, Q, B)` for (semi-)dissipative port-Hamiltonian descriptor systems. -/
abbrev DissipativePHTuple (𝕜 : Type*) (ℓ n m : ℕ) : Type _ :=
  Matrix (Fin ℓ) (Fin n) 𝕜 × Matrix (Fin ℓ) (Fin ℓ) 𝕜 × Matrix (Fin ℓ) (Fin ℓ) 𝕜 ×
    Matrix (Fin ℓ) (Fin n) 𝕜 × Matrix (Fin ℓ) (Fin m) 𝕜

/-- Semi-dissipative port-Hamiltonian descriptor system reference set `Σ_{ℓ,n,m}^{sdH}`:
quintuples `(E, J, R, Q, B)` satisfying `J = -Jᴴ`, `R = Rᴴ ≥ 0`, and `Eᴴ Q = Qᴴ E ≥ 0`. -/
def sigmaSDH (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) : Set (DissipativePHTuple 𝕜 ℓ n m) :=
  { S | S.2.1 = -S.2.1ᴴ ∧ S.2.2.1 = S.2.2.1ᴴ ∧ S.2.2.1.PosSemidef ∧
      S.1ᴴ * S.2.2.2.1 = S.2.2.2.1ᴴ * S.1 ∧ (S.1ᴴ * S.2.2.2.1).PosSemidef }

theorem sigmaSDH_def (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) :
    sigmaSDH 𝕜 ℓ n m =
      { S | S.2.1 = -S.2.1ᴴ ∧ S.2.2.1 = S.2.2.1ᴴ ∧ S.2.2.1.PosSemidef ∧
          S.1ᴴ * S.2.2.2.1 = S.2.2.2.1ᴴ * S.1 ∧ (S.1ᴴ * S.2.2.2.1).PosSemidef } := by
  rfl

@[simp]
lemma mem_sigmaSDH_iff {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    {E : Matrix (Fin ℓ) (Fin n) 𝕜} {J R : Matrix (Fin ℓ) (Fin ℓ) 𝕜}
    {Q : Matrix (Fin ℓ) (Fin n) 𝕜} {B : Matrix (Fin ℓ) (Fin m) 𝕜} :
    (E, J, R, Q, B) ∈ sigmaSDH 𝕜 ℓ n m ↔
      J = -Jᴴ ∧ R.PosSemidef ∧ (Eᴴ * Q).PosSemidef := by
  refine ⟨fun ⟨hJ, _, hR, _, hEQ⟩ ↦ ⟨hJ, hR, hEQ⟩, fun ⟨hJ, hR, hEQ⟩ ↦ ?_⟩
  refine ⟨hJ, hR.isHermitian.symm, hR, ?_, hEQ⟩
  have h := hEQ.isHermitian
  simpa [Matrix.IsHermitian] using h.symm

/-- Strictly dissipative port-Hamiltonian descriptor system reference set `Σ_{ℓ,n,m}^{dH}`:
quintuples `(E, J, R, Q, B)` satisfying `J = -Jᴴ`, `R = Rᴴ > 0`, and `Eᴴ Q = Qᴴ E ≥ 0`. -/
def sigmaDH (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) : Set (DissipativePHTuple 𝕜 ℓ n m) :=
  { S | S.2.1 = -S.2.1ᴴ ∧ S.2.2.1 = S.2.2.1ᴴ ∧ S.2.2.1.PosDef ∧
      S.1ᴴ * S.2.2.2.1 = S.2.2.2.1ᴴ * S.1 ∧ (S.1ᴴ * S.2.2.2.1).PosSemidef }

theorem sigmaDH_def (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) :
    sigmaDH 𝕜 ℓ n m =
      { S | S.2.1 = -S.2.1ᴴ ∧ S.2.2.1 = S.2.2.1ᴴ ∧ S.2.2.1.PosDef ∧
          S.1ᴴ * S.2.2.2.1 = S.2.2.2.1ᴴ * S.1 ∧ (S.1ᴴ * S.2.2.2.1).PosSemidef } := by
  rfl

@[simp]
lemma mem_sigmaDH_iff {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    {E : Matrix (Fin ℓ) (Fin n) 𝕜} {J R : Matrix (Fin ℓ) (Fin ℓ) 𝕜}
    {Q : Matrix (Fin ℓ) (Fin n) 𝕜} {B : Matrix (Fin ℓ) (Fin m) 𝕜} :
    (E, J, R, Q, B) ∈ sigmaDH 𝕜 ℓ n m ↔
      J = -Jᴴ ∧ R.PosDef ∧ (Eᴴ * Q).PosSemidef := by
  refine ⟨fun ⟨hJ, _, hR, _, hEQ⟩ ↦ ⟨hJ, hR, hEQ⟩, fun ⟨hJ, hR, hEQ⟩ ↦ ?_⟩
  refine ⟨hJ, hR.isHermitian.symm, hR, ?_, hEQ⟩
  have h := hEQ.isHermitian
  simpa [Matrix.IsHermitian] using h.symm

/-- Conservative port-Hamiltonian descriptor system reference set `Σ_{ℓ,n,m}^H`:
quadruples `(E, J, Q, B)` satisfying `J = -Jᴴ` and `Eᴴ Q = Qᴴ E ≥ 0`. -/
def sigmaH (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) : Set (ConservativePHTuple 𝕜 ℓ n m) :=
  { S | S.2.1 = -S.2.1ᴴ ∧ S.1ᴴ * S.2.2.1 = S.2.2.1ᴴ * S.1 ∧ (S.1ᴴ * S.2.2.1).PosSemidef }

theorem sigmaH_def (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) :
    sigmaH 𝕜 ℓ n m =
      { S | S.2.1 = -S.2.1ᴴ ∧ S.1ᴴ * S.2.2.1 = S.2.2.1ᴴ * S.1 ∧
          (S.1ᴴ * S.2.2.1).PosSemidef } := by
  rfl

@[simp]
lemma mem_sigmaH_iff {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    {E : Matrix (Fin ℓ) (Fin n) 𝕜} {J : Matrix (Fin ℓ) (Fin ℓ) 𝕜}
    {Q : Matrix (Fin ℓ) (Fin n) 𝕜} {B : Matrix (Fin ℓ) (Fin m) 𝕜} :
    (E, J, Q, B) ∈ sigmaH 𝕜 ℓ n m ↔ J = -Jᴴ ∧ (Eᴴ * Q).PosSemidef := by
  refine ⟨fun ⟨hJ, _, hEQ⟩ ↦ ⟨hJ, hEQ⟩, fun ⟨hJ, hEQ⟩ ↦ ⟨hJ, ?_, hEQ⟩⟩
  have h := hEQ.isHermitian
  simpa [Matrix.IsHermitian] using h.symm

/-- Associated linear DAE triple `(E, J Q, B)` of a conservative port-Hamiltonian tuple
`(E, J, Q, B)`. -/
def conservativeToDAE {𝕜 : Type*} [Semiring 𝕜] {ℓ n m : ℕ}
    (S : ConservativePHTuple 𝕜 ℓ n m) : DAETuple 𝕜 ℓ n m :=
  (S.1, S.2.1 * S.2.2.1, S.2.2.2)

theorem conservativeToDAE_def {𝕜 : Type*} [Semiring 𝕜] {ℓ n m : ℕ}
    (S : ConservativePHTuple 𝕜 ℓ n m) :
    conservativeToDAE S = (S.1, S.2.1 * S.2.2.1, S.2.2.2) := by
  rfl

@[simp]
lemma conservativeToDAE_mk {𝕜 : Type*} [Semiring 𝕜] {ℓ n m : ℕ}
    (E : Matrix (Fin ℓ) (Fin n) 𝕜) (J : Matrix (Fin ℓ) (Fin ℓ) 𝕜)
    (Q : Matrix (Fin ℓ) (Fin n) 𝕜) (B : Matrix (Fin ℓ) (Fin m) 𝕜) :
    conservativeToDAE (E, J, Q, B) = (E, J * Q, B) := by
  rfl

/-- Associated linear DAE triple `(E, (J - R) Q, B)` of a (semi-)dissipative port-Hamiltonian
tuple `(E, J, R, Q, B)`. -/
def dissipativeToDAE {𝕜 : Type*} [Ring 𝕜] {ℓ n m : ℕ}
    (S : DissipativePHTuple 𝕜 ℓ n m) : DAETuple 𝕜 ℓ n m :=
  (S.1, (S.2.1 - S.2.2.1) * S.2.2.2.1, S.2.2.2.2)

theorem dissipativeToDAE_def {𝕜 : Type*} [Ring 𝕜] {ℓ n m : ℕ}
    (S : DissipativePHTuple 𝕜 ℓ n m) :
    dissipativeToDAE S = (S.1, (S.2.1 - S.2.2.1) * S.2.2.2.1, S.2.2.2.2) := by
  rfl

@[simp]
lemma dissipativeToDAE_mk {𝕜 : Type*} [Ring 𝕜] {ℓ n m : ℕ}
    (E : Matrix (Fin ℓ) (Fin n) 𝕜) (J R : Matrix (Fin ℓ) (Fin ℓ) 𝕜)
    (Q : Matrix (Fin ℓ) (Fin n) 𝕜) (B : Matrix (Fin ℓ) (Fin m) 𝕜) :
    dissipativeToDAE (E, J, R, Q, B) = (E, (J - R) * Q, B) := by
  rfl

/-! ### Solution Behaviour of Linear DAEs (Subsection 2.2) -/

/-- Behaviour `𝔅_{[E, A, B]}` of the linear DAE `(d/dt)(E x) = A x + B u`: locally integrable
state-input pairs `(x, u) ∈ L¹_loc(ℝ, 𝕜ⁿ) × L¹_loc(ℝ, 𝕜ᵐ)` such that `E x` is locally absolutely
continuous on `ℝ` and `(d/dt)(E x)(t) = A x(t) + B u(t)` for Lebesgue-almost every `t ∈ ℝ`. -/
def daeBehavior {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    (E A : Matrix (Fin ℓ) (Fin n) 𝕜) (B : Matrix (Fin ℓ) (Fin m) 𝕜) :
    Set ((ℝ → Fin n → 𝕜) × (ℝ → Fin m → 𝕜)) :=
  { xu | LocallyIntegrable xu.1 volume ∧ LocallyIntegrable xu.2 volume ∧
      LocallyAbsolutelyContinuousOn (fun t ↦ E *ᵥ xu.1 t) Set.univ ∧
      ∀ᵐ t ∂volume, HasDerivAt (fun s ↦ E *ᵥ xu.1 s) (A *ᵥ xu.1 t + B *ᵥ xu.2 t) t }

theorem daeBehavior_def {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    (E A : Matrix (Fin ℓ) (Fin n) 𝕜) (B : Matrix (Fin ℓ) (Fin m) 𝕜) :
    daeBehavior E A B =
      { xu | LocallyIntegrable xu.1 volume ∧ LocallyIntegrable xu.2 volume ∧
          LocallyAbsolutelyContinuousOn (fun t ↦ E *ᵥ xu.1 t) Set.univ ∧
          ∀ᵐ t ∂volume, HasDerivAt (fun s ↦ E *ᵥ xu.1 s) (A *ᵥ xu.1 t + B *ᵥ xu.2 t) t } := by
  rfl

@[simp]
lemma mem_daeBehavior_iff {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    {E A : Matrix (Fin ℓ) (Fin n) 𝕜} {B : Matrix (Fin ℓ) (Fin m) 𝕜}
    {x : ℝ → Fin n → 𝕜} {u : ℝ → Fin m → 𝕜} :
    (x, u) ∈ daeBehavior E A B ↔
      LocallyIntegrable x volume ∧ LocallyIntegrable u volume ∧
        LocallyAbsolutelyContinuousOn (fun t ↦ E *ᵥ x t) Set.univ ∧
        ∀ᵐ t ∂volume, HasDerivAt (fun s ↦ E *ᵥ x s) (A *ᵥ x t + B *ᵥ u t) t := by
  rfl

end Papers.arxiv_2302_05156
