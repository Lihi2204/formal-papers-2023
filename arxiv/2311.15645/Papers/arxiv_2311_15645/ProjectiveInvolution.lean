module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zoltán Szilasi, "Hagge configurations and a
   projective generalization of inversion", arXiv:2311.15645 (v1),
   https://arxiv.org/abs/2311.15645. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.ProjectiveConic
public import PaperLib.LinearAlgebra.Projectivization.CrossRatio

/-!
# Projective Involutions, Desargues' Involution Theorem (A), and Frégier's Conic Theorem (B)

This module formalizes the foundational projective-geometric facts from Section 1 and Section 2 of
Zoltán Szilasi, *"Hagge configurations and a projective generalization of inversion"*
(`arXiv:2311.15645v1`), over any commutative field `K` satisfying Fano's axiom `(2 : K) ≠ 0`
(i.e. in any Pappian projective plane satisfying Fano's axiom):

1. **Cross-ratio characterization of involutions** (`hagge_en.tex`, Section 2, line 90):
   Three pairs of points `(P₁, P'₁)`, `(P₂, P'₂)`, `(P₃, P'₃)` on a projective line or conic are
   pairs of an involution if and only if
   `cr(P₁, P₂, P₃, P'₃) = cr(P'₁, P'₂, P'₃, P₃)`.
2. **Fact (A) — Desargues' Involution Theorem** (`hagge_en.tex`, Section 1, line 80):
   The three pairs of opposite sides of a complete quadrangle `A'B'C'D` meet any line `l` (not
   passing through a vertex) in the three pairs `(U', X')`, `(V', Y')`, `(W', Z')` of an
   involution.
3. **Fact (B) — Frégier's Conic Involution Theorem** (`hagge_en.tex`, Section 1, line 82):
   If `U, V, W, X, Y, Z` are six points on a nondegenerate conic, then the three lines
   `UX`, `VY`, `WZ` are concurrent if and only if `(U, X)`, `(V, Y)`, `(W, Z)` are pairs of an
   involution on the conic.
-/

public section

namespace Papers.arxiv_2311_15645

open Matrix EuclideanGeometry Projectivization
open scoped Matrix OnePoint

section CommRingIdentities

variable {K : Type*} [CommRing K]

/-- Explicit expansion of a `3 × 3` determinant with row vectors `u, v, w : Fin 3 → K`. -/
theorem det_row3 (u v w : Fin 3 → K) :
    Matrix.det ![u, v, w] =
      u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) +
        u 2 * (v 0 * w 1 - v 1 * w 0) := by
  change (Matrix.of ![u, v, w]).det = _
  rw [det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val]
  ring

/-- Three homogeneous points `p, q, r : Fin 3 → K` in `ℙ²(K)` are collinear if their determinant
vanishes. -/
def AreCollinear (p q r : Fin 3 → K) : Prop :=
  Matrix.det ![p, q, r] = 0

theorem areCollinear_def (p q r : Fin 3 → K) :
    AreCollinear p q r = (Matrix.det ![p, q, r] = 0) := by rfl

@[simp, grind =]
theorem areCollinear_iff {p q r : Fin 3 → K} :
    AreCollinear p q r ↔ Matrix.det ![p, q, r] = 0 := by rfl

/-- Three homogeneous lines `l₁, l₂, l₃ : Fin 3 → K` in `ℙ²(K)` are concurrent if their determinant
vanishes. -/
def AreConcurrent (l₁ l₂ l₃ : Fin 3 → K) : Prop :=
  Matrix.det ![l₁, l₂, l₃] = 0

theorem areConcurrent_def (l₁ l₂ l₃ : Fin 3 → K) :
    AreConcurrent l₁ l₂ l₃ = (Matrix.det ![l₁, l₂, l₃] = 0) := by rfl

@[simp, grind =]
theorem areConcurrent_iff {l₁ l₂ l₃ : Fin 3 → K} :
    AreConcurrent l₁ l₂ l₃ ↔ Matrix.det ![l₁, l₂, l₃] = 0 := by rfl

/-- Scaling the rows of a `3 × 3` matrix scales the determinant by the product of the scalars. -/
theorem det_smul_row3 (c₁ c₂ c₃ : K) (u v w : Fin 3 → K) :
    Matrix.det ![c₁ • u, c₂ • v, c₃ • w] = c₁ * c₂ * c₃ * Matrix.det ![u, v, w] := by
  rw [det_row3, det_row3]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Vector triple product identity
`((u ⨯₃ v) ⨯₃ l) ⨯₃ P = det[u, v, P] • l - (l ⬝ᵥ P) • (u ⨯₃ v)`. -/
theorem double_cross_cross (u v l P : Fin 3 → K) :
    ((u ⨯₃ v) ⨯₃ l) ⨯₃ P =
      (Matrix.det ![u, v, P]) • l - (dotProduct l P) • (u ⨯₃ v) := by
  ext i
  fin_cases i <;>
    simp [det_row3, cross_apply, dotProduct, Fin.sum_univ_three] <;>
    ring

/-- Expansion of the line-intersection cross product
`(u ⨯₃ v) ⨯₃ l = (l ⬝ᵥ u) • v - (l ⬝ᵥ v) • u`. -/
theorem cross_cross_line (u v l : Fin 3 → K) :
    (u ⨯₃ v) ⨯₃ l = (dotProduct l u) • v - (dotProduct l v) • u := by
  ext i
  fin_cases i <;>
    simp [cross_apply, dotProduct, Fin.sum_univ_three] <;>
    ring

/-- The `3 × 3` involution matrix for three pairs of projective line parameters
`(v₁, v'₁), (v₂, v'₂), (v₃, v'₃) : (Fin 2 → K) × (Fin 2 → K)`. Its rows encode the symmetric
bilinear involution equation `a (sᵢ s'ᵢ) + b (sᵢ t'ᵢ + s'ᵢ tᵢ) + c (tᵢ t'ᵢ) = 0`. -/
def paramInvolutionMatrix (v₁ v'₁ v₂ v'₂ v₃ v'₃ : Fin 2 → K) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of
    ![![v₁ 0 * v'₁ 0, v₁ 0 * v'₁ 1 + v'₁ 0 * v₁ 1, v₁ 1 * v'₁ 1],
      ![v₂ 0 * v'₂ 0, v₂ 0 * v'₂ 1 + v'₂ 0 * v₂ 1, v₂ 1 * v'₂ 1],
      ![v₃ 0 * v'₃ 0, v₃ 0 * v'₃ 1 + v'₃ 0 * v₃ 1, v₃ 1 * v'₃ 1]]

theorem paramInvolutionMatrix_def (v₁ v'₁ v₂ v'₂ v₃ v'₃ : Fin 2 → K) :
    paramInvolutionMatrix v₁ v'₁ v₂ v'₂ v₃ v'₃ =
      Matrix.of
        ![![v₁ 0 * v'₁ 0, v₁ 0 * v'₁ 1 + v'₁ 0 * v₁ 1, v₁ 1 * v'₁ 1],
          ![v₂ 0 * v'₂ 0, v₂ 0 * v'₂ 1 + v'₂ 0 * v₂ 1, v₂ 1 * v'₂ 1],
          ![v₃ 0 * v'₃ 0, v₃ 0 * v'₃ 1 + v'₃ 0 * v₃ 1, v₃ 1 * v'₃ 1]] := by rfl

/-- Three pairs of projective line points `(v₁, v'₁), (v₂, v'₂), (v₃, v'₃) : Fin 2 → K` are pairs
of an involution on `ℙ¹(K)` if their symmetric bilinear involution matrix has determinant zero. -/
def AreParamInvolutionPairs (v₁ v'₁ v₂ v'₂ v₃ v'₃ : Fin 2 → K) : Prop :=
  (paramInvolutionMatrix v₁ v'₁ v₂ v'₂ v₃ v'₃).det = 0

theorem areParamInvolutionPairs_def (v₁ v'₁ v₂ v'₂ v₃ v'₃ : Fin 2 → K) :
    AreParamInvolutionPairs v₁ v'₁ v₂ v'₂ v₃ v'₃ =
      ((paramInvolutionMatrix v₁ v'₁ v₂ v'₂ v₃ v'₃).det = 0) := by rfl

@[simp, grind =]
theorem areParamInvolutionPairs_iff {v₁ v'₁ v₂ v'₂ v₃ v'₃ : Fin 2 → K} :
    AreParamInvolutionPairs v₁ v'₁ v₂ v'₂ v₃ v'₃ ↔
      (paramInvolutionMatrix v₁ v'₁ v₂ v'₂ v₃ v'₃).det = 0 := by rfl

/-- **Cyclic Determinantal Formula for `paramInvolutionMatrix`**:
`(paramInvolutionMatrix v₁ v'₁ v₂ v'₂ v₃ v'₃).det` equals
`-(detFinTwo v₁ v'₂ * detFinTwo v₂ v'₃ * detFinTwo v₃ v'₁ +`
`detFinTwo v'₁ v₂ * detFinTwo v'₂ v₃ * detFinTwo v'₃ v₁)`. -/
theorem paramInvolutionMatrix_det_eq (v₁ v'₁ v₂ v'₂ v₃ v'₃ : Fin 2 → K) :
    (paramInvolutionMatrix v₁ v'₁ v₂ v'₂ v₃ v'₃).det =
      -(detFinTwo v₁ v'₂ * detFinTwo v₂ v'₃ * detFinTwo v₃ v'₁ +
        detFinTwo v'₁ v₂ * detFinTwo v'₂ v₃ * detFinTwo v'₃ v₁) := by
  rw [paramInvolutionMatrix_def, det_fin_three]
  simp only [detFinTwo_def, Matrix.of_apply, Matrix.cons_val]
  ring

/-- **Fundamental Algebraic Identity for Projective Line Involutions**:
The cross-multiplied difference between `cr(v₁, v₂, v₃, v'₃)` and `cr(v'₁, v'₂, v'₃, v₃)` factors
as `detFinTwo v₃ v'₃ * (paramInvolutionMatrix v₁ v'₁ v₂ v'₂ v₃ v'₃).det`. -/
theorem detFinTwo_crossRatio_involution_factor (v₁ v'₁ v₂ v'₂ v₃ v'₃ : Fin 2 → K) :
    detFinTwo v₁ v₃ * detFinTwo v₂ v'₃ * (detFinTwo v'₁ v₃ * detFinTwo v'₂ v'₃) -
      detFinTwo v₁ v'₃ * detFinTwo v₂ v₃ * (detFinTwo v'₁ v'₃ * detFinTwo v'₂ v₃) =
      detFinTwo v₃ v'₃ * (paramInvolutionMatrix v₁ v'₁ v₂ v'₂ v₃ v'₃).det := by
  rw [paramInvolutionMatrix_def, det_fin_three]
  simp only [detFinTwo_def, Matrix.of_apply, Matrix.cons_val]
  ring

/-- Three pairs of points `(P₁, P'₁), (P₂, P'₂), (P₃, P'₃) : Fin 3 → K` form **pencil involution
pairs** from a center `O : Fin 3 → K` if the pencil of lines from `O` satisfies the symmetric
determinantal involution identity
`det[O, P₁, P'₂] * det[O, P₂, P'₃] * det[O, P₃, P'₁] =`
`det[O, P'₁, P₂] * det[O, P'₂, P₃] * det[O, P₁, P'₃]`.
Unlike the cross-multiplied cross-ratio equation, this vanishes if and only if
`(paramInvolutionMatrix).det = 0` in any transversal basis of the pencil at `O`, so it does not
degenerate when `P₃ = P'₃` (or `P₁ = P'₁`, `P₂ = P'₂`). -/
def ArePencilInvolutionPairs (O P₁ P'₁ P₂ P'₂ P₃ P'₃ : Fin 3 → K) : Prop :=
  Matrix.det ![O, P₁, P'₂] * Matrix.det ![O, P₂, P'₃] * Matrix.det ![O, P₃, P'₁] =
    Matrix.det ![O, P'₁, P₂] * Matrix.det ![O, P'₂, P₃] * Matrix.det ![O, P₁, P'₃]

theorem arePencilInvolutionPairs_def (O P₁ P'₁ P₂ P'₂ P₃ P'₃ : Fin 3 → K) :
    ArePencilInvolutionPairs O P₁ P'₁ P₂ P'₂ P₃ P'₃ =
      (Matrix.det ![O, P₁, P'₂] * Matrix.det ![O, P₂, P'₃] * Matrix.det ![O, P₃, P'₁] =
        Matrix.det ![O, P'₁, P₂] * Matrix.det ![O, P'₂, P₃] * Matrix.det ![O, P₁, P'₃]) := by rfl

@[simp, grind =]
theorem arePencilInvolutionPairs_iff {O P₁ P'₁ P₂ P'₂ P₃ P'₃ : Fin 3 → K} :
    ArePencilInvolutionPairs O P₁ P'₁ P₂ P'₂ P₃ P'₃ ↔
      Matrix.det ![O, P₁, P'₂] * Matrix.det ![O, P₂, P'₃] * Matrix.det ![O, P₃, P'₁] =
        Matrix.det ![O, P'₁, P₂] * Matrix.det ![O, P'₂, P₃] * Matrix.det ![O, P₁, P'₃] := by rfl

/-- `ArePencilInvolutionPairs` is invariant under arbitrary scalar rescaling of all seven points. -/
theorem arePencilInvolutionPairs_smul {O P₁ P'₁ P₂ P'₂ P₃ P'₃ : Fin 3 → K}
    (cO c₁ c'₁ c₂ c'₂ c₃ c'₃ : K)
    (h : ArePencilInvolutionPairs O P₁ P'₁ P₂ P'₂ P₃ P'₃) :
    ArePencilInvolutionPairs (cO • O) (c₁ • P₁) (c'₁ • P'₁) (c₂ • P₂) (c'₂ • P'₂)
      (c₃ • P₃) (c'₃ • P'₃) := by
  rw [arePencilInvolutionPairs_iff] at h ⊢
  simp only [det_smul_row3]
  linear_combination (cO ^ 3 * c₁ * c'₁ * c₂ * c'₂ * c₃ * c'₃) * h

/-- Plücker syzygy changing the center `O` to `O'` for two points `P, Q` on a line `l`:
`(l ⬝ᵥ O) * det[O', P, Q] = (l ⬝ᵥ O') * det[O, P, Q]`. -/
theorem dotProduct_mul_det_eq_of_mem_line {l O O' P Q : Fin 3 → K}
    (hP : dotProduct l P = 0) (hQ : dotProduct l Q = 0) :
    dotProduct l O * Matrix.det ![O', P, Q] = dotProduct l O' * Matrix.det ![O, P, Q] := by
  rw [det_row3, det_row3]
  simp only [dotProduct, Fin.sum_univ_three] at hP hQ ⊢
  linear_combination
    -(O 1 * O' 2 - O 2 * O' 1) * (Q 0 * hP - P 0 * hQ) -
    (O 2 * O' 0 - O 0 * O' 2) * (Q 1 * hP - P 1 * hQ) -
    (O 0 * O' 1 - O 1 * O' 0) * (Q 2 * hP - P 2 * hQ)

/-- **Universal Polynomial Identity for Fact (A) (Desargues' Involution Theorem)**:
For any four vertices `A', B', C', D : Fin 3 → K` and any line covector `l : Fin 3 → K`, the six
intersections `U' = (B' ⨯₃ C') ⨯₃ l`, `V' = (A' ⨯₃ C') ⨯₃ l`, `W' = (A' ⨯₃ B') ⨯₃ l`,
`X' = (D ⨯₃ A') ⨯₃ l`, `Y' = (D ⨯₃ B') ⨯₃ l`, `Z' = (D ⨯₃ C') ⨯₃ l` of the opposite sides of the
quadrangle `A'B'C'D` with `l` satisfy `ArePencilInvolutionPairs D U' X' V' Y' W' Z'`. -/
theorem desargues_involution_universal_identity (A' B' C' D l : Fin 3 → K) :
    let U' := (B' ⨯₃ C') ⨯₃ l
    let V' := (A' ⨯₃ C') ⨯₃ l
    let W' := (A' ⨯₃ B') ⨯₃ l
    let X' := (D ⨯₃ A') ⨯₃ l
    let Y' := (D ⨯₃ B') ⨯₃ l
    let Z' := (D ⨯₃ C') ⨯₃ l
    ArePencilInvolutionPairs D U' X' V' Y' W' Z' := by
  dsimp only
  rw [arePencilInvolutionPairs_iff]
  set lA := dotProduct l A'
  set lB := dotProduct l B'
  set lC := dotProduct l C'
  set lD := dotProduct l D
  set dAB := Matrix.det ![D, A', B']
  set dBC := Matrix.det ![D, B', C']
  set dCA := Matrix.det ![D, C', A']
  have hUY : Matrix.det ![D, (B' ⨯₃ C') ⨯₃ l, (D ⨯₃ B') ⨯₃ l] = -lB * lD * dBC := by
    simp only [lB, lD, dBC, cross_cross_line, det_row3,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hVZ : Matrix.det ![D, (A' ⨯₃ C') ⨯₃ l, (D ⨯₃ C') ⨯₃ l] = lC * lD * dCA := by
    simp only [lC, lD, dCA, cross_cross_line, det_row3,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hWX : Matrix.det ![D, (A' ⨯₃ B') ⨯₃ l, (D ⨯₃ A') ⨯₃ l] = -lA * lD * dAB := by
    simp only [lA, lD, dAB, cross_cross_line, det_row3,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hXV : Matrix.det ![D, (D ⨯₃ A') ⨯₃ l, (A' ⨯₃ C') ⨯₃ l] = -lA * lD * dCA := by
    simp only [lA, lD, dCA, cross_cross_line, det_row3,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hYW : Matrix.det ![D, (D ⨯₃ B') ⨯₃ l, (A' ⨯₃ B') ⨯₃ l] = lB * lD * dAB := by
    simp only [lB, lD, dAB, cross_cross_line, det_row3,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hUZ : Matrix.det ![D, (B' ⨯₃ C') ⨯₃ l, (D ⨯₃ C') ⨯₃ l] = -lC * lD * dBC := by
    simp only [lC, lD, dBC, cross_cross_line, det_row3,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hUY, hVZ, hWX, hXV, hYW, hUZ]
  ring

/-- Three points on the standard Veronese conic `(s^2, s t, t^2)` have determinant equal to the
product of the three pairwise `2 × 2` parameter determinants. -/
theorem det_veronese_three (v₀ v₁ v₂ : Fin 2 → K) :
    Matrix.det ![veronese (v₀ 0) (v₀ 1), veronese (v₁ 0) (v₁ 1), veronese (v₂ 0) (v₂ 1)] =
      detFinTwo v₀ v₁ * detFinTwo v₀ v₂ * detFinTwo v₁ v₂ := by
  rw [det_row3]
  simp only [veronese_def, detFinTwo_def, Matrix.cons_val]
  ring

/-- On the Veronese conic, the determinant of the three chord lines `U ⨯₃ X`, `V ⨯₃ Y`, `W ⨯₃ Z`
factors as `detFinTwo v₁ v'₁ * detFinTwo v₂ v'₂ * detFinTwo v₃ v'₃ * det(paramInvolutionMatrix)`. -/
theorem det_cross_veronese_chords (v₁ v'₁ v₂ v'₂ v₃ v'₃ : Fin 2 → K) :
    let U := veronese (v₁ 0) (v₁ 1)
    let X := veronese (v'₁ 0) (v'₁ 1)
    let V := veronese (v₂ 0) (v₂ 1)
    let Y := veronese (v'₂ 0) (v'₂ 1)
    let W := veronese (v₃ 0) (v₃ 1)
    let Z := veronese (v'₃ 0) (v'₃ 1)
    Matrix.det ![U ⨯₃ X, V ⨯₃ Y, W ⨯₃ Z] =
      detFinTwo v₁ v'₁ * detFinTwo v₂ v'₂ * detFinTwo v₃ v'₃ *
        (paramInvolutionMatrix v₁ v'₁ v₂ v'₂ v₃ v'₃).det := by
  dsimp only
  rw [det_row3, paramInvolutionMatrix_def, det_fin_three]
  simp only [veronese_def, detFinTwo_def, cross_apply, Matrix.of_apply, Matrix.cons_val]
  ring

/-- On the Veronese conic, the pencil involution difference from `O = veronese(v₀)`
factors directly in terms of `det(paramInvolutionMatrix)` without any `detFinTwo v₃ v'₃` factor. -/
theorem pencilInvolution_diff_veronese (v₀ v₁ v'₁ v₂ v'₂ v₃ v'₃ : Fin 2 → K) :
    let O := veronese (v₀ 0) (v₀ 1)
    let U := veronese (v₁ 0) (v₁ 1)
    let X := veronese (v'₁ 0) (v'₁ 1)
    let V := veronese (v₂ 0) (v₂ 1)
    let Y := veronese (v'₂ 0) (v'₂ 1)
    let W := veronese (v₃ 0) (v₃ 1)
    let Z := veronese (v'₃ 0) (v'₃ 1)
    Matrix.det ![O, U, Y] * Matrix.det ![O, V, Z] * Matrix.det ![O, W, X] -
      Matrix.det ![O, X, V] * Matrix.det ![O, Y, W] * Matrix.det ![O, U, Z] =
    -(detFinTwo v₀ v₁ * detFinTwo v₀ v'₁ * detFinTwo v₀ v₂ * detFinTwo v₀ v'₂ *
      detFinTwo v₀ v₃ * detFinTwo v₀ v'₃) *
      (paramInvolutionMatrix v₁ v'₁ v₂ v'₂ v₃ v'₃).det := by
  dsimp only
  simp only [det_veronese_three, paramInvolutionMatrix_det_eq, detFinTwo_def]
  ring

end CommRingIdentities

section FieldProjectiveInvolution

variable {K : Type*} [Field K]

/-- Two vectors in `Fin 3 → K` have vanishing cross product with `u ≠ 0` iff the second is a scalar
multiple of `u`. -/
theorem exists_smul_of_crossProduct_eq_zero {u v : Fin 3 → K} (hu : u ≠ 0) (h : u ⨯₃ v = 0) :
    ∃ c : K, v = c • u := by
  have h0 : u 1 * v 2 - u 2 * v 1 = 0 := by simpa [cross_apply] using congrFun h 0
  have h1 : u 2 * v 0 - u 0 * v 2 = 0 := by simpa [cross_apply] using congrFun h 1
  have h2 : u 0 * v 1 - u 1 * v 0 = 0 := by simpa [cross_apply] using congrFun h 2
  by_cases hu0 : u 0 ≠ 0
  · refine ⟨v 0 / u 0, ?_⟩
    ext i; fin_cases i
    · simp [div_mul_cancel₀ _ hu0]
    · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff hu0]; linear_combination h2
    · simp only [Fin.reduceFinMk, Fin.isValue, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff hu0]; linear_combination -h1
  · push Not at hu0
    by_cases hu1 : u 1 ≠ 0
    · refine ⟨v 1 / u 1, ?_⟩
      ext i; fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, smul_eq_mul, hu0, mul_zero]
        exact (mul_eq_zero.mp (by linear_combination -h2 + v 1 * hu0 : u 1 * v 0 = 0)).resolve_left
          hu1
      · simp [div_mul_cancel₀ _ hu1]
      · simp only [Fin.reduceFinMk, Fin.isValue, Pi.smul_apply, smul_eq_mul]
        rw [div_mul_eq_mul_div, eq_div_iff hu1]; linear_combination h0
    · push Not at hu1
      have hu2 : u 2 ≠ 0 := fun hu2 ↦ hu (by ext i; fin_cases i <;> assumption)
      refine ⟨v 2 / u 2, ?_⟩
      ext i; fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, smul_eq_mul, hu0, mul_zero]
        exact (mul_eq_zero.mp (by linear_combination h1 + v 2 * hu0 : u 2 * v 0 = 0)).resolve_left
          hu2
      · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul, hu1, mul_zero]
        exact (mul_eq_zero.mp (by linear_combination -h0 + v 2 * hu1 : u 2 * v 1 = 0)).resolve_left
          hu2
      · simp [div_mul_cancel₀ _ hu2]

/-- Any point `P` lying on both the line `l` and the line through `u` and `v` is a scalar multiple
of `(u ⨯₃ v) ⨯₃ l` whenever `(u ⨯₃ v) ⨯₃ l ≠ 0`. -/
theorem exists_smul_double_cross_of_mem_line {u v l P : Fin 3 → K}
    (hW : (u ⨯₃ v) ⨯₃ l ≠ 0) (hlP : dotProduct l P = 0) (huvP : Matrix.det ![u, v, P] = 0) :
    ∃ c : K, P = c • ((u ⨯₃ v) ⨯₃ l) := by
  refine exists_smul_of_crossProduct_eq_zero hW ?_
  rw [double_cross_cross, huvP, hlP, zero_smul, zero_smul, sub_zero]

/-- If `u` and `v` are non-parallel (`u ⨯₃ v ≠ 0`) and not both on `l`, then `(u ⨯₃ v) ⨯₃ l ≠ 0`. -/
theorem double_cross_line_ne_zero {u v l : Fin 3 → K} (huv : u ⨯₃ v ≠ 0)
    (hl : dotProduct l u ≠ 0 ∨ dotProduct l v ≠ 0) : (u ⨯₃ v) ⨯₃ l ≠ 0 := by
  intro h0
  rw [cross_cross_line] at h0
  rcases hl with hlu | hlv
  · have hcol : (dotProduct l u) • (u ⨯₃ v) = 0 := by
      calc (dotProduct l u) • (u ⨯₃ v) = u ⨯₃ ((dotProduct l u) • v - (dotProduct l v) • u) := by
            ext i; fin_cases i <;> simp [cross_apply] <;> ring
        _ = u ⨯₃ 0 := by rw [h0]
        _ = 0 := by simp
    exact huv ((smul_eq_zero.mp hcol).resolve_left hlu)
  · have hcol : (dotProduct l v) • (u ⨯₃ v) = 0 := by
      calc (dotProduct l v) • (u ⨯₃ v) = -(((dotProduct l u) • v - (dotProduct l v) • u) ⨯₃ v) := by
            ext i; fin_cases i <;> simp [cross_apply]
        _ = -(0 ⨯₃ v) := by rw [h0]
        _ = 0 := by simp
    exact huv ((smul_eq_zero.mp hcol).resolve_left hlv)

/-- **Cross-Ratio Criterion for Projective Line Involutions** (`hagge_en.tex`, Section 2, line 90):
For distinct points `p₃ ≠ p'₃` on `ℙ¹(K)` with non-vanishing cross-ratio denominators, three pairs
`(p₁, p'₁), (p₂, p'₂), (p₃, p'₃)` are pairs of an involution if and only if
`cr(p₁, p₂, p₃, p'₃) = cr(p'₁, p'₂, p'₃, p₃)`. -/
theorem areParamInvolutionPairs_iff_crossRatio_eq
    {v₁ v'₁ v₂ v'₂ v₃ v'₃ : Fin 2 → K}
    (hv₁ : v₁ ≠ 0) (hv'₁ : v'₁ ≠ 0) (hv₂ : v₂ ≠ 0) (hv'₂ : v'₂ ≠ 0)
    (hv₃ : v₃ ≠ 0) (hv'₃ : v'₃ ≠ 0)
    (h₃ : detFinTwo v₃ v'₃ ≠ 0)
    (hden₁ : detFinTwo v₁ v'₃ * detFinTwo v₂ v₃ ≠ 0)
    (hden₂ : detFinTwo v'₁ v₃ * detFinTwo v'₂ v'₃ ≠ 0) :
    AreParamInvolutionPairs v₁ v'₁ v₂ v'₂ v₃ v'₃ ↔
      Projectivization.crossRatio (mk K v₁ hv₁) (mk K v₂ hv₂) (mk K v₃ hv₃) (mk K v'₃ hv'₃) =
        Projectivization.crossRatio
          (mk K v'₁ hv'₁) (mk K v'₂ hv'₂) (mk K v'₃ hv'₃) (mk K v₃ hv₃) := by
  rw [areParamInvolutionPairs_iff,
    crossRatio_mk_eq_coe_of_ne_zero hv₁ hv₂ hv₃ hv'₃ hden₁,
    crossRatio_mk_eq_coe_of_ne_zero hv'₁ hv'₂ hv'₃ hv₃ hden₂,
    OnePoint.coe_eq_coe, div_eq_div_iff hden₁ hden₂, ← sub_eq_zero]
  have hfac := detFinTwo_crossRatio_involution_factor v₁ v'₁ v₂ v'₂ v₃ v'₃
  constructor
  · intro hdet
    linear_combination hfac + detFinTwo v₃ v'₃ * hdet
  · intro hcr
    exact (mul_eq_zero.mp (by linear_combination hcr - hfac)).resolve_left h₃

/-- In any transversal basis `(Q, R)` of the pencil at `O` (`Matrix.det ![O, Q, R] ≠ 0`),
`ArePencilInvolutionPairs O P₁ P'₁ P₂ P'₂ P₃ P'₃` is equivalent to `AreParamInvolutionPairs`
of the projected coordinates `v(P) = ![Matrix.det ![O, P, R], Matrix.det ![O, Q, P]]`, with no
degeneracy when `P₃ = P'₃`. -/
theorem arePencilInvolutionPairs_iff_areParamInvolutionPairs
    {O Q R P₁ P'₁ P₂ P'₂ P₃ P'₃ : Fin 3 → K} (hOQR : Matrix.det ![O, Q, R] ≠ 0) :
    ArePencilInvolutionPairs O P₁ P'₁ P₂ P'₂ P₃ P'₃ ↔
      AreParamInvolutionPairs
        ![Matrix.det ![O, P₁, R], Matrix.det ![O, Q, P₁]]
        ![Matrix.det ![O, P'₁, R], Matrix.det ![O, Q, P'₁]]
        ![Matrix.det ![O, P₂, R], Matrix.det ![O, Q, P₂]]
        ![Matrix.det ![O, P'₂, R], Matrix.det ![O, Q, P'₂]]
        ![Matrix.det ![O, P₃, R], Matrix.det ![O, Q, P₃]]
        ![Matrix.det ![O, P'₃, R], Matrix.det ![O, Q, P'₃]] := by
  have hdet2 : ∀ A B : Fin 3 → K,
      detFinTwo ![Matrix.det ![O, A, R], Matrix.det ![O, Q, A]]
        ![Matrix.det ![O, B, R], Matrix.det ![O, Q, B]] =
        Matrix.det ![O, Q, R] * Matrix.det ![O, A, B] := by
    intro A B
    simp only [detFinTwo_def, det_row3, Matrix.cons_val]
    ring
  rw [arePencilInvolutionPairs_iff, areParamInvolutionPairs_iff, paramInvolutionMatrix_det_eq,
    hdet2, hdet2, hdet2, hdet2, hdet2, hdet2, ← sub_eq_zero]
  have hrel :
      -(Matrix.det ![O, Q, R] * Matrix.det ![O, P₁, P'₂] *
          (Matrix.det ![O, Q, R] * Matrix.det ![O, P₂, P'₃]) *
          (Matrix.det ![O, Q, R] * Matrix.det ![O, P₃, P'₁]) +
        Matrix.det ![O, Q, R] * Matrix.det ![O, P'₁, P₂] *
          (Matrix.det ![O, Q, R] * Matrix.det ![O, P'₂, P₃]) *
          (Matrix.det ![O, Q, R] * Matrix.det ![O, P'₃, P₁])) =
      -(Matrix.det ![O, Q, R]) ^ 3 *
        (Matrix.det ![O, P₁, P'₂] * Matrix.det ![O, P₂, P'₃] * Matrix.det ![O, P₃, P'₁] -
          Matrix.det ![O, P'₁, P₂] * Matrix.det ![O, P'₂, P₃] * Matrix.det ![O, P₁, P'₃]) := by
    have hswap : Matrix.det ![O, P'₃, P₁] = -Matrix.det ![O, P₁, P'₃] := by
      rw [det_row3, det_row3]; ring
    rw [hswap]; ring
  rw [hrel]
  constructor
  · intro h
    rw [h, mul_zero]
  · intro h
    exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr (pow_ne_zero 3 hOQR))

/-- For six points on a line `l`, `ArePencilInvolutionPairs O` is independent of the choice of
center `O ∉ l` (`dotProduct l O ≠ 0`). -/
theorem arePencilInvolutionPairs_iff_of_mem_line {l O O' P₁ P'₁ P₂ P'₂ P₃ P'₃ : Fin 3 → K}
    (hO : dotProduct l O ≠ 0) (hO' : dotProduct l O' ≠ 0)
    (h₁ : dotProduct l P₁ = 0) (h'₁ : dotProduct l P'₁ = 0)
    (h₂ : dotProduct l P₂ = 0) (h'₂ : dotProduct l P'₂ = 0)
    (h₃ : dotProduct l P₃ = 0) (h'₃ : dotProduct l P'₃ = 0) :
    ArePencilInvolutionPairs O P₁ P'₁ P₂ P'₂ P₃ P'₃ ↔
      ArePencilInvolutionPairs O' P₁ P'₁ P₂ P'₂ P₃ P'₃ := by
  have h12' := dotProduct_mul_det_eq_of_mem_line (O := O) (O' := O') h₁ h'₂
  have h23' := dotProduct_mul_det_eq_of_mem_line (O := O) (O' := O') h₂ h'₃
  have h31' := dotProduct_mul_det_eq_of_mem_line (O := O) (O' := O') h₃ h'₁
  have h1'2 := dotProduct_mul_det_eq_of_mem_line (O := O) (O' := O') h'₁ h₂
  have h2'3 := dotProduct_mul_det_eq_of_mem_line (O := O) (O' := O') h'₂ h₃
  have h13' := dotProduct_mul_det_eq_of_mem_line (O := O) (O' := O') h₁ h'₃
  rw [arePencilInvolutionPairs_iff, arePencilInvolutionPairs_iff]
  have hrel :
      (dotProduct l O) ^ 3 *
        (Matrix.det ![O', P₁, P'₂] * Matrix.det ![O', P₂, P'₃] * Matrix.det ![O', P₃, P'₁] -
          Matrix.det ![O', P'₁, P₂] * Matrix.det ![O', P'₂, P₃] * Matrix.det ![O', P₁, P'₃]) =
      (dotProduct l O') ^ 3 *
        (Matrix.det ![O, P₁, P'₂] * Matrix.det ![O, P₂, P'₃] * Matrix.det ![O, P₃, P'₁] -
          Matrix.det ![O, P'₁, P₂] * Matrix.det ![O, P'₂, P₃] * Matrix.det ![O, P₁, P'₃]) := by
    calc (dotProduct l O) ^ 3 * _
        = (dotProduct l O * Matrix.det ![O', P₁, P'₂]) *
            (dotProduct l O * Matrix.det ![O', P₂, P'₃]) *
            (dotProduct l O * Matrix.det ![O', P₃, P'₁]) -
          (dotProduct l O * Matrix.det ![O', P'₁, P₂]) *
            (dotProduct l O * Matrix.det ![O', P'₂, P₃]) *
            (dotProduct l O * Matrix.det ![O', P₁, P'₃]) := by ring
      _ = _ := by
          rw [h12', h23', h31', h1'2, h2'3, h13']
          ring
  constructor
  · intro h
    rw [← sub_eq_zero] at h ⊢
    exact (mul_eq_zero.mp (by rw [hrel, h, mul_zero])).resolve_left (pow_ne_zero 3 hO)
  · intro h'
    rw [← sub_eq_zero] at h' ⊢
    exact (mul_eq_zero.mp (by rw [← hrel, h', mul_zero])).resolve_left (pow_ne_zero 3 hO')

/-- **Fact (A) — Desargues' Involution Theorem** (`hagge_en.tex`, Section 1, line 80):
If the three pairs of opposite sides `(B'C', DA')`, `(A'C', DB')`, `(A'B', DC')` of a quadrangle
`A'B'C'D` are distinct from a line `l` (not passing through a vertex) and meet `l` at the points
`(U', X')`, `(V', Y')`, `(W', Z')`, then `(U', X')`, `(V', Y')`, `(W', Z')` are three pairs of an
involution on `l` (with respect to `D` and every center `O ∉ l`). -/
theorem desargues_involution_theorem
    {A' B' C' D l U' V' W' X' Y' Z' : Fin 3 → K}
    (hBC : (B' ⨯₃ C') ⨯₃ l ≠ 0) (hAC : (A' ⨯₃ C') ⨯₃ l ≠ 0) (hAB : (A' ⨯₃ B') ⨯₃ l ≠ 0)
    (hDA : (D ⨯₃ A') ⨯₃ l ≠ 0) (hDB : (D ⨯₃ B') ⨯₃ l ≠ 0) (hDC : (D ⨯₃ C') ⨯₃ l ≠ 0)
    (hlU : dotProduct l U' = 0) (hlV : dotProduct l V' = 0) (hlW : dotProduct l W' = 0)
    (hlX : dotProduct l X' = 0) (hlY : dotProduct l Y' = 0) (hlZ : dotProduct l Z' = 0)
    (hBCU : Matrix.det ![B', C', U'] = 0) (hACV : Matrix.det ![A', C', V'] = 0)
    (hABW : Matrix.det ![A', B', W'] = 0) (hDAX : Matrix.det ![D, A', X'] = 0)
    (hDBY : Matrix.det ![D, B', Y'] = 0) (hDCZ : Matrix.det ![D, C', Z'] = 0) :
    ArePencilInvolutionPairs D U' X' V' Y' W' Z' := by
  obtain ⟨cU, rfl⟩ := exists_smul_double_cross_of_mem_line hBC hlU hBCU
  obtain ⟨cV, rfl⟩ := exists_smul_double_cross_of_mem_line hAC hlV hACV
  obtain ⟨cW, rfl⟩ := exists_smul_double_cross_of_mem_line hAB hlW hABW
  obtain ⟨cX, rfl⟩ := exists_smul_double_cross_of_mem_line hDA hlX hDAX
  obtain ⟨cY, rfl⟩ := exists_smul_double_cross_of_mem_line hDB hlY hDBY
  obtain ⟨cZ, rfl⟩ := exists_smul_double_cross_of_mem_line hDC hlZ hDCZ
  simpa only [one_smul] using
    arePencilInvolutionPairs_smul (1 : K) cU cX cV cY cW cZ
      (desargues_involution_universal_identity A' B' C' D l)

/-- Two points `veronese(v₁)` and `veronese(v₂)` with `v₁, v₂ ≠ 0` have non-vanishing cross product
if and only if `detFinTwo v₁ v₂ ≠ 0`. -/
theorem veronese_crossProduct_ne_zero_iff {v₁ v₂ : Fin 2 → K} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    veronese (v₁ 0) (v₁ 1) ⨯₃ veronese (v₂ 0) (v₂ 1) ≠ 0 ↔ detFinTwo v₁ v₂ ≠ 0 := by
  have hcross : veronese (v₁ 0) (v₁ 1) ⨯₃ veronese (v₂ 0) (v₂ 1) =
      detFinTwo v₁ v₂ • ![v₁ 1 * v₂ 1, -(v₁ 0 * v₂ 1 + v₁ 1 * v₂ 0), v₁ 0 * v₂ 0] := by
    ext i; fin_cases i <;> simp [veronese_def, detFinTwo_def, cross_apply] <;> ring
  rw [hcross]
  refine ⟨fun h hdet ↦ h (by simp [hdet]), fun hdet h ↦ ?_⟩
  have hvec : (![v₁ 1 * v₂ 1, -(v₁ 0 * v₂ 1 + v₁ 1 * v₂ 0), v₁ 0 * v₂ 0] : Fin 3 → K) = 0 :=
    (smul_eq_zero.mp h).resolve_left hdet
  have h00 : v₁ 0 * v₂ 0 = 0 := congrFun hvec 2
  have h11 : v₁ 1 * v₂ 1 = 0 := congrFun hvec 0
  have hmid : -(v₁ 0 * v₂ 1 + v₁ 1 * v₂ 0) = 0 := congrFun hvec 1
  rcases mul_eq_zero.mp h00 with hv10 | hv20
  · have hv11 : v₁ 1 ≠ 0 := fun h1 ↦ hv₁ (by ext i; fin_cases i <;> assumption)
    have hv21 : v₂ 1 = 0 := (mul_eq_zero.mp h11).resolve_left hv11
    have hv20 : v₂ 0 = 0 :=
      (mul_eq_zero.mp (by linear_combination -hmid - v₂ 1 * hv10 : v₁ 1 * v₂ 0 = 0)).resolve_left
        hv11
    exact hv₂ (by ext i; fin_cases i <;> assumption)
  · have hv21 : v₂ 1 ≠ 0 := fun h1 ↦ hv₂ (by ext i; fin_cases i <;> assumption)
    have hv11 : v₁ 1 = 0 := (mul_eq_zero.mp h11).resolve_right hv21
    have hv10 : v₁ 0 = 0 :=
      (mul_eq_zero.mp (by linear_combination -hmid - v₁ 1 * hv20 : v₁ 0 * v₂ 1 = 0)).resolve_right
        hv21
    exact hv₁ (by ext i; fin_cases i <;> assumption)

/-- **Fact (B) — Frégier's Conic Involution Theorem (Forward Direction: Involution → Concurrency)**
(`hagge_en.tex`, Section 1, line 82):
Let `M` be a nondegenerate symmetric conic over a field `K` with `(2 : K) ≠ 0`, and let
`O, U, V, W, X, Y, Z` lie on `M` with `U, V, W, X, Y, Z` projectively distinct from `O`
(`P ⨯₃ O ≠ 0`). If `(U, X)`, `(V, Y)`, `(W, Z)` are pairs of an involution on `M`
(`ArePencilInvolutionPairs O U X V Y W Z`), then the three lines `UX`, `VY`, `WZ` are concurrent
(`AreConcurrent (U ⨯₃ X) (V ⨯₃ Y) (W ⨯₃ Z)`). -/
theorem concurrent_chords_of_conic_involution (h2 : (2 : K) ≠ 0)
    {M : Matrix (Fin 3) (Fin 3) K} (hMsym : M.IsSymm) (hMdet : M.det ≠ 0)
    {O U V W X Y Z : Fin 3 → K}
    (hO : IsOnConic M O) (hU : IsOnConic M U) (hV : IsOnConic M V) (hW : IsOnConic M W)
    (hX : IsOnConic M X) (hY : IsOnConic M Y) (hZ : IsOnConic M Z)
    (hUO : U ⨯₃ O ≠ 0) (hVO : V ⨯₃ O ≠ 0) (hWO : W ⨯₃ O ≠ 0)
    (hXO : X ⨯₃ O ≠ 0) (hYO : Y ⨯₃ O ≠ 0) (hZO : Z ⨯₃ O ≠ 0)
    (hinv : ArePencilInvolutionPairs O U X V Y W Z) :
    AreConcurrent (U ⨯₃ X) (V ⨯₃ Y) (W ⨯₃ Z) := by
  have hO0 : O ≠ 0 := fun h0 ↦ hUO (by simp [h0])
  obtain ⟨P, μ, hPdet, hμ, hPeq⟩ := exists_congruence_veroneseConic h2 hMsym hMdet hO0 hO
  have hPPinv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hPdet)
  have hpar : ∀ A : Fin 3 → K, IsOnConic M A →
      ∃ (c : K) (v : Fin 2 → K), A = c • P.mulVec (veronese (v 0) (v 1)) := fun A hA ↦ by
    have hPB : P.mulVec (P⁻¹.mulVec A) = A := by rw [mulVec_mulVec, hPPinv, one_mulVec]
    have h' := (isOnConic_mulVec M P (P⁻¹.mulVec A)).mp (by rwa [hPB])
    rw [hPeq] at h'
    obtain ⟨c, s, t, hB⟩ := exists_smul_veronese_of_isOnConic h2
      ((isOnConic_smul_matrix_iff hμ).mp h')
    exact ⟨c, ![s, t], by rw [← hPB, hB, mulVec_smul]; rfl⟩
  obtain ⟨c₀, v₀, hO_eq⟩ := hpar O hO
  obtain ⟨c₁, v₁, hU_eq⟩ := hpar U hU
  obtain ⟨c'₁, v'₁, hX_eq⟩ := hpar X hX
  obtain ⟨c₂, v₂, hV_eq⟩ := hpar V hV
  obtain ⟨c'₂, v'₂, hY_eq⟩ := hpar Y hY
  obtain ⟨c₃, v₃, hW_eq⟩ := hpar W hW
  obtain ⟨c'₃, v'₃, hZ_eq⟩ := hpar Z hZ
  have hcross_ne : ∀ {A : Fin 3 → K} {c : K} {v : Fin 2 → K},
      A = c • P.mulVec (veronese (v 0) (v 1)) → A ⨯₃ O ≠ 0 →
      c ≠ 0 ∧ c₀ ≠ 0 ∧ detFinTwo v₀ v ≠ 0 := by
    intro A c v hA hAO
    have hc : c ≠ 0 := fun hc0 ↦ hAO (by simp [hA, hc0])
    have hc₀ : c₀ ≠ 0 := fun hc0 ↦ hAO (by simp [hO_eq, hc0])
    have hv : v ≠ 0 := fun hv0 ↦ hAO (by
      have : veronese (v 0) (v 1) = 0 := by
        ext i; fin_cases i <;> simp [congrFun hv0 0, congrFun hv0 1]
      simp [hA, this])
    have hv₀ : v₀ ≠ 0 := fun hv0 ↦ hAO (by
      have : veronese (v₀ 0) (v₀ 1) = 0 := by
        ext i; fin_cases i <;> simp [congrFun hv0 0, congrFun hv0 1]
      simp [hO_eq, this])
    have hver_ne : veronese (v₀ 0) (v₀ 1) ⨯₃ veronese (v 0) (v 1) ≠ 0 := by
      intro hzero
      apply hAO
      have hswap : veronese (v 0) (v 1) ⨯₃ veronese (v₀ 0) (v₀ 1) =
          -(veronese (v₀ 0) (v₀ 1) ⨯₃ veronese (v 0) (v 1)) := by
        ext i; fin_cases i <;> simp [cross_apply] <;> ring
      simp [hA, hO_eq, map_smul, LinearMap.smul_apply, crossProduct_mulVec, hswap, hzero]
    exact ⟨hc, hc₀, (veronese_crossProduct_ne_zero_iff hv₀ hv).mp hver_ne⟩
  obtain ⟨hc₁, hc₀, h01⟩ := hcross_ne hU_eq hUO
  obtain ⟨hc'₁, _, h01'⟩ := hcross_ne hX_eq hXO
  obtain ⟨hc₂, _, h02⟩ := hcross_ne hV_eq hVO
  obtain ⟨hc'₂, _, h02'⟩ := hcross_ne hY_eq hYO
  obtain ⟨hc₃, _, h03⟩ := hcross_ne hW_eq hWO
  obtain ⟨hc'₃, _, h03'⟩ := hcross_ne hZ_eq hZO
  rw [arePencilInvolutionPairs_iff, ← sub_eq_zero,
    hO_eq, hU_eq, hX_eq, hV_eq, hY_eq, hW_eq, hZ_eq] at hinv
  simp only [det_smul_row3, det_mulVec_rows] at hinv
  have hscale :
      c₀ * c₁ * c'₂ * (P.det *
        Matrix.det ![veronese (v₀ 0) (v₀ 1), veronese (v₁ 0) (v₁ 1), veronese (v'₂ 0) (v'₂ 1)]) *
      (c₀ * c₂ * c'₃ * (P.det *
        Matrix.det ![veronese (v₀ 0) (v₀ 1), veronese (v₂ 0) (v₂ 1), veronese (v'₃ 0) (v'₃ 1)])) *
      (c₀ * c₃ * c'₁ * (P.det *
        Matrix.det ![veronese (v₀ 0) (v₀ 1), veronese (v₃ 0) (v₃ 1), veronese (v'₁ 0) (v'₁ 1)])) -
      c₀ * c'₁ * c₂ * (P.det *
        Matrix.det ![veronese (v₀ 0) (v₀ 1), veronese (v'₁ 0) (v'₁ 1), veronese (v₂ 0) (v₂ 1)]) *
      (c₀ * c'₂ * c₃ * (P.det *
        Matrix.det ![veronese (v₀ 0) (v₀ 1), veronese (v'₂ 0) (v'₂ 1), veronese (v₃ 0) (v₃ 1)])) *
      (c₀ * c₁ * c'₃ * (P.det *
        Matrix.det ![veronese (v₀ 0) (v₀ 1), veronese (v₁ 0) (v₁ 1), veronese (v'₃ 0) (v'₃ 1)])) =
      -(c₀ ^ 3 * c₁ * c'₁ * c₂ * c'₂ * c₃ * c'₃ * P.det ^ 3) *
        (detFinTwo v₀ v₁ * detFinTwo v₀ v'₁ * detFinTwo v₀ v₂ * detFinTwo v₀ v'₂ *
          detFinTwo v₀ v₃ * detFinTwo v₀ v'₃) *
        (paramInvolutionMatrix v₁ v'₁ v₂ v'₂ v₃ v'₃).det := by
    linear_combination
      (c₀ ^ 3 * c₁ * c'₁ * c₂ * c'₂ * c₃ * c'₃ * P.det ^ 3) *
        pencilInvolution_diff_veronese v₀ v₁ v'₁ v₂ v'₂ v₃ v'₃
  rw [hscale] at hinv
  have hcoef1 : -(c₀ ^ 3 * c₁ * c'₁ * c₂ * c'₂ * c₃ * c'₃ * P.det ^ 3) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hc₀) hc₁) hc'₁) hc₂) hc'₂) hc₃) hc'₃)
      (pow_ne_zero 3 hPdet))
  have hcoef2 : detFinTwo v₀ v₁ * detFinTwo v₀ v'₁ * detFinTwo v₀ v₂ * detFinTwo v₀ v'₂ *
      detFinTwo v₀ v₃ * detFinTwo v₀ v'₃ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      h01 h01') h02) h02') h03) h03'
  have hcore : (paramInvolutionMatrix v₁ v'₁ v₂ v'₂ v₃ v'₃).det = 0 :=
    (mul_eq_zero.mp hinv).resolve_left (mul_ne_zero hcoef1 hcoef2)
  rw [areConcurrent_iff, hU_eq, hX_eq, hV_eq, hY_eq, hW_eq, hZ_eq]
  simp only [map_smul, LinearMap.smul_apply, smul_smul, crossProduct_mulVec]
  rw [det_smul_row3, det_mulVec_rows, det_cross_veronese_chords]
  linear_combination
    (c₁ * c'₁ * (c₂ * c'₂) * (c₃ * c'₃) * P.adjugateᵀ.det *
      detFinTwo v₁ v'₁ * detFinTwo v₂ v'₂ * detFinTwo v₃ v'₃) * hcore

/-- **Fact (B) — Frégier's Conic Involution Theorem (Equivalence Form)** (`hagge_en.tex`,
Section 1, line 82):
For six points `U, V, W, X, Y, Z` on a nondegenerate symmetric conic `M` over a field `K` with
`(2 : K) ≠ 0` such that `U ≠ X`, `V ≠ Y`, and `W ≠ Z`
(`U ⨯₃ X ≠ 0`, `V ⨯₃ Y ≠ 0`, `W ⨯₃ Z ≠ 0`) and a base point `O` on `M` distinct from
`U, V, W, X, Y, Z`, the three lines `UX`, `VY`, `WZ` are concurrent if and only if
`(U, X)`, `(V, Y)`, `(W, Z)` are pairs of an involution on `M`. -/
theorem fregier_conic_involution_iff (h2 : (2 : K) ≠ 0)
    {M : Matrix (Fin 3) (Fin 3) K} (hMsym : M.IsSymm) (hMdet : M.det ≠ 0)
    {O U V W X Y Z : Fin 3 → K}
    (hO : IsOnConic M O) (hU : IsOnConic M U) (hV : IsOnConic M V) (hW : IsOnConic M W)
    (hX : IsOnConic M X) (hY : IsOnConic M Y) (hZ : IsOnConic M Z)
    (hUO : U ⨯₃ O ≠ 0) (hVO : V ⨯₃ O ≠ 0) (hWO : W ⨯₃ O ≠ 0)
    (hXO : X ⨯₃ O ≠ 0) (hYO : Y ⨯₃ O ≠ 0) (hZO : Z ⨯₃ O ≠ 0)
    (hUX : U ⨯₃ X ≠ 0) (hVY : V ⨯₃ Y ≠ 0) (hWZ : W ⨯₃ Z ≠ 0) :
    AreConcurrent (U ⨯₃ X) (V ⨯₃ Y) (W ⨯₃ Z) ↔
      ArePencilInvolutionPairs O U X V Y W Z := by
  refine ⟨fun hconc ↦ ?_,
    concurrent_chords_of_conic_involution h2 hMsym hMdet hO hU hV hW hX hY hZ
      hUO hVO hWO hXO hYO hZO⟩
  have hO0 : O ≠ 0 := fun h0 ↦ hUO (by simp [h0])
  obtain ⟨P, μ, hPdet, hμ, hPeq⟩ := exists_congruence_veroneseConic h2 hMsym hMdet hO0 hO
  have hPPinv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hPdet)
  have hpar : ∀ A : Fin 3 → K, IsOnConic M A →
      ∃ (c : K) (v : Fin 2 → K), A = c • P.mulVec (veronese (v 0) (v 1)) := fun A hA ↦ by
    have hPB : P.mulVec (P⁻¹.mulVec A) = A := by rw [mulVec_mulVec, hPPinv, one_mulVec]
    have h' := (isOnConic_mulVec M P (P⁻¹.mulVec A)).mp (by rwa [hPB])
    rw [hPeq] at h'
    obtain ⟨c, s, t, hB⟩ := exists_smul_veronese_of_isOnConic h2
      ((isOnConic_smul_matrix_iff hμ).mp h')
    exact ⟨c, ![s, t], by rw [← hPB, hB, mulVec_smul]; rfl⟩
  obtain ⟨c₀, v₀, hO_eq⟩ := hpar O hO
  obtain ⟨c₁, v₁, hU_eq⟩ := hpar U hU
  obtain ⟨c'₁, v'₁, hX_eq⟩ := hpar X hX
  obtain ⟨c₂, v₂, hV_eq⟩ := hpar V hV
  obtain ⟨c'₂, v'₂, hY_eq⟩ := hpar Y hY
  obtain ⟨c₃, v₃, hW_eq⟩ := hpar W hW
  obtain ⟨c'₃, v'₃, hZ_eq⟩ := hpar Z hZ
  have hpair_ne : ∀ {A B : Fin 3 → K} {cA cB : K} {vA vB : Fin 2 → K},
      A = cA • P.mulVec (veronese (vA 0) (vA 1)) →
      B = cB • P.mulVec (veronese (vB 0) (vB 1)) → A ⨯₃ B ≠ 0 →
      cA ≠ 0 ∧ cB ≠ 0 ∧ detFinTwo vA vB ≠ 0 := by
    intro A B cA cB vA vB hA hB hAB
    have hcA : cA ≠ 0 := fun hc0 ↦ hAB (by simp [hA, hc0])
    have hcB : cB ≠ 0 := fun hc0 ↦ hAB (by simp [hB, hc0])
    have hvA : vA ≠ 0 := fun hv0 ↦ hAB (by
      have : veronese (vA 0) (vA 1) = 0 := by
        ext i; fin_cases i <;> simp [congrFun hv0 0, congrFun hv0 1]
      simp [hA, this])
    have hvB : vB ≠ 0 := fun hv0 ↦ hAB (by
      have : veronese (vB 0) (vB 1) = 0 := by
        ext i; fin_cases i <;> simp [congrFun hv0 0, congrFun hv0 1]
      simp [hB, this])
    have hver_ne : veronese (vA 0) (vA 1) ⨯₃ veronese (vB 0) (vB 1) ≠ 0 := fun hzero ↦
      hAB (by
        simp [hA, hB, map_smul, LinearMap.smul_apply, crossProduct_mulVec, hzero])
    exact ⟨hcA, hcB, (veronese_crossProduct_ne_zero_iff hvA hvB).mp hver_ne⟩
  obtain ⟨hc₁, hc'₁, h11'⟩ := hpair_ne hU_eq hX_eq hUX
  obtain ⟨hc₂, hc'₂, h22'⟩ := hpair_ne hV_eq hY_eq hVY
  obtain ⟨hc₃, hc'₃, h33'⟩ := hpair_ne hW_eq hZ_eq hWZ
  have hadj_det : P.adjugateᵀ.det ≠ 0 := by
    rw [Matrix.det_transpose, det_adjugate]
    simp only [Fintype.card_fin, Nat.add_one_sub_one]
    exact pow_ne_zero 2 hPdet
  rw [areConcurrent_iff, hU_eq, hX_eq, hV_eq, hY_eq, hW_eq, hZ_eq] at hconc
  simp only [map_smul, LinearMap.smul_apply, smul_smul, crossProduct_mulVec] at hconc
  rw [det_smul_row3, det_mulVec_rows, det_cross_veronese_chords] at hconc
  have hcoef :
      c₁ * c'₁ * (c₂ * c'₂) * (c₃ * c'₃) * (P.adjugateᵀ.det *
        (detFinTwo v₁ v'₁ * detFinTwo v₂ v'₂ * detFinTwo v₃ v'₃)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hc₁ hc'₁) (mul_ne_zero hc₂ hc'₂))
      (mul_ne_zero hc₃ hc'₃)) (mul_ne_zero hadj_det (mul_ne_zero (mul_ne_zero h11' h22') h33'))
  have hcore : (paramInvolutionMatrix v₁ v'₁ v₂ v'₂ v₃ v'₃).det = 0 := by
    have hmul :
        (c₁ * c'₁ * (c₂ * c'₂) * (c₃ * c'₃) * (P.adjugateᵀ.det *
          (detFinTwo v₁ v'₁ * detFinTwo v₂ v'₂ * detFinTwo v₃ v'₃))) *
        (paramInvolutionMatrix v₁ v'₁ v₂ v'₂ v₃ v'₃).det = 0 := by
      linear_combination hconc
    exact (mul_eq_zero.mp hmul).resolve_left hcoef
  rw [arePencilInvolutionPairs_iff, ← sub_eq_zero,
    hO_eq, hU_eq, hX_eq, hV_eq, hY_eq, hW_eq, hZ_eq]
  simp only [det_smul_row3, det_mulVec_rows]
  linear_combination
    (c₀ ^ 3 * c₁ * c'₁ * c₂ * c'₂ * c₃ * c'₃ * P.det ^ 3) *
      pencilInvolution_diff_veronese v₀ v₁ v'₁ v₂ v'₂ v₃ v'₃ -
    (c₀ ^ 3 * c₁ * c'₁ * c₂ * c'₂ * c₃ * c'₃ * P.det ^ 3 *
      (detFinTwo v₀ v₁ * detFinTwo v₀ v'₁ * detFinTwo v₀ v₂ * detFinTwo v₀ v'₂ *
        detFinTwo v₀ v₃ * detFinTwo v₀ v'₃)) * hcore

end FieldProjectiveInvolution

section RationalWitnesses

/-- Concrete non-degenerate rational witness for Desargues' involution theorem (A) on the
quadrangle `A' = (1, 1, 4)`, `B' = (1, 2, 1)`, `C' = (1, 3, 5)`, `D = (1, 0, 0)` and generic line
`l = (1, 2, -1)` (missing all four vertices, with pairwise distinct involution pairs
`U' ≠ X'`, `V' ≠ Y'`, `W' ≠ Z'`). -/
theorem desargues_involution_witness_rat :
    let A' : Fin 3 → ℚ := ![1, 1, 4]
    let B' : Fin 3 → ℚ := ![1, 2, 1]
    let C' : Fin 3 → ℚ := ![1, 3, 5]
    let D : Fin 3 → ℚ := ![1, 0, 0]
    let l : Fin 3 → ℚ := ![1, 2, -1]
    let U' := (B' ⨯₃ C') ⨯₃ l
    let V' := (A' ⨯₃ C') ⨯₃ l
    let W' := (A' ⨯₃ B') ⨯₃ l
    let X' := (D ⨯₃ A') ⨯₃ l
    let Y' := (D ⨯₃ B') ⨯₃ l
    let Z' := (D ⨯₃ C') ⨯₃ l
    dotProduct l D ≠ 0 ∧ dotProduct l A' ≠ 0 ∧ dotProduct l B' ≠ 0 ∧ dotProduct l C' ≠ 0 ∧
    U' ⨯₃ X' ≠ 0 ∧ V' ⨯₃ Y' ≠ 0 ∧ W' ⨯₃ Z' ≠ 0 ∧
    ArePencilInvolutionPairs D U' X' V' Y' W' Z' := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_,
    desargues_involution_universal_identity ![1, 1, 4] ![1, 2, 1] ![1, 3, 5] ![1, 0, 0] ![1, 2, -1]⟩
  · simp [dotProduct, Fin.sum_univ_three]
  · simp [dotProduct, Fin.sum_univ_three]; norm_num
  · simp [dotProduct, Fin.sum_univ_three]
  · simp [dotProduct, Fin.sum_univ_three]; norm_num
  · intro h; have := congrFun h 0; simp [cross_apply] at this; norm_num at this
  · intro h; have := congrFun h 0; simp [cross_apply] at this; norm_num at this
  · intro h; have := congrFun h 0; simp [cross_apply] at this; norm_num at this

/-- Concrete rational witness for Frégier's conic involution theorem (B) on the Veronese conic over
`ℚ`. -/
theorem fregier_conic_involution_witness_rat :
    let U : Fin 3 → ℚ := veronese 1 1
    let X : Fin 3 → ℚ := veronese 1 (-1)
    let V : Fin 3 → ℚ := veronese 2 1
    let Y : Fin 3 → ℚ := veronese (-2) 1
    let W : Fin 3 → ℚ := veronese 3 1
    let Z : Fin 3 → ℚ := veronese (-3) 1
    AreConcurrent (U ⨯₃ X) (V ⨯₃ Y) (W ⨯₃ Z) ∧
      ArePencilInvolutionPairs (veronese (0 : ℚ) 1) U X V Y W Z := by
  refine ⟨?_, ?_⟩
  · rw [areConcurrent_iff, det_row3]
    simp [veronese_def, cross_apply]
  · rw [arePencilInvolutionPairs_iff]
    simp [det_row3, veronese_def]
    norm_num

/-- Non-degeneracy check for `ArePencilInvolutionPairs` when `P₃ = P'₃`:
for the involution `(1, 1) ↔ (1, -1)` and `(2, 1) ↔ (-2, 1)` on the Veronese conic, the point
`veronese 1 2` is not a fixed point, so `ArePencilInvolutionPairs` evaluates to `False`. -/
example :
    let U : Fin 3 → ℚ := veronese 1 1
    let X : Fin 3 → ℚ := veronese 1 (-1)
    let V : Fin 3 → ℚ := veronese 2 1
    let Y : Fin 3 → ℚ := veronese (-2) 1
    let W : Fin 3 → ℚ := veronese 1 2
    ¬ ArePencilInvolutionPairs (veronese (0 : ℚ) 1) U X V Y W W := by
  dsimp only
  rw [arePencilInvolutionPairs_iff]
  simp [det_row3, veronese_def]
  norm_num

end RationalWitnesses

end Papers.arxiv_2311_15645
