module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Brodie A. J. Lawson, Kevin Burrage,
Kerrie Mengersen, and Rodrigo Weber dos Santos, "The Fisher Geometry and Geodesics of the
Multivariate Normals, without Differential Geometry", arXiv:2306.01278 (v1),
https://arxiv.org/abs/2306.01278v1. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Papers.arxiv_2306_01278.GeodesicEquations
public import TauCeti.Analysis.Matrix.CovariancePseudoInverse

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Eriksen's Augmented Matrix Exponential and Auxiliary Geodesic Operators

This module formalizes Eriksen's `(2d + 1) × (2d + 1)` augmented matrix exponential representation
of multivariate normal (MVN) geodesics starting from the origin `(0, 1)`
(`\eqref{MVNgeodesic_solution_matrix}` in Section 2.2 of Lawson, Burrage, Mengersen, and dos
Santos, `arXiv:2306.01278v1`), together with
the extracted canonical-coordinate trajectory `mvnOriginCanonicalGeodesic`, the mean-covariance
geodesic `mvnOriginGeodesic`, the general basepoint geodesic `mvnGeodesicFrom`, the auxiliary
positive-semidefinite operator `G = (B² + 2 x xᵀ)^{1/2}`, the matrix hyperbolic functions
`mvnMatrixCosh` and `mvnMatrixSinh`, and the Moore–Penrose generalized-inverse absorption relations
`G G⁻ B = B`, `B G G⁻ = B`, and `(G G⁻) x = (G⁻ G) x = x`.

All theorems in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2306_01278.mvnEriksenGenerator`, `Papers.arxiv_2306_01278.mvnEriksenExp`,
  `Papers.arxiv_2306_01278.posDef_mvnEriksenExp`,
  `Papers.arxiv_2306_01278.mvnOriginCanonicalGeodesic`,
  `Papers.arxiv_2306_01278.mvnOriginGeodesic`, `Papers.arxiv_2306_01278.mvnGeodesicFrom`:
  Eriksen's augmented generator and matrix exponential, positive definiteness, and extracted
  canonical and mean-covariance geodesics.
- `Papers.arxiv_2306_01278.mvnGeodesicG2`, `Papers.arxiv_2306_01278.mvnGeodesicG`,
  `Papers.arxiv_2306_01278.mvnMatrixCosh`, `Papers.arxiv_2306_01278.mvnMatrixSinh`:
  auxiliary positive-semidefinite matrix `G = (B² + 2 x xᵀ)^{1/2}` and matrix hyperbolic cosine and
  sine.
- `Papers.arxiv_2306_01278.mvnGeodesicG_mul_pseudoInverse_mul_B`,
  `Papers.arxiv_2306_01278.mul_mvnGeodesicG_mul_pseudoInverse`,
  `Papers.arxiv_2306_01278.toEuclideanLin_mvnGeodesicG_mul_pseudoInverse`,
  `Papers.arxiv_2306_01278.toEuclideanLin_pseudoInverse_mul_mvnGeodesicG`: generalized-inverse
  absorption identities on `B` and `x`.

## Source correspondence

- `MVNgeodesics.tex`:
  - Auxiliary matrix `G² = B² + 2 x xᵀ` and generalized-inverse absorption laws:
    `\label{MVNgeodesic_solution}` (lines 233–241, `arXiv:2306.01278v1`).
  - Eriksen's `(2d + 1) × (2d + 1)` matrix exponential representation:
    `\label{MVNgeodesic_solution_matrix}` (lines 242–256, `arXiv:2306.01278v1`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_01278

open NormedSpace
open scoped Matrix MatrixOrder Matrix.Norms.Frobenius RealInnerProductSpace

/-! ### Eriksen's `(2d + 1) × (2d + 1)` augmented matrix exponential and origin geodesics -/

section EriksenExponential

/-- Eriksen's `(2d + 1) × (2d + 1)` augmented generator matrix
`[[-B, x, 0], [xᵀ, 0, -xᵀ], [0, -x, B]]` indexed by `ι ⊕ Unit ⊕ ι` for initial geodesic velocity
`(x, B)` at the MVN origin. -/
def mvnEriksenGenerator {ι : Type*} (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ) :
    Matrix (ι ⊕ Unit ⊕ ι) (ι ⊕ Unit ⊕ ι) ℝ :=
  Matrix.of fun r c ↦
    match r, c with
    | Sum.inl i, Sum.inl j => -B i j
    | Sum.inl i, Sum.inr (Sum.inl ()) => x i
    | Sum.inl _, Sum.inr (Sum.inr _) => 0
    | Sum.inr (Sum.inl ()), Sum.inl j => x j
    | Sum.inr (Sum.inl ()), Sum.inr (Sum.inl ()) => 0
    | Sum.inr (Sum.inl ()), Sum.inr (Sum.inr j) => -x j
    | Sum.inr (Sum.inr _), Sum.inl _ => 0
    | Sum.inr (Sum.inr i), Sum.inr (Sum.inl ()) => -x i
    | Sum.inr (Sum.inr i), Sum.inr (Sum.inr j) => B i j

/-- Defining formula for `mvnEriksenGenerator`. -/
theorem mvnEriksenGenerator_def {ι : Type*} (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ) :
    mvnEriksenGenerator x B =
      Matrix.of fun r c ↦
        match r, c with
        | Sum.inl i, Sum.inl j => -B i j
        | Sum.inl i, Sum.inr (Sum.inl ()) => x i
        | Sum.inl _, Sum.inr (Sum.inr _) => 0
        | Sum.inr (Sum.inl ()), Sum.inl j => x j
        | Sum.inr (Sum.inl ()), Sum.inr (Sum.inl ()) => 0
        | Sum.inr (Sum.inl ()), Sum.inr (Sum.inr j) => -x j
        | Sum.inr (Sum.inr _), Sum.inl _ => 0
        | Sum.inr (Sum.inr i), Sum.inr (Sum.inl ()) => -x i
        | Sum.inr (Sum.inr i), Sum.inr (Sum.inr j) => B i j := by rfl

@[simp, grind =]
theorem mvnEriksenGenerator_inl_inl {ι : Type*} (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ)
    (i j : ι) : mvnEriksenGenerator x B (Sum.inl i) (Sum.inl j) = -B i j := by rfl

@[simp, grind =]
theorem mvnEriksenGenerator_inl_mid {ι : Type*} (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ)
    (i : ι) : mvnEriksenGenerator x B (Sum.inl i) (Sum.inr (Sum.inl ())) = x i := by rfl

@[simp, grind =]
theorem mvnEriksenGenerator_inl_inr {ι : Type*} (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ)
    (i j : ι) : mvnEriksenGenerator x B (Sum.inl i) (Sum.inr (Sum.inr j)) = 0 := by rfl

@[simp, grind =]
theorem mvnEriksenGenerator_mid_inl {ι : Type*} (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ)
    (j : ι) : mvnEriksenGenerator x B (Sum.inr (Sum.inl ())) (Sum.inl j) = x j := by rfl

@[simp, grind =]
theorem mvnEriksenGenerator_mid_mid {ι : Type*} (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ) :
    mvnEriksenGenerator x B (Sum.inr (Sum.inl ())) (Sum.inr (Sum.inl ())) = 0 := by rfl

@[simp, grind =]
theorem mvnEriksenGenerator_mid_inr {ι : Type*} (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ)
    (j : ι) : mvnEriksenGenerator x B (Sum.inr (Sum.inl ())) (Sum.inr (Sum.inr j)) = -x j := by rfl

@[simp, grind =]
theorem mvnEriksenGenerator_inr_inl {ι : Type*} (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ)
    (i j : ι) : mvnEriksenGenerator x B (Sum.inr (Sum.inr i)) (Sum.inl j) = 0 := by rfl

@[simp, grind =]
theorem mvnEriksenGenerator_inr_mid {ι : Type*} (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ)
    (i : ι) : mvnEriksenGenerator x B (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inl ())) = -x i := by rfl

@[simp, grind =]
theorem mvnEriksenGenerator_inr_inr {ι : Type*} (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ)
    (i j : ι) : mvnEriksenGenerator x B (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr j)) = B i j := by
  rfl

@[simp, grind =]
theorem mvnEriksenGenerator_zero {ι : Type*} :
    mvnEriksenGenerator (0 : EuclideanSpace ℝ ι) (0 : Matrix ι ι ℝ) = 0 := by
  ext r c
  rcases r with i | ⟨⟨⟩⟩ | i <;> rcases c with j | ⟨⟨⟩⟩ | j <;> simp

@[simp, grind =]
theorem mvnEriksenGenerator_smul {ι : Type*} (s : ℝ) (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ) :
    mvnEriksenGenerator (s • x) (s • B) = s • mvnEriksenGenerator x B := by
  ext r c
  rcases r with i | ⟨⟨⟩⟩ | i <;> rcases c with j | ⟨⟨⟩⟩ | j <;> simp [mul_neg]

@[simp, grind =]
theorem mvnEriksenGenerator_add {ι : Type*} (x₁ x₂ : EuclideanSpace ℝ ι) (B₁ B₂ : Matrix ι ι ℝ) :
    mvnEriksenGenerator (x₁ + x₂) (B₁ + B₂) =
      mvnEriksenGenerator x₁ B₁ + mvnEriksenGenerator x₂ B₂ := by
  ext r c
  rcases r with i | ⟨⟨⟩⟩ | i <;> rcases c with j | ⟨⟨⟩⟩ | j <;> simp only [Matrix.add_apply,
    PiLp.add_apply, mvnEriksenGenerator_inl_inl, mvnEriksenGenerator_inl_mid,
    mvnEriksenGenerator_inl_inr, mvnEriksenGenerator_mid_inl, mvnEriksenGenerator_mid_mid,
    mvnEriksenGenerator_mid_inr, mvnEriksenGenerator_inr_inl, mvnEriksenGenerator_inr_mid,
    mvnEriksenGenerator_inr_inr] <;> ring

/-- When `B` is symmetric, `mvnEriksenGenerator x B` is symmetric. -/
theorem isSymm_mvnEriksenGenerator {ι : Type*} {B : Matrix ι ι ℝ} (hB : B.IsSymm)
    (x : EuclideanSpace ℝ ι) : (mvnEriksenGenerator x B).IsSymm := by
  ext r c
  rcases r with i | ⟨⟨⟩⟩ | i <;> rcases c with j | ⟨⟨⟩⟩ | j
  · exact congrArg Neg.neg (hB.apply i j)
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact hB.apply i j

section EriksenFintype

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Eriksen's augmented matrix exponential `exp(t • mvnEriksenGenerator x B)`. -/
def mvnEriksenExp (t : ℝ) (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ) :
    Matrix (ι ⊕ Unit ⊕ ι) (ι ⊕ Unit ⊕ ι) ℝ :=
  NormedSpace.exp (t • mvnEriksenGenerator x B)

/-- Defining formula for `mvnEriksenExp`. -/
theorem mvnEriksenExp_def (t : ℝ) (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ) :
    mvnEriksenExp t x B = NormedSpace.exp (t • mvnEriksenGenerator x B) := by rfl

@[simp, grind =]
theorem mvnEriksenExp_zero (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ) :
    mvnEriksenExp 0 x B = 1 := by
  simp [mvnEriksenExp]

/-- Scaling homogeneity of `mvnEriksenExp`: scaling the velocity `(x, B)` by `s` scales the time
parameter `t` by `s`. -/
theorem mvnEriksenExp_smul (t s : ℝ) (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ) :
    mvnEriksenExp t (s • x) (s • B) = mvnEriksenExp (t * s) x B := by
  rw [mvnEriksenExp_def, mvnEriksenGenerator_smul, smul_smul, ← mvnEriksenExp_def]

/-- When `B` is symmetric, `mvnEriksenExp t x B` is symmetric for all `t : ℝ`. -/
theorem isSymm_mvnEriksenExp {B : Matrix ι ι ℝ} (hB : B.IsSymm) (t : ℝ)
    (x : EuclideanSpace ℝ ι) : (mvnEriksenExp t x B).IsSymm :=
  ((isSymm_mvnEriksenGenerator hB x).smul t).exp

/-- Over `ℝ`, when `B` is symmetric, `mvnEriksenExp t x B` is Hermitian for all `t : ℝ`. -/
theorem isHermitian_mvnEriksenExp {B : Matrix ι ι ℝ} (hB : B.IsSymm) (t : ℝ)
    (x : EuclideanSpace ℝ ι) : (mvnEriksenExp t x B).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_mvnEriksenExp hB t x

/-- When `B` is symmetric, `mvnEriksenExp t x B` is positive definite for all `t : ℝ`. -/
theorem posDef_mvnEriksenExp {B : Matrix ι ι ℝ} (hB : B.IsSymm) (t : ℝ)
    (x : EuclideanSpace ℝ ι) : (mvnEriksenExp t x B).PosDef := by
  let A := mvnEriksenGenerator x B
  let M := NormedSpace.exp ((t / 2) • A)
  have hMsymm : M.IsSymm := ((isSymm_mvnEriksenGenerator hB x).smul (t / 2)).exp
  have hMstar : star M = M := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, hMsymm.eq]
  have hexp : mvnEriksenExp t x B = star M * 1 * M := by
    have ht : t • A = (t / 2) • A + (t / 2) • A := by rw [← add_smul]; ring_nf
    rw [mvnEriksenExp_def, ht, Matrix.exp_add_of_commute _ _ (Commute.refl _), hMstar, mul_one]
  rw [hexp]
  exact (Matrix.IsUnit.posDef_star_left_conjugate_iff (Matrix.isUnit_exp _)).mpr Matrix.PosDef.one

/-- Canonical precision coordinates `(δ(t), Δ(t))` of the origin MVN geodesic with initial velocity
`(x, B)`, read off from the `(inl, inr (inl ()))` and `(inl, inl)` blocks of `mvnEriksenExp t x B`.
-/
def mvnOriginCanonicalGeodesic (t : ℝ) (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ) :
    EuclideanSpace ℝ ι × Matrix ι ι ℝ :=
  (WithLp.toLp 2 (fun i ↦ mvnEriksenExp t x B (Sum.inl i) (Sum.inr (Sum.inl ()))),
    (mvnEriksenExp t x B).submatrix Sum.inl Sum.inl)

/-- Defining formula for `mvnOriginCanonicalGeodesic`. -/
theorem mvnOriginCanonicalGeodesic_def (t : ℝ) (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ) :
    mvnOriginCanonicalGeodesic t x B =
      (WithLp.toLp 2 (fun i ↦ mvnEriksenExp t x B (Sum.inl i) (Sum.inr (Sum.inl ()))),
        (mvnEriksenExp t x B).submatrix Sum.inl Sum.inl) := by rfl

@[simp, grind =]
theorem mvnOriginCanonicalGeodesic_fst_apply (t : ℝ) (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ)
    (i : ι) :
    (mvnOriginCanonicalGeodesic t x B).1 i =
      mvnEriksenExp t x B (Sum.inl i) (Sum.inr (Sum.inl ())) := by rfl

@[simp, grind =]
theorem mvnOriginCanonicalGeodesic_snd_apply (t : ℝ) (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ)
    (i j : ι) :
    (mvnOriginCanonicalGeodesic t x B).2 i j = mvnEriksenExp t x B (Sum.inl i) (Sum.inl j) := by
  rfl

/-- Submatrix representation of `(mvnOriginCanonicalGeodesic t x B).2`. -/
theorem mvnOriginCanonicalGeodesic_snd_eq_submatrix (t : ℝ) (x : EuclideanSpace ℝ ι)
    (B : Matrix ι ι ℝ) :
    (mvnOriginCanonicalGeodesic t x B).2 = (mvnEriksenExp t x B).submatrix Sum.inl Sum.inl := by
  rfl

@[simp, grind =]
theorem mvnOriginCanonicalGeodesic_zero (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ) :
    mvnOriginCanonicalGeodesic 0 x B = (0, 1) := by
  refine Prod.ext ?_ ?_
  · ext i; simp [mvnOriginCanonicalGeodesic]
  · ext i j; simp [mvnOriginCanonicalGeodesic, Matrix.one_apply]

/-- Scaling homogeneity of `mvnOriginCanonicalGeodesic`. -/
theorem mvnOriginCanonicalGeodesic_smul (t s : ℝ) (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ) :
    mvnOriginCanonicalGeodesic t (s • x) (s • B) = mvnOriginCanonicalGeodesic (t * s) x B := by
  simp only [mvnOriginCanonicalGeodesic_def, mvnEriksenExp_smul]

/-- At zero initial velocity `(0, 0)`, `mvnOriginCanonicalGeodesic t 0 0` stays at `(0, 1)`. -/
@[simp, grind =]
theorem mvnOriginCanonicalGeodesic_zero_vel (t : ℝ) :
    mvnOriginCanonicalGeodesic t (0 : EuclideanSpace ℝ ι) (0 : Matrix ι ι ℝ) = (0, 1) := by
  have h := mvnOriginCanonicalGeodesic_smul t 0 (0 : EuclideanSpace ℝ ι) (0 : Matrix ι ι ℝ)
  simpa only [zero_smul, mul_zero, mvnOriginCanonicalGeodesic_zero] using h

/-- When `B` is symmetric, the canonical precision matrix `(mvnOriginCanonicalGeodesic t x B).2` is
symmetric. -/
theorem isSymm_mvnOriginCanonicalGeodesic_snd {B : Matrix ι ι ℝ} (hB : B.IsSymm) (t : ℝ)
    (x : EuclideanSpace ℝ ι) : (mvnOriginCanonicalGeodesic t x B).2.IsSymm := by
  ext i j
  exact (isSymm_mvnEriksenExp hB t x).apply (Sum.inl i) (Sum.inl j)

/-- When `B` is symmetric, the canonical precision matrix `(mvnOriginCanonicalGeodesic t x B).2` is
positive definite (as the top-left principal block of positive-definite `mvnEriksenExp t x B`). -/
theorem posDef_mvnOriginCanonicalGeodesic_snd {B : Matrix ι ι ℝ} (hB : B.IsSymm) (t : ℝ)
    (x : EuclideanSpace ℝ ι) : (mvnOriginCanonicalGeodesic t x B).2.PosDef :=
  (posDef_mvnEriksenExp hB t x).submatrix Sum.inl_injective

/-- Mean-covariance trajectory `(μ(t), Σ(t)) = (Δ(t)⁻¹ δ(t), Δ(t)⁻¹)` of the MVN geodesic starting
at the origin `(0, 1)` with initial velocity `(x, B)`. -/
def mvnOriginGeodesic (t : ℝ) (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ) :
    EuclideanSpace ℝ ι × Matrix ι ι ℝ :=
  mvnFromCanonicalCoord (mvnOriginCanonicalGeodesic t x B)

/-- Defining formula for `mvnOriginGeodesic`. -/
theorem mvnOriginGeodesic_def (t : ℝ) (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ) :
    mvnOriginGeodesic t x B = mvnFromCanonicalCoord (mvnOriginCanonicalGeodesic t x B) := by rfl

/-- Mean component of `mvnOriginGeodesic` in terms of `mvnOriginCanonicalGeodesic`. -/
theorem mvnOriginGeodesic_fst (t : ℝ) (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ) :
    (mvnOriginGeodesic t x B).1 =
      (mvnOriginCanonicalGeodesic t x B).2⁻¹.toEuclideanLin
        (mvnOriginCanonicalGeodesic t x B).1 := by
  rw [mvnOriginGeodesic_def, mvnFromCanonicalCoord_fst]

/-- Covariance component of `mvnOriginGeodesic` as the inverse of
`(mvnOriginCanonicalGeodesic t x B).2`. -/
theorem mvnOriginGeodesic_snd (t : ℝ) (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ) :
    (mvnOriginGeodesic t x B).2 = (mvnOriginCanonicalGeodesic t x B).2⁻¹ := by
  rw [mvnOriginGeodesic_def, mvnFromCanonicalCoord_snd]

@[simp, grind =]
theorem mvnOriginGeodesic_zero (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ) :
    mvnOriginGeodesic 0 x B = (0, 1) := by
  refine Prod.ext ?_ ?_
  · simp [mvnOriginGeodesic_def]
  · simp [mvnOriginGeodesic_def]

@[simp, grind =]
theorem mvnOriginGeodesic_zero_vel (t : ℝ) :
    mvnOriginGeodesic t (0 : EuclideanSpace ℝ ι) (0 : Matrix ι ι ℝ) = (0, 1) := by
  rw [mvnOriginGeodesic_def, mvnOriginCanonicalGeodesic_zero_vel]
  refine Prod.ext ?_ ?_ <;> simp

/-- Scaling homogeneity of `mvnOriginGeodesic` (`\mathcal{G}(t (s • v)) = \mathcal{G}((t * s) v)`).
-/
theorem mvnOriginGeodesic_smul (t s : ℝ) (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ) :
    mvnOriginGeodesic t (s • x) (s • B) = mvnOriginGeodesic (t * s) x B := by
  rw [mvnOriginGeodesic_def, mvnOriginCanonicalGeodesic_smul, ← mvnOriginGeodesic_def]

/-- When `B` is symmetric, the covariance `(mvnOriginGeodesic t x B).2` is positive definite for all
`t : ℝ`. -/
theorem posDef_mvnOriginGeodesic_snd {B : Matrix ι ι ℝ} (hB : B.IsSymm) (t : ℝ)
    (x : EuclideanSpace ℝ ι) : (mvnOriginGeodesic t x B).2.PosDef := by
  rw [mvnOriginGeodesic_def, mvnFromCanonicalCoord_snd]
  exact (posDef_mvnOriginCanonicalGeodesic_snd hB t x).inv

/-- When `B` is symmetric, `(mvnOriginGeodesic t x B).2` is symmetric. -/
theorem isSymm_mvnOriginGeodesic_snd {B : Matrix ι ι ℝ} (hB : B.IsSymm) (t : ℝ)
    (x : EuclideanSpace ℝ ι) : (mvnOriginGeodesic t x B).2.IsSymm := by
  rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (posDef_mvnOriginGeodesic_snd hB t x).isHermitian

/-- When `B` is symmetric, converting `mvnOriginGeodesic t x B` to canonical precision coordinates
recovers `mvnOriginCanonicalGeodesic t x B`. -/
theorem mvnCanonicalCoord_mvnOriginGeodesic {B : Matrix ι ι ℝ} (hB : B.IsSymm) (t : ℝ)
    (x : EuclideanSpace ℝ ι) :
    mvnCanonicalCoord (mvnOriginGeodesic t x B) = mvnOriginCanonicalGeodesic t x B := by
  have hΔ : IsUnit (mvnOriginCanonicalGeodesic t x B).2 :=
    (Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (posDef_mvnOriginCanonicalGeodesic_snd hB t x).det_pos.ne')
  exact mvnCanonicalCoord_mvnFromCanonicalCoord hΔ

/-- General MVN geodesic starting from `(μ₀, S₀)` (parameterized via the origin-mapping matrix
`mvnOriginMatrix S₀ R`) with whitened initial velocity `(x, B)`. -/
def mvnGeodesicFrom (μ₀ : EuclideanSpace ℝ ι) (S₀ R : Matrix ι ι ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ) : EuclideanSpace ℝ ι × Matrix ι ι ℝ :=
  mvnAffineParam (mvnOriginMatrix S₀ R) μ₀ (mvnOriginGeodesic t x B)

/-- Defining formula for `mvnGeodesicFrom`. -/
theorem mvnGeodesicFrom_def (μ₀ : EuclideanSpace ℝ ι) (S₀ R : Matrix ι ι ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ) :
    mvnGeodesicFrom μ₀ S₀ R t x B =
      mvnAffineParam (mvnOriginMatrix S₀ R) μ₀ (mvnOriginGeodesic t x B) := by rfl

/-- At `t = 0`, `mvnGeodesicFrom μ₀ S₀ R 0 x B` starts at `(μ₀, S₀)` whenever `S₀` is positive
definite and `R` is orthogonal. -/
theorem mvnGeodesicFrom_zero (μ₀ : EuclideanSpace ℝ ι) {S₀ R : Matrix ι ι ℝ} (hS₀ : S₀.PosDef)
    (hR : R ∈ Matrix.orthogonalGroup ι ℝ) (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ) :
    mvnGeodesicFrom μ₀ S₀ R 0 x B = (μ₀, S₀) := by
  rw [mvnGeodesicFrom_def, mvnOriginGeodesic_zero]
  exact mvnAffineParam_mvnOriginMatrix_origin μ₀ hS₀ hR

/-- Scaling homogeneity of `mvnGeodesicFrom`. -/
theorem mvnGeodesicFrom_smul (μ₀ : EuclideanSpace ℝ ι) (S₀ R : Matrix ι ι ℝ) (t s : ℝ)
    (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ) :
    mvnGeodesicFrom μ₀ S₀ R t (s • x) (s • B) = mvnGeodesicFrom μ₀ S₀ R (t * s) x B := by
  rw [mvnGeodesicFrom_def, mvnOriginGeodesic_smul, ← mvnGeodesicFrom_def]

/-- Positive definiteness of the covariance along `mvnGeodesicFrom`. -/
theorem posDef_mvnGeodesicFrom_snd (μ₀ : EuclideanSpace ℝ ι) {S₀ R : Matrix ι ι ℝ}
    (hS₀ : S₀.PosDef) (hR : R ∈ Matrix.orthogonalGroup ι ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ ι) {B : Matrix ι ι ℝ} (hB : B.IsSymm) :
    (mvnGeodesicFrom μ₀ S₀ R t x B).2.PosDef :=
  posDef_mvnAffineParam_snd (isUnit_mvnOriginMatrix hS₀ hR) μ₀
    (posDef_mvnOriginGeodesic_snd hB t x)

end EriksenFintype

end EriksenExponential

/-! ### Auxiliary operator `G = (B² + 2 x xᵀ)^{1/2}`, matrix `cosh`/`sinh`, and absorption laws -/

section AuxiliaryOperators

/-- The auxiliary positive-semidefinite matrix `G² = B² + 2 x xᵀ` governing the closed-form origin
geodesic equations. -/
def mvnGeodesicG2 {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ) :
    Matrix ι ι ℝ :=
  B * B + (2 : ℝ) • mvnOuter x x

/-- Defining formula for `mvnGeodesicG2`. -/
theorem mvnGeodesicG2_def {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ) :
    mvnGeodesicG2 x B = B * B + (2 : ℝ) • mvnOuter x x := by rfl

/-- When `B` is symmetric, `mvnGeodesicG2 x B` is symmetric. -/
theorem isSymm_mvnGeodesicG2 {ι : Type*} [Fintype ι] {B : Matrix ι ι ℝ} (hB : B.IsSymm)
    (x : EuclideanSpace ℝ ι) : (mvnGeodesicG2 x B).IsSymm := by
  rw [mvnGeodesicG2_def]
  exact (by simp only [Matrix.IsSymm, Matrix.transpose_mul, hB.eq] : (B * B).IsSymm).add
    ((isSymm_mvnOuter_self x).smul 2)

/-- When `B` is symmetric, `mvnGeodesicG2 x B` is positive semidefinite. -/
theorem posSemidef_mvnGeodesicG2 {ι : Type*} [Fintype ι] {B : Matrix ι ι ℝ} (hB : B.IsSymm)
    (x : EuclideanSpace ℝ ι) : (mvnGeodesicG2 x B).PosSemidef := by
  rw [mvnGeodesicG2_def]
  have hBB : (B * B).PosSemidef := by
    have hEq : B * B = Bᴴ * B := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, hB.eq]
    rw [hEq]
    exact Matrix.posSemidef_conjTranspose_mul_self B
  exact hBB.add ((posSemidef_mvnOuter_self x).smul (by norm_num))

section HyperbolicFintype

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The positive-semidefinite matrix square root `G = (B² + 2 x xᵀ)^{1/2}`. -/
def mvnGeodesicG (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  CFC.sqrt (mvnGeodesicG2 x B)

/-- Defining formula for `mvnGeodesicG`. -/
theorem mvnGeodesicG_def (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ) :
    mvnGeodesicG x B = CFC.sqrt (mvnGeodesicG2 x B) := by rfl

/-- `mvnGeodesicG x B` is positive semidefinite for all `x` and `B`. -/
theorem posSemidef_mvnGeodesicG (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ) :
    (mvnGeodesicG x B).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (mvnGeodesicG2 x B))

/-- `mvnGeodesicG x B` is symmetric for all `x` and `B`. -/
theorem isSymm_mvnGeodesicG (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ) :
    (mvnGeodesicG x B).IsSymm := by
  rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (posSemidef_mvnGeodesicG x B).isHermitian

/-- When `B` is symmetric, `mvnGeodesicG x B * mvnGeodesicG x B = mvnGeodesicG2 x B`. -/
theorem mvnGeodesicG_mul_self {B : Matrix ι ι ℝ} (hB : B.IsSymm) (x : EuclideanSpace ℝ ι) :
    mvnGeodesicG x B * mvnGeodesicG x B = mvnGeodesicG2 x B :=
  CFC.sqrt_mul_sqrt_self (mvnGeodesicG2 x B) (posSemidef_mvnGeodesicG2 hB x).nonneg

/-- Matrix hyperbolic cosine `cosh(M) = (1 / 2) • (exp(M) + exp(-M))`. -/
def mvnMatrixCosh (M : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (2⁻¹ : ℝ) • (NormedSpace.exp M + NormedSpace.exp (-M))

/-- Matrix hyperbolic sine `sinh(M) = (1 / 2) • (exp(M) - exp(-M))`. -/
def mvnMatrixSinh (M : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (2⁻¹ : ℝ) • (NormedSpace.exp M - NormedSpace.exp (-M))

/-- Defining formula for `mvnMatrixCosh`. -/
theorem mvnMatrixCosh_def (M : Matrix ι ι ℝ) :
    mvnMatrixCosh M = (2⁻¹ : ℝ) • (NormedSpace.exp M + NormedSpace.exp (-M)) := by rfl

/-- Defining formula for `mvnMatrixSinh`. -/
theorem mvnMatrixSinh_def (M : Matrix ι ι ℝ) :
    mvnMatrixSinh M = (2⁻¹ : ℝ) • (NormedSpace.exp M - NormedSpace.exp (-M)) := by rfl

@[simp, grind =]
theorem mvnMatrixCosh_zero : mvnMatrixCosh (0 : Matrix ι ι ℝ) = 1 := by
  ext i j
  simp [mvnMatrixCosh, Matrix.one_apply]
  ring

@[simp, grind =]
theorem mvnMatrixSinh_zero : mvnMatrixSinh (0 : Matrix ι ι ℝ) = 0 := by
  simp [mvnMatrixSinh]

@[simp, grind =]
theorem mvnMatrixCosh_neg (M : Matrix ι ι ℝ) : mvnMatrixCosh (-M) = mvnMatrixCosh M := by
  simp [mvnMatrixCosh, add_comm]

@[simp, grind =]
theorem mvnMatrixSinh_neg (M : Matrix ι ι ℝ) : mvnMatrixSinh (-M) = -mvnMatrixSinh M := by
  rw [mvnMatrixSinh_def, mvnMatrixSinh_def, neg_neg, ← smul_neg, neg_sub]

/-- When `M` is symmetric, `mvnMatrixCosh M` is symmetric. -/
theorem isSymm_mvnMatrixCosh {M : Matrix ι ι ℝ} (hM : M.IsSymm) : (mvnMatrixCosh M).IsSymm :=
  (hM.exp.add hM.neg.exp).smul 2⁻¹

/-- When `M` is symmetric, `mvnMatrixSinh M` is symmetric. -/
theorem isSymm_mvnMatrixSinh {M : Matrix ι ι ℝ} (hM : M.IsSymm) : (mvnMatrixSinh M).IsSymm :=
  (hM.exp.sub hM.neg.exp).smul 2⁻¹

/-- Any matrix commuting with `M` commutes with `mvnMatrixCosh M`. -/
theorem commute_mvnMatrixCosh {A M : Matrix ι ι ℝ} (h : Commute A M) :
    Commute A (mvnMatrixCosh M) := by
  have h1 : Commute A (NormedSpace.exp M) := Commute.exp_right h
  have h2 : Commute A (NormedSpace.exp (-M)) := Commute.exp_right h.neg_right
  exact (h1.add_right h2).smul_right (2⁻¹ : ℝ)

/-- Any matrix commuting with `M` commutes with `mvnMatrixSinh M`. -/
theorem commute_mvnMatrixSinh {A M : Matrix ι ι ℝ} (h : Commute A M) :
    Commute A (mvnMatrixSinh M) := by
  have h1 : Commute A (NormedSpace.exp M) := Commute.exp_right h
  have h2 : Commute A (NormedSpace.exp (-M)) := Commute.exp_right h.neg_right
  exact (h1.sub_right h2).smul_right (2⁻¹ : ℝ)

private lemma kernel_proj_mvnGeodesicG {B : Matrix ι ι ℝ} (hB : B.IsSymm)
    (x : EuclideanSpace ℝ ι) :
    (1 - mvnGeodesicG x B * (mvnGeodesicG x B).covariancePseudoInverse) * B = 0 ∧
      (1 - mvnGeodesicG x B * (mvnGeodesicG x B).covariancePseudoInverse).toEuclideanLin x = 0 := by
  let G := mvnGeodesicG x B
  let W := G.covariancePseudoInverse
  let Q := 1 - G * W
  have hGt : Gᵀ = G := isSymm_mvnGeodesicG x B
  have hGW_symm : (G * W).IsSymm := by
    rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact G.isHermitian_mul_covariancePseudoInverse
  have hQt : Qᵀ = Q := by simp [Q, hGW_symm.eq]
  have hQG : Q * G = 0 := by
    dsimp [Q]
    rw [Matrix.sub_mul, one_mul, G.mul_covariancePseudoInverse_mul (posSemidef_mvnGeodesicG x B),
      sub_self]
  have hGQ : G * Q = 0 := by
    have := congrArg Matrix.transpose hQG
    simpa only [Matrix.transpose_mul, hQt, hGt, Matrix.transpose_zero] using this
  have hQ_G2_Q : Q * mvnGeodesicG2 x B * Qᵀ = 0 := by
    rw [← mvnGeodesicG_mul_self hB x, hQt]
    calc Q * (G * G) * Q = (Q * G) * (G * Q) := by simp [Matrix.mul_assoc]
      _ = 0 := by rw [hQG, zero_mul]
  have hexp : Q * mvnGeodesicG2 x B * Qᵀ =
      (Q * B) * (Q * B)ᵀ + (2 : ℝ) • mvnOuter (Q.toEuclideanLin x) (Q.toEuclideanLin x) := by
    rw [mvnGeodesicG2_def, Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul, hB.eq,
      Matrix.mul_smul, Matrix.smul_mul, mul_mvnOuter, mvnOuter_mul, Matrix.transpose_transpose]
    simp [Matrix.mul_assoc]
  rw [hQ_G2_Q] at hexp
  have hdiag : ∀ i : ι,
      (∑ k, ((Q * B) i k) ^ 2) + 2 * (Q.toEuclideanLin x i) ^ 2 = 0 := fun i ↦ by
    have hii := congrArg (fun M : Matrix ι ι ℝ ↦ M i i) hexp.symm
    simpa only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
      mvnOuter_apply, smul_eq_mul, Matrix.zero_apply, ← sq] using hii
  constructor
  · ext i k
    have hi := hdiag i
    have hsum_nn : 0 ≤ ∑ j, ((Q * B) i j) ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    have hx_nn : 0 ≤ 2 * (Q.toEuclideanLin x i) ^ 2 := by positivity
    have hsum_zero : ∑ j, ((Q * B) i j) ^ 2 = 0 := by linarith
    have hk_le : ((Q * B) i k) ^ 2 ≤ ∑ j, ((Q * B) i j) ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ k)
    exact sq_eq_zero_iff.mp (le_antisymm (hk_le.trans_eq hsum_zero) (sq_nonneg _))
  · ext i
    have hi := hdiag i
    have hsum_nn : 0 ≤ ∑ j, ((Q * B) i j) ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    have hx_zero : (Q.toEuclideanLin x i) ^ 2 = 0 := by
      have : 0 ≤ (Q.toEuclideanLin x i) ^ 2 := sq_nonneg _
      linarith
    exact sq_eq_zero_iff.mp hx_zero

/-- Generalized-inverse absorption on `B` (`G G⁻ B = B`, Imai 2011 / line 240). -/
theorem mvnGeodesicG_mul_pseudoInverse_mul_B {B : Matrix ι ι ℝ} (hB : B.IsSymm)
    (x : EuclideanSpace ℝ ι) :
    mvnGeodesicG x B * (mvnGeodesicG x B).covariancePseudoInverse * B = B := by
  have h := (kernel_proj_mvnGeodesicG hB x).1
  rw [Matrix.sub_mul, one_mul, sub_eq_zero] at h
  exact h.symm

/-- Generalized-inverse right absorption on `B` (`B G G⁻ = B`, Imai 2011 / line 240). -/
theorem mul_mvnGeodesicG_mul_pseudoInverse {B : Matrix ι ι ℝ} (hB : B.IsSymm)
    (x : EuclideanSpace ℝ ι) :
    B * mvnGeodesicG x B * (mvnGeodesicG x B).covariancePseudoInverse = B := by
  have h := congrArg Matrix.transpose (mvnGeodesicG_mul_pseudoInverse_mul_B hB x)
  have hGW : (mvnGeodesicG x B * (mvnGeodesicG x B).covariancePseudoInverse)ᵀ =
      mvnGeodesicG x B * (mvnGeodesicG x B).covariancePseudoInverse := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (mvnGeodesicG x B).isHermitian_mul_covariancePseudoInverse
  rw [Matrix.transpose_mul, hB.eq, hGW, ← Matrix.mul_assoc] at h
  exact h

/-- Generalized-inverse absorption on `x` (`(G G⁻) x = x`, line 240). -/
theorem toEuclideanLin_mvnGeodesicG_mul_pseudoInverse {B : Matrix ι ι ℝ} (hB : B.IsSymm)
    (x : EuclideanSpace ℝ ι) :
    (mvnGeodesicG x B * (mvnGeodesicG x B).covariancePseudoInverse).toEuclideanLin x = x := by
  have h := (kernel_proj_mvnGeodesicG hB x).2
  rw [map_sub Matrix.toEuclideanLin, LinearMap.sub_apply, Matrix.toEuclideanLin,
    Matrix.toLpLin_one, LinearMap.id_apply, sub_eq_zero] at h
  exact h.symm

/-- Reversed generalized-inverse absorption on `x` (`(G⁻ G) x = x`, line 240). -/
theorem toEuclideanLin_pseudoInverse_mul_mvnGeodesicG {B : Matrix ι ι ℝ} (hB : B.IsSymm)
    (x : EuclideanSpace ℝ ι) :
    ((mvnGeodesicG x B).covariancePseudoInverse * mvnGeodesicG x B).toEuclideanLin x = x := by
  rw [(mvnGeodesicG x B).commute_covariancePseudoInverse.symm.eq]
  exact toEuclideanLin_mvnGeodesicG_mul_pseudoInverse hB x

end HyperbolicFintype

end AuxiliaryOperators

end Papers.arxiv_2306_01278

end
