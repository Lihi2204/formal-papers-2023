module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Blomquist, Scott R. West, Adam L.
   Binswanger, Maxime Theillard, "Stable nodal projection method on octree grids",
   arXiv:2306.09957 (v1), https://arxiv.org/abs/2306.09957v1, DOI:
   https://doi.org/10.1016/j.jcp.2023.112695. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Discrete Nodal Projection Operators and Iterated Limits

Formalization of the discrete projection operator properties and iterated nodal projection limits
for collocated incompressible Navier–Stokes solvers (using standard Lean axioms):

1. **Exact discrete projection**: `nodalProjection` ($I - G S D$) (covering both invertible
   $L = D G$ and pinned Laplacians), idempotence, exact divergence-freeness, symmetry when
   $D = -G^T$ and $S^T = S$, orthogonality, Pythagorean identity, and $L^2$-contraction on
   `EuclideanSpace ℝ E`.
2. **Iterated nodal projection limit & eigenspace characterization**: limit idempotence
   ($P_\infty^2 = P_\infty$, $P_\infty P_N = P_N P_\infty = P_\infty$), limit eigenvalues in
   $\{0, 1\}$, eigenvalue dichotomy ($\mu = 1$ or $\|\mu\| < 1$) and spectral projection action,
   $1$-eigenspace characterization under $\ker G_N = \{0\}$ or $G_N = -D_N^T$ with
   $L_N = -G_N^T G_N$, fixed-point and range characterization of $P_\infty$, preservation of
   symmetry in the limit, and a $2 \times 2$ counterexample demonstrating convergence to a
   non-symmetric (oblique) projection.

Ghosted-edge staggered projection and adaptive convergence analysis live in
`Papers.arxiv_2306_09957.GhostEdgeStability`.

## Main declarations

- `nodalProjection`, `nodalProjection_def`, `nodalProjection_mul_self`,
  `nodalProjection_inv_mul_self`, `mul_nodalProjection_eq_zero`,
  `mulVec_nodalProjection_eq_zero`, `isSymm_nodalProjection`, `isSymm_nodalProjection_inv`,
  `nodalProjection_orthog`, `nodalProjection_dotProduct_eq`, `nodalProjection_norm_sq_eq`,
  `nodalProjection_norm_le`, `l2_opNorm_nodalProjection_le_one`,
  `nodalProjection_inv_norm_sq_eq`, `nodalProjection_inv_norm_le`.
- `matrixPow_limit_idempotent`, `matrixPow_limit_eigenvalue_zero_or_one`,
  `matrixPow_limit_eigenvalue_dichotomy`, `nodalProjection_limit_idempotent`,
  `nodalProjection_limit_eigenvalue_zero_or_one`, `nodalProjection_eigenvalue_dichotomy`,
  `nodalProjection_mulVec_eq_self_of_mulVec_eq_zero`,
  `nodalProjection_pow_mulVec_eq_self_of_mulVec_eq_zero`,
  `nodalProjection_limit_mulVec_eq_self_of_mulVec_eq_zero`,
  `mulVec_eq_zero_of_nodalProjection_mulVec_eq_self_of_ker`,
  `mulVec_eq_zero_of_nodalProjection_mulVec_eq_self_of_transpose`,
  `nodalProjection_limit_fixed_iff_and_div_eq_zero`, `isSymm_of_tendsto_pow`,
  `isSymm_nodalProjection_limit`, `nodalProjection_limit_orthog_of_isSymm`,
  `exists_oblique_nodalProjection_limit_fin_two`.

## Source correspondence

- `main.tex`:
  - Section `\label{sec:generalstuff}` (`lines 253–273`): `nodalProjection`,
    `nodalProjection_mul_self`, `nodalProjection_inv_mul_self`, `mul_nodalProjection_eq_zero`,
    `isSymm_nodalProjection`, `nodalProjection_orthog`, `nodalProjection_dotProduct_eq`,
    `nodalProjection_norm_sq_eq`, `nodalProjection_norm_le`.
  - Section `\label{sec:pres_and_gen_prop}` (`lines 329–357`):
    `nodalProjection_limit_idempotent`, `nodalProjection_limit_eigenvalue_zero_or_one`,
    `nodalProjection_eigenvalue_dichotomy`,
    `nodalProjection_mulVec_eq_self_of_mulVec_eq_zero`,
    `mulVec_eq_zero_of_nodalProjection_mulVec_eq_self_of_ker`,
    `mulVec_eq_zero_of_nodalProjection_mulVec_eq_self_of_transpose`,
    `nodalProjection_limit_fixed_iff_and_div_eq_zero`, `isSymm_nodalProjection_limit`,
    `exists_oblique_nodalProjection_limit_fin_two`.

## Formalization Notes

- Statement discrepancy in Section `\label{sec:pres_and_gen_prop}` (`lines 342–356`): the paper
  states that if the iterated nodal projection converges then its limit is the canonical orthogonal
  projection onto the divergence-free subspace; without symmetry ($D = -G^T$ and $S^T = S$), the
  limit is a projection onto $\ker D_N$ that need not be symmetric/orthogonal, as witnessed by
  `exists_oblique_nodalProjection_limit_fin_two`.
-/

public section

namespace Papers.arxiv_2306_09957

open Filter
open scoped Matrix NNReal ENNReal Topology

/-! ### Exact discrete projection operator -/

private lemma map_mul_ringHom {m n p R R' : Type*} [Fintype n] [Semiring R] [Semiring R']
    (f : R →+* R') (A : Matrix m n R) (B : Matrix n p R) :
    (A * B).map f = A.map f * B.map f := by
  ext i j; simp [Matrix.mul_apply]

private lemma map_sub_ringHom {m n R R' : Type*} [Ring R] [Ring R'] (f : R →+* R')
    (A B : Matrix m n R) : (A - B).map f = A.map f - B.map f := by ext i j; simp

private lemma map_one_ringHom {n R R' : Type*} [DecidableEq n] [Ring R] [Ring R'] (f : R →+* R') :
    (1 : Matrix n n R).map f = 1 :=
  Matrix.map_one f f.map_zero f.map_one

private lemma map_mul_ofReal {m n p : Type*} [Fintype n] (A : Matrix m n ℝ) (B : Matrix n p ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal :=
  map_mul_ringHom Complex.ofRealHom A B

private lemma map_sub_ofReal {m n : Type*} (A B : Matrix m n ℝ) :
    (A - B).map Complex.ofReal = A.map Complex.ofReal - B.map Complex.ofReal :=
  map_sub_ringHom Complex.ofRealHom A B

private lemma map_one_ofReal {n : Type*} [DecidableEq n] :
    (1 : Matrix n n ℝ).map Complex.ofReal = 1 := map_one_ringHom Complex.ofRealHom

private lemma map_pow_ofReal {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (k : ℕ) :
    (A ^ k).map Complex.ofReal = (A.map Complex.ofReal) ^ k :=
  Matrix.map_pow A Complex.ofRealHom k

section NodalProjectionDef
variable {E N R : Type*} [Fintype N] [DecidableEq E] [Ring R]

/-- The discrete projection operator `1 - G * S * D` determined by a discrete gradient `G`,
a discrete Laplacian solver `S`, and a discrete divergence `D`. -/
def nodalProjection (G : Matrix E N R) (S : Matrix N N R) (D : Matrix N E R) : Matrix E E R :=
  1 - G * S * D

/-- Definitional expansion of `nodalProjection`. -/
theorem nodalProjection_def (G : Matrix E N R) (S : Matrix N N R) (D : Matrix N E R) :
    nodalProjection G S D = 1 - G * S * D := by rfl

/-- When the discrete gradient is zero, `nodalProjection` reduces to the identity matrix. -/
@[simp, grind =] theorem nodalProjection_zero_left (S : Matrix N N R) (D : Matrix N E R) :
    nodalProjection (0 : Matrix E N R) S D = 1 := by simp [nodalProjection_def]

/-- When the Laplacian solver is zero, `nodalProjection` reduces to the identity matrix. -/
@[simp, grind =] theorem nodalProjection_zero_mid (G : Matrix E N R) (D : Matrix N E R) :
    nodalProjection G (0 : Matrix N N R) D = 1 := by simp [nodalProjection_def]

/-- When the discrete divergence is zero, `nodalProjection` reduces to the identity matrix. -/
@[simp, grind =] theorem nodalProjection_zero_right (G : Matrix E N R) (S : Matrix N N R) :
    nodalProjection G S (0 : Matrix N E R) = 1 := by simp [nodalProjection_def]

/-- Mapping a ring homomorphism entrywise commutes with `nodalProjection`. -/
@[simp, grind =] theorem nodalProjection_map_ringHom {R' : Type*} [Ring R'] (f : R →+* R')
    (G : Matrix E N R) (S : Matrix N N R) (D : Matrix N E R) :
    (nodalProjection G S D).map f = nodalProjection (G.map f) (S.map f) (D.map f) := by
  rw [nodalProjection_def, nodalProjection_def, map_sub_ringHom, map_one_ringHom,
    map_mul_ringHom, map_mul_ringHom]

/-- Complexification `Matrix.map · Complex.ofReal` commutes with `nodalProjection`. -/
@[simp, grind =] theorem nodalProjection_map_ofReal (G : Matrix E N ℝ) (S : Matrix N N ℝ)
    (D : Matrix N E ℝ) :
    (nodalProjection G S D).map Complex.ofReal =
      nodalProjection (G.map Complex.ofReal) (S.map Complex.ofReal) (D.map Complex.ofReal) :=
  nodalProjection_map_ringHom Complex.ofRealHom G S D

/-- Matrix-vector application of `nodalProjection`: `(1 - G * S * D) *ᵥ u =
u - G *ᵥ (S *ᵥ (D *ᵥ u))`. -/
theorem nodalProjection_mulVec [Fintype E] (G : Matrix E N R) (S : Matrix N N R)
    (D : Matrix N E R) (u : E → R) :
    nodalProjection G S D *ᵥ u = u - G *ᵥ (S *ᵥ (D *ᵥ u)) := by
  rw [nodalProjection_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec]
end NodalProjectionDef

section NodalProjectionTranspose

variable {E N R : Type*} [Fintype N] [DecidableEq E] [CommRing R]

/-- Transposing `nodalProjection G S D` swaps and transposes the gradient and divergence. -/
@[simp, grind =] theorem nodalProjection_transpose (G : Matrix E N R) (S : Matrix N N R)
    (D : Matrix N E R) :
    (nodalProjection G S D)ᵀ = nodalProjection Dᵀ Sᵀ Gᵀ := by
  rw [nodalProjection_def, nodalProjection_def, Matrix.transpose_sub, Matrix.transpose_one,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc]

end NodalProjectionTranspose

section NodalProjectionAlgebra

variable {E N R : Type*} [Fintype E] [Fintype N] [DecidableEq E] [Ring R]

/-- **Idempotence of the exact discrete projection**: if the solver `S` satisfies
`D * G * S * D = D`, then `(nodalProjection G S D) * (nodalProjection G S D) =
nodalProjection G S D`. -/
theorem nodalProjection_mul_self {G : Matrix E N R} {S : Matrix N N R} {D : Matrix N E R}
    (hDGSD : D * G * S * D = D) :
    nodalProjection G S D * nodalProjection G S D = nodalProjection G S D := by
  rw [nodalProjection_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one]
  have hquad : G * S * D * (G * S * D) = G * S * D := by
    calc
      G * S * D * (G * S * D) = G * S * (D * G * S * D) := by simp only [Matrix.mul_assoc]
      _ = G * S * D := by rw [hDGSD]
  rw [hquad, sub_self, sub_zero]

/-- **Exact divergence-freeness (matrix form)**: if `D * G * S * D = D`, then
`D * nodalProjection G S D = 0`. -/
theorem mul_nodalProjection_eq_zero {G : Matrix E N R} {S : Matrix N N R} {D : Matrix N E R}
    (hDGSD : D * G * S * D = D) :
    D * nodalProjection G S D = 0 := by
  rw [nodalProjection_def, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, hDGSD, sub_self]

/-- **Exact divergence-freeness (vector form)**: if `D * G * S * D = D`, then every projected
field `nodalProjection G S D *ᵥ u` is exactly divergence-free under `D`. -/
theorem mulVec_nodalProjection_eq_zero {G : Matrix E N R} {S : Matrix N N R} {D : Matrix N E R}
    (hDGSD : D * G * S * D = D) (u : E → R) :
    D *ᵥ (nodalProjection G S D *ᵥ u) = 0 := by
  rw [Matrix.mulVec_mulVec, mul_nodalProjection_eq_zero hDGSD, Matrix.zero_mulVec]

end NodalProjectionAlgebra

section NodalProjectionUnitLaplacian

variable {E N R : Type*} [Fintype E] [Fintype N] [DecidableEq E] [DecidableEq N] [CommRing R]

omit [DecidableEq E] in
private lemma mul_mul_inv_mul_eq_self {G : Matrix E N R} {D : Matrix N E R}
    (hDG : IsUnit (D * G)) :
    D * G * (D * G)⁻¹ * D = D := by
  rw [Matrix.mul_nonsing_inv (D * G) ((D * G).isUnit_iff_isUnit_det.mp hDG), Matrix.one_mul]

/-- When `L = D * G` is a unit, `nodalProjection G (D * G)⁻¹ D` is idempotent. -/
theorem nodalProjection_inv_mul_self {G : Matrix E N R} {D : Matrix N E R}
    (hDG : IsUnit (D * G)) :
    nodalProjection G (D * G)⁻¹ D * nodalProjection G (D * G)⁻¹ D =
      nodalProjection G (D * G)⁻¹ D :=
  nodalProjection_mul_self (mul_mul_inv_mul_eq_self hDG)

/-- When `L = D * G` is a unit, `D * nodalProjection G (D * G)⁻¹ D = 0`. -/
theorem mul_nodalProjection_inv_eq_zero {G : Matrix E N R} {D : Matrix N E R}
    (hDG : IsUnit (D * G)) :
    D * nodalProjection G (D * G)⁻¹ D = 0 :=
  mul_nodalProjection_eq_zero (mul_mul_inv_mul_eq_self hDG)

/-- When `L = D * G` is a unit, every projected field `nodalProjection G (D * G)⁻¹ D *ᵥ u`
satisfies `D *ᵥ (nodalProjection G (D * G)⁻¹ D *ᵥ u) = 0`. -/
theorem mulVec_nodalProjection_inv_eq_zero {G : Matrix E N R} {D : Matrix N E R}
    (hDG : IsUnit (D * G)) (u : E → R) :
    D *ᵥ (nodalProjection G (D * G)⁻¹ D *ᵥ u) = 0 :=
  mulVec_nodalProjection_eq_zero (mul_mul_inv_mul_eq_self hDG) u

end NodalProjectionUnitLaplacian

section NodalProjectionSymmetry

variable {E N R : Type*} [Fintype N] [DecidableEq E] [CommRing R]

/-- **Symmetry of the discrete projection**: if `D = -Gᵀ` and `S` is symmetric, then
`nodalProjection G S D` is symmetric. -/
theorem isSymm_nodalProjection {G : Matrix E N R} {S : Matrix N N R} {D : Matrix N E R}
    (hD : D = -Gᵀ) (hS : S.IsSymm) :
    (nodalProjection G S D).IsSymm := by
  rw [Matrix.IsSymm, nodalProjection_transpose, hD, Matrix.transpose_neg,
    Matrix.transpose_transpose, hS.eq, nodalProjection_def, nodalProjection_def,
    Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg]

end NodalProjectionSymmetry

section NodalProjectionSymmInv

variable {E N R : Type*} [Fintype E] [Fintype N] [DecidableEq E] [DecidableEq N] [CommRing R]

/-- **Symmetry with inverse Laplacian**: when `D = -Gᵀ`, the Laplacian `D * G` is symmetric, and
hence `nodalProjection G (D * G)⁻¹ D` is symmetric. -/
theorem isSymm_nodalProjection_inv {G : Matrix E N R} {D : Matrix N E R} (hD : D = -Gᵀ) :
    (nodalProjection G (D * G)⁻¹ D).IsSymm := by
  refine isSymm_nodalProjection hD ?_
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hD, Matrix.transpose_mul, Matrix.transpose_neg,
    Matrix.transpose_transpose, Matrix.neg_mul, Matrix.mul_neg]

end NodalProjectionSymmInv

section NodalProjectionOrthog

variable {E N R : Type*} [Fintype E] [Fintype N] [DecidableEq E] [CommRing R]

/-- **Discrete Helmholtz–Hodge orthogonality**: if `D = -Gᵀ` and `D * G * S * D = D`, then the
projected field `P *ᵥ u` is orthogonal to the gradient correction `G *ᵥ (S *ᵥ (D *ᵥ u))`. -/
theorem nodalProjection_orthog {G : Matrix E N R} {S : Matrix N N R} {D : Matrix N E R}
    (hD : D = -Gᵀ) (hDGSD : D * G * S * D = D) (u : E → R) :
    (nodalProjection G S D *ᵥ u) ⬝ᵥ (G *ᵥ (S *ᵥ (D *ᵥ u))) = 0 := by
  have hGt : Gᵀ = -D := by rw [hD, neg_neg]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hGt, Matrix.neg_mulVec,
    mulVec_nodalProjection_eq_zero hDGSD u, neg_zero, zero_dotProduct]

/-- **Discrete Pythagorean identity**: if `D = -Gᵀ` and `D * G * S * D = D`, then
`(P *ᵥ u) ⬝ᵥ (P *ᵥ u) = u ⬝ᵥ u - (G *ᵥ (S *ᵥ (D *ᵥ u))) ⬝ᵥ (G *ᵥ (S *ᵥ (D *ᵥ u)))`. -/
theorem nodalProjection_dotProduct_eq {G : Matrix E N R} {S : Matrix N N R} {D : Matrix N E R}
    (hD : D = -Gᵀ) (hDGSD : D * G * S * D = D) (u : E → R) :
    (nodalProjection G S D *ᵥ u) ⬝ᵥ (nodalProjection G S D *ᵥ u) =
      u ⬝ᵥ u - (G *ᵥ (S *ᵥ (D *ᵥ u))) ⬝ᵥ (G *ᵥ (S *ᵥ (D *ᵥ u))) := by
  set p : E → R := nodalProjection G S D *ᵥ u
  set g : E → R := G *ᵥ (S *ᵥ (D *ᵥ u))
  have hu : u = p + g := by
    simp only [p, g, nodalProjection_mulVec, sub_add_cancel]
  have hpg : p ⬝ᵥ g = 0 := nodalProjection_orthog hD hDGSD u
  have hgp : g ⬝ᵥ p = 0 := by rw [dotProduct_comm, hpg]
  have hsum : u ⬝ᵥ u = p ⬝ᵥ p + g ⬝ᵥ g := by
    calc
      u ⬝ᵥ u = (p + g) ⬝ᵥ (p + g) := by rw [hu]
      _ = p ⬝ᵥ p + p ⬝ᵥ g + (g ⬝ᵥ p + g ⬝ᵥ g) := by
        rw [add_dotProduct, dotProduct_add, dotProduct_add]
      _ = p ⬝ᵥ p + g ⬝ᵥ g := by rw [hpg, hgp, add_zero, zero_add]
  exact eq_sub_of_add_eq hsum.symm

end NodalProjectionOrthog

section NodalProjectionEuclidean

variable {E N : Type*} [Fintype E] [Fintype N] [DecidableEq E]

private lemma norm_sq_euclideanSpace_eq_dotProduct {ι : Type*} [Fintype ι]
    (v : EuclideanSpace ℝ ι) :
    ‖v‖ ^ 2 = v.ofLp ⬝ᵥ v.ofLp := by
  rw [PiLp.norm_sq_eq_of_L2, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, sq]

/-- **Discrete Pythagorean norm identity on `EuclideanSpace ℝ E`**: if `D = -Gᵀ` and
`D * G * S * D = D`, then `‖P u‖^2 = ‖u‖^2 - ‖G (S (D u))‖^2`. -/
theorem nodalProjection_norm_sq_eq [DecidableEq N] {G : Matrix E N ℝ} {S : Matrix N N ℝ}
    {D : Matrix N E ℝ} (hD : D = -Gᵀ) (hDGSD : D * G * S * D = D) (u : EuclideanSpace ℝ E) :
    ‖(nodalProjection G S D).toEuclideanLin u‖ ^ 2 =
      ‖u‖ ^ 2 - ‖G.toEuclideanLin (S.toEuclideanLin (D.toEuclideanLin u))‖ ^ 2 := by
  rw [norm_sq_euclideanSpace_eq_dotProduct, norm_sq_euclideanSpace_eq_dotProduct,
    norm_sq_euclideanSpace_eq_dotProduct]
  have hp : ((nodalProjection G S D).toEuclideanLin u).ofLp =
      nodalProjection G S D *ᵥ u.ofLp := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hg : (G.toEuclideanLin (S.toEuclideanLin (D.toEuclideanLin u))).ofLp =
      G *ᵥ (S *ᵥ (D *ᵥ u.ofLp)) := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  rw [hp, hg]
  exact nodalProjection_dotProduct_eq hD hDGSD u.ofLp

/-- **Discrete `L²` contraction on `EuclideanSpace ℝ E`**: if `D = -Gᵀ` and `D * G * S * D = D`,
then `‖(nodalProjection G S D).toEuclideanLin u‖ ≤ ‖u‖`. -/
theorem nodalProjection_norm_le {G : Matrix E N ℝ} {S : Matrix N N ℝ} {D : Matrix N E ℝ}
    (hD : D = -Gᵀ) (hDGSD : D * G * S * D = D) (u : EuclideanSpace ℝ E) :
    ‖(nodalProjection G S D).toEuclideanLin u‖ ≤ ‖u‖ := by
  classical
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [nodalProjection_norm_sq_eq hD hDGSD u]
  exact sub_le_self _ (sq_nonneg _)

open scoped Matrix.Norms.L2Operator in
/-- **Euclidean operator norm bound**: if `D = -Gᵀ` and `D * G * S * D = D`, then
`‖nodalProjection G S D‖ ≤ 1` in the `L2Operator` norm. -/
theorem l2_opNorm_nodalProjection_le_one {G : Matrix E N ℝ} {S : Matrix N N ℝ}
    {D : Matrix N E ℝ} (hD : D = -Gᵀ) (hDGSD : D * G * S * D = D) :
    ‖nodalProjection G S D‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
  rw [one_mul]
  exact nodalProjection_norm_le hD hDGSD u

/-- Unit-Laplacian specialization of `nodalProjection_norm_sq_eq` when `D = -Gᵀ` and
`IsUnit (D * G)`. -/
theorem nodalProjection_inv_norm_sq_eq [DecidableEq N] {G : Matrix E N ℝ} {D : Matrix N E ℝ}
    (hD : D = -Gᵀ) (hDG : IsUnit (D * G)) (u : EuclideanSpace ℝ E) :
    ‖(nodalProjection G (D * G)⁻¹ D).toEuclideanLin u‖ ^ 2 =
      ‖u‖ ^ 2 - ‖G.toEuclideanLin ((D * G)⁻¹.toEuclideanLin (D.toEuclideanLin u))‖ ^ 2 :=
  nodalProjection_norm_sq_eq hD (mul_mul_inv_mul_eq_self hDG) u

/-- Unit-Laplacian specialization of `nodalProjection_norm_le` when `D = -Gᵀ` and
`IsUnit (D * G)`. -/
theorem nodalProjection_inv_norm_le [DecidableEq N] {G : Matrix E N ℝ} {D : Matrix N E ℝ}
    (hD : D = -Gᵀ) (hDG : IsUnit (D * G)) (u : EuclideanSpace ℝ E) :
    ‖(nodalProjection G (D * G)⁻¹ D).toEuclideanLin u‖ ≤ ‖u‖ :=
  nodalProjection_norm_le hD (mul_mul_inv_mul_eq_self hDG) u

end NodalProjectionEuclidean

/-! ### Iterated nodal projection limit and eigenspace characterization -/

private lemma continuous_map_ofReal {V : Type*} :
    Continuous (fun A : Matrix V V ℝ ↦ A.map Complex.ofReal) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  exact Complex.continuous_ofReal.comp ((continuous_apply j).comp (continuous_apply i))

private lemma continuous_mul_left_matrix {m n p R : Type*} [Fintype n] [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] (A : Matrix m n R) :
    Continuous (fun B : Matrix n p R ↦ A * B) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  simp only [Matrix.mul_apply]
  fun_prop

private lemma continuous_mul_right_matrix {m n p R : Type*} [Fintype n] [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] (B : Matrix n p R) :
    Continuous (fun A : Matrix m n R ↦ A * B) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  simp only [Matrix.mul_apply]
  fun_prop

section MatrixPowerLimits

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private lemma continuous_mulVec_const {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] (v : V → R) :
    Continuous (fun A : Matrix V V R ↦ A *ᵥ v) := by
  refine continuous_pi fun i ↦ ?_
  simp only [Matrix.mulVec, dotProduct]
  fun_prop

/-- **Limit idempotence of convergent matrix powers**: if `A ^ k → A_inf` as `k → ∞`, then
`A_inf * A_inf = A_inf`, `A_inf * A = A_inf`, and `A * A_inf = A_inf`. -/
theorem matrixPow_limit_idempotent {A A_inf : Matrix V V ℝ}
    (hlim : Tendsto (fun k : ℕ ↦ A ^ k) atTop (nhds A_inf)) :
    A_inf * A_inf = A_inf ∧ A_inf * A = A_inf ∧ A * A_inf = A_inf := by
  have hshift : Tendsto (fun k : ℕ ↦ A ^ (k + 1)) atTop (nhds A_inf) :=
    (tendsto_add_atTop_iff_nat 1).mpr hlim
  have hright : A_inf * A = A_inf := by
    have hmul : Tendsto (fun k : ℕ ↦ A ^ k * A) atTop (nhds (A_inf * A)) :=
      (continuous_mul_right_matrix A).tendsto A_inf |>.comp hlim
    simp_rw [← pow_succ] at hmul
    exact tendsto_nhds_unique hmul hshift
  have hleft : A * A_inf = A_inf := by
    have hmul : Tendsto (fun k : ℕ ↦ A * A ^ k) atTop (nhds (A * A_inf)) :=
      (continuous_mul_left_matrix A).tendsto A_inf |>.comp hlim
    simp_rw [← pow_succ'] at hmul
    exact tendsto_nhds_unique hmul hshift
  have hpow_inf : ∀ k : ℕ, A ^ k * A_inf = A_inf := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Matrix.mul_assoc, hleft, ih]
  have hidem : A_inf * A_inf = A_inf := by
    have hmul : Tendsto (fun k : ℕ ↦ A ^ k * A_inf) atTop (nhds (A_inf * A_inf)) :=
      (continuous_mul_right_matrix A_inf).tendsto A_inf |>.comp hlim
    simp_rw [hpow_inf] at hmul
    exact tendsto_nhds_unique hmul tendsto_const_nhds
  exact ⟨hidem, hright, hleft⟩

/-- Every complex eigenvalue of a convergent matrix power limit `A_inf` (with `A ^ k → A_inf`)
is either `0` or `1`. -/
theorem matrixPow_limit_eigenvalue_zero_or_one {A A_inf : Matrix V V ℝ}
    (hlim : Tendsto (fun k : ℕ ↦ A ^ k) atTop (nhds A_inf))
    {v : V → ℂ} {μ : ℂ} (hAv : (A_inf.map Complex.ofReal) *ᵥ v = μ • v) (hv : v ≠ 0) :
    μ = 0 ∨ μ = 1 := by
  have hidem : A_inf * A_inf = A_inf := (matrixPow_limit_idempotent hlim).1
  have hsq : (μ ^ 2) • v = μ • v := by
    calc
      (μ ^ 2) • v = μ • (μ • v) := by rw [sq, mul_smul]
      _ = μ • ((A_inf.map Complex.ofReal) *ᵥ v) := by rw [hAv]
      _ = (A_inf.map Complex.ofReal) *ᵥ (μ • v) := by rw [← Matrix.mulVec_smul]
      _ = (A_inf.map Complex.ofReal) *ᵥ ((A_inf.map Complex.ofReal) *ᵥ v) := by rw [hAv]
      _ = ((A_inf.map Complex.ofReal) * (A_inf.map Complex.ofReal)) *ᵥ v := by
        rw [Matrix.mulVec_mulVec]
      _ = ((A_inf * A_inf).map Complex.ofReal) *ᵥ v := by rw [← map_mul_ofReal]
      _ = (A_inf.map Complex.ofReal) *ᵥ v := by rw [hidem]
      _ = μ • v := hAv
  have hsub : (μ * (μ - 1)) • v = 0 := by
    have h1 : (μ ^ 2 - μ) • v = 0 := by rw [sub_smul, hsq, sub_self]
    rwa [show μ ^ 2 - μ = μ * (μ - 1) by ring] at h1
  have hprod : μ * (μ - 1) = 0 := (smul_eq_zero.mp hsub).resolve_right hv
  exact (mul_eq_zero.mp hprod).imp_right sub_eq_zero.mp

/-- **Eigenvalue limit dichotomy**: if `A ^ k → A_inf` and `(A.map Complex.ofReal) *ᵥ v = μ • v`
with `v ≠ 0`, then either `μ = 1` or `‖μ‖ < 1`, and
`(A_inf.map Complex.ofReal) *ᵥ v = (if μ = 1 then (1 : ℂ) else 0) • v`. -/
theorem matrixPow_limit_eigenvalue_dichotomy {A A_inf : Matrix V V ℝ}
    (hlim : Tendsto (fun k : ℕ ↦ A ^ k) atTop (nhds A_inf))
    {v : V → ℂ} {μ : ℂ} (hAv : (A.map Complex.ofReal) *ᵥ v = μ • v) (hv : v ≠ 0) :
    (μ = 1 ∨ ‖μ‖ < 1) ∧
      (A_inf.map Complex.ofReal) *ᵥ v = (if μ = 1 then (1 : ℂ) else 0) • v := by
  have hpow_map : ∀ k : ℕ, (A ^ k).map Complex.ofReal = (A.map Complex.ofReal) ^ k := fun k ↦
    Matrix.map_pow A Complex.ofRealHom k
  have hpow_v : ∀ k : ℕ, (A ^ k).map Complex.ofReal *ᵥ v = (μ ^ k) • v := fun k ↦ by
    rw [hpow_map k]
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hAv, smul_smul, pow_succ',
        mul_comm]
  have hlim_v : Tendsto (fun k : ℕ ↦ (μ ^ k) • v) atTop
      (nhds ((A_inf.map Complex.ofReal) *ᵥ v)) := by
    have h1 := ((continuous_mulVec_const v).comp continuous_map_ofReal).tendsto A_inf |>.comp hlim
    simpa only [Function.comp_def, hpow_v] using h1
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
  let c : ℂ := ((A_inf.map Complex.ofReal) *ᵥ v) i₀ * (v i₀)⁻¹
  have hcoord : Tendsto (fun k : ℕ ↦ μ ^ k * v i₀) atTop
      (nhds (((A_inf.map Complex.ofReal) *ᵥ v) i₀)) := by
    simpa [Function.comp_def, Pi.smul_apply, smul_eq_mul] using
      ((continuous_apply i₀).tendsto _).comp hlim_v
  have hpow_μ : Tendsto (fun k : ℕ ↦ μ ^ k) atTop (nhds c) := by
    simpa [c, mul_assoc, mul_inv_cancel₀ hi₀] using hcoord.mul_const (v i₀)⁻¹
  have hcm : c * μ = c := by
    have h1 : Tendsto (fun k : ℕ ↦ μ ^ k * μ) atTop (nhds (c * μ)) := hpow_μ.mul_const μ
    have h2 : Tendsto (fun k : ℕ ↦ μ ^ (k + 1)) atTop (nhds c) :=
      (tendsto_add_atTop_iff_nat 1).mpr hpow_μ
    simp_rw [← pow_succ] at h1
    exact tendsto_nhds_unique h1 h2
  by_cases hc : c = 0
  · rw [hc] at hpow_μ
    have hnorm : ‖μ‖ < 1 := tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp hpow_μ
    have hne : μ ≠ 1 := fun h1 ↦ by simp [h1] at hnorm
    have hlim0 : Tendsto (fun k : ℕ ↦ (μ ^ k) • v) atTop (nhds (0 : V → ℂ)) := by
      simpa using hpow_μ.smul_const v
    have hAinf0 : (A_inf.map Complex.ofReal) *ᵥ v = 0 := tendsto_nhds_unique hlim_v hlim0
    exact ⟨Or.inr hnorm, by simp [hne, hAinf0]⟩
  · have hμ1 : μ = 1 := mul_left_cancel₀ hc (hcm.trans (mul_one c).symm)
    have hlim1 : Tendsto (fun k : ℕ ↦ (μ ^ k) • v) atTop (nhds v) := by
      simp [hμ1]
    have hAinfv : (A_inf.map Complex.ofReal) *ᵥ v = v := tendsto_nhds_unique hlim_v hlim1
    exact ⟨Or.inl hμ1, by simp [hμ1, hAinfv]⟩

/-- **Symmetry preservation under power limits**: if `A` is symmetric and `A ^ k → A_inf`, then
the limit `A_inf` is symmetric (an orthogonal projection). -/
theorem isSymm_of_tendsto_pow {A A_inf : Matrix V V ℝ} (hS : A.IsSymm)
    (hlim : Tendsto (fun k : ℕ ↦ A ^ k) atTop (nhds A_inf)) :
    A_inf.IsSymm := by
  have hcont_t : Continuous (fun M : Matrix V V ℝ ↦ Mᵀ) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ (continuous_apply i).comp (continuous_apply j)
  have ht_lim : Tendsto (fun k : ℕ ↦ (A ^ k)ᵀ) atTop (nhds A_infᵀ) :=
    (hcont_t.tendsto A_inf).comp hlim
  have hpow_t : ∀ k : ℕ, (A ^ k)ᵀ = A ^ k := fun k ↦ by
    rw [Matrix.transpose_pow, hS.eq]
  simp_rw [hpow_t] at ht_lim
  exact tendsto_nhds_unique ht_lim hlim

end MatrixPowerLimits

section NodalProjectionIterated

variable {V N : Type*} [Fintype V] [Fintype N] [DecidableEq V]

/-- Limit idempotence specialized to `P_N = nodalProjection G_N S D_N`: if `P_N ^ k → P_inf`,
then `P_inf * P_inf = P_inf`, `P_inf * P_N = P_inf`, and `P_N * P_inf = P_inf`. -/
theorem nodalProjection_limit_idempotent {G_N : Matrix V N ℝ} {S : Matrix N N ℝ}
    {D_N : Matrix N V ℝ} {P_inf : Matrix V V ℝ}
    (hlim : Tendsto (fun k : ℕ ↦ (nodalProjection G_N S D_N) ^ k) atTop (nhds P_inf)) :
    P_inf * P_inf = P_inf ∧
      P_inf * nodalProjection G_N S D_N = P_inf ∧
      nodalProjection G_N S D_N * P_inf = P_inf :=
  matrixPow_limit_idempotent hlim

/-- Every complex eigenvalue of the iterated nodal projection limit `P_inf` (with
`(nodalProjection G_N S D_N) ^ k → P_inf`) is either `0` or `1`. -/
theorem nodalProjection_limit_eigenvalue_zero_or_one {G_N : Matrix V N ℝ} {S : Matrix N N ℝ}
    {D_N : Matrix N V ℝ} {P_inf : Matrix V V ℝ}
    (hlim : Tendsto (fun k : ℕ ↦ (nodalProjection G_N S D_N) ^ k) atTop (nhds P_inf))
    {v : V → ℂ} {μ : ℂ} (hPv : (P_inf.map Complex.ofReal) *ᵥ v = μ • v) (hv : v ≠ 0) :
    μ = 0 ∨ μ = 1 :=
  matrixPow_limit_eigenvalue_zero_or_one hlim hPv hv

/-- Eigenvalue dichotomy specialized to `P_N = nodalProjection G_N S D_N`. -/
theorem nodalProjection_eigenvalue_dichotomy {G_N : Matrix V N ℝ} {S : Matrix N N ℝ}
    {D_N : Matrix N V ℝ} {P_inf : Matrix V V ℝ}
    (hlim : Tendsto (fun k : ℕ ↦ (nodalProjection G_N S D_N) ^ k) atTop (nhds P_inf))
    {v : V → ℂ} {μ : ℂ}
    (hPv : ((nodalProjection G_N S D_N).map Complex.ofReal) *ᵥ v = μ • v) (hv : v ≠ 0) :
    (μ = 1 ∨ ‖μ‖ < 1) ∧
      (P_inf.map Complex.ofReal) *ᵥ v = (if μ = 1 then (1 : ℂ) else 0) • v :=
  matrixPow_limit_eigenvalue_dichotomy hlim hPv hv

/-- Every divergence-free mode (`D_N *ᵥ u = 0`) is fixed by `nodalProjection G_N S D_N`. -/
theorem nodalProjection_mulVec_eq_self_of_mulVec_eq_zero {R : Type*} [Ring R]
    {G_N : Matrix V N R} {S : Matrix N N R} {D_N : Matrix N V R} {u : V → R}
    (hdiv : D_N *ᵥ u = 0) :
    nodalProjection G_N S D_N *ᵥ u = u := by
  rw [nodalProjection_mulVec, hdiv, Matrix.mulVec_zero, Matrix.mulVec_zero, sub_zero]

/-- Every divergence-free mode (`D_N *ᵥ u = 0`) is fixed by every power
`(nodalProjection G_N S D_N) ^ k`. -/
theorem nodalProjection_pow_mulVec_eq_self_of_mulVec_eq_zero {R : Type*} [Ring R]
    {G_N : Matrix V N R} {S : Matrix N N R} {D_N : Matrix N V R} {u : V → R}
    (hdiv : D_N *ᵥ u = 0) (k : ℕ) :
    (nodalProjection G_N S D_N ^ k) *ᵥ u = u := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih,
      nodalProjection_mulVec_eq_self_of_mulVec_eq_zero hdiv]

/-- Every divergence-free mode (`D_N *ᵥ u = 0`) is fixed by the limit `P_inf`. -/
theorem nodalProjection_limit_mulVec_eq_self_of_mulVec_eq_zero {G_N : Matrix V N ℝ}
    {S : Matrix N N ℝ} {D_N : Matrix N V ℝ} {P_inf : Matrix V V ℝ}
    (hlim : Tendsto (fun k : ℕ ↦ (nodalProjection G_N S D_N) ^ k) atTop (nhds P_inf))
    {u : V → ℝ} (hdiv : D_N *ᵥ u = 0) :
    P_inf *ᵥ u = u := by
  have hcont : Continuous (fun A : Matrix V V ℝ ↦ A *ᵥ u) := continuous_mulVec_const u
  have hA : Tendsto (fun k : ℕ ↦ (nodalProjection G_N S D_N ^ k) *ᵥ u) atTop (nhds (P_inf *ᵥ u)) :=
    (hcont.tendsto P_inf).comp hlim
  simp_rw [nodalProjection_pow_mulVec_eq_self_of_mulVec_eq_zero hdiv] at hA
  exact tendsto_nhds_unique hA tendsto_const_nhds

/-- **1-eigenspace converse under injective discrete gradient**: if `ker G_N = {0}` and
`L_N * S * D_N = D_N`, then every fixed point of `nodalProjection G_N S D_N` satisfies
`D_N *ᵥ u = 0`. -/
theorem mulVec_eq_zero_of_nodalProjection_mulVec_eq_self_of_ker {R : Type*} [Ring R]
    {G_N : Matrix V N R} {S L_N : Matrix N N R} {D_N : Matrix N V R}
    (hker : ∀ φ : N → R, G_N *ᵥ φ = 0 → φ = 0)
    (hLSD : L_N * S * D_N = D_N) {u : V → R}
    (hfix : nodalProjection G_N S D_N *ᵥ u = u) :
    D_N *ᵥ u = 0 := by
  rw [nodalProjection_mulVec, sub_eq_self] at hfix
  have hSDu : S *ᵥ (D_N *ᵥ u) = 0 := hker _ hfix
  calc
    D_N *ᵥ u = (L_N * S * D_N) *ᵥ u := by rw [hLSD]
    _ = L_N *ᵥ (S *ᵥ (D_N *ᵥ u)) := by rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    _ = 0 := by rw [hSDu, Matrix.mulVec_zero]

/-- **1-eigenspace characterization under injective discrete gradient**: if `ker G_N = {0}` and
`L_N * S * D_N = D_N`, then `nodalProjection G_N S D_N *ᵥ u = u ↔ D_N *ᵥ u = 0`. -/
theorem nodalProjection_mulVec_eq_self_iff_of_ker {R : Type*} [Ring R]
    {G_N : Matrix V N R} {S L_N : Matrix N N R} {D_N : Matrix N V R}
    (hker : ∀ φ : N → R, G_N *ᵥ φ = 0 → φ = 0)
    (hLSD : L_N * S * D_N = D_N) (u : V → R) :
    nodalProjection G_N S D_N *ᵥ u = u ↔ D_N *ᵥ u = 0 :=
  ⟨mulVec_eq_zero_of_nodalProjection_mulVec_eq_self_of_ker hker hLSD,
    nodalProjection_mulVec_eq_self_of_mulVec_eq_zero⟩

/-- **1-eigenspace converse when `G_N = -D_Nᵀ` and `L_N = -G_Nᵀ * G_N`**: without assuming
`ker G_N = {0}`, if `L_N * S * D_N = D_N` then every fixed point of `nodalProjection G_N S D_N`
satisfies `D_N *ᵥ u = 0`. -/
theorem mulVec_eq_zero_of_nodalProjection_mulVec_eq_self_of_transpose {R : Type*} [CommRing R]
    {G_N : Matrix V N R} {S L_N : Matrix N N R} {D_N : Matrix N V R}
    (hG : G_N = -D_Nᵀ) (hL : L_N = -G_Nᵀ * G_N) (hLSD : L_N * S * D_N = D_N) {u : V → R}
    (hfix : nodalProjection G_N S D_N *ᵥ u = u) :
    D_N *ᵥ u = 0 := by
  rw [nodalProjection_mulVec, sub_eq_self] at hfix
  have hL_eq : L_N = D_N * G_N := by
    rw [hL, hG, Matrix.transpose_neg, Matrix.transpose_transpose, neg_neg]
  calc
    D_N *ᵥ u = (L_N * S * D_N) *ᵥ u := by rw [hLSD]
    _ = ((D_N * G_N) * S * D_N) *ᵥ u := by rw [hL_eq]
    _ = D_N *ᵥ (G_N *ᵥ (S *ᵥ (D_N *ᵥ u))) := by
      simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
    _ = 0 := by rw [hfix, Matrix.mulVec_zero]

/-- **1-eigenspace characterization when `G_N = -D_Nᵀ` and `L_N = -G_Nᵀ * G_N`**: if
`L_N * S * D_N = D_N`, then `nodalProjection G_N S D_N *ᵥ u = u ↔ D_N *ᵥ u = 0`. -/
theorem nodalProjection_mulVec_eq_self_iff_of_transpose {R : Type*} [CommRing R]
    {G_N : Matrix V N R} {S L_N : Matrix N N R} {D_N : Matrix N V R}
    (hG : G_N = -D_Nᵀ) (hL : L_N = -G_Nᵀ * G_N) (hLSD : L_N * S * D_N = D_N) (u : V → R) :
    nodalProjection G_N S D_N *ᵥ u = u ↔ D_N *ᵥ u = 0 :=
  ⟨mulVec_eq_zero_of_nodalProjection_mulVec_eq_self_of_transpose hG hL hLSD,
    nodalProjection_mulVec_eq_self_of_mulVec_eq_zero⟩

/-- **Range and fixed-point characterization of `P_inf`**: when `P_N ^ k → P_inf` and the
`1`-eigenspace of `P_N` equals `ker D_N`, the `1`-eigenspace of `P_inf` also equals `ker D_N`
and `P_inf` maps every vector into `ker D_N`. -/
theorem nodalProjection_limit_fixed_iff_and_div_eq_zero {G_N : Matrix V N ℝ}
    {S : Matrix N N ℝ} {D_N : Matrix N V ℝ} {P_inf : Matrix V V ℝ}
    (hlim : Tendsto (fun k : ℕ ↦ (nodalProjection G_N S D_N) ^ k) atTop (nhds P_inf))
    (hfix : ∀ u : V → ℝ, nodalProjection G_N S D_N *ᵥ u = u ↔ D_N *ᵥ u = 0) :
    (∀ u : V → ℝ, P_inf *ᵥ u = u ↔ D_N *ᵥ u = 0) ∧
      (∀ u : V → ℝ, D_N *ᵥ (P_inf *ᵥ u) = 0) := by
  obtain ⟨hidem, -, hleft⟩ := nodalProjection_limit_idempotent hlim
  have hiff : ∀ u : V → ℝ, P_inf *ᵥ u = u ↔ D_N *ᵥ u = 0 := fun u ↦ by
    refine ⟨fun hu ↦ ?_, nodalProjection_limit_mulVec_eq_self_of_mulVec_eq_zero hlim⟩
    rw [← hfix]
    calc
      nodalProjection G_N S D_N *ᵥ u = nodalProjection G_N S D_N *ᵥ (P_inf *ᵥ u) := by rw [hu]
      _ = (nodalProjection G_N S D_N * P_inf) *ᵥ u := by rw [Matrix.mulVec_mulVec]
      _ = P_inf *ᵥ u := by rw [hleft]
      _ = u := hu
  refine ⟨hiff, fun u ↦ ?_⟩
  rw [← hiff (P_inf *ᵥ u), Matrix.mulVec_mulVec, hidem]

/-- If `nodalProjection G_N S D_N` is symmetric and `P_N ^ k → P_inf`, then `P_inf` is
symmetric. -/
theorem isSymm_nodalProjection_limit {G_N : Matrix V N ℝ} {S : Matrix N N ℝ}
    {D_N : Matrix N V ℝ} {P_inf : Matrix V V ℝ}
    (hS : (nodalProjection G_N S D_N).IsSymm)
    (hlim : Tendsto (fun k : ℕ ↦ (nodalProjection G_N S D_N) ^ k) atTop (nhds P_inf)) :
    P_inf.IsSymm :=
  isSymm_of_tendsto_pow hS hlim

/-- If `nodalProjection G_N S D_N` is symmetric and `P_N ^ k → P_inf`, then `P_inf` is an
orthogonal projection: `(P_inf *ᵥ u) ⬝ᵥ ((1 - P_inf) *ᵥ v) = 0` for all `u, v : V → ℝ`. -/
theorem nodalProjection_limit_orthog_of_isSymm {G_N : Matrix V N ℝ} {S : Matrix N N ℝ}
    {D_N : Matrix N V ℝ} {P_inf : Matrix V V ℝ}
    (hS : (nodalProjection G_N S D_N).IsSymm)
    (hlim : Tendsto (fun k : ℕ ↦ (nodalProjection G_N S D_N) ^ k) atTop (nhds P_inf))
    (u v : V → ℝ) :
    (P_inf *ᵥ u) ⬝ᵥ ((1 - P_inf) *ᵥ v) = 0 := by
  have hsymm : P_inf.IsSymm := isSymm_nodalProjection_limit hS hlim
  have hidem : P_inf * P_inf = P_inf := (nodalProjection_limit_idempotent hlim).1
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_sub,
    Matrix.transpose_one, hsymm.eq, Matrix.mulVec_mulVec, Matrix.sub_mul, Matrix.one_mul,
    hidem, sub_self, Matrix.zero_mulVec, zero_dotProduct]
end NodalProjectionIterated

section ObliqueCounterexample

/-- **Counterexample to orthogonality of `P_inf`**: on `V = Fin 2`, `N = Fin 1`, with
`G_N = !![1; 0]` and `D_N = !![1, 1]`, the nodal Laplacian `L_N = D_N * G_N` is invertible,
`ker G_N = {0}`, `P_N = nodalProjection G_N L_N⁻¹ D_N` converges to a projection `P_inf` onto
`ker D_N`, yet `P_inf` is oblique (`¬ P_inf.IsSymm`). -/
theorem exists_oblique_nodalProjection_limit_fin_two :
    ∃ (G_N : Matrix (Fin 2) (Fin 1) ℝ) (D_N : Matrix (Fin 1) (Fin 2) ℝ)
      (P_inf : Matrix (Fin 2) (Fin 2) ℝ),
      let L_N : Matrix (Fin 1) (Fin 1) ℝ := D_N * G_N
      let P_N : Matrix (Fin 2) (Fin 2) ℝ := nodalProjection G_N L_N⁻¹ D_N
      IsUnit L_N ∧
        (∀ φ : Fin 1 → ℝ, G_N *ᵥ φ = 0 → φ = 0) ∧
        P_N * P_N = P_N ∧
        Tendsto (fun k : ℕ ↦ P_N ^ k) atTop (nhds P_inf) ∧
        (∀ u : Fin 2 → ℝ, P_inf *ᵥ u = u ↔ D_N *ᵥ u = 0) ∧
        (∀ u : Fin 2 → ℝ, D_N *ᵥ (P_inf *ᵥ u) = 0) ∧
        ¬ P_inf.IsSymm := by
  let G_N : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else 0
  let D_N : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  let L_N : Matrix (Fin 1) (Fin 1) ℝ := D_N * G_N
  let P_N : Matrix (Fin 2) (Fin 2) ℝ := nodalProjection G_N L_N⁻¹ D_N
  have hL_eq : L_N = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [L_N, D_N, G_N, Matrix.mul_apply]
  have hL_unit : IsUnit L_N := hL_eq ▸ isUnit_one
  have hker : ∀ φ : Fin 1 → ℝ, G_N *ᵥ φ = 0 → φ = 0 := fun φ hφ ↦ by
    ext i
    fin_cases i
    have h0 := congr_fun hφ 0
    simpa [G_N, Matrix.mulVec, dotProduct] using h0
  have hidem : P_N * P_N = P_N := nodalProjection_inv_mul_self hL_unit
  have hpow : ∀ k : ℕ, P_N ^ (k + 1) = P_N := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, hidem]
  have hlim : Tendsto (fun k : ℕ ↦ P_N ^ k) atTop (nhds P_N) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    simp_rw [hpow]
    exact tendsto_const_nhds
  have hLSD : L_N * L_N⁻¹ * D_N = D_N := by
    rw [Matrix.mul_nonsing_inv L_N (L_N.isUnit_iff_isUnit_det.mp hL_unit), Matrix.one_mul]
  have hfix : ∀ u : Fin 2 → ℝ, P_N *ᵥ u = u ↔ D_N *ᵥ u = 0 :=
    nodalProjection_mulVec_eq_self_iff_of_ker hker hLSD
  obtain ⟨hP_inf_fix, hP_inf_div⟩ := nodalProjection_limit_fixed_iff_and_div_eq_zero hlim hfix
  have hnot_symm : ¬ P_N.IsSymm := fun hsymm ↦ by
    have h01 : P_N 0 1 = -1 := by
      simp [P_N, nodalProjection_def, hL_eq, G_N, D_N, Matrix.mul_apply]
    have h10 : P_N 1 0 = 0 := by
      simp [P_N, nodalProjection_def, hL_eq, G_N, D_N, Matrix.mul_apply]
    have heq := congr_fun (congr_fun hsymm.eq 1) 0
    rw [Matrix.transpose_apply, h01, h10] at heq
    norm_num at heq
  exact ⟨G_N, D_N, P_N, hL_unit, hker, hidem, hlim, hP_inf_fix, hP_inf_div, hnot_symm⟩

end ObliqueCounterexample

end Papers.arxiv_2306_09957
