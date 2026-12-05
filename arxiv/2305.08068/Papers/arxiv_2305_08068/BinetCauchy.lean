module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fredric D. Ancel, "A Pythagorean Theorem for Volume", arXiv:2305.08068,
https://arxiv.org/abs/2305.08068. Original paper copyright (c) 2023 Fredric D. Ancel, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.LinearAlgebra.ExteriorPower.Plucker

import Papers.arxiv_2305_08068.LinearPrelims
import TauCeti.LinearAlgebra.Matrix.Gram

/-!
# The Binet–Cauchy Formula and the Inner Product on $\Lambda_k(\mathbb{E}^n)$

Formalization of Section 6 of Fredric D. Ancel, *A Pythagorean Theorem for Volume*
(`Pythag-volume.tex`, lines 868–944), establishing the column
submatrices $A^{[J]}$, the exact agreement between inner products on
$\Lambda_k(\mathbb{E}^n) = \bigwedge^k_{\mathbb{R}}(\mathrm{EuclideanSpace}\ \mathbb{R}\
(\mathrm{Fin}\ n))$ and matrix determinants, the equivalence between the Binet–Cauchy formula and
the orthonormal-basis product formula for the inner product on $\Lambda_k(\mathbb{E}^n)$, as well as
the rank characterizations relating full row rank to Gram and minor nonvanishing.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2305.08068»`:

* `colSubmatrix`: the `k × k` column submatrix $A^{[J]}$ formed from columns in
  $J \in \mathcal{S}(n, k)$ in increasing order (`colSubmatrix_def`, `colSubmatrix_apply`,
  `det_colSubmatrix_eq_plucker`).
* `rowVec`: the `i`-th row of `A` viewed in `EuclideanSpace ℝ (Fin n)` (`rowVec_def`,
  `rowVec_apply`).
* `inner_exteriorPower_rowVec`: Gram inner product identity
  `⟪exteriorPower.ιMulti ℝ k (rowVec A), exteriorPower.ιMulti ℝ k (rowVec B)⟫_ℝ = (A * Bᵀ).det`.
* `inner_exteriorPower_rowVec_basis`: orthonormal-basis coordinate identity
  `⟪exteriorPower.ιMulti ℝ k (rowVec A), (EuclideanSpace.basisFun (Fin n) ℝ).exteriorPower k J⟫_ℝ`
  equals `(colSubmatrix A J).det`.
* `binet_cauchy_formula`: the Binet–Cauchy formula for `k × n` real matrices, derived from the
  product formula for the inner product on `⋀[ℝ]^k (EuclideanSpace ℝ (Fin n))`.
* `binet_cauchy_iff_exteriorPower_productFormula_at`,
  `binet_cauchy_iff_exteriorPower_productFormula`, and
  `binet_cauchy_iff_exteriorPower_productFormula_all`: explicit pointwise, pure-$k$-vector, and
  full-space equivalences between the Binet–Cauchy formula for `k × n` matrices and the
  orthonormal-basis inner-product expansion on `⋀[ℝ]^k (EuclideanSpace ℝ (Fin n))`.
* `matrix_rank_eq_iff_det_mul_transpose_ne_zero`: rank characterization
  `A.rank = k ↔ (A * Aᵀ).det ≠ 0` for `k × n` real matrices (generalizing Lemma 6.2 to the
  rectangular `k × n` form used in Corollary 6.1).
* `matrix_rank_eq_iff_exists_det_colSubmatrix_ne_zero`: Corollary 6.1,
  `A.rank = k ↔ ∃ J : Set.powersetCard (Fin n) k, (colSubmatrix A J).det ≠ 0`.

## Source correspondence

* Section 6 (`Pythag-volume.tex`, lines 869–870): `colSubmatrix`, `colSubmatrix_def`,
  `colSubmatrix_apply`, `det_colSubmatrix_eq_plucker`.
* Section 6 (`Pythag-volume.tex`, lines 872–909): `rowVec`, `inner_exteriorPower_rowVec`,
  `inner_exteriorPower_rowVec_basis`, `binet_cauchy_formula`,
  `binet_cauchy_iff_exteriorPower_productFormula_at`,
  `binet_cauchy_iff_exteriorPower_productFormula`,
  `binet_cauchy_iff_exteriorPower_productFormula_all`.
* Section 6, Lemma 6.2 (`Pythag-volume.tex`, lines 930–943):
  `matrix_rank_eq_iff_det_mul_transpose_ne_zero`.
* Section 6, Corollary 6.1 (`Pythag-volume.tex`, lines 913–928):
  `matrix_rank_eq_iff_exists_det_colSubmatrix_ne_zero`.
-/

@[expose] public section

namespace Papers.arxiv_2305_08068

open scoped InnerProductSpace Matrix

section SubmatrixAndRows

variable {k n : ℕ}

/-- The `k × k` column submatrix $A^{[J]}$ obtained by selecting the `k` columns of `A` in
$J \in \mathcal{S}(n, k)$ in strictly increasing order. -/
noncomputable def colSubmatrix (A : Matrix (Fin k) (Fin n) ℝ) (J : Set.powersetCard (Fin n) k) :
    Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i t ↦ A i (Set.powersetCard.ofFinEmbEquiv.symm J t)

/-- Definitional unfolding of `colSubmatrix`. -/
theorem colSubmatrix_def (A : Matrix (Fin k) (Fin n) ℝ) (J : Set.powersetCard (Fin n) k) :
    colSubmatrix A J = Matrix.of fun i t ↦ A i (Set.powersetCard.ofFinEmbEquiv.symm J t) :=
  rfl

/-- Entry evaluation for the column submatrix $A^{[J]}$. -/
@[simp, grind =]
theorem colSubmatrix_apply (A : Matrix (Fin k) (Fin n) ℝ) (J : Set.powersetCard (Fin n) k)
    (i t : Fin k) :
    colSubmatrix A J i t = A i (Set.powersetCard.ofFinEmbEquiv.symm J t) :=
  rfl

/-- The determinant of $A^{[J]}$ coincides with the Plücker coordinate of the rows of `A` at
`J`. -/
theorem det_colSubmatrix_eq_plucker (A : Matrix (Fin k) (Fin n) ℝ)
    (J : Set.powersetCard (Fin n) k) :
    (colSubmatrix A J).det = TauCeti.plucker A.row J :=
  (TauCeti.plucker_apply A.row J).symm

/-- The `i`-th row of a `k × n` real matrix `A`, viewed as a vector in `EuclideanSpace ℝ (Fin n)`.
-/
def rowVec (A : Matrix (Fin k) (Fin n) ℝ) (i : Fin k) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (A i)

/-- Definitional unfolding of `rowVec`. -/
theorem rowVec_def (A : Matrix (Fin k) (Fin n) ℝ) (i : Fin k) :
    rowVec A i = WithLp.toLp 2 (A i) :=
  rfl

/-- Coordinate evaluation for `rowVec A i`. -/
@[simp, grind =]
theorem rowVec_apply (A : Matrix (Fin k) (Fin n) ℝ) (i : Fin k) (j : Fin n) :
    rowVec A i j = A i j :=
  rfl

end SubmatrixAndRows

section InnerProductAndBinetCauchy

variable {k n : ℕ}

/-- The inner product in $\Lambda_k(\mathbb{E}^n)$ of the wedge products of the rows of `A` and `B`
equals $\det(AB^T)$. -/
theorem inner_exteriorPower_rowVec (A B : Matrix (Fin k) (Fin n) ℝ) :
    ⟪exteriorPower.ιMulti ℝ k (rowVec A), exteriorPower.ιMulti ℝ k (rowVec B)⟫_ℝ =
      (A * B.transpose).det := by
  rw [exteriorPower.inner_ιMulti_ιMulti, ← Matrix.det_transpose]
  congr 1
  ext i j
  simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.mul_apply,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, RCLike.star_def,
    conj_trivial, rowVec_apply, mul_comm]

/-- The inner product in $\Lambda_k(\mathbb{E}^n)$ of the wedge product of the rows of `A` with
the `J`-th standard exterior-power orthonormal basis vector equals $\det(A^{[J]})$. -/
theorem inner_exteriorPower_rowVec_basis (A : Matrix (Fin k) (Fin n) ℝ)
    (J : Set.powersetCard (Fin n) k) :
    ⟪exteriorPower.ιMulti ℝ k (rowVec A),
        (EuclideanSpace.basisFun (Fin n) ℝ).exteriorPower k J⟫_ℝ =
      (colSubmatrix A J).det := by
  have hbasis : ((EuclideanSpace.basisFun (Fin n) ℝ).exteriorPower k J :
      ⋀[ℝ]^k (EuclideanSpace ℝ (Fin n))) =
      exteriorPower.ιMulti ℝ k
        (fun t : Fin k ↦ EuclideanSpace.basisFun (Fin n) ℝ
          (Set.powersetCard.ofFinEmbEquiv.symm J t)) := by
    change ((EuclideanSpace.basisFun (Fin n) ℝ).exteriorPower k).toBasis J = _
    rw [OrthonormalBasis.toBasis_exteriorPower, exteriorPower.basis_apply,
      OrthonormalBasis.coe_toBasis]
    rfl
  rw [hbasis, exteriorPower.inner_ιMulti_ιMulti, ← Matrix.det_transpose]
  congr 1
  ext i t
  simp only [Matrix.transpose_apply, Matrix.of_apply, EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_right, one_mul, conj_trivial, rowVec_apply, colSubmatrix_apply]

/-- **The Binet–Cauchy Formula**: for any two `k × n` real matrices `A` and `B`,
$\det(AB^T) = \sum_{J \in \mathcal{S}(n, k)} \det(A^{[J]}) \det(B^{[J]})$, derived from the
orthonormal-basis inner-product expansion on `⋀[ℝ]^k (EuclideanSpace ℝ (Fin n))`. -/
theorem binet_cauchy_formula (A B : Matrix (Fin k) (Fin n) ℝ) :
    (A * B.transpose).det =
      ∑ J : Set.powersetCard (Fin n) k, (colSubmatrix A J).det * (colSubmatrix B J).det := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).exteriorPower k
  have hprod := b.sum_inner_mul_inner (exteriorPower.ιMulti ℝ k (rowVec A))
    (exteriorPower.ιMulti ℝ k (rowVec B))
  rw [inner_exteriorPower_rowVec] at hprod
  rw [← hprod]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [real_inner_comm _ (b J), inner_exteriorPower_rowVec_basis A J,
    inner_exteriorPower_rowVec_basis B J]

/-- Pointwise equivalence between the Binet–Cauchy formula for fixed `k × n` real matrices `A, B`
and the orthonormal-basis inner-product expansion on $\Lambda_k(\mathbb{E}^n)$ evaluated at the
wedge products of the rows of `A` and `B`. -/
theorem binet_cauchy_iff_exteriorPower_productFormula_at (A B : Matrix (Fin k) (Fin n) ℝ) :
    ((A * B.transpose).det =
      ∑ J : Set.powersetCard (Fin n) k, (colSubmatrix A J).det * (colSubmatrix B J).det) ↔
    (⟪exteriorPower.ιMulti ℝ k (rowVec A), exteriorPower.ιMulti ℝ k (rowVec B)⟫_ℝ =
      ∑ J : Set.powersetCard (Fin n) k,
        ⟪exteriorPower.ιMulti ℝ k (rowVec A),
            (EuclideanSpace.basisFun (Fin n) ℝ).exteriorPower k J⟫_ℝ *
          ⟪exteriorPower.ιMulti ℝ k (rowVec B),
            (EuclideanSpace.basisFun (Fin n) ℝ).exteriorPower k J⟫_ℝ) := by
  simp only [inner_exteriorPower_rowVec, inner_exteriorPower_rowVec_basis]

/-- Equivalence between the Binet–Cauchy formula for `k × n` real matrices and the orthonormal-basis
product formula for the inner product on $\Lambda_k(\mathbb{E}^n)$ with respect to
`((EuclideanSpace.basisFun (Fin n) ℝ).exteriorPower k)`, evaluated on wedge products of matrix
rows. -/
theorem binet_cauchy_iff_exteriorPower_productFormula (k n : ℕ) :
    (∀ A B : Matrix (Fin k) (Fin n) ℝ,
      (A * B.transpose).det =
        ∑ J : Set.powersetCard (Fin n) k, (colSubmatrix A J).det * (colSubmatrix B J).det) ↔
      (∀ A B : Matrix (Fin k) (Fin n) ℝ,
        ⟪exteriorPower.ιMulti ℝ k (rowVec A), exteriorPower.ιMulti ℝ k (rowVec B)⟫_ℝ =
          ∑ J : Set.powersetCard (Fin n) k,
            ⟪exteriorPower.ιMulti ℝ k (rowVec A),
                (EuclideanSpace.basisFun (Fin n) ℝ).exteriorPower k J⟫_ℝ *
              ⟪exteriorPower.ιMulti ℝ k (rowVec B),
                (EuclideanSpace.basisFun (Fin n) ℝ).exteriorPower k J⟫_ℝ) :=
  ⟨fun h A B ↦ (binet_cauchy_iff_exteriorPower_productFormula_at A B).mp (h A B),
   fun h A B ↦ (binet_cauchy_iff_exteriorPower_productFormula_at A B).mpr (h A B)⟩

/-- Full equivalence between the Binet–Cauchy formula for `k × n` real matrices and the
orthonormal-basis product formula for the inner product on $\Lambda_k(\mathbb{E}^n)$ for all
elements `x, y : ⋀[ℝ]^k (EuclideanSpace ℝ (Fin n))`. -/
theorem binet_cauchy_iff_exteriorPower_productFormula_all (k n : ℕ) :
    (∀ A B : Matrix (Fin k) (Fin n) ℝ,
      (A * B.transpose).det =
        ∑ J : Set.powersetCard (Fin n) k, (colSubmatrix A J).det * (colSubmatrix B J).det) ↔
    (∀ x y : ⋀[ℝ]^k (EuclideanSpace ℝ (Fin n)),
      ⟪x, y⟫_ℝ =
        ∑ J : Set.powersetCard (Fin n) k,
          ⟪x, (EuclideanSpace.basisFun (Fin n) ℝ).exteriorPower k J⟫_ℝ *
            ⟪y, (EuclideanSpace.basisFun (Fin n) ℝ).exteriorPower k J⟫_ℝ) := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).exteriorPower k
  let P : ⋀[ℝ]^k (EuclideanSpace ℝ (Fin n)) → ⋀[ℝ]^k (EuclideanSpace ℝ (Fin n)) → Prop :=
    fun x y ↦ ⟪x, y⟫_ℝ = ∑ J : Set.powersetCard (Fin n) k, ⟪x, b J⟫_ℝ * ⟪y, b J⟫_ℝ
  constructor
  · intro h
    have hrows := (binet_cauchy_iff_exteriorPower_productFormula k n).mp h
    have hpure : ∀ v w : Fin k → EuclideanSpace ℝ (Fin n),
        P (exteriorPower.ιMulti ℝ k v) (exteriorPower.ιMulti ℝ k w) := by
      intro v w
      let A : Matrix (Fin k) (Fin n) ℝ := Matrix.of fun i j ↦ v i j
      let B : Matrix (Fin k) (Fin n) ℝ := Matrix.of fun i j ↦ w i j
      have hv : rowVec A = v := by
        ext i j
        rfl
      have hw : rowVec B = w := by
        ext i j
        rfl
      simpa only [P, b, hv, hw] using hrows A B
    have hright (v : Fin k → EuclideanSpace ℝ (Fin n))
        (y : ⋀[ℝ]^k (EuclideanSpace ℝ (Fin n))) :
        P (exteriorPower.ιMulti ℝ k v) y := by
      let S : Submodule ℝ (⋀[ℝ]^k (EuclideanSpace ℝ (Fin n))) :=
        { carrier := {y | P (exteriorPower.ιMulti ℝ k v) y}
          zero_mem' := by
            change P (exteriorPower.ιMulti ℝ k v) 0
            simp [P]
          add_mem' := fun {y₁ y₂} hy₁ hy₂ ↦ by
            change P (exteriorPower.ιMulti ℝ k v) y₁ at hy₁
            change P (exteriorPower.ιMulti ℝ k v) y₂ at hy₂
            change P (exteriorPower.ιMulti ℝ k v) (y₁ + y₂)
            dsimp only [P] at hy₁ hy₂ ⊢
            simp only [inner_add_right, inner_add_left, mul_add, Finset.sum_add_distrib, hy₁, hy₂]
          smul_mem' := fun r {y} hy ↦ by
            change P (exteriorPower.ιMulti ℝ k v) y at hy
            change P (exteriorPower.ιMulti ℝ k v) (r • y)
            dsimp only [P] at hy ⊢
            simp only [inner_smul_right, inner_smul_left, RCLike.conj_to_real, hy, Finset.mul_sum]
            refine Finset.sum_congr rfl fun J _ ↦ by ring }
      have hle : Submodule.span ℝ (Set.range (exteriorPower.ιMulti ℝ k)) ≤ S :=
        Submodule.span_le.mpr (by rintro _ ⟨w, rfl⟩; exact hpure v w)
      rw [span_range_ιMulti_eq_top] at hle
      exact hle trivial
    intro x y
    let T : Submodule ℝ (⋀[ℝ]^k (EuclideanSpace ℝ (Fin n))) :=
      { carrier := {x | P x y}
        zero_mem' := by
          change P 0 y
          simp [P]
        add_mem' := fun {x₁ x₂} hx₁ hx₂ ↦ by
          change P x₁ y at hx₁
          change P x₂ y at hx₂
          change P (x₁ + x₂) y
          dsimp only [P] at hx₁ hx₂ ⊢
          simp only [inner_add_left, add_mul, Finset.sum_add_distrib, hx₁, hx₂]
        smul_mem' := fun r {x} hx ↦ by
          change P x y at hx
          change P (r • x) y
          dsimp only [P] at hx ⊢
          simp only [inner_smul_left, RCLike.conj_to_real, hx, Finset.mul_sum]
          refine Finset.sum_congr rfl fun J _ ↦ by ring }
    have hle : Submodule.span ℝ (Set.range (exteriorPower.ιMulti ℝ k)) ≤ T :=
      Submodule.span_le.mpr (by rintro _ ⟨v, rfl⟩; exact hright v y)
    rw [span_range_ιMulti_eq_top] at hle
    exact hle trivial
  · intro h
    exact (binet_cauchy_iff_exteriorPower_productFormula k n).mpr
      fun A B ↦ h (exteriorPower.ιMulti ℝ k (rowVec A)) (exteriorPower.ιMulti ℝ k (rowVec B))

end InnerProductAndBinetCauchy

section RankAndMinors

variable {k n : ℕ}

/-- A `k × n` real matrix `A` has rank `k` if and only if its Gram determinant $\det(AA^T)$ is
nonzero. -/
theorem matrix_rank_eq_iff_det_mul_transpose_ne_zero (A : Matrix (Fin k) (Fin n) ℝ) :
    A.rank = k ↔ (A * A.transpose).det ≠ 0 := by
  have hli : A.rank = k ↔ LinearIndependent ℝ A.row := by
    rw [A.rank_eq_finrank_span_row, linearIndependent_iff_card_eq_finrank_span, Set.finrank,
      Fintype.card_fin, eq_comm]
  rw [hli, Matrix.det_mul_transpose_ne_zero_iff]

/-- A `k × n` real matrix `A` has rank `k` if and only if $\det(A^{[J]}) \neq 0$ for some
`k`-element column subset $J \in \mathcal{S}(n, k)$. -/
theorem matrix_rank_eq_iff_exists_det_colSubmatrix_ne_zero (A : Matrix (Fin k) (Fin n) ℝ) :
    A.rank = k ↔ ∃ J : Set.powersetCard (Fin n) k, (colSubmatrix A J).det ≠ 0 := by
  rw [matrix_rank_eq_iff_det_mul_transpose_ne_zero, binet_cauchy_formula A A]
  simp_rw [← pow_two]
  constructor
  · intro hsum
    by_contra! hall
    apply hsum
    exact Finset.sum_eq_zero fun J _ ↦ by rw [hall J, zero_pow two_ne_zero]
  · rintro ⟨J, hJ⟩ hsum
    have hnn : ∀ K ∈ (Finset.univ : Finset (Set.powersetCard (Fin n) k)),
        0 ≤ (colSubmatrix A K).det ^ 2 := fun _ _ ↦ sq_nonneg _
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum J (Finset.mem_univ J)
    exact hJ (sq_eq_zero_iff.mp hzero)

end RankAndMinors

end Papers.arxiv_2305_08068
