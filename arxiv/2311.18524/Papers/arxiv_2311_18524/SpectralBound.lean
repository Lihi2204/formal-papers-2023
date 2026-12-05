module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benny Sudakov, István Tomon, "Matrix
   discrepancy and the log-rank conjecture", arXiv:2311.18524, https://arxiv.org/abs/2311.18524,
   DOI: https://doi.org/10.1007/s10107-024-02117-9. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_18524.SemidefiniteRelaxation

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Spectral Lower Bounds on Matrix Discrepancy for Low-Rank Binary Matrices

Spectral construction of positive semidefinite test matrices for `sdpDisc`, the cubic eigenvalue
lower bound on `pdisc`, the low-rank discrepancy bounds (with and without maximum-degree
hypotheses), and the balanced low-density submatrix corollary, following Sections 1 and 3 of Benny
Sudakov and István Tomon, *Matrix discrepancy and the log-rank conjecture* (`arXiv:2311.18524`).

1. **Spectral combinations of bipartite eigenvectors**: `bipartiteEigvec` and
   `bipartiteSpectralCombination`, together with orthonormality, Parseval's identity, spectral
   expansions of `bipartiteSymm M` and `bipartiteSymm M * bipartiteSymm M`, and positive
   semidefiniteness.
2. **Spectral SDP test matrix bound (`lemma_discX`)**: lower bound on
   `sdpDisc M (bipartiteSpectralCombination M a)` via the rank-two decomposition
   `completeBipartiteMatrix_eq_half_sub` and Parseval's identity (valid for all `m, n : ℕ`).
3. **Cubic eigenvalue bound (`lemma_cubesum`)**: lower bound
   `(1 / maxDegree M) * ∑_{1 ≤ i < n} λ_i ^ 3 ≤ pdisc M` for all square binary matrices.
4. **Low-rank discrepancy bounds (`lemma_lowrank`, `lemma_main`, `thm_disc_main`)**:
   degree-regular and unrestricted lower bounds on `pdisc M` and `disc M` in terms of rank and
   density/average degree, plus the balanced half-sized submatrix density decrement `cor_main`.

## Main declarations

- `Papers.arxiv_2311_18524.bipartiteEigvec`, `Papers.arxiv_2311_18524.bipartiteEigvec_def`,
  `Papers.arxiv_2311_18524.dotProduct_bipartiteEigvec`,
  `Papers.arxiv_2311_18524.dotProduct_bipartiteEigvec_self`,
  `Papers.arxiv_2311_18524.sum_sq_dotProduct_bipartiteEigvec`,
  `Papers.arxiv_2311_18524.bipartiteSymm_eq_sum_vecMulVec`,
  `Papers.arxiv_2311_18524.bipartiteSymm_mul_self_eq_sum_vecMulVec`: orthonormal eigenbasis of
  `bipartiteSymm M` and spectral expansions of `A` and `A ^ 2`.
- `Papers.arxiv_2311_18524.bipartiteSpectralCombination`,
  `Papers.arxiv_2311_18524.bipartiteSpectralCombination_def`,
  `Papers.arxiv_2311_18524.bipartiteSpectralCombination_apply`,
  `Papers.arxiv_2311_18524.bipartiteSymm_eq_bipartiteSpectralCombination`,
  `Papers.arxiv_2311_18524.bipartiteSymm_mul_self_eq_bipartiteSpectralCombination`,
  `Papers.arxiv_2311_18524.posSemidef_bipartiteSpectralCombination`,
  `Papers.arxiv_2311_18524.frobInner_bipartiteSpectralCombination`,
  `Papers.arxiv_2311_18524.frobInner_bipartiteSpectralCombination_vecMulVec`: linear combinations
  of
  spectral rank-one projectors of `bipartiteSymm M`.
- `Papers.arxiv_2311_18524.lemma_discX_bound`, `Papers.arxiv_2311_18524.lemma_discX`,
  `Papers.arxiv_2311_18524.lemma_discX_of_isBinaryMatrix`: spectral SDP discrepancy lower bound.
- `Papers.arxiv_2311_18524.lemma_cubesum`: cubic eigenvalue lower bound on `pdisc M`.
- `Papers.arxiv_2311_18524.lemma_lowrank`, `Papers.arxiv_2311_18524.lemma_lowrank_rpow`:
  low-rank discrepancy
  lower bound under the bounded maximum-degree hypothesis `maxDegree M ≤ 1.1 * avgDegree M`.
- `Papers.arxiv_2311_18524.lemma_main`: unrestricted low-rank discrepancy lower bound on `pdisc
  M`.
- `Papers.arxiv_2311_18524.thm_disc_main`: main matrix discrepancy lower bound on `disc M` for
  rectangular binary matrices of density at most `1 / 2`.
- `Papers.arxiv_2311_18524.cor_main`: existence of half-sized submatrices with density strictly
  below
  `density M` by `Ω(Real.sqrt (density M) / Real.sqrt r)`.

## Source correspondence

Corresponds to `main.tex` (Sections 1 and 3):
- `\label{lemma:discX}` (`main.tex` lines 232–243): `Papers.arxiv_2311_18524.lemma_discX_bound`,
  `Papers.arxiv_2311_18524.lemma_discX`,
  `Papers.arxiv_2311_18524.lemma_discX_of_isBinaryMatrix`.
- `\label{lemma:cubesum}` (`main.tex` lines 247–258): `Papers.arxiv_2311_18524.lemma_cubesum`.
- `\label{lemma:lowrank}` (`main.tex` lines 262–270): `Papers.arxiv_2311_18524.lemma_lowrank`,
  `Papers.arxiv_2311_18524.lemma_lowrank_rpow`.
- `\label{lemma:main}` (`main.tex` lines 274–290): `Papers.arxiv_2311_18524.lemma_main`.
- `\label{thm:disc_main}` (`main.tex` lines 126–128, 292):
  `Papers.arxiv_2311_18524.thm_disc_main`.
- `\label{cor:main}` (`main.tex` lines 294–303): `Papers.arxiv_2311_18524.cor_main`.

-/

public section

open scoped ComplexOrder InnerProductSpace Matrix

namespace Papers.arxiv_2311_18524

/-! ### 1. Spectral Helpers for Bipartite Symmetrization -/

section SpectralHelpers

/-- Orthonormal eigenvector of `bipartiteSymm M` corresponding to the sorted eigenvalue at
zero-based index `i : Fin (Fintype.card (Fin m ⊕ Fin n))`. -/
noncomputable def bipartiteEigvec {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin (Fintype.card (Fin m ⊕ Fin n))) : Fin m ⊕ Fin n → ℝ :=
  ⇑((isHermitian_bipartiteSymm M).eigenvectorBasis (Fintype.equivOfCardEq (Fintype.card_fin _) i))

/-- Definitional formula for `bipartiteEigvec`. -/
lemma bipartiteEigvec_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin (Fintype.card (Fin m ⊕ Fin n))) :
    bipartiteEigvec M i =
      ⇑((isHermitian_bipartiteSymm M).eigenvectorBasis
        (Fintype.equivOfCardEq (Fintype.card_fin _) i)) := by rfl

/-- Orthonormality of the eigenvectors `bipartiteEigvec M`. -/
theorem dotProduct_bipartiteEigvec {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (i j : Fin (Fintype.card (Fin m ⊕ Fin n))) :
    dotProduct (bipartiteEigvec M i) (bipartiteEigvec M j) = if i = j then 1 else 0 := by
  let hA := isHermitian_bipartiteSymm M
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m ⊕ Fin n)))
  have horth := orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal (e i) (e j)
  rw [EuclideanSpace.inner_eq_star_dotProduct] at horth
  simp only [star_trivial, dotProduct_comm] at horth
  simpa [bipartiteEigvec_def, e] using horth

/-- Each eigenvector `bipartiteEigvec M i` has unit Euclidean norm squared. -/
theorem dotProduct_bipartiteEigvec_self {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin (Fintype.card (Fin m ⊕ Fin n))) :
    dotProduct (bipartiteEigvec M i) (bipartiteEigvec M i) = 1 := by
  simp [dotProduct_bipartiteEigvec]

/-- Parseval's identity for the orthonormal eigenbasis `bipartiteEigvec M`: for any vector `x`,
`∑ i, (dotProduct (bipartiteEigvec M i) x) ^ 2 = dotProduct x x`. -/
theorem sum_sq_dotProduct_bipartiteEigvec {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin m ⊕ Fin n → ℝ) :
    ∑ i : Fin (Fintype.card (Fin m ⊕ Fin n)), (dotProduct (bipartiteEigvec M i) x) ^ 2 =
      dotProduct x x := by
  let hA := isHermitian_bipartiteSymm M
  let b := hA.eigenvectorBasis
  let u : EuclideanSpace ℝ (Fin m ⊕ Fin n) := WithLp.toLp 2 x
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m ⊕ Fin n)))
  have hparseval := b.sum_sq_norm_inner_right u
  have hnorm : ‖u‖ ^ 2 = dotProduct x x := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp [u]
  have hsum :
      ∑ i : Fin (Fintype.card (Fin m ⊕ Fin n)), (dotProduct (bipartiteEigvec M i) x) ^ 2 =
        ∑ k : Fin m ⊕ Fin n, ‖⟪b k, u⟫_ℝ‖ ^ 2 := by
    refine Fintype.sum_equiv e _ _ fun i ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, EuclideanSpace.inner_eq_star_dotProduct]
    simp [bipartiteEigvec_def, b, u, e, dotProduct_comm]
  rw [hsum, hparseval, hnorm]

/-- Spectral expansion of `bipartiteSymm M` as a sum of rank-one outer products
`λ_i • vecMulVec (v_i) (v_i)`. -/
theorem bipartiteSymm_eq_sum_vecMulVec {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    bipartiteSymm M =
      ∑ i : Fin (Fintype.card (Fin m ⊕ Fin n)),
        (isHermitian_bipartiteSymm M).eigenvalues₀ i •
          Matrix.vecMulVec (bipartiteEigvec M i) (bipartiteEigvec M i) := by
  let hA := isHermitian_bipartiteSymm M
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m ⊕ Fin n)))
  ext p q
  rw [Matrix.IsHermitian.apply_eq_sum_eigenvalues hA p q]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
    Matrix.IsHermitian.eigenvectorUnitary_apply, star_trivial]
  refine (Fintype.sum_equiv e _ _ fun i ↦ ?_).symm
  rw [Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hA i]
  simp only [bipartiteEigvec_def, mul_assoc]
  rfl

private lemma vecMulVec_mul_vecMulVec {ι : Type*} [Fintype ι] (u v w z : ι → ℝ) :
    Matrix.vecMulVec u v * Matrix.vecMulVec w z = (v ⬝ᵥ w) • Matrix.vecMulVec u z := by
  ext p q
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Spectral expansion of `bipartiteSymm M * bipartiteSymm M` as a sum of rank-one outer products
`λ_i ^ 2 • vecMulVec (v_i) (v_i)`. -/
theorem bipartiteSymm_mul_self_eq_sum_vecMulVec {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    bipartiteSymm M * bipartiteSymm M =
      ∑ i : Fin (Fintype.card (Fin m ⊕ Fin n)),
        ((isHermitian_bipartiteSymm M).eigenvalues₀ i) ^ 2 •
          Matrix.vecMulVec (bipartiteEigvec M i) (bipartiteEigvec M i) := by
  conv_lhs => rw [bipartiteSymm_eq_sum_vecMulVec M]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_eq_single i]
  · rw [Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec, dotProduct_bipartiteEigvec]
    simp [sq, smul_smul]
  · intro j _ hji
    rw [Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec, dotProduct_bipartiteEigvec]
    simp [hji.symm]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Weighted spectral combination `∑ i, a i • vecMulVec (bipartiteEigvec M i) (bipartiteEigvec M i)`
of the rank-one eigenprojectors of `bipartiteSymm M`. -/
noncomputable def bipartiteSpectralCombination {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (a : Fin (Fintype.card (Fin m ⊕ Fin n)) → ℝ) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  ∑ i, a i • Matrix.vecMulVec (bipartiteEigvec M i) (bipartiteEigvec M i)

/-- Definitional formula for `bipartiteSpectralCombination`. -/
lemma bipartiteSpectralCombination_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (a : Fin (Fintype.card (Fin m ⊕ Fin n)) → ℝ) :
    bipartiteSpectralCombination M a =
      ∑ i, a i • Matrix.vecMulVec (bipartiteEigvec M i) (bipartiteEigvec M i) := by rfl

/-- Entrywise evaluation of `bipartiteSpectralCombination`. -/
@[simp, grind =]
lemma bipartiteSpectralCombination_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (a : Fin (Fintype.card (Fin m ⊕ Fin n)) → ℝ) (p q : Fin m ⊕ Fin n) :
    bipartiteSpectralCombination M a p q =
      ∑ i, a i * (bipartiteEigvec M i p * bipartiteEigvec M i q) := by
  simp only [bipartiteSpectralCombination_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.vecMulVec_apply]

/-- `bipartiteSymm M` as a `bipartiteSpectralCombination` weighted by its sorted eigenvalues. -/
theorem bipartiteSymm_eq_bipartiteSpectralCombination {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    bipartiteSymm M =
      bipartiteSpectralCombination M (isHermitian_bipartiteSymm M).eigenvalues₀ :=
  bipartiteSymm_eq_sum_vecMulVec M

/-- `bipartiteSymm M * bipartiteSymm M` as a `bipartiteSpectralCombination` weighted by its
squared sorted eigenvalues. -/
theorem bipartiteSymm_mul_self_eq_bipartiteSpectralCombination {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ) :
    bipartiteSymm M * bipartiteSymm M =
      bipartiteSpectralCombination M (fun i ↦ ((isHermitian_bipartiteSymm M).eigenvalues₀ i) ^ 2) :=
  bipartiteSymm_mul_self_eq_sum_vecMulVec M

/-- Any `bipartiteSpectralCombination` with nonnegative weights is positive semidefinite. -/
theorem posSemidef_bipartiteSpectralCombination {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    {a : Fin (Fintype.card (Fin m ⊕ Fin n)) → ℝ} (ha : ∀ i, 0 ≤ a i) :
    (bipartiteSpectralCombination M a).PosSemidef := by
  rw [bipartiteSpectralCombination_def]
  refine Matrix.posSemidef_sum Finset.univ fun i _ ↦ ?_
  simpa using (Matrix.posSemidef_vecMulVec_self_star (bipartiteEigvec M i)).smul (ha i)

private lemma bipartiteSpectralCombination_sub {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (a b : Fin (Fintype.card (Fin m ⊕ Fin n)) → ℝ) :
    bipartiteSpectralCombination M a - bipartiteSpectralCombination M b =
      bipartiteSpectralCombination M (fun i ↦ a i - b i) := by
  simp only [bipartiteSpectralCombination_def, ← Finset.sum_sub_distrib, sub_smul]

private lemma smul_bipartiteSpectralCombination {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (c : ℝ) (a : Fin (Fintype.card (Fin m ⊕ Fin n)) → ℝ) :
    c • bipartiteSpectralCombination M a =
      bipartiteSpectralCombination M (fun i ↦ c * a i) := by
  simp only [bipartiteSpectralCombination_def, Finset.smul_sum, smul_smul]

private lemma frobInner_sum_left {ι : Type*} [Fintype ι] {κ : Type*} (s : Finset κ)
    (X : κ → Matrix ι ι ℝ) (Y : Matrix ι ι ℝ) :
    frobInner (∑ i ∈ s, X i) Y = ∑ i ∈ s, frobInner (X i) Y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, frobInner_add_left, Finset.sum_insert hi, ih]

private lemma frobInner_sum_right {ι : Type*} [Fintype ι] {κ : Type*} (X : Matrix ι ι ℝ)
    (s : Finset κ) (Y : κ → Matrix ι ι ℝ) :
    frobInner X (∑ i ∈ s, Y i) = ∑ i ∈ s, frobInner X (Y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, frobInner_add_right, Finset.sum_insert hi, ih]

/-- Frobenius inner product of two spectral combinations of `bipartiteSymm M`. -/
lemma frobInner_bipartiteSpectralCombination {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (a b : Fin (Fintype.card (Fin m ⊕ Fin n)) → ℝ) :
    frobInner (bipartiteSpectralCombination M a) (bipartiteSpectralCombination M b) =
      ∑ i, a i * b i := by
  rw [bipartiteSpectralCombination_def, bipartiteSpectralCombination_def, frobInner_sum_left]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [frobInner_smul_left, frobInner_sum_right]
  simp [frobInner_smul_right, frobInner_vecMulVec_self, dotProduct_bipartiteEigvec]

/-- Frobenius inner product of a spectral combination with a symmetric rank-one matrix
`Matrix.vecMulVec u u`. -/
lemma frobInner_bipartiteSpectralCombination_vecMulVec {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (a : Fin (Fintype.card (Fin m ⊕ Fin n)) → ℝ) (u : Fin m ⊕ Fin n → ℝ) :
    frobInner (bipartiteSpectralCombination M a) (Matrix.vecMulVec u u) =
      ∑ i, a i * (dotProduct (bipartiteEigvec M i) u) ^ 2 := by
  rw [bipartiteSpectralCombination_def, frobInner_sum_left]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [frobInner_smul_left, frobInner_vecMulVec_self]

end SpectralHelpers

/-! ### 2. Spectral SDP Discrepancy Bound -/

section DiscX

/-- Parametric lower bound on `sdpDisc M (bipartiteSpectralCombination M a)` whenever
`0 ≤ density M`, `∀ i, 0 ≤ a i`, and `∀ i, a i + a (Fin.rev i) ≤ R`. -/
theorem lemma_discX_bound {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (hp : 0 ≤ density M)
    {a : Fin (Fintype.card (Fin m ⊕ Fin n)) → ℝ} (ha : ∀ i, 0 ≤ a i) {R : ℝ}
    (hR : ∀ i, a i + a (Fin.rev i) ≤ R) :
    ∑ i, a i * (isHermitian_bipartiteSymm M).eigenvalues₀ i -
        density M * (((m + n : ℕ) : ℝ) / 2) * R ≤
      sdpDisc M (bipartiteSpectralCombination M a) := by
  let X := bipartiteSpectralCombination M a
  let e := onesVec m n
  let f := signPartVec m n
  have hA : frobInner X (bipartiteSymm M) =
      ∑ i, a i * (isHermitian_bipartiteSymm M).eigenvalues₀ i := by
    conv_lhs => rw [bipartiteSymm_eq_bipartiteSpectralCombination]
    exact frobInner_bipartiteSpectralCombination M a (isHermitian_bipartiteSymm M).eigenvalues₀
  have hee : dotProduct e e = ((m + n : ℕ) : ℝ) := by simp [dotProduct, e, Fintype.card_sum]
  have hL_eq : frobInner X (completeBipartiteMatrix m n) =
      (1 / 2 : ℝ) * (∑ i, a i * (dotProduct (bipartiteEigvec M i) e) ^ 2 -
        ∑ i, a i * (dotProduct (bipartiteEigvec M i) f) ^ 2) := by
    rw [completeBipartiteMatrix_eq_half_sub, frobInner_smul_right, frobInner_sub_right,
      frobInner_bipartiteSpectralCombination_vecMulVec,
      frobInner_bipartiteSpectralCombination_vecMulVec]
  have hf_nn : 0 ≤ ∑ i, a i * (dotProduct (bipartiteEigvec M i) f) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha i) (sq_nonneg _)
  have he_le : ∑ i, a i * (dotProduct (bipartiteEigvec M i) e) ^ 2 ≤ R * ((m + n : ℕ) : ℝ) := by
    calc
      ∑ i, a i * (dotProduct (bipartiteEigvec M i) e) ^ 2
          ≤ ∑ i, R * (dotProduct (bipartiteEigvec M i) e) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_right (by linarith [ha (Fin.rev i), hR i]) (sq_nonneg _)
      _ = R * ∑ i, (dotProduct (bipartiteEigvec M i) e) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = R * ((m + n : ℕ) : ℝ) := by rw [sum_sq_dotProduct_bipartiteEigvec, hee]
  have hL_le : frobInner X (completeBipartiteMatrix m n) ≤ (((m + n : ℕ) : ℝ) / 2) * R := by
    linarith
  have hdens : density M * frobInner X (completeBipartiteMatrix m n) ≤
      density M * (((m + n : ℕ) : ℝ) / 2) * R := by
    rw [mul_assoc (density M)]
    exact mul_le_mul_of_nonneg_left hL_le hp
  rw [sdpDisc_def, hA]
  linarith

/-- Lower bound on `sdpDisc M (bipartiteSpectralCombination M a)` in terms of the maximum
symmetrized pair weight `maxPair = max_i (a i + a (Fin.rev i))`. -/
theorem lemma_discX {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (hp : 0 ≤ density M)
    {a : Fin (Fintype.card (Fin m ⊕ Fin n)) → ℝ} (ha : ∀ i, 0 ≤ a i) :
    let maxPair : ℝ :=
      if h : 0 < m + n then
        (Finset.univ : Finset (Fin (Fintype.card (Fin m ⊕ Fin n)))).sup'
          ⟨⟨0, by simpa using h⟩, Finset.mem_univ _⟩
          (fun i ↦ a i + a (Fin.rev i))
      else 0
    ∑ i, a i * (isHermitian_bipartiteSymm M).eigenvalues₀ i -
        density M * (((m + n : ℕ) : ℝ) / 2) * maxPair ≤
      sdpDisc M (bipartiteSpectralCombination M a) := by
  dsimp only
  by_cases h : 0 < m + n
  · simp only [h, ↓reduceDIte]
    exact lemma_discX_bound M hp ha fun i ↦
      Finset.le_sup' (fun i ↦ a i + a (Fin.rev i)) (Finset.mem_univ i)
  · simp only [h, ↓reduceDIte]
    have hcard0 : Fintype.card (Fin m ⊕ Fin n) = 0 := by
      simp [Nat.eq_zero_of_not_pos h]
    exact lemma_discX_bound M hp ha fun i ↦
      False.elim (Nat.not_lt_zero _ (lt_of_lt_of_eq i.isLt hcard0))

/-- Specialization of `lemma_discX` to binary matrices `M`. -/
theorem lemma_discX_of_isBinaryMatrix {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsBinaryMatrix M) {a : Fin (Fintype.card (Fin m ⊕ Fin n)) → ℝ} (ha : ∀ i, 0 ≤ a i) :
    let maxPair : ℝ :=
      if h : 0 < m + n then
        (Finset.univ : Finset (Fin (Fintype.card (Fin m ⊕ Fin n)))).sup'
          ⟨⟨0, by simpa using h⟩, Finset.mem_univ _⟩
          (fun i ↦ a i + a (Fin.rev i))
      else 0
    ∑ i, a i * (isHermitian_bipartiteSymm M).eigenvalues₀ i -
        density M * (((m + n : ℕ) : ℝ) / 2) * maxPair ≤
      sdpDisc M (bipartiteSpectralCombination M a) :=
  lemma_discX M (density_nonneg hM) ha

end DiscX

/-! ### 3. Cubic Eigenvalue Bound and Low-Rank Discrepancy Bounds -/

section LowRankBounds

private lemma avgDegree_nonneg {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} (hM : IsBinaryMatrix M) :
    0 ≤ avgDegree M := by
  rw [avgDegree_def]
  exact div_nonneg (mul_nonneg (by norm_num) (onesCount_nonneg hM)) (by positivity)

private lemma onesCount_eq_avgDegree_mul {n : ℕ} (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℝ) :
    onesCount M = avgDegree M * n := by
  rw [avgDegree_eq_density_mul M rfl, density_def]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  field_simp

private lemma avgDegree_eq_sum_div {n : ℕ} (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℝ) :
    avgDegree M = (∑ i, ∑ j, M i j) / n := by
  rw [← onesCount_def, onesCount_eq_avgDegree_mul hn M]
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  field_simp

private lemma sum_sq_eq_onesCount {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsBinaryMatrix M) :
    ∑ i : Fin m, ∑ j : Fin n, (M i j) ^ 2 = onesCount M := by
  rw [onesCount_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rcases isBinaryMatrix_iff.mp hM i j with h | h <;> simp [h]

private lemma sum_fin_split_zero {n : ℕ} (hn : 0 < n) (g : Fin n → ℝ) :
    ∑ i : Fin n, g i = g ⟨0, hn⟩ + ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < i.1), g i := by
  have hfil : Finset.univ.erase (⟨0, hn⟩ : Fin n) =
      Finset.univ.filter (fun i : Fin n ↦ 0 < i.1) := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_univ, Finset.mem_filter, true_and, and_true, ne_eq,
      Fin.ext_iff]
    exact Nat.pos_iff_ne_zero.symm
  rw [← hfil, Finset.add_sum_erase Finset.univ g (Finset.mem_univ _)]

private lemma cubesum_mem_sdpFeasibleSet {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : IsBinaryMatrix M) (hΔ : 0 < maxDegree M) :
    bipartiteSpectralCombination M
        (fun i ↦ if i.1 < n then ((isHermitian_bipartiteSymm M).eigenvalues₀ i) ^ 2 / maxDegree M
          else 0) ∈ sdpFeasibleSet n n := by
  set Δ : ℝ := maxDegree M
  let lam := (isHermitian_bipartiteSymm M).eigenvalues₀
  let a : Fin (Fintype.card (Fin n ⊕ Fin n)) → ℝ :=
    fun i ↦ if i.1 < n then (lam i) ^ 2 / Δ else 0
  have ha : ∀ i, 0 ≤ a i := fun i ↦ by dsimp [a]; split_ifs <;> positivity
  have hdiff_psd : ((1 / Δ) • (bipartiteSymm M * bipartiteSymm M) -
      bipartiteSpectralCombination M a).PosSemidef := by
    rw [bipartiteSymm_mul_self_eq_bipartiteSpectralCombination, smul_bipartiteSpectralCombination,
      bipartiteSpectralCombination_sub]
    refine posSemidef_bipartiteSpectralCombination M fun i ↦ ?_
    dsimp [a]
    split_ifs with hi
    · rw [show (1 / Δ) * (lam i) ^ 2 - (lam i) ^ 2 / Δ = 0 by ring]
    · simp only [sub_zero]; positivity
  refine (mem_sdpFeasibleSet_iff).mpr ⟨posSemidef_bipartiteSpectralCombination M ha, fun q ↦ ?_⟩
  have h0 : 0 ≤ ((1 / Δ) • (bipartiteSymm M * bipartiteSymm M) -
      bipartiteSpectralCombination M a) q q := hdiff_psd.diag_nonneg
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_nonneg] at h0
  have hAA_le : (bipartiteSymm M * bipartiteSymm M) q q ≤ Δ := by
    rw [bipartiteSymm_mul_self]
    rcases q with i | j
    · simp only [Matrix.fromBlocks_apply₁₁, Matrix.mul_apply, Matrix.transpose_apply, ← sq]
      calc
        ∑ k : Fin n, (M i k) ^ 2 = rowDeg M i := by
          rw [rowDeg_def]
          exact Finset.sum_congr rfl fun k _ ↦ by
            rcases isBinaryMatrix_iff.mp hM i k with h | h <;> simp [h]
        _ ≤ Δ := rowDeg_le_maxDegree M i
    · simp only [Matrix.fromBlocks_apply₂₂, Matrix.mul_apply, Matrix.transpose_apply, ← sq]
      calc
        ∑ k : Fin n, (M k j) ^ 2 = colDeg M j := by
          rw [colDeg_def]
          exact Finset.sum_congr rfl fun k _ ↦ by
            rcases isBinaryMatrix_iff.mp hM k j with h | h <;> simp [h]
        _ ≤ Δ := colDeg_le_maxDegree M j
  calc
    bipartiteSpectralCombination M a q q ≤ (1 / Δ) * (bipartiteSymm M * bipartiteSymm M) q q := h0
    _ ≤ (1 / Δ) * Δ := mul_le_mul_of_nonneg_left hAA_le (by positivity)
    _ = 1 := one_div_mul_cancel hΔ.ne'

private lemma cubesum_sum_a_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (Δ : ℝ) :
    ∑ i : Fin (Fintype.card (Fin n ⊕ Fin n)),
        (if i.1 < n then ((isHermitian_bipartiteSymm M).eigenvalues₀ i) ^ 2 / Δ else 0) *
          (isHermitian_bipartiteSymm M).eigenvalues₀ i =
      (1 / Δ) * ∑ i : Fin n,
        ((isHermitian_bipartiteSymm M).eigenvalues₀
          ⟨i.1, Nat.lt_of_lt_of_le i.2 (by simp)⟩) ^ 3 := by
  let lam := (isHermitian_bipartiteSymm M).eigenvalues₀
  have hleft :
      ∑ i : Fin (Fintype.card (Fin n ⊕ Fin n)), (if i.1 < n then (lam i) ^ 2 / Δ else 0) * lam i =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card (Fin n ⊕ Fin n)) ↦ i.1 < n),
          (lam i) ^ 3 / Δ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring
  let f : Fin n ↪ Fin (Fintype.card (Fin n ⊕ Fin n)) :=
    ⟨fun i ↦ ⟨i.1, Nat.lt_of_lt_of_le i.2 (by simp)⟩,
      fun _ _ hij ↦ Fin.ext (by simpa using congrArg Fin.val hij)⟩
  have hmap : Finset.univ.map f =
      Finset.univ.filter (fun i : Fin (Fintype.card (Fin n ⊕ Fin n)) ↦ i.1 < n) := by
    ext k
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter, f]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ i.2, fun hk ↦ ⟨⟨k.1, hk⟩, rfl⟩⟩
  rw [hleft, ← hmap, Finset.sum_map, one_div, Finset.mul_sum]
  have hf_apply : ∀ i : Fin n, f i = ⟨i.1, Nat.lt_of_lt_of_le i.2 (by simp)⟩ := fun _ ↦ rfl
  simp only [hf_apply, div_eq_mul_inv]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Cubic eigenvalue lower bound on `pdisc M` for square binary matrices:
`(1 / maxDegree M) * ∑_{1 ≤ i < n} λ_i ^ 3 ≤ pdisc M`. -/
theorem lemma_cubesum {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : IsBinaryMatrix M) :
    (1 / maxDegree M) *
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < i.1),
          ((isHermitian_bipartiteSymm M).eigenvalues₀
            ⟨i.1, Nat.lt_of_lt_of_le i.2 (by simp)⟩) ^ 3 ≤
      pdisc M := by
  have hΔ_nn : 0 ≤ maxDegree M := maxDegree_nonneg hM.nonneg
  rcases hΔ_nn.eq_or_lt with hΔ0 | hΔ_pos
  · rw [← hΔ0]
    simp [pdisc_nonneg M]
  have hn : 0 < n := by
    by_contra hn0
    have hn_eq : n = 0 := Nat.eq_zero_of_not_pos hn0
    subst hn_eq
    linarith [show maxDegree M = 0 by simp [maxDegree_def]]
  set Δ : ℝ := maxDegree M
  let hA := isHermitian_bipartiteSymm M
  let lam := hA.eigenvalues₀
  let a : Fin (Fintype.card (Fin n ⊕ Fin n)) → ℝ :=
    fun i ↦ if i.1 < n then (lam i) ^ 2 / Δ else 0
  have ha : ∀ i, 0 ≤ a i := fun i ↦ by dsimp [a]; split_ifs <;> positivity
  let idx0 : Fin (Fintype.card (Fin n ⊕ Fin n)) := ⟨0, by simp [hn]⟩
  let R : ℝ := (lam idx0) ^ 2 / Δ
  have hR : ∀ i, a i + a (Fin.rev i) ≤ R := by
    have ha_le : ∀ k : Fin (Fintype.card (Fin n ⊕ Fin n)), a k ≤ R := fun k ↦ by
      dsimp [a, R]
      split_ifs with hk
      · have hk0 : 0 ≤ lam k := eigenvalues₀_bipartiteSymm_nonneg_of_lt M k hk
        have hk_le : lam k ≤ lam idx0 :=
          hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (Nat.zero_le k.1))
        exact div_le_div_of_nonneg_right (sq_le_sq' (by linarith) hk_le) hΔ_pos.le
      · positivity
    intro i
    have hcard : Fintype.card (Fin n ⊕ Fin n) = n + n := by simp
    have hsum_val : i.1 + (Fin.rev i).1 = n + n - 1 := by
      have hrev_val := Fin.val_rev i
      omega
    by_cases hi : i.1 < n
    · have hrev : ¬ ((Fin.rev i).1 < n) := by omega
      have harev : a (Fin.rev i) = 0 := by
        dsimp [a]
        split_ifs with h
        · exact absurd h hrev
        · rfl
      rw [harev, add_zero]
      exact ha_le i
    · have hai : a i = 0 := by dsimp [a]; split_ifs; rfl
      rw [hai, zero_add]
      exact ha_le (Fin.rev i)
  have hdiscX := lemma_discX_bound M (density_nonneg hM) ha hR
  have hX_le := sdpDisc_le_pdisc M (cubesum_mem_sdpFeasibleSet M hM hΔ_pos)
  have hdens_eq : density M * (((n + n : ℕ) : ℝ) / 2) * R =
      (1 / Δ) * (avgDegree M * (lam idx0) ^ 2) := by
    have hhalf : (((n + n : ℕ) : ℝ) / 2) = (n : ℝ) := by push_cast; ring
    rw [hhalf, ← mul_assoc, ← avgDegree_eq_density_mul M rfl]
    dsimp [R]
    ring
  have havg_le : avgDegree M ≤ lam idx0 := by
    rw [avgDegree_eq_sum_div hn M]
    exact avgSum_le_eigenvalues₀_zero hn M
  have hlam0_abs : avgDegree M * (lam idx0) ^ 2 ≤ (lam idx0) ^ 3 := by
    rw [show (lam idx0) ^ 3 = lam idx0 * (lam idx0) ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right havg_le (sq_nonneg _)
  have hsplit := sum_fin_split_zero hn (fun i : Fin n ↦
    (lam ⟨i.1, Nat.lt_of_lt_of_le i.2 (by simp)⟩) ^ 3)
  have hdiff_le :
      (1 / Δ) * ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < i.1),
          (lam ⟨i.1, Nat.lt_of_lt_of_le i.2 (by simp)⟩) ^ 3 ≤
        ∑ i, a i * lam i - density M * (((n + n : ℕ) : ℝ) / 2) * R := by
    rw [cubesum_sum_a_eq M Δ, hdens_eq, hsplit]
    have hidx : (⟨(⟨0, hn⟩ : Fin n).1, Nat.lt_of_lt_of_le (⟨0, hn⟩ : Fin n).2 (by simp)⟩ :
        Fin (Fintype.card (Fin n ⊕ Fin n))) = idx0 := by rfl
    rw [hidx]
    calc
      (1 / Δ) * ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < i.1),
          (lam ⟨i.1, Nat.lt_of_lt_of_le i.2 (by simp)⟩) ^ 3
          ≤ (1 / Δ) * (((lam idx0) ^ 3 - avgDegree M * (lam idx0) ^ 2) +
              ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < i.1),
                (lam ⟨i.1, Nat.lt_of_lt_of_le i.2 (by simp)⟩) ^ 3) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  exact hdiff_le.trans (hdiscX.trans hX_le)

private lemma sum_filter_pos_pow_eq_sum_fin {n r : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hr : M.rank ≤ r) (hr2 : 2 ≤ r) (p : ℕ) (hp : 1 ≤ p) :
    let lam := (isHermitian_bipartiteSymm M).eigenvalues₀
    let f : Fin (r - 1) → ℝ := fun j ↦
      if h : j.1 + 1 < n then lam ⟨j.1 + 1, Nat.lt_of_lt_of_le h (by simp)⟩ else 0
    ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < i.1),
        (lam ⟨i.1, Nat.lt_of_lt_of_le i.2 (by simp)⟩) ^ p =
      ∑ j : Fin (r - 1), (f j) ^ p := by
  dsimp only
  let lam := (isHermitian_bipartiteSymm M).eigenvalues₀
  let g : ℕ → ℝ := fun t ↦ if h : t < n then lam ⟨t, Nat.lt_of_lt_of_le h (by simp)⟩ else 0
  have hp0 : p ≠ 0 := by omega
  have hL : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < i.1),
      (lam ⟨i.1, Nat.lt_of_lt_of_le i.2 (by simp)⟩) ^ p =
      ∑ t ∈ Finset.Ico 1 (max n r), (g t) ^ p := by
    have hIco_n :
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < i.1),
            (lam ⟨i.1, Nat.lt_of_lt_of_le i.2 (by simp)⟩) ^ p =
          ∑ t ∈ Finset.Ico 1 n, (g t) ^ p := by
      refine Finset.sum_bij (fun i _ ↦ i.1)
        (fun i hi ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2, i.2⟩)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun t ht ↦ ⟨⟨t, (Finset.mem_Ico.mp ht).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp ht).1⟩, rfl⟩)
        (fun i _ ↦ by simp [g, i.2])
    rw [hIco_n]
    refine Finset.sum_subset (Finset.Ico_subset_Ico_right (le_max_left n r)) fun t ht hnot ↦ ?_
    rw [Finset.mem_Ico] at ht hnot
    simp [g, show ¬ t < n by omega, zero_pow hp0]
  have hR : ∑ j : Fin (r - 1),
      (if h : j.1 + 1 < n then lam ⟨j.1 + 1, Nat.lt_of_lt_of_le h (by simp)⟩ else 0) ^ p =
      ∑ t ∈ Finset.Ico 1 (max n r), (g t) ^ p := by
    have hIco_r :
        ∑ j : Fin (r - 1),
            (if h : j.1 + 1 < n then lam ⟨j.1 + 1, Nat.lt_of_lt_of_le h (by simp)⟩ else 0) ^ p =
          ∑ t ∈ Finset.Ico 1 r, (g t) ^ p := by
      refine Finset.sum_bij (fun j _ ↦ j.1 + 1)
        (fun j _ ↦ Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
        (fun _ _ _ _ h ↦ Fin.ext (by omega))
        (fun t ht ↦ by
          obtain ⟨ht1, htr⟩ := Finset.mem_Ico.mp ht
          exact ⟨⟨t - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩)
        (fun j _ ↦ by dsimp [g])
    rw [hIco_r]
    refine Finset.sum_subset (Finset.Ico_subset_Ico_right (le_max_right n r)) fun t ht hnot ↦ ?_
    rw [Finset.mem_Ico] at ht hnot
    have hgt : g t = 0 := by
      dsimp [g]
      split_ifs with htn
      · exact eigenvalues₀_bipartiteSymm_eq_zero_of_rank_le M hr
          ⟨t, Nat.lt_of_lt_of_le htn (by simp)⟩ (by dsimp only; omega) htn
      · rfl
    rw [hgt, zero_pow hp0]
  exact hL.trans hR.symm

private lemma sum_pos_sq_tail_ge {n : ℕ} (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : IsBinaryMatrix M) (hd : avgDegree M ≤ (n : ℝ) / 2)
    (hΔ : maxDegree M ≤ 1.1 * avgDegree M) :
    0.395 * avgDegree M * n ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < i.1),
        ((isHermitian_bipartiteSymm M).eigenvalues₀
          ⟨i.1, Nat.lt_of_lt_of_le i.2 (by simp)⟩) ^ 2 := by
  have hd_nn : 0 ≤ avgDegree M := avgDegree_nonneg hM
  let lam := (isHermitian_bipartiteSymm M).eigenvalues₀
  let idx0 : Fin (Fintype.card (Fin n ⊕ Fin n)) := ⟨0, by simp [hn]⟩
  have hsum2_all :
      ∑ i : Fin n, (lam ⟨i.1, Nat.lt_of_lt_of_le i.2 (by simp)⟩) ^ 2 = avgDegree M * n := by
    rw [sum_sq_eigenvalues₀_bipartiteSymm_left M, sum_sq_eq_onesCount hM,
      onesCount_eq_avgDegree_mul hn M]
  have hlam0_le : lam idx0 ≤ maxDegree M :=
    eigenvalues₀_zero_le_maxDeg hn M hM.nonneg
      (fun i ↦ by rw [← rowDeg_def M i]; exact rowDeg_le_maxDegree M i)
      (fun j ↦ by rw [← colDeg_def M j]; exact colDeg_le_maxDegree M j)
  have hlam0_nn : 0 ≤ lam idx0 := eigenvalues₀_bipartiteSymm_nonneg_of_lt M idx0 hn
  have hlam0_sq : (lam idx0) ^ 2 ≤ 0.605 * avgDegree M * n := by
    have h1 : (lam idx0) ^ 2 ≤ (maxDegree M) ^ 2 :=
      sq_le_sq' (by linarith [maxDegree_nonneg hM.nonneg]) hlam0_le
    have h2 : (maxDegree M) ^ 2 ≤ (1.1 * avgDegree M) ^ 2 :=
      sq_le_sq' (by linarith [maxDegree_nonneg hM.nonneg]) hΔ
    have h3 : (avgDegree M) ^ 2 ≤ avgDegree M * ((n : ℝ) / 2) := by
      rw [sq]; exact mul_le_mul_of_nonneg_left hd hd_nn
    nlinarith
  have hsplit2 := sum_fin_split_zero hn (fun i : Fin n ↦
    (lam ⟨i.1, Nat.lt_of_lt_of_le i.2 (by simp)⟩) ^ 2)
  have hidx : (⟨(⟨0, hn⟩ : Fin n).1, Nat.lt_of_lt_of_le (⟨0, hn⟩ : Fin n).2 (by simp)⟩ :
      Fin (Fintype.card (Fin n ⊕ Fin n))) = idx0 := by rfl
  rw [hsplit2, hidx] at hsum2_all
  linarith

/-- Low-rank discrepancy lower bound under bounded maximum degree: if `M : Matrix (Fin n) (Fin n) ℝ`
is binary with `M.rank ≤ r`, `avgDegree M ≤ n / 2`, and `maxDegree M ≤ 1.1 * avgDegree M`, then
`Real.sqrt (avgDegree M) * (n * Real.sqrt n) / (7 * Real.sqrt r) ≤ pdisc M`. -/
theorem lemma_lowrank {n r : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : IsBinaryMatrix M)
    (hr : M.rank ≤ r) (hd : avgDegree M ≤ (n : ℝ) / 2)
    (hΔ : maxDegree M ≤ 1.1 * avgDegree M) :
    Real.sqrt (avgDegree M) * ((n : ℝ) * Real.sqrt n) / (7 * Real.sqrt r) ≤ pdisc M := by
  have hd_nn : 0 ≤ avgDegree M := avgDegree_nonneg hM
  rcases eq_or_lt_of_le hd_nn with hd0 | hd_pos
  · simp [← hd0, pdisc_nonneg M]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [pdisc_nonneg M]
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · simp [pdisc_nonneg M]
  let lam := (isHermitian_bipartiteSymm M).eigenvalues₀
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have htail2 := sum_pos_sq_tail_ge hn M hM hd hΔ
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hr_pos) with _ | hr2
  · have hr_one : M.rank ≤ 1 := by omega
    exfalso
    have htail_zero :
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < i.1),
          (lam ⟨i.1, Nat.lt_of_lt_of_le i.2 (by simp)⟩) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hzero : lam ⟨i.1, Nat.lt_of_lt_of_le i.2 (by simp)⟩ = 0 :=
        eigenvalues₀_bipartiteSymm_eq_zero_of_rank_le M hr_one
          ⟨i.1, Nat.lt_of_lt_of_le i.2 (by simp)⟩ hi i.2
      rw [hzero, zero_pow (by norm_num)]
    rw [htail_zero] at htail2
    nlinarith
  · have hr2' : 2 ≤ r := hr2
    let f : Fin (r - 1) → ℝ := fun j ↦
      if h : j.1 + 1 < n then lam ⟨j.1 + 1, Nat.lt_of_lt_of_le h (by simp)⟩ else 0
    have hf : ∀ j, 0 ≤ f j := fun j ↦ by
      dsimp [f]; split_ifs with hj
      · exact eigenvalues₀_bipartiteSymm_nonneg_of_lt M _ hj
      · exact le_rfl
    have hsum2_eq := sum_filter_pos_pow_eq_sum_fin M hr hr2' 2 (by norm_num)
    have hsum3_eq := sum_filter_pos_pow_eq_sum_fin M hr hr2' 3 (by norm_num)
    have hS : avgDegree M * n / 3 ≤ ∑ j : Fin (r - 1), (f j) ^ 2 := by
      rw [← hsum2_eq]; linarith [mul_pos hd_pos hn_pos]
    have hmean := mul_sqrt_div_sqrt_le_sum_cube (by omega) f hf (by positivity) hS
    have hcube := lemma_cubesum M hM
    rw [hsum3_eq] at hcube
    have hΔ_pos : 0 < maxDegree M := by
      by_contra hle
      have hΔ0 : maxDegree M = 0 := le_antisymm (not_lt.mp hle) (maxDegree_nonneg hM.nonneg)
      have hones0 : onesCount M = 0 := by
        rw [onesCount_def]
        exact Finset.sum_eq_zero fun i _ ↦ le_antisymm
          (by rw [← rowDeg_def, ← hΔ0]; exact rowDeg_le_maxDegree M i)
          (Finset.sum_nonneg fun j _ ↦ hM.nonneg i j)
      rw [onesCount_eq_avgDegree_mul hn M] at hones0
      rcases mul_eq_zero.mp hones0 with h | h <;> linarith
    have hpdisc_ge : (1 / (1.1 * avgDegree M)) *
        ((avgDegree M * n / 3) * Real.sqrt (avgDegree M * n / 3) /
          Real.sqrt (r - 1 : ℕ)) ≤ pdisc M := by
      have hinv := one_div_le_one_div_of_le hΔ_pos hΔ
      have hsum3_nn : 0 ≤ ∑ j : Fin (r - 1), (f j) ^ 3 :=
        Finset.sum_nonneg fun j _ ↦ pow_nonneg (hf j) 3
      calc
        (1 / (1.1 * avgDegree M)) *
            ((avgDegree M * n / 3) * Real.sqrt (avgDegree M * n / 3) /
              Real.sqrt (r - 1 : ℕ))
            ≤ (1 / (1.1 * avgDegree M)) * ∑ j : Fin (r - 1), (f j) ^ 3 :=
              mul_le_mul_of_nonneg_left hmean (by positivity)
        _ ≤ (1 / maxDegree M) * ∑ j : Fin (r - 1), (f j) ^ 3 :=
              mul_le_mul_of_nonneg_right hinv hsum3_nn
        _ ≤ pdisc M := hcube
    have hconst : 3.3 * Real.sqrt 3 ≤ 7 := by
      refine (sq_le_sq₀ (by positivity) (by norm_num)).mp ?_
      calc
        (3.3 * Real.sqrt 3) ^ 2 = 3.3 ^ 2 * (Real.sqrt 3) ^ 2 := by ring
        _ = 3.3 ^ 2 * 3 := by rw [Real.sq_sqrt (by norm_num)]
        _ ≤ 7 ^ 2 := by norm_num
    have hdenom_le : (3.3 * Real.sqrt 3) * Real.sqrt (r - 1 : ℕ) ≤ 7 * Real.sqrt r :=
      mul_le_mul hconst (Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le r 1))
        (Real.sqrt_nonneg _) (by norm_num)
    have hrew : (1 / (1.1 * avgDegree M)) *
        ((avgDegree M * n / 3) * Real.sqrt (avgDegree M * n / 3) /
          Real.sqrt (r - 1 : ℕ)) =
        Real.sqrt (avgDegree M) * ((n : ℝ) * Real.sqrt n) /
          ((3.3 * Real.sqrt 3) * Real.sqrt (r - 1 : ℕ)) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul hd_nn]
      field_simp
      ring
    rw [hrew] at hpdisc_ge
    have hdenom_pos : 0 < (3.3 * Real.sqrt 3) * Real.sqrt (r - 1 : ℕ) := by
      have hr1_pos : (0 : ℝ) < (r - 1 : ℕ) := by exact_mod_cast (by omega : 0 < r - 1)
      positivity
    exact (div_le_div_of_nonneg_left (by positivity) hdenom_pos hdenom_le).trans hpdisc_ge

/-- Real-power (`rpow`) variant of `lemma_lowrank`. -/
theorem lemma_lowrank_rpow {n r : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : IsBinaryMatrix M)
    (hr : M.rank ≤ r) (hd : avgDegree M ≤ (n : ℝ) / 2)
    (hΔ : maxDegree M ≤ 1.1 * avgDegree M) :
    avgDegree M ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) / (7 * Real.sqrt r) ≤ pdisc M := by
  have h1 : avgDegree M ^ (1 / 2 : ℝ) = Real.sqrt (avgDegree M) :=
    (Real.sqrt_eq_rpow (avgDegree M)).symm
  have h2 : (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) * Real.sqrt n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (Nat.cast_pos.mpr hn),
        Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [h1, h2]
  exact lemma_lowrank M hM hr hd hΔ

private lemma half_delta_submatrixOnesCount_le_submatrixDisc {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (hd_nn : 0 ≤ avgDegree M)
    (U : Finset (Fin n)) (hU : ∀ i ∈ U, 1.01 * avgDegree M ≤ rowDeg M i) :
    0.005 * submatrixOnesCount M U Finset.univ ≤ submatrixDisc M U Finset.univ := by
  have hdisc_eq : submatrixDisc M U Finset.univ = ∑ i ∈ U, (rowDeg M i - avgDegree M) := by
    rw [submatrixDisc_def, submatrixOnesCount_def, Finset.card_univ, Fintype.card_fin,
      mul_right_comm, ← avgDegree_eq_density_mul M rfl]
    simp only [rowDeg_def, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  have hones_eq : submatrixOnesCount M U Finset.univ = ∑ i ∈ U, rowDeg M i := by
    rw [submatrixOnesCount_def]
    exact Finset.sum_congr rfl fun i _ ↦ (rowDeg_def M i).symm
  rw [hdisc_eq, hones_eq, Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi ↦ by linarith [hU i hi, hd_nn]

private def trimHighDeg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (U_r U_c : Finset (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i ↦ if i ∈ U_r then (0 : ℝ) else 1) * M *
    Matrix.diagonal (fun j ↦ if j ∈ U_c then (0 : ℝ) else 1)

private lemma trimHighDeg_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (U_r U_c : Finset (Fin n)) (i j : Fin n) :
    trimHighDeg M U_r U_c i j =
      (if i ∈ U_r then (0 : ℝ) else 1) * M i j * (if j ∈ U_c then (0 : ℝ) else 1) := by
  rw [trimHighDeg, Matrix.mul_diagonal, Matrix.diagonal_mul]

private lemma isBinaryMatrix_trimHighDeg {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsBinaryMatrix M) (U_r U_c : Finset (Fin n)) :
    IsBinaryMatrix (trimHighDeg M U_r U_c) := by
  rw [isBinaryMatrix_iff]
  intro i j
  rw [trimHighDeg_apply]
  by_cases hi : i ∈ U_r <;> by_cases hj : j ∈ U_c
  · simp [hi, hj]
  · simp [hi, hj]
  · simp [hi, hj]
  · simpa [hi, hj] using isBinaryMatrix_iff.mp hM i j

private lemma trimHighDeg_le {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsBinaryMatrix M) (U_r U_c : Finset (Fin n)) (i j : Fin n) :
    trimHighDeg M U_r U_c i j ≤ M i j := by
  rw [trimHighDeg_apply]
  have hij := hM.nonneg i j
  by_cases hi : i ∈ U_r <;> by_cases hj : j ∈ U_c <;> simp [hi, hj, hij]

private lemma sum_abs_sub_trimHighDeg_le {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsBinaryMatrix M) (U_r U_c : Finset (Fin n)) :
    ∑ i : Fin n, ∑ j : Fin n, |M i j - trimHighDeg M U_r U_c i j| ≤
      submatrixOnesCount M U_r Finset.univ + submatrixOnesCount M Finset.univ U_c := by
  have hle : ∀ i j : Fin n, |M i j - trimHighDeg M U_r U_c i j| ≤
      (if i ∈ U_r then M i j else 0) + (if j ∈ U_c then M i j else 0) := fun i j ↦ by
    rw [abs_of_nonneg (sub_nonneg.mpr (trimHighDeg_le hM U_r U_c i j)), trimHighDeg_apply]
    have hij := hM.nonneg i j
    by_cases hi : i ∈ U_r <;> by_cases hj : j ∈ U_c <;> simp [hi, hj, hij]
  calc
    ∑ i : Fin n, ∑ j : Fin n, |M i j - trimHighDeg M U_r U_c i j|
        ≤ ∑ i : Fin n, ∑ j : Fin n,
            ((if i ∈ U_r then M i j else 0) + (if j ∈ U_c then M i j else 0)) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hle i j
    _ = (∑ i : Fin n, ∑ j : Fin n, if i ∈ U_r then M i j else 0) +
          (∑ i : Fin n, ∑ j : Fin n, if j ∈ U_c then M i j else 0) := by
          simp only [Finset.sum_add_distrib]
    _ = submatrixOnesCount M U_r Finset.univ + submatrixOnesCount M Finset.univ U_c := by
          rw [submatrixOnesCount_def, submatrixOnesCount_def]
          congr 1
          · simp_rw [show ∀ i : Fin n, (∑ j : Fin n, if i ∈ U_r then M i j else 0) =
                if i ∈ U_r then ∑ j : Fin n, M i j else 0 from fun i ↦ by split_ifs <;> simp]
            rw [← Finset.sum_filter]
            exact Finset.sum_congr (by ext i; simp) fun _ _ ↦ rfl
          · refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.sum_filter]
            exact Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl

private lemma trimHighDeg_maxDegree_le {n : ℕ} (hn : 0 < n) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsBinaryMatrix M) (hd_nn : 0 ≤ avgDegree M) :
    let U_r := Finset.univ.filter (fun i ↦ 1.01 * avgDegree M ≤ rowDeg M i)
    let U_c := Finset.univ.filter (fun j ↦ 1.01 * avgDegree M ≤ colDeg M j)
    maxDegree (trimHighDeg M U_r U_c) ≤ 1.01 * avgDegree M := by
  classical
  intro U_r U_c
  rw [maxDegree_def]
  simp only [hn, or_self, ↓reduceDIte]
  refine Finset.sup'_le _ _ fun q _ ↦ ?_
  rcases q with i | j
  · simp only [Sum.elim_inl]
    by_cases hi : i ∈ U_r
    · have h0 : rowDeg (trimHighDeg M U_r U_c) i = 0 := by
        rw [rowDeg_def]
        exact Finset.sum_eq_zero fun j _ ↦ by simp [trimHighDeg_apply, hi]
      linarith
    · have hi_lt : rowDeg M i < 1.01 * avgDegree M := by
        by_contra hge
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_lt.mp hge⟩)
      have hrow : rowDeg (trimHighDeg M U_r U_c) i ≤ rowDeg M i := by
        rw [rowDeg_def, rowDeg_def]
        exact Finset.sum_le_sum fun j _ ↦ trimHighDeg_le hM U_r U_c i j
      linarith
  · simp only [Sum.elim_inr]
    by_cases hj : j ∈ U_c
    · have h0 : colDeg (trimHighDeg M U_r U_c) j = 0 := by
        rw [colDeg_def]
        exact Finset.sum_eq_zero fun i _ ↦ by simp [trimHighDeg_apply, hj]
      linarith
    · have hj_lt : colDeg M j < 1.01 * avgDegree M := by
        by_contra hge
        exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, not_lt.mp hge⟩)
      have hcol : colDeg (trimHighDeg M U_r U_c) j ≤ colDeg M j := by
        rw [colDeg_def, colDeg_def]
        exact Finset.sum_le_sum fun i _ ↦ trimHighDeg_le hM U_r U_c i j
      linarith

private lemma lemma_main_small_case {n r : ℕ} (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : IsBinaryMatrix M) (hr : M.rank ≤ r) (hd : avgDegree M ≤ (n : ℝ) / 2) :
    let D := min (avgDegree M * n)
      (Real.sqrt (avgDegree M) * ((n : ℝ) * Real.sqrt n) / Real.sqrt r / 7)
    let U_r := Finset.univ.filter (fun i ↦ 1.01 * avgDegree M ≤ rowDeg M i)
    let U_c := Finset.univ.filter (fun j ↦ 1.01 * avgDegree M ≤ colDeg M j)
    submatrixOnesCount M U_r Finset.univ + submatrixOnesCount M Finset.univ U_c < 0.01 * D →
      0.46 * D ≤ pdisc M := by
  classical
  intro D U_r U_c hsmall
  set M' := trimHighDeg M U_r U_c
  have hM' : IsBinaryMatrix M' := isBinaryMatrix_trimHighDeg hM U_r U_c
  have hr' : M'.rank ≤ r := by
    rw [show M' = Matrix.diagonal (fun i ↦ if i ∈ U_r then (0 : ℝ) else 1) * M *
      Matrix.diagonal (fun j ↦ if j ∈ U_c then (0 : ℝ) else 1) from rfl]
    exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans hr)
  have hdiff_sum := sum_abs_sub_trimHighDeg_le hM U_r U_c
  have hones_sub : onesCount M - onesCount M' ≤
      submatrixOnesCount M U_r Finset.univ + submatrixOnesCount M Finset.univ U_c := by
    have heq : onesCount M - onesCount M' = ∑ i : Fin n, ∑ j : Fin n, |M i j - M' i j| := by
      rw [onesCount_def, onesCount_def, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦
          (abs_of_nonneg (sub_nonneg.mpr (trimHighDeg_le hM U_r U_c i j))).symm
    linarith
  have hd'_le : avgDegree M' ≤ avgDegree M := by
    rw [avgDegree_eq_sum_div hn M', avgDegree_eq_sum_div hn M]
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ trimHighDeg_le hM U_r U_c i j)
      (by positivity)
  have hD_le_dn : D ≤ avgDegree M * n := min_le_left _ _
  have hd'_ge : 0.99 * avgDegree M ≤ avgDegree M' := by
    rw [onesCount_eq_avgDegree_mul hn M, onesCount_eq_avgDegree_mul hn M'] at hones_sub
    exact le_of_mul_le_mul_right (by linarith) (Nat.cast_pos.mpr hn)
  have hΔ' : maxDegree M' ≤ 1.1 * avgDegree M' :=
    (trimHighDeg_maxDegree_le hn hM (avgDegree_nonneg hM)).trans (by linarith)
  have hlow := lemma_lowrank M' hM' hr' (hd'_le.trans hd) hΔ'
  have hpdisc_M' : D / 2 ≤ pdisc M' := by
    have hsqrt_num : 1 / 2 ≤ Real.sqrt 0.99 := by
      refine (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp ?_
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    have hsqrt_d : (1 / 2 : ℝ) * Real.sqrt (avgDegree M) ≤ Real.sqrt (avgDegree M') := calc
      (1 / 2 : ℝ) * Real.sqrt (avgDegree M)
          ≤ Real.sqrt 0.99 * Real.sqrt (avgDegree M) :=
            mul_le_mul_of_nonneg_right hsqrt_num (Real.sqrt_nonneg _)
      _ = Real.sqrt (0.99 * avgDegree M) := (Real.sqrt_mul (by norm_num) _).symm
      _ ≤ Real.sqrt (avgDegree M') := Real.sqrt_le_sqrt hd'_ge
    have hD_le_R : D ≤ Real.sqrt (avgDegree M) * ((n : ℝ) * Real.sqrt n) / (7 * Real.sqrt r) := by
      have h := min_le_right (avgDegree M * n)
        (Real.sqrt (avgDegree M) * ((n : ℝ) * Real.sqrt n) / Real.sqrt r / 7)
      have hdiv : Real.sqrt (avgDegree M) * ((n : ℝ) * Real.sqrt n) / Real.sqrt r / 7 =
          Real.sqrt (avgDegree M) * ((n : ℝ) * Real.sqrt n) / (7 * Real.sqrt r) := by ring
      linarith
    calc
      D / 2 ≤ (Real.sqrt (avgDegree M) * ((n : ℝ) * Real.sqrt n) / (7 * Real.sqrt r)) / 2 :=
            div_le_div_of_nonneg_right hD_le_R (by norm_num)
      _ = ((1 / 2 : ℝ) * Real.sqrt (avgDegree M)) * ((n : ℝ) * Real.sqrt n) / (7 * Real.sqrt r) :=
            by ring
      _ ≤ Real.sqrt (avgDegree M') * ((n : ℝ) * Real.sqrt n) / (7 * Real.sqrt r) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsqrt_d (by positivity))
              (by positivity)
      _ ≤ pdisc M' := hlow
  obtain ⟨X, hX_psd, hX_diag, hX_eq⟩ := exists_posSemidef_diag_le_one_sdpDisc_eq_pdisc M'
  have hX_mem : X ∈ sdpFeasibleSet n n := (mem_sdpFeasibleSet_iff).mpr ⟨hX_psd, hX_diag⟩
  have hpert := abs_sdpDisc_sub_le M M' (abs_apply_le_one_of_mem_sdpFeasibleSet hX_mem)
  have hpert' : |sdpDisc M X - sdpDisc M' X| ≤ 0.04 * D := by linarith
  have hsdp_M : sdpDisc M X ≤ pdisc M := sdpDisc_le_pdisc M hX_mem
  linarith [(abs_le.mp hpert').1]

/-- Unrestricted low-rank discrepancy lower bound: there exists a universal constant `c > 0`
such that for every square binary matrix `M : Matrix (Fin n) (Fin n) ℝ` with `M.rank ≤ r` and
`avgDegree M ≤ n / 2`,
`c * min (avgDegree M * n) (Real.sqrt (avgDegree M) * (n * Real.sqrt n) / Real.sqrt r) ≤ pdisc M`.
-/
theorem lemma_main :
    ∃ c : ℝ, 0 < c ∧
      ∀ {n r : ℕ} (M : Matrix (Fin n) (Fin n) ℝ),
        IsBinaryMatrix M → M.rank ≤ r → avgDegree M ≤ (n : ℝ) / 2 →
        c * min (avgDegree M * n)
          (Real.sqrt (avgDegree M) * ((n : ℝ) * Real.sqrt n) / Real.sqrt r) ≤ pdisc M := by
  classical
  refine ⟨1 / 140000, by norm_num, fun {n r} M hM hr hd ↦ ?_⟩
  have hd_nn : 0 ≤ avgDegree M := avgDegree_nonneg hM
  rcases eq_or_lt_of_le hd_nn with hd0 | _
  · have hmin0 : min (avgDegree M * n)
        (Real.sqrt (avgDegree M) * ((n : ℝ) * Real.sqrt n) / Real.sqrt r) ≤ 0 := by
      rw [← hd0]; simp
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hmin0) (pdisc_nonneg M)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [pdisc_nonneg M]
  rcases Nat.eq_zero_or_pos r with rfl | _
  · have hmin0 : min (avgDegree M * n)
        (Real.sqrt (avgDegree M) * ((n : ℝ) * Real.sqrt n) / Real.sqrt (0 : ℕ)) ≤ 0 := by
      simp only [Nat.cast_zero, Real.sqrt_zero, div_zero]
      exact min_le_right _ _
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hmin0) (pdisc_nonneg M)
  set D : ℝ := min (avgDegree M * n)
    (Real.sqrt (avgDegree M) * ((n : ℝ) * Real.sqrt n) / Real.sqrt r / 7)
  have hD_nn : 0 ≤ D := le_min (by positivity) (by positivity)
  have hD_ge : (1 / 7 : ℝ) * min (avgDegree M * n)
      (Real.sqrt (avgDegree M) * ((n : ℝ) * Real.sqrt n) / Real.sqrt r) ≤ D := by
    refine le_min ?_ ?_
    · exact le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
        (by nlinarith [hd_nn])
    · have hle := mul_le_mul_of_nonneg_left (min_le_right (avgDegree M * n)
        (Real.sqrt (avgDegree M) * ((n : ℝ) * Real.sqrt n) / Real.sqrt r))
        (by norm_num : (0 : ℝ) ≤ 1 / 7)
      linarith
  set U_r : Finset (Fin n) := Finset.univ.filter (fun i ↦ 1.01 * avgDegree M ≤ rowDeg M i)
  set U_c : Finset (Fin n) := Finset.univ.filter (fun j ↦ 1.01 * avgDegree M ≤ colDeg M j)
  set t_r : ℝ := submatrixOnesCount M U_r Finset.univ
  set t_c : ℝ := submatrixOnesCount M Finset.univ U_c
  have hmainD : 0.00005 * D ≤ pdisc M := by
    by_cases hbig : 0.01 * D ≤ t_r + t_c
    · have htr : 0.005 * t_r ≤ posDisc M :=
        (half_delta_submatrixOnesCount_le_submatrixDisc M hd_nn U_r
          (fun i hi ↦ (Finset.mem_filter.mp hi).2)).trans
          (submatrixDisc_le_posDisc M U_r Finset.univ)
      have htc : 0.005 * t_c ≤ posDisc M := by
        have hT : avgDegree Mᵀ = avgDegree M := by simp [avgDegree_def]
        have hU_cT : ∀ j ∈ U_c, 1.01 * avgDegree Mᵀ ≤ rowDeg Mᵀ j := fun j hj ↦ by
          rw [hT]
          simpa [rowDeg_def, colDeg_def] using (Finset.mem_filter.mp hj).2
        have hsub := half_delta_submatrixOnesCount_le_submatrixDisc Mᵀ (hT ▸ hd_nn) U_c hU_cT
        rw [submatrixDisc_transpose, submatrixOnesCount_transpose] at hsub
        exact hsub.trans (submatrixDisc_le_posDisc M Finset.univ U_c)
      linarith [(claim_pdisc M).1]
    · linarith [lemma_main_small_case hn M hM hr hd (lt_of_not_ge hbig)]
  linarith

/-- Main low-rank discrepancy theorem: there exists a universal constant `c > 0` such that for
every binary matrix `M : Matrix (Fin m) (Fin n) ℝ` with `M.rank ≤ r` and `density M ≤ 1 / 2`,
`c * m * n * min (density M) (Real.sqrt (density M) / Real.sqrt r) ≤ disc M`. -/
theorem thm_disc_main :
    ∃ c : ℝ, 0 < c ∧
      ∀ {m n r : ℕ} (M : Matrix (Fin m) (Fin n) ℝ),
        IsBinaryMatrix M → M.rank ≤ r → density M ≤ 1 / 2 →
        c * (m : ℝ) * (n : ℝ) * min (density M) (Real.sqrt (density M) / Real.sqrt r) ≤
          disc M := by
  obtain ⟨c₀, hc₀_pos, hmain⟩ := lemma_main
  refine ⟨c₀ / 64, div_pos hc₀_pos (by norm_num), fun {m n r} M hM hr hp ↦ ?_⟩
  have hp_nn : 0 ≤ density M := density_nonneg hM
  rcases eq_or_lt_of_le (by positivity : (0 : ℝ) ≤ (m : ℝ) * (n : ℝ)) with hmn0 | hmn_pos
  · have hL : (c₀ / 64) * (m : ℝ) * (n : ℝ) *
        min (density M) (Real.sqrt (density M) / Real.sqrt r) = 0 := by
      calc
        (c₀ / 64) * (m : ℝ) * (n : ℝ) * min (density M) (Real.sqrt (density M) / Real.sqrt r)
            = (c₀ / 64) * ((m : ℝ) * (n : ℝ)) *
                min (density M) (Real.sqrt (density M) / Real.sqrt r) := by ring
        _ = 0 := by rw [← hmn0]; ring
    rw [hL]
    exact disc_nonneg M
  · let M' := tensorBlowupFin M
    set N : ℝ := (m : ℝ) * (n : ℝ)
    have hN_cast : ((m * n : ℕ) : ℝ) = N := by push_cast; rfl
    have havg' : avgDegree M' = density M * N := by
      rw [avgDegree_eq_density_mul M' rfl, density_tensorBlowup, hN_cast]
    have hd' : avgDegree M' ≤ ((m * n : ℕ) : ℝ) / 2 := by
      rw [havg', hN_cast]
      linarith [mul_le_mul_of_nonneg_right hp hmn_pos.le]
    have hbound := hmain M' (isBinaryMatrix_tensorBlowup hM)
      ((rank_tensorBlowupFin M).symm ▸ hr) hd'
    rw [havg', hN_cast] at hbound
    have hterm2 : Real.sqrt (density M * N) * (N * Real.sqrt N) / Real.sqrt r =
        N ^ 2 * (Real.sqrt (density M) / Real.sqrt r) := by
      rw [Real.sqrt_mul hp_nn]
      calc
        Real.sqrt (density M) * Real.sqrt N * (N * Real.sqrt N) / Real.sqrt r
            = (Real.sqrt N * Real.sqrt N) * N * (Real.sqrt (density M) / Real.sqrt r) := by ring
        _ = N ^ 2 * (Real.sqrt (density M) / Real.sqrt r) := by
              rw [Real.mul_self_sqrt hmn_pos.le]; ring
    rw [show (density M * N) * N = N ^ 2 * density M by ring, hterm2,
      ← mul_min_of_nonneg _ _ (sq_nonneg N)] at hbound
    have hcomb : c₀ * (N ^ 2 * min (density M) (Real.sqrt (density M) / Real.sqrt r)) ≤
        64 * N * disc M :=
      hbound.trans ((pdisc_tensorBlowup_le_mul_disc M).trans_eq (by simp only [N]; ring))
    have hdiv : (c₀ / 64) * N * min (density M) (Real.sqrt (density M) / Real.sqrt r) ≤ disc M :=
      le_of_mul_le_mul_left (by
        calc
          64 * N * ((c₀ / 64) * N * min (density M) (Real.sqrt (density M) / Real.sqrt r))
              = c₀ * (N ^ 2 * min (density M) (Real.sqrt (density M) / Real.sqrt r)) := by ring
          _ ≤ 64 * N * disc M := hcomb) (by positivity)
    exact (by simp only [N]; ring :
      (c₀ / 64) * (m : ℝ) * (n : ℝ) * min (density M) (Real.sqrt (density M) / Real.sqrt r) =
        (c₀ / 64) * N * min (density M) (Real.sqrt (density M) / Real.sqrt r)) ▸ hdiv

private lemma eq_zero_of_rank_eq_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hr : M.rank = 0) :
    M = 0 := by
  have hsum : ∑ i : Fin n, ∑ j : Fin n, (M i j) ^ 2 = 0 := by
    rw [← sum_sq_eigenvalues₀_bipartiteSymm_left M]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hzero := eigenvalues₀_bipartiteSymm_eq_zero_of_rank_le M hr.le
      ⟨i.1, Nat.lt_of_lt_of_le i.2 (by simp)⟩ (Nat.zero_le _) i.2
    simp [hzero]
  ext i j
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
    Finset.sum_nonneg fun b _ ↦ sq_nonneg (M a b)).mp hsum i (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
    sq_nonneg (M i b)).mp hi j (Finset.mem_univ j))

private lemma cor_main_min_ge {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (M : Matrix (Fin n) (Fin n) ℝ) (hp : 0 ≤ density M)
    (hlow : 1 / (8 * (r : ℝ)) ≤ density M) :
    (1 / 3 : ℝ) * (Real.sqrt (density M) * (n : ℝ) ^ 2 / Real.sqrt r) ≤
      min (avgDegree M * n)
        (Real.sqrt (avgDegree M) * ((n : ℝ) * Real.sqrt n) / Real.sqrt r) := by
  have havg : avgDegree M = density M * n := avgDegree_eq_density_mul M rfl
  have hsqrt_8 : Real.sqrt 8 ≤ 3 :=
    (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
  have h13 : (1 / 3 : ℝ) * (Real.sqrt (density M) / Real.sqrt r) ≤ density M := by
    have hsqrt_low : 1 / (Real.sqrt 8 * Real.sqrt r) ≤ Real.sqrt (density M) := by
      have h := Real.sqrt_le_sqrt hlow
      rwa [Real.sqrt_div (by norm_num), Real.sqrt_one, Real.sqrt_mul (by norm_num)] at h
    have hmul := mul_le_mul_of_nonneg_left hsqrt_low (Real.sqrt_nonneg (density M))
    rw [Real.mul_self_sqrt hp] at hmul
    have h13_le : 1 / 3 ≤ 1 / Real.sqrt 8 :=
      one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by norm_num)) hsqrt_8
    have hleft := mul_le_mul_of_nonneg_right h13_le
      (by positivity : 0 ≤ Real.sqrt (density M) / Real.sqrt r)
    linarith [show (1 / Real.sqrt 8) * (Real.sqrt (density M) / Real.sqrt r) =
        Real.sqrt (density M) * (1 / (Real.sqrt 8 * Real.sqrt r)) by ring]
  have hterm1 : (1 / 3 : ℝ) * (Real.sqrt (density M) * (n : ℝ) ^ 2 / Real.sqrt r) ≤
      avgDegree M * n := by
    rw [havg]
    calc
      (1 / 3 : ℝ) * (Real.sqrt (density M) * (n : ℝ) ^ 2 / Real.sqrt r)
          = ((1 / 3 : ℝ) * (Real.sqrt (density M) / Real.sqrt r)) * (n : ℝ) ^ 2 := by ring
      _ ≤ density M * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h13 (sq_nonneg _)
      _ = density M * n * n := by ring
  have hterm2_eq : Real.sqrt (avgDegree M) * ((n : ℝ) * Real.sqrt n) / Real.sqrt r =
      Real.sqrt (density M) * (n : ℝ) ^ 2 / Real.sqrt r := by
    rw [havg, Real.sqrt_mul hp]
    calc
      Real.sqrt (density M) * Real.sqrt n * ((n : ℝ) * Real.sqrt n) / Real.sqrt r
          = Real.sqrt (density M) * (n : ℝ) * (Real.sqrt n * Real.sqrt n) / Real.sqrt r := by ring
      _ = Real.sqrt (density M) * (n : ℝ) ^ 2 / Real.sqrt r := by
            rw [Real.mul_self_sqrt (Nat.cast_nonneg n)]; ring
  refine le_min hterm1 ?_
  rw [hterm2_eq]
  linarith [show (0 : ℝ) ≤ Real.sqrt (density M) * (n : ℝ) ^ 2 / Real.sqrt r by positivity]

/-- Balanced half-sized submatrix density decrement: there exists a universal constant `c > 0`
such that every `n × n` binary matrix `M` with `M.rank ≤ r` and `1 / (8 * r) ≤ density M ≤ 1 / 2`
contains `(n / 2) × (n / 2)` row and column subsets `(X, Y)` with
`submatrixDensity M X Y ≤ density M - c * (Real.sqrt (density M) / Real.sqrt r)`. -/
theorem cor_main :
    ∃ c : ℝ, 0 < c ∧
      ∀ {n r : ℕ} (M : Matrix (Fin n) (Fin n) ℝ),
        IsBinaryMatrix M → M.rank ≤ r → 1 / (8 * (r : ℝ)) ≤ density M →
        density M ≤ 1 / 2 →
        ∃ (X Y : Finset (Fin n)),
          X.card = n / 2 ∧ Y.card = n / 2 ∧
          submatrixDensity M X Y ≤ density M - c * (Real.sqrt (density M) / Real.sqrt r) := by
  obtain ⟨c₀, hc₀_pos, hmain⟩ := lemma_main
  refine ⟨c₀ / (3 * 576 * 108), div_pos hc₀_pos (by norm_num), fun {n r} M hM hr hlow hhigh ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨∅, ∅, by simp, by simp, by simp [submatrixDensity_def, density_def]⟩
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with hn1 | hn2
  · have hn_eq : n = 1 := hn1.symm
    subst hn_eq
    have hdens_zero : density M = 0 := by
      rw [density_def, onesCount_def] at hhigh ⊢
      rcases isBinaryMatrix_iff.mp hM 0 0 with h | h
      · simp [h]
      · norm_num [h] at hhigh
    exact ⟨∅, ∅, by simp, by simp, by simp [submatrixDensity_def, hdens_zero]⟩
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · have hM0 : M = 0 := eq_zero_of_rank_eq_zero (Nat.eq_zero_of_le_zero hr)
    have hcard : n / 2 ≤ (Finset.univ : Finset (Fin n)).card := by
      simp [Nat.div_le_self]
    obtain ⟨X, -, hX⟩ := Finset.exists_subset_card_eq hcard
    exact ⟨X, X, hX, hX, by
      simp [hM0, submatrixDensity_def, submatrixOnesCount_def, density_def, onesCount_def]⟩
  · have hp_nn : 0 ≤ density M := density_nonneg hM
    have hd : avgDegree M ≤ (n : ℝ) / 2 := by
      rw [avgDegree_eq_density_mul M rfl]; nlinarith
    have hmin_ge := cor_main_min_ge hn hr_pos M hp_nn hlow
    have hpdisc := hmain M hM hr hd
    have hneg := (claim_pdisc M).2.2.2
    obtain ⟨X, Y, hXcard, hYcard, hhalf⟩ := claim_half_floor hn2 hn2 M
    have hsub_neg :
        (c₀ / (3 * 576 * 108)) * (Real.sqrt (density M) * (n : ℝ) ^ 2 / Real.sqrt r) ≤
          -submatrixDisc M X Y := by
      have h1 : (c₀ / 3) * (Real.sqrt (density M) * (n : ℝ) ^ 2 / Real.sqrt r) ≤ pdisc M := by
        calc
          (c₀ / 3) * (Real.sqrt (density M) * (n : ℝ) ^ 2 / Real.sqrt r)
              = c₀ * ((1 / 3 : ℝ) * (Real.sqrt (density M) * (n : ℝ) ^ 2 / Real.sqrt r)) := by
                ring
          _ ≤ c₀ * min (avgDegree M * n)
                (Real.sqrt (avgDegree M) * ((n : ℝ) * Real.sqrt n) / Real.sqrt r) :=
                mul_le_mul_of_nonneg_left hmin_ge hc₀_pos.le
          _ ≤ pdisc M := hpdisc
      linarith
    have hXY_pos : 0 < (X.card : ℝ) * (Y.card : ℝ) := by
      have h1 : 1 ≤ n / 2 := by omega
      exact mul_pos (by exact_mod_cast (hXcard.symm ▸ h1 : 0 < X.card))
        (by exact_mod_cast (hYcard.symm ▸ h1 : 0 < Y.card))
    have hXY_le : (X.card : ℝ) * (Y.card : ℝ) ≤ (n : ℝ) ^ 2 := by
      have hXle : (X.card : ℝ) ≤ n := by
        exact_mod_cast (hXcard.symm ▸ Nat.div_le_self n 2 : X.card ≤ n)
      have hYle : (Y.card : ℝ) ≤ n := by
        exact_mod_cast (hYcard.symm ▸ Nat.div_le_self n 2 : Y.card ≤ n)
      rw [sq]
      exact mul_le_mul hXle hYle (by positivity) (Nat.cast_nonneg n)
    have hmul_le :
        (c₀ / (3 * 576 * 108)) * (Real.sqrt (density M) / Real.sqrt r) *
            ((X.card : ℝ) * (Y.card : ℝ)) ≤
          (density M - submatrixDensity M X Y) * ((X.card : ℝ) * (Y.card : ℝ)) := by
      calc
        (c₀ / (3 * 576 * 108)) * (Real.sqrt (density M) / Real.sqrt r) *
            ((X.card : ℝ) * (Y.card : ℝ))
            ≤ (c₀ / (3 * 576 * 108)) * (Real.sqrt (density M) / Real.sqrt r) * (n : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left hXY_le (by positivity)
        _ = (c₀ / (3 * 576 * 108)) * (Real.sqrt (density M) * (n : ℝ) ^ 2 / Real.sqrt r) := by
              ring
        _ ≤ -submatrixDisc M X Y := hsub_neg
        _ = (density M - submatrixDensity M X Y) * ((X.card : ℝ) * (Y.card : ℝ)) := by
              rw [submatrixDisc_eq_submatrixDensity_sub_mul]; ring
    exact ⟨X, Y, hXcard, hYcard, by linarith [le_of_mul_le_mul_right hmul_le hXY_pos]⟩

end LowRankBounds

end Papers.arxiv_2311_18524
