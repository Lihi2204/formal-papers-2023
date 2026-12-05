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

public import Mathlib.Analysis.Matrix.Spectrum

import PaperLib.Combinatorics.SpectralGraph.BipartiteSpectrum
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Grothendieck
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Grothendieck Inequality and Bipartite Matrix Spectral Infrastructure

This module formalizes Grothendieck's inequality and the bipartite spectral, trace, rank,
power-mean, and Kronecker blow-up infrastructure used in Sudakov and Tomon's work on matrix
discrepancy and the log-rank conjecture (`arXiv:2311.18524`).

## Main declarations

- **Grothendieck's inequality**:
  `Papers.arxiv_2311_18524.groth_bound_real`, `Papers.arxiv_2311_18524.lemma_groth`.
- **Bipartite symmetrization and complete bipartite matrix**:
  `Papers.arxiv_2311_18524.bipartiteSymm`, `Papers.arxiv_2311_18524.bipartiteSymm_def`,
  `Papers.arxiv_2311_18524.bipartiteSymm_apply_inl_inl`,
  `Papers.arxiv_2311_18524.bipartiteSymm_apply_inl_inr`,
  `Papers.arxiv_2311_18524.bipartiteSymm_apply_inr_inl`,
  `Papers.arxiv_2311_18524.bipartiteSymm_apply_inr_inr`,
  `Papers.arxiv_2311_18524.transpose_bipartiteSymm`,
  `Papers.arxiv_2311_18524.isSymm_bipartiteSymm`,
  `Papers.arxiv_2311_18524.isHermitian_bipartiteSymm`,
  `Papers.arxiv_2311_18524.bipartiteSymm_mul_self`,
  `Papers.arxiv_2311_18524.bipartiteSymm_mulVec_sum_elim`,
  `Papers.arxiv_2311_18524.rank_bipartiteSymm`,
  `Papers.arxiv_2311_18524.completeBipartiteMatrix`,
  `Papers.arxiv_2311_18524.completeBipartiteMatrix_def`,
  `Papers.arxiv_2311_18524.completeBipartiteMatrix_apply_inl_inl`,
  `Papers.arxiv_2311_18524.completeBipartiteMatrix_apply_inl_inr`,
  `Papers.arxiv_2311_18524.completeBipartiteMatrix_apply_inr_inl`,
  `Papers.arxiv_2311_18524.completeBipartiteMatrix_apply_inr_inr`,
  `Papers.arxiv_2311_18524.isSymm_completeBipartiteMatrix`,
  `Papers.arxiv_2311_18524.isHermitian_completeBipartiteMatrix`,
  `Papers.arxiv_2311_18524.onesVec`, `Papers.arxiv_2311_18524.onesVec_def`,
  `Papers.arxiv_2311_18524.onesVec_apply`,
  `Papers.arxiv_2311_18524.signPartVec`, `Papers.arxiv_2311_18524.signPartVec_def`,
  `Papers.arxiv_2311_18524.signPartVec_apply_inl`,
  `Papers.arxiv_2311_18524.signPartVec_apply_inr`,
  `Papers.arxiv_2311_18524.signPartVec_dichotomy`,
  `Papers.arxiv_2311_18524.completeBipartiteMatrix_eq_half_sub`.
- **Spectral properties of bipartite symmetrizations**:
  `Papers.arxiv_2311_18524.diagonal_signPartVec_mul_bipartiteSymm`,
  `Papers.arxiv_2311_18524.eigenvalues₀_bipartiteSymm_rev`,
  `Papers.arxiv_2311_18524.eigenvalues₀_bipartiteSymm_nonneg_of_lt`,
  `Papers.arxiv_2311_18524.eigenvalues₀_bipartiteSymm_eq_zero_of_rank_le`,
  `Papers.arxiv_2311_18524.trace_sq_bipartiteSymm`,
  `Papers.arxiv_2311_18524.sum_sq_eigenvalues₀_bipartiteSymm`,
  `Papers.arxiv_2311_18524.sum_sq_eigenvalues₀_bipartiteSymm_left`,
  `Papers.arxiv_2311_18524.avgSum_le_eigenvalues₀_zero`,
  `Papers.arxiv_2311_18524.eigenvalues₀_zero_le_maxDeg`.
- **Cubic-to-quadratic power mean inequality**:
  `Papers.arxiv_2311_18524.sum_sq_cube_le_sum_cube_sq`,
  `Papers.arxiv_2311_18524.mul_sqrt_div_sqrt_le_sum_cube`.
- **Kronecker blow-up**:
  `Papers.arxiv_2311_18524.tensorBlowup`, `Papers.arxiv_2311_18524.tensorBlowup_def`,
  `Papers.arxiv_2311_18524.tensorBlowup_apply`,
  `Papers.arxiv_2311_18524.tensorBlowup_eq_kronecker`,
  `Papers.arxiv_2311_18524.rank_tensorBlowup`.

## Source correspondence

- `main.tex`:
  - `\label{lemma:groth}`: `Papers.arxiv_2311_18524.lemma_groth`,
    `Papers.arxiv_2311_18524.groth_bound_real`.
  - Section 2 (bipartite symmetrization $A$, complete bipartite matrix $L$, vectors $e$ and $f$,
    and Kronecker blow-up $M^{\otimes}$):
    `Papers.arxiv_2311_18524.bipartiteSymm`, `Papers.arxiv_2311_18524.rank_bipartiteSymm`,
    `Papers.arxiv_2311_18524.completeBipartiteMatrix`, `Papers.arxiv_2311_18524.onesVec`,
    `Papers.arxiv_2311_18524.signPartVec`,
    `Papers.arxiv_2311_18524.completeBipartiteMatrix_eq_half_sub`,
    `Papers.arxiv_2311_18524.tensorBlowup`, `Papers.arxiv_2311_18524.tensorBlowup_eq_kronecker`,
    `Papers.arxiv_2311_18524.rank_tensorBlowup`.
  - Section 3 (spectral symmetry $\lambda_i = -\lambda_{N+1-i}$, nonnegativity on the upper
    half, vanishing past the rank, trace of $A^2$, Rayleigh and maximum-degree bounds, and
    cubic-to-quadratic power mean inequality):
    `Papers.arxiv_2311_18524.eigenvalues₀_bipartiteSymm_rev`,
    `Papers.arxiv_2311_18524.eigenvalues₀_bipartiteSymm_nonneg_of_lt`,
    `Papers.arxiv_2311_18524.eigenvalues₀_bipartiteSymm_eq_zero_of_rank_le`,
    `Papers.arxiv_2311_18524.trace_sq_bipartiteSymm`,
    `Papers.arxiv_2311_18524.sum_sq_eigenvalues₀_bipartiteSymm`,
    `Papers.arxiv_2311_18524.sum_sq_eigenvalues₀_bipartiteSymm_left`,
    `Papers.arxiv_2311_18524.avgSum_le_eigenvalues₀_zero`,
    `Papers.arxiv_2311_18524.eigenvalues₀_zero_le_maxDeg`,
    `Papers.arxiv_2311_18524.sum_sq_cube_le_sum_cube_sq`,
    `Papers.arxiv_2311_18524.mul_sqrt_div_sqrt_le_sum_cube`.

-/

public section

open scoped InnerProductSpace Kronecker Matrix

namespace Papers.arxiv_2311_18524

/-! ### 1. Grothendieck's Inequality -/

section Grothendieck

private lemma bddAbove_grothRealSet (n m : ℕ) (Q : Matrix (Fin n) (Fin m) ℝ) :
    BddAbove {r : ℝ | ∃ (x : Fin n → ℝ) (y : Fin m → ℝ),
      (∀ i, x i ∈ Set.Icc (-1) 1) ∧ (∀ j, y j ∈ Set.Icc (-1) 1) ∧
      r = ∑ i, ∑ j, Q i j * x i * y j} := by
  refine ⟨∑ i, ∑ j, |Q i j|, ?_⟩
  rintro r ⟨x, y, hx, hy, rfl⟩
  refine (le_abs_self _).trans ?_
  have hx' : ∀ i, ‖x i‖ ≤ 1 := fun i ↦ by
    rw [Real.norm_eq_abs, abs_le]
    exact hx i
  have hy' : ∀ j, ‖y j‖ ≤ 1 := fun j ↦ by
    rw [Real.norm_eq_abs, abs_le]
    exact hy j
  simpa only [Real.inner_apply, mul_comm (y _), mul_assoc] using
    Q.abs_sum_sum_mul_inner_le_sum_sum_abs hx' hy'

private lemma nonempty_grothRealSet (n m : ℕ) (Q : Matrix (Fin n) (Fin m) ℝ) :
    {r : ℝ | ∃ (x : Fin n → ℝ) (y : Fin m → ℝ),
      (∀ i, x i ∈ Set.Icc (-1) 1) ∧ (∀ j, y j ∈ Set.Icc (-1) 1) ∧
      r = ∑ i, ∑ j, Q i j * x i * y j}.Nonempty :=
  ⟨0, 0, 0, fun _ ↦ ⟨by norm_num, by norm_num⟩, fun _ ↦ ⟨by norm_num, by norm_num⟩, by simp⟩

private lemma bddAbove_grothInnerSet (n m : ℕ) (Q : Matrix (Fin n) (Fin m) ℝ) :
    BddAbove {r : ℝ | ∃ (v : Fin n → EuclideanSpace ℝ (Fin (n + m)))
      (w : Fin m → EuclideanSpace ℝ (Fin (n + m))),
      (∀ i, ‖v i‖ ≤ 1) ∧ (∀ j, ‖w j‖ ≤ 1) ∧
      r = ∑ i, ∑ j, Q i j * ⟪v i, w j⟫_ℝ} := by
  refine ⟨∑ i, ∑ j, |Q i j|, ?_⟩
  rintro r ⟨v, w, hv, hw, rfl⟩
  exact (le_abs_self _).trans (Q.abs_sum_sum_mul_inner_le_sum_sum_abs hv hw)

private lemma nonempty_grothInnerSet (n m : ℕ) (Q : Matrix (Fin n) (Fin m) ℝ) :
    {r : ℝ | ∃ (v : Fin n → EuclideanSpace ℝ (Fin (n + m)))
      (w : Fin m → EuclideanSpace ℝ (Fin (n + m))),
      (∀ i, ‖v i‖ ≤ 1) ∧ (∀ j, ‖w j‖ ≤ 1) ∧
      r = ∑ i, ∑ j, Q i j * ⟪v i, w j⟫_ℝ}.Nonempty :=
  ⟨0, 0, 0, fun _ ↦ by simp, fun _ ↦ by simp, by simp⟩

/-- Explicit constant-`8` Grothendieck inequality for any matrix `Q : Matrix (Fin n) (Fin m) ℝ`:
the real bilinear supremum `β` over `x i, y j ∈ [-1, 1]` and the Euclidean inner-product supremum
`β_star` over unit-ball vectors in `EuclideanSpace ℝ (Fin (n + m))` satisfy
`β ≤ β_star ∧ β_star ≤ 8 * β`. -/
theorem groth_bound_real (n m : ℕ) (Q : Matrix (Fin n) (Fin m) ℝ) :
    let β := sSup {r : ℝ | ∃ (x : Fin n → ℝ) (y : Fin m → ℝ),
      (∀ i, x i ∈ Set.Icc (-1) 1) ∧ (∀ j, y j ∈ Set.Icc (-1) 1) ∧
      r = ∑ i, ∑ j, Q i j * x i * y j}
    let β_star := sSup {r : ℝ | ∃ (v : Fin n → EuclideanSpace ℝ (Fin (n + m)))
      (w : Fin m → EuclideanSpace ℝ (Fin (n + m))),
      (∀ i, ‖v i‖ ≤ 1) ∧ (∀ j, ‖w j‖ ≤ 1) ∧
      r = ∑ i, ∑ j, Q i j * ⟪v i, w j⟫_ℝ}
    β ≤ β_star ∧ β_star ≤ 8 * β := by
  dsimp only
  set S_real := {r : ℝ | ∃ (x : Fin n → ℝ) (y : Fin m → ℝ),
    (∀ i, x i ∈ Set.Icc (-1) 1) ∧ (∀ j, y j ∈ Set.Icc (-1) 1) ∧
    r = ∑ i, ∑ j, Q i j * x i * y j}
  set S_star := {r : ℝ | ∃ (v : Fin n → EuclideanSpace ℝ (Fin (n + m)))
    (w : Fin m → EuclideanSpace ℝ (Fin (n + m))),
    (∀ i, ‖v i‖ ≤ 1) ∧ (∀ j, ‖w j‖ ≤ 1) ∧
    r = ∑ i, ∑ j, Q i j * ⟪v i, w j⟫_ℝ}
  refine ⟨csSup_le_csSup (bddAbove_grothInnerSet n m Q) (nonempty_grothRealSet n m Q) ?_, ?_⟩
  · rintro r ⟨x, y, hx, hy, rfl⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨0, 0, fun _ ↦ by simp, fun _ ↦ by simp, by simp⟩
    · have hnm : 0 < n + m := Nat.add_pos_left hn m
      let e₀ : EuclideanSpace ℝ (Fin (n + m)) :=
        EuclideanSpace.basisFun (Fin (n + m)) ℝ ⟨0, hnm⟩
      have he₀_norm : ‖e₀‖ = 1 :=
        (EuclideanSpace.basisFun (Fin (n + m)) ℝ).orthonormal.norm_eq_one ⟨0, hnm⟩
      have he₀_inner : ⟪e₀, e₀⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq, he₀_norm, one_pow]
      refine ⟨fun i ↦ x i • e₀, fun j ↦ y j • e₀, fun i ↦ ?_, fun j ↦ ?_, ?_⟩
      · rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, abs_le]
        exact hx i
      · rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, abs_le]
        exact hy j
      · simp only [inner_smul_left, inner_smul_right, he₀_inner, mul_one, RCLike.conj_to_real]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring
  · have hbound : ∀ (s : Fin n → ℝ) (t : Fin m → ℝ),
        (∀ i, |s i| ≤ 1) → (∀ j, |t j| ≤ 1) →
        |∑ i, ∑ j, Q i j * s i * t j| ≤ sSup S_real := by
      intro s t hs ht
      rw [abs_le]
      constructor
      · have hneg : -(∑ i, ∑ j, Q i j * s i * t j) ∈ S_real := by
          refine ⟨fun i ↦ -s i, t, fun i ↦ ?_, fun j ↦ abs_le.mp (ht j), ?_⟩
          · rw [Set.mem_Icc]
            have hsi := abs_le.mp (hs i)
            constructor <;> linarith
          · simp only [mul_neg, neg_mul, Finset.sum_neg_distrib]
        linarith [le_csSup (bddAbove_grothRealSet n m Q) hneg]
      · refine le_csSup (bddAbove_grothRealSet n m Q) ⟨s, t, ?_, ?_, rfl⟩
        · exact fun i ↦ abs_le.mp (hs i)
        · exact fun j ↦ abs_le.mp (ht j)
    refine csSup_le (nonempty_grothInnerSet n m Q) ?_
    rintro r ⟨v, w, hv, hw, rfl⟩
    exact (le_abs_self _).trans (Q.abs_sum_sum_mul_inner_le_eight_mul hbound hv hw)

/-- **Grothendieck's inequality** for real matrices: there exists a universal constant `K > 0`
(specifically `K = 8`) such that for every `Q : Matrix (Fin n) (Fin m) ℝ`, the Euclidean
inner-product bilinear supremum over unit-ball vectors in `EuclideanSpace ℝ (Fin (n + m))` is at
least the `[-1, 1]` scalar bilinear supremum `β` and at most `K * β`. -/
theorem lemma_groth :
    ∃ K : ℝ, 0 < K ∧ ∀ (n m : ℕ) (Q : Matrix (Fin n) (Fin m) ℝ),
      let β := sSup {r : ℝ | ∃ (x : Fin n → ℝ) (y : Fin m → ℝ),
        (∀ i, x i ∈ Set.Icc (-1) 1) ∧ (∀ j, y j ∈ Set.Icc (-1) 1) ∧
        r = ∑ i, ∑ j, Q i j * x i * y j}
      let β_star := sSup {r : ℝ | ∃ (v : Fin n → EuclideanSpace ℝ (Fin (n + m)))
        (w : Fin m → EuclideanSpace ℝ (Fin (n + m))),
        (∀ i, ‖v i‖ ≤ 1) ∧ (∀ j, ‖w j‖ ≤ 1) ∧
        r = ∑ i, ∑ j, Q i j * ⟪v i, w j⟫_ℝ}
      β ≤ β_star ∧ β_star ≤ K * β :=
  ⟨8, by norm_num, fun n m Q ↦ groth_bound_real n m Q⟩

end Grothendieck

/-! ### 2. Bipartite Symmetrization and Complete Bipartite Matrix -/

section BipartiteSymm

/-- The bipartite symmetrization of a real `m × n` matrix `M`, forming the `(m + n) × (m + n)`
symmetric block matrix `Matrix.fromBlocks 0 M Mᵀ 0` on `Fin m ⊕ Fin n`. -/
def bipartiteSymm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 0 M Mᵀ 0

/-- Definitional expansion of `Papers.arxiv_2311_18524.bipartiteSymm`. -/
theorem bipartiteSymm_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    bipartiteSymm M = Matrix.fromBlocks 0 M Mᵀ 0 := by rfl

@[simp, grind =]
theorem bipartiteSymm_apply_inl_inl {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i j : Fin m) :
    bipartiteSymm M (Sum.inl i) (Sum.inl j) = 0 := by
  rfl

@[simp, grind =]
theorem bipartiteSymm_apply_inl_inr {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) :
    bipartiteSymm M (Sum.inl i) (Sum.inr j) = M i j := by
  rfl

@[simp, grind =]
theorem bipartiteSymm_apply_inr_inl {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin n) (j : Fin m) :
    bipartiteSymm M (Sum.inr i) (Sum.inl j) = M j i := by
  rfl

@[simp, grind =]
theorem bipartiteSymm_apply_inr_inr {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i j : Fin n) :
    bipartiteSymm M (Sum.inr i) (Sum.inr j) = 0 := by
  rfl

@[simp, grind =]
theorem transpose_bipartiteSymm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    (bipartiteSymm M)ᵀ = bipartiteSymm M := by
  ext a b
  rcases a with i | i <;> rcases b with j | j <;> simp

/-- The bipartite symmetrization `bipartiteSymm M` is symmetric. -/
theorem isSymm_bipartiteSymm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    (bipartiteSymm M).IsSymm :=
  transpose_bipartiteSymm M

/-- The bipartite symmetrization `bipartiteSymm M` is Hermitian over `ℝ`. -/
theorem isHermitian_bipartiteSymm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    (bipartiteSymm M).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_bipartiteSymm M)

/-- The square of `bipartiteSymm M` is block diagonal with Gram blocks `M * Mᵀ` and `Mᵀ * M`. -/
theorem bipartiteSymm_mul_self {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    bipartiteSymm M * bipartiteSymm M = Matrix.fromBlocks (M * Mᵀ) 0 0 (Mᵀ * M) := by
  rw [bipartiteSymm_def, Matrix.fromBlocks_multiply]
  simp

/-- Action of `bipartiteSymm M` on a split vector `Sum.elim u v`. -/
theorem bipartiteSymm_mulVec_sum_elim {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (u : Fin m → ℝ) (v : Fin n → ℝ) :
    bipartiteSymm M *ᵥ Sum.elim u v = Sum.elim (M *ᵥ v) (Mᵀ *ᵥ u) := by
  ext a
  rcases a with i | i
  · simp [Matrix.mulVec, dotProduct]
  · simp [Matrix.mulVec, dotProduct]

/-- The rank of the bipartite symmetrization `bipartiteSymm M` equals `2 * M.rank`. -/
theorem rank_bipartiteSymm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    (bipartiteSymm M).rank = 2 * M.rank := by
  let e : (Fin m ⊕ Fin n → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) × (Fin n → ℝ) :=
    { toFun := fun f ↦ (f ∘ Sum.inl, f ∘ Sum.inr)
      invFun := fun p ↦ Sum.elim p.1 p.2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun f ↦ by ext a; rcases a with i | i <;> rfl
      right_inv := fun ⟨u, v⟩ ↦ by ext <;> rfl }
  have hmap :
      Submodule.map e.toLinearMap (LinearMap.range (bipartiteSymm M).mulVecLin) =
        (LinearMap.range M.mulVecLin).prod (LinearMap.range Mᵀ.mulVecLin) := by
    ext ⟨a, b⟩
    simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_coe, Submodule.mem_prod,
      Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨x, ⟨y, rfl⟩, hpair⟩
      have hy : y = Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr) := by
        ext p; rcases p with i | i <;> rfl
      have hmul : bipartiteSymm M *ᵥ y =
          Sum.elim (M *ᵥ (y ∘ Sum.inr)) (Mᵀ *ᵥ (y ∘ Sum.inl)) := by
        conv_lhs => rw [hy]
        exact bipartiteSymm_mulVec_sum_elim M (y ∘ Sum.inl) (y ∘ Sum.inr)
      have ha : (bipartiteSymm M *ᵥ y) ∘ Sum.inl = M *ᵥ (y ∘ Sum.inr) := by
        ext i; simp [hmul]
      have hb : (bipartiteSymm M *ᵥ y) ∘ Sum.inr = Mᵀ *ᵥ (y ∘ Sum.inl) := by
        ext j; simp [hmul]
      have hab := Prod.ext_iff.mp hpair
      dsimp [e] at hab
      exact ⟨⟨y ∘ Sum.inr, ha.symm.trans hab.1⟩, ⟨y ∘ Sum.inl, hb.symm.trans hab.2⟩⟩
    · rintro ⟨⟨v, rfl⟩, ⟨u, rfl⟩⟩
      refine ⟨Sum.elim (M *ᵥ v) (Mᵀ *ᵥ u), ⟨Sum.elim u v, bipartiteSymm_mulVec_sum_elim M u v⟩, ?_⟩
      dsimp [e]
  let eProd :
      ↥((LinearMap.range M.mulVecLin).prod (LinearMap.range Mᵀ.mulVecLin)) ≃ₗ[ℝ]
        ↥(LinearMap.range M.mulVecLin) × ↥(LinearMap.range Mᵀ.mulVecLin) :=
    { toFun := fun p ↦ (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩)
      invFun := fun q ↦ ⟨(q.1.1, q.2.1), ⟨q.1.2, q.2.2⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hfin : (bipartiteSymm M).rank =
      Module.finrank ℝ ((LinearMap.range M.mulVecLin).prod (LinearMap.range Mᵀ.mulVecLin)) := by
    rw [Matrix.rank, ← LinearEquiv.finrank_map_eq e (LinearMap.range (bipartiteSymm M).mulVecLin),
      hmap]
  rw [hfin, eProd.finrank_eq, Module.finrank_prod, ← Matrix.rank, ← Matrix.rank,
    Matrix.rank_transpose, two_mul]

/-- The adjacency matrix of the complete bipartite graph `K_{m, n}` on `Fin m ⊕ Fin n`. -/
def completeBipartiteMatrix (m n : ℕ) : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  bipartiteSymm (Matrix.of fun _ _ ↦ 1)

/-- Definitional expansion of `Papers.arxiv_2311_18524.completeBipartiteMatrix`. -/
theorem completeBipartiteMatrix_def (m n : ℕ) :
    completeBipartiteMatrix m n = bipartiteSymm (Matrix.of fun _ _ ↦ 1) := by rfl

@[simp, grind =]
theorem completeBipartiteMatrix_apply_inl_inl (m n : ℕ) (i j : Fin m) :
    completeBipartiteMatrix m n (Sum.inl i) (Sum.inl j) = 0 := by
  rfl

@[simp, grind =]
theorem completeBipartiteMatrix_apply_inl_inr (m n : ℕ) (i : Fin m) (j : Fin n) :
    completeBipartiteMatrix m n (Sum.inl i) (Sum.inr j) = 1 := by
  rfl

@[simp, grind =]
theorem completeBipartiteMatrix_apply_inr_inl (m n : ℕ) (i : Fin n) (j : Fin m) :
    completeBipartiteMatrix m n (Sum.inr i) (Sum.inl j) = 1 := by
  rfl

@[simp, grind =]
theorem completeBipartiteMatrix_apply_inr_inr (m n : ℕ) (i j : Fin n) :
    completeBipartiteMatrix m n (Sum.inr i) (Sum.inr j) = 0 := by
  rfl

/-- `completeBipartiteMatrix m n` is symmetric. -/
theorem isSymm_completeBipartiteMatrix (m n : ℕ) : (completeBipartiteMatrix m n).IsSymm :=
  isSymm_bipartiteSymm _

/-- `completeBipartiteMatrix m n` is Hermitian over `ℝ`. -/
theorem isHermitian_completeBipartiteMatrix (m n : ℕ) :
    (completeBipartiteMatrix m n).IsHermitian :=
  isHermitian_bipartiteSymm _

/-- The all-ones vector on `Fin m ⊕ Fin n`. -/
def onesVec (m n : ℕ) : Fin m ⊕ Fin n → ℝ :=
  fun _ ↦ 1

/-- Definitional expansion of `Papers.arxiv_2311_18524.onesVec`. -/
theorem onesVec_def (m n : ℕ) : onesVec m n = fun _ ↦ 1 := by rfl

@[simp, grind =]
theorem onesVec_apply (m n : ℕ) (i : Fin m ⊕ Fin n) : onesVec m n i = 1 := by rfl

/-- The bipartite sign-partition vector on `Fin m ⊕ Fin n`, taking value `1` on the left part
`Fin m` and `-1` on the right part `Fin n`. -/
def signPartVec (m n : ℕ) : Fin m ⊕ Fin n → ℝ :=
  Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)

/-- Definitional expansion of `Papers.arxiv_2311_18524.signPartVec`. -/
theorem signPartVec_def (m n : ℕ) : signPartVec m n = Sum.elim (fun _ ↦ 1) (fun _ ↦ -1) := by
  rfl

@[simp, grind =]
theorem signPartVec_apply_inl (m n : ℕ) (i : Fin m) :
    signPartVec m n (Sum.inl i) = 1 := by rfl

@[simp, grind =]
theorem signPartVec_apply_inr (m n : ℕ) (j : Fin n) :
    signPartVec m n (Sum.inr j) = -1 := by rfl

/-- Every coordinate of `signPartVec m n` is either `1` or `-1`. -/
theorem signPartVec_dichotomy (m n : ℕ) (i : Fin m ⊕ Fin n) :
    signPartVec m n i = 1 ∨ signPartVec m n i = -1 := by
  rcases i with i | j
  · exact Or.inl (signPartVec_apply_inl m n i)
  · exact Or.inr (signPartVec_apply_inr m n j)

/-- Rank-two decomposition `L = (1 / 2) • (e eᵀ - f fᵀ)` of the complete bipartite adjacency
matrix `completeBipartiteMatrix m n`. -/
theorem completeBipartiteMatrix_eq_half_sub (m n : ℕ) :
    completeBipartiteMatrix m n =
      (1 / 2 : ℝ) •
        (Matrix.vecMulVec (onesVec m n) (onesVec m n) -
          Matrix.vecMulVec (signPartVec m n) (signPartVec m n)) := by
  ext a b
  rcases a with i | i <;> rcases b with j | j <;>
    simp [Matrix.vecMulVec_apply] <;> norm_num

end BipartiteSymm

/-! ### 3. Spectrum, Trace, and Rayleigh Bounds for Bipartite Symmetrization -/

section Spectrum

/-- Conjugating `bipartiteSymm M` by `Matrix.diagonal (signPartVec m n)` negates
`bipartiteSymm M`. -/
theorem diagonal_signPartVec_mul_bipartiteSymm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.diagonal (signPartVec m n) * bipartiteSymm M * Matrix.diagonal (signPartVec m n) =
      -bipartiteSymm M := by
  ext a b
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  rcases a with i | i <;> rcases b with j | j <;> simp

/-- The sorted eigenvalues of `bipartiteSymm M` are symmetric about zero:
`λ_{N - 1 - i} = -λ_i` (with zero-based `Fin.rev`). -/
theorem eigenvalues₀_bipartiteSymm_rev {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin (Fintype.card (Fin m ⊕ Fin n))) :
    (isHermitian_bipartiteSymm M).eigenvalues₀ (Fin.rev i) =
      -(isHermitian_bipartiteSymm M).eigenvalues₀ i := by
  let hA := isHermitian_bipartiteSymm M
  have hneg := hA.eigenvalues₀_neg_conj_diagonal_sign (signPartVec_dichotomy m n) (Fin.rev i)
  have hmat :
      -(Matrix.diagonal (signPartVec m n) * bipartiteSymm M * Matrix.diagonal (signPartVec m n)) =
        bipartiteSymm M := by
    rw [diagonal_signPartVec_mul_bipartiteSymm, neg_neg]
  have heq :
      (hA.conj_diagonal (signPartVec m n)).neg.eigenvalues₀ (Fin.rev i) =
        hA.eigenvalues₀ (Fin.rev i) := by
    congr 1
  rw [← heq, hneg, Fin.rev_rev]

/-- For a square real matrix `M : Matrix (Fin n) (Fin n) ℝ`, the first `n` sorted eigenvalues of
`bipartiteSymm M` are nonnegative. -/
theorem eigenvalues₀_bipartiteSymm_nonneg_of_lt {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin (Fintype.card (Fin n ⊕ Fin n))) (hi : i.1 < n) :
    0 ≤ (isHermitian_bipartiteSymm M).eigenvalues₀ i := by
  let hA := isHermitian_bipartiteSymm M
  have hcard : Fintype.card (Fin n ⊕ Fin n) = n + n := by simp
  have hle : i ≤ Fin.rev i := by
    change i.1 ≤ (Fin.rev i).1
    rw [Fin.val_rev]
    omega
  have hant := hA.eigenvalues₀_antitone hle
  rw [eigenvalues₀_bipartiteSymm_rev] at hant
  linarith

/-- If `M : Matrix (Fin n) (Fin n) ℝ` has rank at most `r`, then every sorted eigenvalue of
`bipartiteSymm M` at index `i` with `r ≤ i.1 < n` equals `0`. -/
theorem eigenvalues₀_bipartiteSymm_eq_zero_of_rank_le {n r : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hr : M.rank ≤ r) (i : Fin (Fintype.card (Fin n ⊕ Fin n)))
    (hir : r ≤ i.1) (hin : i.1 < n) :
    (isHermitian_bipartiteSymm M).eigenvalues₀ i = 0 := by
  classical
  let hA := isHermitian_bipartiteSymm M
  have hnn : 0 ≤ hA.eigenvalues₀ i := eigenvalues₀_bipartiteSymm_nonneg_of_lt M i hin
  by_contra hne
  have hpos : 0 < hA.eigenvalues₀ i := lt_of_le_of_ne hnn (Ne.symm hne)
  have hcard : Fintype.card (Fin n ⊕ Fin n) = n + n := by simp
  let ι := {k : Fin (Fintype.card (Fin n ⊕ Fin n)) // hA.eigenvalues₀ k ≠ 0}
  let f : Fin (i.1 + 1) ⊕ Fin (i.1 + 1) → ι := fun s ↦
    match s with
    | Sum.inl a =>
      ⟨⟨a.1, by omega⟩, by
        have hle : (⟨a.1, by omega⟩ : Fin (Fintype.card (Fin n ⊕ Fin n))) ≤ i := by
          change a.1 ≤ i.1
          omega
        exact ((hpos.trans_le (hA.eigenvalues₀_antitone hle)).ne')⟩
    | Sum.inr a =>
      ⟨Fin.rev ⟨a.1, by omega⟩, by
        have hle : (⟨a.1, by omega⟩ : Fin (Fintype.card (Fin n ⊕ Fin n))) ≤ i := by
          change a.1 ≤ i.1
          omega
        have hpos_a : 0 < hA.eigenvalues₀ ⟨a.1, by omega⟩ :=
          hpos.trans_le (hA.eigenvalues₀_antitone hle)
        rw [eigenvalues₀_bipartiteSymm_rev]
        linarith⟩
  have hf : Function.Injective f := by
    rintro (a | a) (b | b) hab
    · have hval := congrArg (fun x : ι ↦ x.1.1) hab
      exact congrArg Sum.inl (Fin.ext hval)
    · have hval := congrArg (fun x : ι ↦ x.1.1) hab
      change a.1 = (Fin.rev ⟨b.1, by omega⟩).1 at hval
      simp only [Fin.val_rev, hcard] at hval
      omega
    · have hval := congrArg (fun x : ι ↦ x.1.1) hab
      change (Fin.rev ⟨a.1, by omega⟩).1 = b.1 at hval
      simp only [Fin.val_rev, hcard] at hval
      omega
    · have hval := congrArg (fun x : ι ↦ x.1) hab
      have hfin : (⟨a.1, by omega⟩ : Fin (Fintype.card (Fin n ⊕ Fin n))) = ⟨b.1, by omega⟩ :=
        Fin.rev_inj.mp hval
      exact congrArg Sum.inr (Fin.ext (by simpa using congrArg Fin.val hfin))
  have hcard_le : 2 * (i.1 + 1) ≤ (bipartiteSymm M).rank := by
    have hle := Fintype.card_le_of_injective f hf
    rw [← hA.rank_eq_card_non_zero_eigenvalues₀] at hle
    simpa [two_mul] using hle
  rw [rank_bipartiteSymm] at hcard_le
  omega

/-- The trace of `(bipartiteSymm M) ^ 2` equals `2 * ∑ i, ∑ j, (M i j) ^ 2`. -/
theorem trace_sq_bipartiteSymm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    (bipartiteSymm M * bipartiteSymm M).trace = 2 * ∑ i, ∑ j, (M i j) ^ 2 := by
  rw [bipartiteSymm_mul_self, Matrix.trace]
  simp only [Matrix.diag_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₂₂, Matrix.mul_apply, Matrix.transpose_apply, ← sq]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun j i ↦ (M i j) ^ 2),
    two_mul]

/-- The sum of the squared sorted eigenvalues of `bipartiteSymm M` equals
`(bipartiteSymm M * bipartiteSymm M).trace`. -/
theorem sum_sq_eigenvalues₀_bipartiteSymm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    ∑ i : Fin (Fintype.card (Fin m ⊕ Fin n)),
        ((isHermitian_bipartiteSymm M).eigenvalues₀ i) ^ 2 =
      (bipartiteSymm M * bipartiteSymm M).trace := by
  let hA := isHermitian_bipartiteSymm M
  have htr := hA.trace_pow_eq_sum_eigenvalues_pow 2
  rw [sq] at htr
  rw [htr]
  have hsum :
      ∑ i : Fin (Fintype.card (Fin m ⊕ Fin n)), (hA.eigenvalues₀ i) ^ 2 =
        ∑ j : Fin m ⊕ Fin n, (hA.eigenvalues j) ^ 2 := by
    refine Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)) _ _ fun i ↦ ?_
    rw [hA.eigenvalues_apply_equivOfCardEq]
  exact hsum

/-- For a square real matrix `M : Matrix (Fin n) (Fin n) ℝ`, the sum of squares of the first `n`
sorted eigenvalues of `bipartiteSymm M` equals `∑ i, ∑ j, (M i j) ^ 2`. -/
theorem sum_sq_eigenvalues₀_bipartiteSymm_left {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    ∑ i : Fin n,
        ((isHermitian_bipartiteSymm M).eigenvalues₀
          ⟨i.1, Nat.lt_of_lt_of_le i.2 (by simp)⟩) ^ 2 =
      ∑ i, ∑ j, (M i j) ^ 2 := by
  let hA := isHermitian_bipartiteSymm M
  let S_left : ℝ :=
    ∑ i : Fin n, (hA.eigenvalues₀ ⟨i.1, Nat.lt_of_lt_of_le i.2 (by simp)⟩) ^ 2
  have hcard : Fintype.card (Fin n ⊕ Fin n) = n + n := by simp
  let e : Fin n ⊕ Fin n ≃ Fin (Fintype.card (Fin n ⊕ Fin n)) :=
    finSumFinEquiv.trans (finCongr hcard.symm)
  have hsplit :
      ∑ k : Fin (Fintype.card (Fin n ⊕ Fin n)), (hA.eigenvalues₀ k) ^ 2 =
        S_left +
          ∑ j : Fin n, (hA.eigenvalues₀ ⟨n + j.1, by simp [hcard]⟩) ^ 2 := by
    have he := (Fintype.sum_equiv e
      (fun x ↦ (hA.eigenvalues₀ (e x)) ^ 2)
      (fun k ↦ (hA.eigenvalues₀ k) ^ 2) (fun _ ↦ rfl)).symm
    rw [he, Fintype.sum_sum_type]
    rfl
  have hright :
      ∑ j : Fin n, (hA.eigenvalues₀ ⟨n + j.1, by simp [hcard]⟩) ^ 2 = S_left := by
    refine Fintype.sum_equiv Fin.revPerm _ _ fun j ↦ ?_
    have hrev :
        (⟨n + j.1, by simp [hcard]⟩ : Fin (Fintype.card (Fin n ⊕ Fin n))) =
          Fin.rev ⟨(Fin.rev j).1, Nat.lt_of_lt_of_le (Fin.rev j).2 (by simp)⟩ := by
      ext
      simp only [Fin.val_rev, hcard]
      omega
    rw [hrev, eigenvalues₀_bipartiteSymm_rev, neg_sq]
    rfl
  have hfull := (sum_sq_eigenvalues₀_bipartiteSymm M).trans (trace_sq_bipartiteSymm M)
  rw [hsplit, hright, ← two_mul] at hfull
  linarith

private lemma dotProduct_mulVec_le_eigenvalues₀_zero {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (x : ι → ℝ) :
    x ⬝ᵥ (A *ᵥ x) ≤ hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * (x ⬝ᵥ x) := by
  let b := hA.eigenvectorBasis
  let u : EuclideanSpace ℝ ι := WithLp.toLp 2 x
  let c : ι → ℝ := fun j ↦ b.repr u j
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  have hsum_u : ∑ j, c j • b j = u := b.sum_repr u
  have hquad : x ⬝ᵥ (A *ᵥ x) = ∑ j, hA.eigenvalues j * (c j) ^ 2 := by
    have hinner : x ⬝ᵥ (A *ᵥ x) = ⟪u, A.toEuclideanLin u⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [u, Matrix.toLpLin_apply, dotProduct_comm]
    rw [hinner]
    have hspec := hA.inner_toEuclideanLin_sum_smul_eigenvectorBasis c
    rw [hsum_u] at hspec
    simpa [Real.norm_eq_abs, sq_abs] using hspec
  have hnorm_sq : x ⬝ᵥ x = ∑ j, (c j) ^ 2 := by
    have hinner : x ⬝ᵥ x = ‖u‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
      simp [u]
    have hparseval := b.sum_sq_norm_inner_right u
    simp_rw [← b.repr_apply_apply, Real.norm_eq_abs, sq_abs] at hparseval
    rw [hinner, ← hparseval]
  rw [hquad, hnorm_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg (c j))
  have hj : hA.eigenvalues j = hA.eigenvalues₀ (e.symm j) := by
    simpa [e] using hA.eigenvalues_apply_equivOfCardEq (e.symm j)
  rw [hj]
  exact hA.eigenvalues₀_antitone (Fin.zero_le (e.symm j))

/-- For any square real matrix `M : Matrix (Fin n) (Fin n) ℝ` with `0 < n`, the average entry
sum `(∑ i, ∑ j, M i j) / n` is bounded above by the largest eigenvalue of `bipartiteSymm M`. -/
theorem avgSum_le_eigenvalues₀_zero {n : ℕ} (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℝ) :
    (∑ i, ∑ j, M i j) / n ≤
      (isHermitian_bipartiteSymm M).eigenvalues₀
        ⟨0, Nat.lt_of_lt_of_le hn (by simp)⟩ := by
  have : Nonempty (Fin n ⊕ Fin n) := ⟨Sum.inl ⟨0, hn⟩⟩
  let hA := isHermitian_bipartiteSymm M
  let x := onesVec n n
  have hray := dotProduct_mulVec_le_eigenvalues₀_zero hA x
  have hxx : x ⬝ᵥ x = 2 * (n : ℝ) := by
    simp [dotProduct, x, two_mul]
  have hxAx : x ⬝ᵥ (bipartiteSymm M *ᵥ x) = 2 * ∑ i, ∑ j, M i j := by
    simp only [dotProduct, Matrix.mulVec, x, onesVec_apply, one_mul, mul_one,
      Fintype.sum_sum_type, bipartiteSymm_apply_inl_inl, bipartiteSymm_apply_inl_inr,
      bipartiteSymm_apply_inr_inl, bipartiteSymm_apply_inr_inr, Finset.sum_const_zero,
      add_zero, zero_add]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun i j ↦ M j i), two_mul]
  rw [hxx, hxAx] at hray
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [div_le_iff₀ hn_pos]
  linarith

/-- If `M : Matrix (Fin n) (Fin n) ℝ` (`0 < n`) has nonnegative entries and every row sum and
column sum is at most `Δ`, then the largest eigenvalue of `bipartiteSymm M` is at most `Δ`. -/
theorem eigenvalues₀_zero_le_maxDeg {n : ℕ} (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℝ)
    {Δ : ℝ} (hM : ∀ i j, 0 ≤ M i j)
    (hrow : ∀ i, ∑ j, M i j ≤ Δ) (hcol : ∀ j, ∑ i, M i j ≤ Δ) :
    (isHermitian_bipartiteSymm M).eigenvalues₀
      ⟨0, Nat.lt_of_lt_of_le hn (by simp)⟩ ≤ Δ := by
  have : Nonempty (Fin n ⊕ Fin n) := ⟨Sum.inl ⟨0, hn⟩⟩
  let hA := isHermitian_bipartiteSymm M
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n ⊕ Fin n)))
  let k₀ := e ⟨0, Nat.lt_of_lt_of_le hn (by simp)⟩
  let u : Fin n ⊕ Fin n → ℝ := ⇑(hA.eigenvectorBasis k₀)
  have hu_ne : u ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.2 (hA.eigenvectorBasis.orthonormal.ne_zero k₀)
  have hu_eig : bipartiteSymm M *ᵥ u =
      hA.eigenvalues₀ ⟨0, Nat.lt_of_lt_of_le hn (by simp)⟩ • u := by
    have h := hA.mulVec_eigenvectorBasis k₀
    rwa [hA.eigenvalues_apply_equivOfCardEq] at h
  obtain ⟨p, -, hp_max⟩ := Finset.exists_max_image Finset.univ (fun q ↦ |u q|) Finset.univ_nonempty
  have hp_pos : 0 < |u p| := by
    obtain ⟨q, hq⟩ := Function.ne_iff.mp hu_ne
    exact (abs_pos.mpr hq).trans_le (hp_max q (Finset.mem_univ q))
  have hrow_sum : ∑ q, |bipartiteSymm M p q| ≤ Δ := by
    rcases p with i | j
    · simp only [Fintype.sum_sum_type, bipartiteSymm_apply_inl_inl, bipartiteSymm_apply_inl_inr,
        abs_zero, Finset.sum_const_zero, zero_add]
      calc ∑ q, |M i q| = ∑ q, M i q :=
            Finset.sum_congr rfl fun q _ ↦ abs_of_nonneg (hM i q)
        _ ≤ Δ := hrow i
    · simp only [Fintype.sum_sum_type, bipartiteSymm_apply_inr_inl, bipartiteSymm_apply_inr_inr,
        abs_zero, Finset.sum_const_zero, add_zero]
      calc ∑ q, |M q j| = ∑ q, M q j :=
            Finset.sum_congr rfl fun q _ ↦ abs_of_nonneg (hM q j)
        _ ≤ Δ := hcol j
  set lam0 := hA.eigenvalues₀ ⟨0, Nat.lt_of_lt_of_le hn (by simp)⟩
  have heq_p : lam0 * u p = ∑ q, bipartiteSymm M p q * u q := by
    simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using
      (congrFun hu_eig p).symm
  have habs_le : lam0 * |u p| ≤ Δ * |u p| := by
    calc lam0 * |u p| ≤ |lam0| * |u p| :=
          mul_le_mul_of_nonneg_right (le_abs_self lam0) (abs_nonneg (u p))
      _ = |lam0 * u p| := (abs_mul lam0 (u p)).symm
      _ = |∑ q, bipartiteSymm M p q * u q| := by rw [heq_p]
      _ ≤ ∑ q, |bipartiteSymm M p q * u q| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ q, |bipartiteSymm M p q| * |u q| :=
          Finset.sum_congr rfl fun q _ ↦ abs_mul _ _
      _ ≤ ∑ q, |bipartiteSymm M p q| * |u p| :=
          Finset.sum_le_sum fun q _ ↦
            mul_le_mul_of_nonneg_left (hp_max q (Finset.mem_univ q)) (abs_nonneg _)
      _ = (∑ q, |bipartiteSymm M p q|) * |u p| := (Finset.sum_mul _ _ _).symm
      _ ≤ Δ * |u p| := mul_le_mul_of_nonneg_right hrow_sum (abs_nonneg (u p))
  exact le_of_mul_le_mul_right habs_le hp_pos

end Spectrum

/-! ### 4. Cubic-to-Quadratic Power Mean Inequality -/

section PowerMean

/-- Polynomial form of the cubic-to-quadratic power mean inequality: for `f : Fin k → ℝ` with
nonnegative entries, `(∑ i, (f i) ^ 2) ^ 3 ≤ (k : ℝ) * (∑ i, (f i) ^ 3) ^ 2`. -/
theorem sum_sq_cube_le_sum_cube_sq {k : ℕ} (f : Fin k → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i, (f i) ^ 2) ^ 3 ≤ (k : ℝ) * (∑ i, (f i) ^ 3) ^ 2 := by
  set S₁ : ℝ := ∑ i, f i
  set S₂ : ℝ := ∑ i, (f i) ^ 2
  set S₃ : ℝ := ∑ i, (f i) ^ 3
  have hS₂_nn : 0 ≤ S₂ := Finset.sum_nonneg fun i _ ↦ sq_nonneg (f i)
  have hS₃_nn : 0 ≤ S₃ := Finset.sum_nonneg fun i _ ↦ pow_nonneg (hf i) 3
  rcases hS₂_nn.eq_or_lt with h0 | hpos
  · rw [← h0, zero_pow (by norm_num)]
    positivity
  · have hcs1 : S₁ ^ 2 ≤ (k : ℝ) * S₂ := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k))
        (fun _ ↦ (1 : ℝ)) f
      simpa [S₁, S₂] using h
    have hcs2 : S₂ ^ 2 ≤ S₁ * S₃ := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k))
        (fun i ↦ Real.sqrt (f i)) (fun i ↦ f i * Real.sqrt (f i))
      have hL : ∑ i : Fin k, Real.sqrt (f i) * (f i * Real.sqrt (f i)) = S₂ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        calc Real.sqrt (f i) * (f i * Real.sqrt (f i))
            = f i * (Real.sqrt (f i) * Real.sqrt (f i)) := by ring
          _ = f i * f i := by rw [Real.mul_self_sqrt (hf i)]
          _ = (f i) ^ 2 := (sq (f i)).symm
      have hR1 : ∑ i : Fin k, (Real.sqrt (f i)) ^ 2 = S₁ := by
        refine Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (hf i)
      have hR2 : ∑ i : Fin k, (f i * Real.sqrt (f i)) ^ 2 = S₃ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        calc (f i * Real.sqrt (f i)) ^ 2
            = (f i) ^ 2 * (Real.sqrt (f i)) ^ 2 := by ring
          _ = (f i) ^ 2 * f i := by rw [Real.sq_sqrt (hf i)]
          _ = (f i) ^ 3 := by ring
      rwa [hL, hR1, hR2] at h
    have hpow4 : S₂ ^ 4 ≤ (k : ℝ) * S₂ * S₃ ^ 2 := by
      calc S₂ ^ 4 = (S₂ ^ 2) ^ 2 := by ring
        _ ≤ (S₁ * S₃) ^ 2 := pow_le_pow_left₀ (sq_nonneg S₂) hcs2 2
        _ = S₁ ^ 2 * S₃ ^ 2 := by ring
        _ ≤ ((k : ℝ) * S₂) * S₃ ^ 2 := mul_le_mul_of_nonneg_right hcs1 (sq_nonneg S₃)
        _ = (k : ℝ) * S₂ * S₃ ^ 2 := by ring
    have hmul : S₂ ^ 3 * S₂ ≤ ((k : ℝ) * S₃ ^ 2) * S₂ := by
      calc S₂ ^ 3 * S₂ = S₂ ^ 4 := by ring
        _ ≤ (k : ℝ) * S₂ * S₃ ^ 2 := hpow4
        _ = ((k : ℝ) * S₃ ^ 2) * S₂ := by ring
    exact le_of_mul_le_mul_right hmul hpos

/-- Square-root form of the cubic-to-quadratic power mean lower bound: if `0 < k`, `0 ≤ S`,
`S ≤ ∑ i, (f i) ^ 2`, and `∀ i, 0 ≤ f i`, then
`S * Real.sqrt S / Real.sqrt k ≤ ∑ i, (f i) ^ 3`. -/
theorem mul_sqrt_div_sqrt_le_sum_cube {k : ℕ} (hk : 0 < k) (f : Fin k → ℝ) (hf : ∀ i, 0 ≤ f i)
    {S : ℝ} (hS0 : 0 ≤ S) (hS : S ≤ ∑ i, (f i) ^ 2) :
    S * Real.sqrt S / Real.sqrt k ≤ ∑ i, (f i) ^ 3 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hsum3_nn : 0 ≤ ∑ i : Fin k, (f i) ^ 3 := Finset.sum_nonneg fun i _ ↦ pow_nonneg (hf i) 3
  refine (sq_le_sq₀ (by positivity) hsum3_nn).mp ?_
  have hsq : (S * Real.sqrt S / Real.sqrt k) ^ 2 = S ^ 3 / (k : ℝ) := by
    rw [div_pow, mul_pow, Real.sq_sqrt hS0, Real.sq_sqrt hk_pos.le]
    ring
  rw [hsq, div_le_iff₀ hk_pos]
  calc S ^ 3 ≤ (∑ i, (f i) ^ 2) ^ 3 := pow_le_pow_left₀ hS0 hS 3
    _ ≤ (k : ℝ) * (∑ i, (f i) ^ 3) ^ 2 := sum_sq_cube_le_sum_cube_sq f hf
    _ = (∑ i, (f i) ^ 3) ^ 2 * (k : ℝ) := mul_comm _ _

end PowerMean

/-! ### 5. Kronecker Blow-Up and Rank Preservation -/

section TensorBlowup

/-- The `(mn) × (mn)` blow-up `M^{⊗}` of an `m × n` real matrix `M`, obtained by repeating each
row `n` times and each column `m` times: `(tensorBlowup M) (i, a) (j, b) = M i j`. -/
def tensorBlowup {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m × Fin n) (Fin n × Fin m) ℝ :=
  Matrix.of fun p q ↦ M p.1 q.1

/-- Definitional expansion of `Papers.arxiv_2311_18524.tensorBlowup`. -/
theorem tensorBlowup_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    tensorBlowup M = Matrix.of fun p q ↦ M p.1 q.1 := by rfl

@[simp, grind =]
theorem tensorBlowup_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (p : Fin m × Fin n) (q : Fin n × Fin m) :
    tensorBlowup M p q = M p.1 q.1 := by rfl

/-- `tensorBlowup M` is the Kronecker product `M ⊗ₖ J` with the `n × m` all-ones matrix `J`. -/
theorem tensorBlowup_eq_kronecker {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    tensorBlowup M = M ⊗ₖ Matrix.of (fun (_ : Fin n) (_ : Fin m) ↦ (1 : ℝ)) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp

/-- The Kronecker blow-up `tensorBlowup M` preserves rank: `(tensorBlowup M).rank = M.rank`. -/
theorem rank_tensorBlowup {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    (tensorBlowup M).rank = M.rank := by
  rw [tensorBlowup_eq_kronecker, Matrix.rank_kronecker]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hrank0 : M.rank = 0 :=
      Nat.eq_zero_of_le_zero (by simpa using M.rank_le_card_height)
    simp [hrank0]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hrank0 : M.rank = 0 :=
      Nat.eq_zero_of_le_zero (by simpa using M.rank_le_card_width)
    simp [hrank0]
  let J : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun _ _ ↦ 1
  let v₁ : Fin n → ℝ := fun _ ↦ 1
  have hv₁_ne : v₁ ≠ 0 := by
    intro h
    have h0 := congrFun h ⟨0, hn⟩
    norm_num [v₁] at h0
  have hrange : LinearMap.range J.mulVecLin = Submodule.span ℝ ({v₁} : Set (Fin n → ℝ)) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨w, rfl⟩
      have hw : J *ᵥ w = (∑ j : Fin m, w j) • v₁ := by
        ext i
        simp [J, v₁, Matrix.mulVec, dotProduct]
      rw [Matrix.mulVecLin_apply, hw]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v₁))
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      refine ⟨Pi.single ⟨0, hm⟩ 1, ?_⟩
      ext i
      simp [J, v₁, Matrix.mulVec, dotProduct]
  have hJ_rank : J.rank = 1 := by
    rw [Matrix.rank, hrange, finrank_span_singleton hv₁_ne]
  rw [hJ_rank, mul_one]

end TensorBlowup

end Papers.arxiv_2311_18524
