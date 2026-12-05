module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erik Christensen, "Bilinear forms, Schur
   multipliers, complete boundedness and duality", arXiv:2301.05005,
   https://arxiv.org/abs/2301.05005, DOI: https://doi.org/10.7146/math.scand.a-140205. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HadamardProduct
public import PaperLib.Analysis.OperatorSpace.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Rank-Reduction and Column-Normalized Diagonal Matrix Factorizations

This module formalizes two foundational matrix factorization lemmas from Erik Christensen,
*Bilinear forms, Schur multipliers, complete boundedness and duality* (`arXiv:2301.05005`,
`main.tex`):

1. **Rank-reduction factorization**: Any product $A B$ of complex matrices
   $A \in M_{m,k}(\mathbb{C})$ and $B \in M_{k,n}(\mathbb{C})$ of rank $r$ factors as
   $A B = L R$ through $L \in M_{m,r}(\mathbb{C})$ and $R \in M_{r,n}(\mathbb{C})$ of full rank
   $r$, simultaneously contracting the Euclidean operator norm, Frobenius norm, maximum row
   Euclidean norm (for $L$), and maximum column Euclidean norm (for $R$), together with the
   conjugate-transpose variant $A^* B = L^* R$.
2. **Column-normalized diagonal factorization**: Any matrix $T \in M_{m,n}(\mathbb{C})$ of unit
   Frobenius norm factors as $T = R\,\Delta_n(\xi)$ where $R$ has maximum column Euclidean norm
   $1$, every column of $R$ has squared Euclidean norm $0$ or $1$, and $\xi \in \mathbb{C}^n$ is a
   unit vector with nonnegative real entries; conversely, any product $R\,\Delta_n(\xi)$ has
   Frobenius norm at most $c_{\max}(R)\,\|\xi\|_2$.

## Main declarations

- `Papers.arxiv_2301_05005.exists_rank_reduction_factorization`
- `Papers.arxiv_2301_05005.exists_rank_reduction_conjTranspose_mul`
- `Papers.arxiv_2301_05005.exists_colNorm_diagonal_factorization`
- `Papers.arxiv_2301_05005.frobenius_norm_mul_diagonal_le`
- `Papers.arxiv_2301_05005.frobenius_norm_mul_diagonal_le_one`

## Source correspondence

- `main.tex`:
  - : `Papers.arxiv_2301_05005.exists_rank_reduction_factorization`,
    `Papers.arxiv_2301_05005.exists_rank_reduction_conjTranspose_mul`
  - : `Papers.arxiv_2301_05005.exists_colNorm_diagonal_factorization`,
    `Papers.arxiv_2301_05005.frobenius_norm_mul_diagonal_le`,
    `Papers.arxiv_2301_05005.frobenius_norm_mul_diagonal_le_one`

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2301_05005

private lemma toEuclideanRectCLM_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ)
    (x : EuclideanSpace ℂ (Fin n)) :
    Matrix.toEuclideanRectCLM M x = M.toEuclideanLin x := rfl

private lemma toEuclideanRectCLM_ofLp {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ)
    (x : EuclideanSpace ℂ (Fin n)) (i : Fin m) :
    (Matrix.toEuclideanRectCLM M x).ofLp i = ∑ j : Fin n, M i j * x.ofLp j := by
  rw [toEuclideanRectCLM_apply]
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma sum_sq_row_mul_orthonormal_le {m k r : ℕ} (A : Matrix (Fin m) (Fin k) ℂ)
    (u : Fin r → EuclideanSpace ℂ (Fin k)) (hu : Orthonormal ℂ u) (i : Fin m) :
    ∑ t : Fin r, ‖∑ a : Fin k, A i a * (u t).ofLp a‖ ^ 2 ≤ ∑ a : Fin k, ‖A i a‖ ^ 2 := by
  let rowVec : EuclideanSpace ℂ (Fin k) := WithLp.toLp 2 (fun a ↦ star (A i a))
  have hinner (t : Fin r) : ⟪u t, rowVec⟫_ℂ = star (∑ a : Fin k, A i a * (u t).ofLp a) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [rowVec, Pi.star_apply, star_sum, star_mul']
  calc
    ∑ t : Fin r, ‖∑ a : Fin k, A i a * (u t).ofLp a‖ ^ 2
      = ∑ t : Fin r, ‖⟪u t, rowVec⟫_ℂ‖ ^ 2 := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [hinner t, norm_star]
    _ ≤ ‖rowVec‖ ^ 2 := hu.sum_inner_products_le rowVec
    _ = ∑ a : Fin k, ‖A i a‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp [rowVec]

private lemma sum_sq_col_conjTranspose_mul_orthonormal_le {k n r : ℕ}
    (B : Matrix (Fin k) (Fin n) ℂ) (u : Fin r → EuclideanSpace ℂ (Fin k))
    (hu : Orthonormal ℂ u) (j : Fin n) :
    ∑ t : Fin r, ‖∑ a : Fin k, star ((u t).ofLp a) * B a j‖ ^ 2 ≤
      ∑ a : Fin k, ‖B a j‖ ^ 2 := by
  let colVec : EuclideanSpace ℂ (Fin k) := WithLp.toLp 2 (fun a ↦ B a j)
  have hinner (t : Fin r) : ⟪u t, colVec⟫_ℂ = ∑ a : Fin k, star ((u t).ofLp a) * B a j := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp [colVec, mul_comm]
  calc
    ∑ t : Fin r, ‖∑ a : Fin k, star ((u t).ofLp a) * B a j‖ ^ 2
      = ∑ t : Fin r, ‖⟪u t, colVec⟫_ℂ‖ ^ 2 := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [hinner t]
    _ ≤ ‖colVec‖ ^ 2 := hu.sum_inner_products_le colVec
    _ = ∑ a : Fin k, ‖B a j‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]

private lemma exists_subspace_isometry_proj {k r : ℕ}
    (S : Submodule ℂ (EuclideanSpace ℂ (Fin k))) (hdim : Module.finrank ℂ S = r) :
    ∃ (u : Fin r → EuclideanSpace ℂ (Fin k)) (W : Matrix (Fin k) (Fin r) ℂ),
      Orthonormal ℂ u ∧
      (∀ a t, W a t = (u t).ofLp a) ∧
      Wᴴ * W = 1 ∧
      (∀ x : EuclideanSpace ℂ (Fin k),
        Matrix.toEuclideanRectCLM (W * Wᴴ) x = S.starProjection x) := by
  let b : OrthonormalBasis (Fin r) ℂ S := (stdOrthonormalBasis ℂ S).reindex (finCongr hdim)
  let u : Fin r → EuclideanSpace ℂ (Fin k) := fun t ↦ (b t : EuclideanSpace ℂ (Fin k))
  have hu : Orthonormal ℂ u := by
    refine orthonormal_iff_ite.mpr fun s t ↦ ?_
    change ⟪(b s : S), (b t : S)⟫_ℂ = if s = t then 1 else 0
    exact orthonormal_iff_ite.mp b.orthonormal s t
  let W : Matrix (Fin k) (Fin r) ℂ := Matrix.of fun a t ↦ (u t).ofLp a
  have hWhW : Wᴴ * W = 1 := by
    ext s t
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hst : (∑ a : Fin k, Wᴴ s a * W a t) = ⟪u s, u t⟫_ℂ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp [W, mul_comm]
    rw [hst, orthonormal_iff_ite.mp hu s t]
  have hWWh (x : EuclideanSpace ℂ (Fin k)) :
      Matrix.toEuclideanRectCLM (W * Wᴴ) x = S.starProjection x := by
    have hproj : S.starProjection x = ∑ t : Fin r, ⟪u t, x⟫_ℂ • u t := by
      rw [Submodule.starProjection_apply, b.orthogonalProjectionOnto_apply_eq_sum]
      simp [u]
    ext a
    rw [toEuclideanRectCLM_ofLp, hproj]
    have hsum_x : (∑ t : Fin r, ⟪u t, x⟫_ℂ • u t).ofLp a =
        ∑ t : Fin r, ⟪u t, x⟫_ℂ * (u t).ofLp a := by
      simp [WithLp.ofLp_sum, WithLp.ofLp_smul]
    rw [hsum_x]
    calc
      ∑ c : Fin k, (W * Wᴴ) a c * x.ofLp c
        = ∑ c : Fin k, (∑ t : Fin r, W a t * star (W c t)) * x.ofLp c := by
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            simp [Matrix.mul_apply]
      _ = ∑ c : Fin k, ∑ t : Fin r, W a t * star (W c t) * x.ofLp c := by
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            rw [Finset.sum_mul]
      _ = ∑ t : Fin r, ∑ c : Fin k, W a t * star (W c t) * x.ofLp c := Finset.sum_comm
      _ = ∑ t : Fin r, (∑ c : Fin k, star ((u t).ofLp c) * x.ofLp c) * (u t).ofLp a := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            simp [W]; ring
      _ = ∑ t : Fin r, ⟪u t, x⟫_ℂ * (u t).ofLp a := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
            simp [mul_comm]
  exact ⟨u, W, hu, fun _ _ ↦ rfl, hWhW, hWWh⟩

/-- Rank-reduction factorization for matrix products: any product `A * B` of complex matrices
`A : Matrix (Fin m) (Fin k) ℂ` and `B : Matrix (Fin k) (Fin n) ℂ` factors as `A * B = L * R`
through inner dimension `(A * B).rank`, with both factors having full rank `(A * B).rank` and
non-increasing Euclidean operator norm, Frobenius norm, row Euclidean norm (for `L`), and column
Euclidean norm (for `R`). -/
theorem exists_rank_reduction_factorization {k m n : ℕ}
    (A : Matrix (Fin m) (Fin k) ℂ) (B : Matrix (Fin k) (Fin n) ℂ) :
    ∃ (L : Matrix (Fin m) (Fin (A * B).rank) ℂ) (R : Matrix (Fin (A * B).rank) (Fin n) ℂ),
      A * B = L * R ∧
      L.rank = (A * B).rank ∧
      R.rank = (A * B).rank ∧
      Matrix.l2OpNorm L ≤ Matrix.l2OpNorm A ∧
      Matrix.l2OpNorm R ≤ Matrix.l2OpNorm B ∧
      Real.sqrt (∑ i : Fin m, ∑ t : Fin (A * B).rank, ‖L i t‖ ^ 2) ≤
        Real.sqrt (∑ i : Fin m, ∑ a : Fin k, ‖A i a‖ ^ 2) ∧
      Real.sqrt (∑ t : Fin (A * B).rank, ∑ j : Fin n, ‖R t j‖ ^ 2) ≤
        Real.sqrt (∑ a : Fin k, ∑ j : Fin n, ‖B a j‖ ^ 2) ∧
      L.maxRowEuclideanNorm ≤ A.maxRowEuclideanNorm ∧
      R.maxColEuclideanNorm ≤ B.maxColEuclideanNorm := by
  classical
  let E : Submodule ℂ (EuclideanSpace ℂ (Fin k)) := LinearMap.range B.toEuclideanLin
  let T : EuclideanSpace ℂ (Fin k) →L[ℂ] EuclideanSpace ℂ (Fin m) :=
    (Matrix.toEuclideanRectCLM A).comp E.starProjection
  have hRangeT : LinearMap.range T.toLinearMap = LinearMap.range (A * B).toEuclideanLin := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      obtain ⟨y, hy⟩ : E.starProjection x ∈ E := E.starProjection_apply_mem x
      refine ⟨y, ?_⟩
      change (A * B).toEuclideanLin y = Matrix.toEuclideanRectCLM A (E.starProjection x)
      rw [← hy, toEuclideanRectCLM_apply]
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    · rintro _ ⟨y, rfl⟩
      refine ⟨B.toEuclideanLin y, ?_⟩
      have hmem : B.toEuclideanLin y ∈ E := LinearMap.mem_range_self _ y
      change Matrix.toEuclideanRectCLM A (E.starProjection (B.toEuclideanLin y)) =
        (A * B).toEuclideanLin y
      rw [E.starProjection_eq_self_iff.mpr hmem, toEuclideanRectCLM_apply]
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  have hFinrankT : Module.finrank ℂ (LinearMap.range T.toLinearMap) = (A * B).rank := by
    rw [hRangeT, ← Matrix.rank_eq_finrank_range_toEuclideanLin]
  let S : Submodule ℂ (EuclideanSpace ℂ (Fin k)) := (LinearMap.ker T.toLinearMap)ᗮ
  have hKer : Eᗮ ≤ LinearMap.ker T.toLinearMap := by
    intro x hx
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    have hPx : E.starProjection x = 0 :=
      LinearMap.mem_ker.mp (E.ker_starProjection.symm ▸ hx)
    simp [T, hPx]
  have hSE : S ≤ E := (Submodule.orthogonal_le_iff_orthogonal_le).mp hKer
  have hFinrankS : Module.finrank ℂ S = (A * B).rank := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (LinearMap.ker T.toLinearMap)
    have h2 := LinearMap.finrank_range_add_finrank_ker T.toLinearMap
    rw [hFinrankT] at h2
    change Module.finrank ℂ (LinearMap.ker T.toLinearMap) + Module.finrank ℂ S = _ at h1
    omega
  obtain ⟨u, W, hu, hW_def, hWhW, hWWh⟩ := exists_subspace_isometry_proj S hFinrankS
  have hAWWhB : A * (W * Wᴴ) * B = A * B := by
    apply Matrix.toEuclideanLin.injective
    ext y a
    have hmap : A.toEuclideanLin ((W * Wᴴ).toEuclideanLin (B.toEuclideanLin y)) =
        A.toEuclideanLin (B.toEuclideanLin y) := by
      let z : EuclideanSpace ℂ (Fin k) := B.toEuclideanLin y
      rw [← toEuclideanRectCLM_apply (W * Wᴴ) z, hWWh z]
      have hz_mem : z ∈ E := LinearMap.mem_range_self _ y
      have hSz_mem : S.starProjection z ∈ E := hSE (S.starProjection_apply_mem z)
      have hsub_ker : z - S.starProjection z ∈ LinearMap.ker T.toLinearMap := by
        have hsub : z - S.starProjection z ∈ Sᗮ := S.sub_starProjection_mem_orthogonal z
        rwa [Submodule.orthogonal_orthogonal] at hsub
      have hT_eq : T (S.starProjection z) = T z := by
        have h0 : T z - T (S.starProjection z) = 0 := by
          simpa [map_sub] using hsub_ker
        exact (sub_eq_zero.mp h0).symm
      have hL1 : T (S.starProjection z) = Matrix.toEuclideanRectCLM A (S.starProjection z) := by
        change Matrix.toEuclideanRectCLM A (E.starProjection (S.starProjection z)) = _
        rw [E.starProjection_eq_self_iff.mpr hSz_mem]
      have hL2 : T z = Matrix.toEuclideanRectCLM A z := by
        change Matrix.toEuclideanRectCLM A (E.starProjection z) = _
        rw [E.starProjection_eq_self_iff.mpr hz_mem]
      rw [← toEuclideanRectCLM_apply A (S.starProjection z), ← toEuclideanRectCLM_apply A z,
        ← hL1, ← hL2, hT_eq]
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same] using congr_arg (fun v ↦ v.ofLp a) hmap
  let L : Matrix (Fin m) (Fin (A * B).rank) ℂ := A * W
  let R : Matrix (Fin (A * B).rank) (Fin n) ℂ := Wᴴ * B
  have hmul : A * B = L * R := by
    dsimp [L, R]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc W Wᴴ B, ← Matrix.mul_assoc A (W * Wᴴ) B, hAWWhB]
  have hL_rank : L.rank = (A * B).rank := by
    simpa using Matrix.rank_left_factor_eq (M := A * B) (L := L) (C := R)
      (by simp) hmul
  have hR_rank : R.rank = (A * B).rank := by
    refine le_antisymm (R.rank_le_card_height.trans_eq (Fintype.card_fin _)) ?_
    conv_lhs => rw [hmul]
    exact Matrix.rank_mul_le_right L R
  have hW_op : Matrix.l2OpNorm W ≤ 1 := Matrix.l2OpNorm_le_one_of_conjTranspose_mul_self hWhW
  have hWh_op : Matrix.l2OpNorm Wᴴ ≤ 1 := by
    rw [Matrix.l2OpNorm_conjTranspose]
    exact hW_op
  have hL_op : Matrix.l2OpNorm L ≤ Matrix.l2OpNorm A := by
    exact (Matrix.l2OpNorm_mul_le A W).trans
      (mul_le_of_le_one_right (Matrix.l2OpNorm_nonneg A) hW_op)
  have hR_op : Matrix.l2OpNorm R ≤ Matrix.l2OpNorm B := by
    exact (Matrix.l2OpNorm_mul_le Wᴴ B).trans
      (mul_le_of_le_one_left (Matrix.l2OpNorm_nonneg B) hWh_op)
  have hL_row_sq (i : Fin m) :
      ∑ t : Fin (A * B).rank, ‖L i t‖ ^ 2 ≤ ∑ a : Fin k, ‖A i a‖ ^ 2 := by
    have hL_entry (t : Fin (A * B).rank) : L i t = ∑ a : Fin k, A i a * (u t).ofLp a := by
      simp [L, Matrix.mul_apply, hW_def]
    simp_rw [hL_entry]
    exact sum_sq_row_mul_orthonormal_le A u hu i
  have hR_col_sq (j : Fin n) :
      ∑ t : Fin (A * B).rank, ‖R t j‖ ^ 2 ≤ ∑ a : Fin k, ‖B a j‖ ^ 2 := by
    have hR_entry (t : Fin (A * B).rank) :
        R t j = ∑ a : Fin k, star ((u t).ofLp a) * B a j := by
      simp [R, Matrix.mul_apply, hW_def]
    simp_rw [hR_entry]
    exact sum_sq_col_conjTranspose_mul_orthonormal_le B u hu j
  have hL_frob : Real.sqrt (∑ i : Fin m, ∑ t : Fin (A * B).rank, ‖L i t‖ ^ 2) ≤
      Real.sqrt (∑ i : Fin m, ∑ a : Fin k, ‖A i a‖ ^ 2) :=
    Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ hL_row_sq i)
  have hR_frob : Real.sqrt (∑ t : Fin (A * B).rank, ∑ j : Fin n, ‖R t j‖ ^ 2) ≤
      Real.sqrt (∑ a : Fin k, ∑ j : Fin n, ‖B a j‖ ^ 2) := by
    refine Real.sqrt_le_sqrt ?_
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun j _ ↦ hR_col_sq j
  have hL_row : L.maxRowEuclideanNorm ≤ A.maxRowEuclideanNorm := by
    refine (L.maxRowEuclideanNorm_le_iff A.maxRowEuclideanNorm_nonneg).mpr fun i ↦ ?_
    exact (Real.sqrt_le_sqrt (hL_row_sq i)).trans (A.sqrt_sum_norm_sq_row_le_maxRowEuclideanNorm i)
  have hR_col : R.maxColEuclideanNorm ≤ B.maxColEuclideanNorm := by
    refine (R.maxColEuclideanNorm_le_iff B.maxColEuclideanNorm_nonneg).mpr fun j ↦ ?_
    exact (Real.sqrt_le_sqrt (hR_col_sq j)).trans (B.sqrt_sum_norm_sq_col_le_maxColEuclideanNorm j)
  exact ⟨L, R, hmul, hL_rank, hR_rank, hL_op, hR_op, hL_frob, hR_frob, hL_row, hR_col⟩

/-- Conjugate-transpose rank-reduction factorization: for `A : Matrix (Fin k) (Fin m) ℂ` and
`B : Matrix (Fin k) (Fin n) ℂ`, there exist `L : Matrix (Fin (Aᴴ * B).rank) (Fin m) ℂ` and
`R : Matrix (Fin (Aᴴ * B).rank) (Fin n) ℂ` with `Lᴴ * R = Aᴴ * B`, both of full rank
`(Aᴴ * B).rank`, and with non-increasing maximum column Euclidean norms and Euclidean operator
norms. -/
theorem exists_rank_reduction_conjTranspose_mul {k m n : ℕ}
    (A : Matrix (Fin k) (Fin m) ℂ) (B : Matrix (Fin k) (Fin n) ℂ) :
    ∃ (L : Matrix (Fin (Aᴴ * B).rank) (Fin m) ℂ) (R : Matrix (Fin (Aᴴ * B).rank) (Fin n) ℂ),
      Lᴴ * R = Aᴴ * B ∧
      L.rank = (Aᴴ * B).rank ∧
      R.rank = (Aᴴ * B).rank ∧
      L.maxColEuclideanNorm ≤ A.maxColEuclideanNorm ∧
      R.maxColEuclideanNorm ≤ B.maxColEuclideanNorm ∧
      Matrix.l2OpNorm L ≤ Matrix.l2OpNorm A ∧
      Matrix.l2OpNorm R ≤ Matrix.l2OpNorm B := by
  obtain ⟨L₀, R, hmul, hL₀_rank, hR_rank, hL₀_op, hR_op, -, -, hL₀_row, hR_col⟩ :=
    exists_rank_reduction_factorization Aᴴ B
  refine ⟨L₀ᴴ, R, ?_, ?_, hR_rank, ?_, hR_col, ?_, hR_op⟩
  · rw [Matrix.conjTranspose_conjTranspose, hmul.symm]
  · rw [Matrix.rank_conjTranspose_of_field, hL₀_rank]
  · rw [Matrix.maxColEuclideanNorm_conjTranspose]
    exact hL₀_row.trans (by rw [Matrix.maxRowEuclideanNorm_conjTranspose])
  · rw [Matrix.l2OpNorm_conjTranspose]
    exact hL₀_op.trans (by rw [Matrix.l2OpNorm_conjTranspose])

/-- Column-normalized diagonal factorization of a unit Frobenius-norm matrix: if
`T : Matrix (Fin m) (Fin n) ℂ` has Frobenius norm `1`, then `T = R * Matrix.diagonal ξ` where
`R` has maximum column Euclidean norm `1`, every column of `R` has squared Euclidean norm `1` or
`0`, and `ξ` is a unit `ℓ²` vector with nonnegative real entries. -/
theorem exists_colNorm_diagonal_factorization {m n : ℕ} (T : Matrix (Fin m) (Fin n) ℂ)
    (hT : Real.sqrt (∑ i : Fin m, ∑ j : Fin n, ‖T i j‖ ^ 2) = 1) :
    ∃ (R : Matrix (Fin m) (Fin n) ℂ) (ξ : Fin n → ℂ),
      R.maxColEuclideanNorm = 1 ∧
      (∀ j : Fin n, (∑ i : Fin m, ‖R i j‖ ^ 2 = 1) ∨ (∑ i : Fin m, ‖R i j‖ ^ 2 = 0)) ∧
      (∀ j : Fin n, 0 ≤ (ξ j).re ∧ (ξ j).im = 0) ∧
      ‖WithLp.toLp 2 ξ‖ = 1 ∧
      T = R * Matrix.diagonal ξ := by
  let r : Fin n → ℝ := fun j ↦ Real.sqrt (∑ i : Fin m, ‖T i j‖ ^ 2)
  let ξ : Fin n → ℂ := fun j ↦ (r j : ℂ)
  let R : Matrix (Fin m) (Fin n) ℂ :=
    Matrix.of fun i j ↦ if r j = 0 then 0 else T i j / (r j : ℂ)
  have hr_nonneg (j : Fin n) : 0 ≤ r j := Real.sqrt_nonneg _
  have hr_sq (j : Fin n) : r j ^ 2 = ∑ i : Fin m, ‖T i j‖ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hcol_norm (j : Fin n) :
      (∑ i : Fin m, ‖R i j‖ ^ 2 = 1) ∨ (∑ i : Fin m, ‖R i j‖ ^ 2 = 0) := by
    by_cases hj : r j = 0
    · right
      simp [R, hj]
    · left
      have hr2_ne : ∑ i : Fin m, ‖T i j‖ ^ 2 ≠ 0 := by
        rw [← hr_sq j]
        exact pow_ne_zero 2 hj
      calc
        ∑ i : Fin m, ‖R i j‖ ^ 2
          = ∑ i : Fin m, ‖T i j‖ ^ 2 / r j ^ 2 := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp [R, hj, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (hr_nonneg j), div_pow]
        _ = (∑ i : Fin m, ‖T i j‖ ^ 2) / (∑ i : Fin m, ‖T i j‖ ^ 2) := by
              rw [← Finset.sum_div, hr_sq j]
        _ = 1 := div_self hr2_ne
  have hT_sum : ∑ i : Fin m, ∑ j : Fin n, ‖T i j‖ ^ 2 = 1 := by
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hT
    simpa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      using hsq
  have hmax_col : R.maxColEuclideanNorm = 1 := by
    refine le_antisymm ?_ ?_
    · refine (R.maxColEuclideanNorm_le_iff zero_le_one).mpr fun j ↦ ?_
      rcases hcol_norm j with h1 | h0
      · rw [h1, Real.sqrt_one]
      · rw [h0, Real.sqrt_zero]; exact zero_le_one
    · have hex : ∃ j₀ : Fin n, ∑ i : Fin m, ‖T i j₀‖ ^ 2 ≠ 0 := by
        by_contra hnone
        push Not at hnone
        have hsum0 : ∑ i : Fin m, ∑ j : Fin n, ‖T i j‖ ^ 2 = 0 := by
          rw [Finset.sum_comm]
          exact Finset.sum_eq_zero fun j _ ↦ hnone j
        linarith
      obtain ⟨j₀, hj₀⟩ := hex
      have hr0 : r j₀ ≠ 0 := by
        intro hz
        apply hj₀
        rw [← hr_sq j₀, hz, zero_pow two_ne_zero]
      have h1 : ∑ i : Fin m, ‖R i j₀‖ ^ 2 = 1 := by
        rcases hcol_norm j₀ with h1 | h0
        · exact h1
        · exfalso
          have hsub : ∃ i₀ : Fin m, T i₀ j₀ ≠ 0 := by
            by_contra hzi
            push Not at hzi
            exact hj₀ (Finset.sum_eq_zero fun i _ ↦ by simp [hzi i])
          obtain ⟨i₀, hi₀⟩ := hsub
          have hpos : 0 < ‖R i₀ j₀‖ ^ 2 := by
            simp only [R, Matrix.of_apply, hr0, ↓reduceIte, norm_div, Complex.norm_real,
              Real.norm_eq_abs, abs_of_nonneg (hr_nonneg j₀)]
            positivity
          have hle : ‖R i₀ j₀‖ ^ 2 ≤ ∑ i : Fin m, ‖R i j₀‖ ^ 2 :=
            Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖R i j₀‖) (Finset.mem_univ i₀)
          linarith
      have hsq1 : Real.sqrt (∑ i : Fin m, ‖R i j₀‖ ^ 2) = 1 := by rw [h1, Real.sqrt_one]
      exact hsq1 ▸ R.sqrt_sum_norm_sq_col_le_maxColEuclideanNorm j₀
  have hξ_nonneg : ∀ j : Fin n, 0 ≤ (ξ j).re ∧ (ξ j).im = 0 := fun j ↦ by
    simp [ξ, hr_nonneg j]
  have hξ_norm : ‖WithLp.toLp 2 ξ‖ = 1 := by
    have hsq : ‖WithLp.toLp 2 ξ‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2]
      calc
        ∑ j : Fin n, ‖ξ j‖ ^ 2 = ∑ j : Fin n, r j ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [ξ, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hr_nonneg j)]
        _ = ∑ j : Fin n, ∑ i : Fin m, ‖T i j‖ ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ hr_sq j
        _ = ∑ i : Fin m, ∑ j : Fin n, ‖T i j‖ ^ 2 := Finset.sum_comm
        _ = 1 := hT_sum
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (WithLp.toLp 2 ξ)])
  have hfac : T = R * Matrix.diagonal ξ := by
    ext i j
    rw [Matrix.mul_diagonal]
    by_cases hj : r j = 0
    · have hsum0 : ∑ i' : Fin m, ‖T i' j‖ ^ 2 = 0 := by rw [← hr_sq j, hj, zero_pow two_ne_zero]
      have hTij0 : T i j = 0 := by
        have hle : ‖T i j‖ ^ 2 ≤ ∑ i' : Fin m, ‖T i' j‖ ^ 2 :=
          Finset.single_le_sum (fun i' _ ↦ sq_nonneg ‖T i' j‖) (Finset.mem_univ i)
        have hsq0 : ‖T i j‖ ^ 2 = 0 := le_antisymm (hsum0 ▸ hle) (sq_nonneg _)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      simp [R, ξ, hj, hTij0]
    · have hξne : (r j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hj
      simp [R, ξ, hj, div_mul_cancel₀ _ hξne]
  exact ⟨R, ξ, hmax_col, hcol_norm, hξ_nonneg, hξ_norm, hfac⟩

/-- Frobenius-norm bound for right-diagonal scaling: the Frobenius norm of `R * Matrix.diagonal ξ`
is at most `R.maxColEuclideanNorm * ‖WithLp.toLp 2 ξ‖`. -/
theorem frobenius_norm_mul_diagonal_le {m n : ℕ}
    (R : Matrix (Fin m) (Fin n) ℂ) (ξ : Fin n → ℂ) :
    Real.sqrt (∑ i : Fin m, ∑ j : Fin n, ‖(R * Matrix.diagonal ξ) i j‖ ^ 2) ≤
      R.maxColEuclideanNorm * ‖WithLp.toLp 2 ξ‖ := by
  have hsq : ∑ i : Fin m, ∑ j : Fin n, ‖(R * Matrix.diagonal ξ) i j‖ ^ 2 ≤
      (R.maxColEuclideanNorm * ‖WithLp.toLp 2 ξ‖) ^ 2 := by
    rw [Finset.sum_comm]
    calc
      ∑ j : Fin n, ∑ i : Fin m, ‖(R * Matrix.diagonal ξ) i j‖ ^ 2
        = ∑ j : Fin n, (∑ i : Fin m, ‖R i j‖ ^ 2) * ‖ξ j‖ ^ 2 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Matrix.mul_diagonal, norm_mul, mul_pow]
      _ ≤ ∑ j : Fin n, R.maxColEuclideanNorm ^ 2 * ‖ξ j‖ ^ 2 :=
            Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_right (R.sum_norm_sq_col_le_maxColEuclideanNorm_sq j)
                (sq_nonneg _)
      _ = R.maxColEuclideanNorm ^ 2 * ∑ j : Fin n, ‖ξ j‖ ^ 2 := by rw [← Finset.mul_sum]
      _ = (R.maxColEuclideanNorm * ‖WithLp.toLp 2 ξ‖) ^ 2 := by
            have hξ_sq : ∑ j : Fin n, ‖ξ j‖ ^ 2 = ‖WithLp.toLp 2 ξ‖ ^ 2 := by
              rw [PiLp.norm_sq_eq_of_L2]
            rw [hξ_sq, mul_pow]
  calc
    Real.sqrt (∑ i : Fin m, ∑ j : Fin n, ‖(R * Matrix.diagonal ξ) i j‖ ^ 2)
      ≤ Real.sqrt ((R.maxColEuclideanNorm * ‖WithLp.toLp 2 ξ‖) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = R.maxColEuclideanNorm * ‖WithLp.toLp 2 ξ‖ :=
        Real.sqrt_sq (mul_nonneg R.maxColEuclideanNorm_nonneg (norm_nonneg _))

/-- Unit Frobenius-norm specialization: if `R.maxColEuclideanNorm ≤ 1` and `‖WithLp.toLp 2 ξ‖ ≤ 1`,
then `R * Matrix.diagonal ξ` has Frobenius norm at most `1`. -/
theorem frobenius_norm_mul_diagonal_le_one {m n : ℕ}
    (R : Matrix (Fin m) (Fin n) ℂ) (ξ : Fin n → ℂ)
    (hR : R.maxColEuclideanNorm ≤ 1) (hξ : ‖WithLp.toLp 2 ξ‖ ≤ 1) :
    Real.sqrt (∑ i : Fin m, ∑ j : Fin n, ‖(R * Matrix.diagonal ξ) i j‖ ^ 2) ≤ 1 :=
  (frobenius_norm_mul_diagonal_le R ξ).trans
    ((mul_le_mul hR hξ (norm_nonneg _) zero_le_one).trans_eq (mul_one 1))

end Papers.arxiv_2301_05005
