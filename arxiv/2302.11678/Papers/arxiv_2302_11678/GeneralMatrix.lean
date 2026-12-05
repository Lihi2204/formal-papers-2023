module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyong Sun, Brian D. O. Anderson, Wei
   Chen, "A note on real similarity to a diagonal dominant matrix", arXiv:2302.11678v1,
   https://arxiv.org/abs/2302.11678. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_11678.Defs

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Projection
import PaperLib.LinearAlgebra.Eigenspace.Fitting
import PaperLib.LinearAlgebra.JordanNormalForm.Decomposition

/-!
# Real and Complex Similarity of General Non-Singular Matrices (`arXiv:2302.11678`, Section 5)

This module formalizes Section 5 ("Real similarity with general matrix") of Zhiyong Sun,
Brian D. O. Anderson, and Wei Chen, *"A note on real similarity to a diagonal dominant matrix"*
(`arXiv:2302.11678v1`), including:
- Diagonal scaling of invertible upper-triangular matrices over `ℝ` and `ℂ` to simultaneously
  strictly row- and column-diagonal dominant matrices
  (`exists_isSimilar_strictlyDiagDominant_of_isUpperTriangular`).
- **Theorem 4** (`thm_nonsingular_complex_similar_strictlyDiagDominant`) and **Theorem 3**
  (`thm_hurwitz_complex_similar_strictlyDiagDominant`): every real non-singular matrix (and in
  particular every real Hurwitz matrix) is complex similar to a strictly row- and column-diagonal
  dominant complex matrix.
- **Theorem 2, Bullet 1** (`thm_general_real_eigenvalues`): every real non-singular matrix whose
  eigenvalues are all real is real similar to a strictly row- and column-diagonal dominant real
  matrix.
- **Theorem 2, Bullet 2** (`thm_general_complex_strict`): every real non-singular matrix whose
  non-real complex eigenvalues `z` all satisfy `|z.im| < |z.re|` is real similar to a strictly
  row- and column-diagonal dominant real matrix.
- **Theorem 2, Bullet 3** (`thm_general_complex_nonstrict`): every real non-singular matrix whose
  non-real complex eigenvalues `z` satisfy `|z.im| ≤ |z.re|` and are semisimple whenever
  `|z.re| = |z.im|` is real similar to a non-strict row- and column-diagonal dominant real matrix.
- **Theorem 2, Bullet 4 (sharp $2 \times 2$ impossibility and $3 \times 3$ counterexample)**:
  `thm_general_impossible_fin_two` proves that no $2 \times 2$ real matrix with a complex
  eigenvalue satisfying `|z.re| < |z.im|` is real similar to a diagonal dominant real matrix, while
  `counterexampleMatrixThree` and `counterexample_thm_general_bullet4_fin_three` exhibit a
  $3 \times 3$ non-singular Hurwitz matrix with a complex eigenvalue pair `-3 ± 2√3 i` satisfying
  `|-3| < |2√3|` that is already strictly row- and column-diagonal dominant.
-/

public section

namespace Papers.arxiv_2302_11678

open Matrix Polynomial

/-! ### 1. Diagonal Scaling of Invertible Upper-Triangular Matrices -/

section UpperTriangularScaling

/-- Any invertible upper-triangular matrix over `𝕜` (`[RCLike 𝕜]`, i.e., `ℝ` or `ℂ`) is similar
via a positive diagonal scaling matrix to a matrix that is simultaneously strictly row-diagonal
dominant and strictly column-diagonal dominant (`Hurwitz.tex:340, 352, 374`). -/
theorem exists_isSimilar_strictlyDiagDominant_of_isUpperTriangular
    {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] {T : Matrix (Fin n) (Fin n) 𝕜}
    (htri : T.IsUpperTriangular) (hT : IsUnit T) :
    ∃ B : Matrix (Fin n) (Fin n) 𝕜,
      T.IsSimilar B ∧ B.IsStrictlyRowDiagDominant ∧ B.IsStrictlyColDiagDominant := by
  have hdet_ne : T.det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det T).mp hT)
  rw [Matrix.det_of_isUpperTriangular htri] at hdet_ne
  have hdiag_pos : ∀ i : Fin n, 0 < ‖T i i‖ := fun i ↦
    norm_pos_iff.mpr ((Finset.prod_ne_zero_iff.mp hdet_ne) i (Finset.mem_univ i))
  by_cases hn : n = 0
  · subst hn
    refine ⟨T, Matrix.IsSimilar.refl T, ?_, ?_⟩
    · rw [Matrix.isStrictlyRowDiagDominant_iff]
      intro i
      exact Fin.elim0 i
    · rw [Matrix.isStrictlyColDiagDominant_iff]
      intro j
      exact Fin.elim0 j
  · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
    let bound : Fin n → ℝ :=
      fun i ↦ ‖T i i‖ / (2 * (T.offDiagRowSum i + T.offDiagColSum i + 1))
    have hbound_pos : ∀ i : Fin n, 0 < bound i := by
      intro i
      refine div_pos (hdiag_pos i) ?_
      have hrow := T.offDiagRowSum_nonneg i
      have hcol := T.offDiagColSum_nonneg i
      linarith
    let ε : ℝ := min 1 (Finset.univ.inf' Finset.univ_nonempty bound)
    have hε_pos : 0 < ε := by
      refine lt_min zero_lt_one ?_
      rw [Finset.lt_inf'_iff]
      intro i _
      exact hbound_pos i
    have hε_le_one : ε ≤ 1 := min_le_left _ _
    have hε_le_bound : ∀ i : Fin n, ε ≤ bound i := fun i ↦
      (min_le_right 1 _).trans (Finset.inf'_le bound (Finset.mem_univ i))
    have hεK_ne : (ε : 𝕜) ≠ 0 := by
      rw [Ne, RCLike.ofReal_eq_zero]
      exact hε_pos.ne'
    let d : Fin n → 𝕜 := fun i ↦ ((ε : 𝕜) ^ (i : ℕ))⁻¹
    let dinv : Fin n → 𝕜 := fun i ↦ (ε : 𝕜) ^ (i : ℕ)
    have hdd : Matrix.diagonal d * Matrix.diagonal dinv = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one using 2
      ext i
      exact inv_mul_cancel₀ (pow_ne_zero (i : ℕ) hεK_ne)
    have hdinvd : Matrix.diagonal dinv * Matrix.diagonal d = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one using 2
      ext i
      exact mul_inv_cancel₀ (pow_ne_zero (i : ℕ) hεK_ne)
    let P : (Matrix (Fin n) (Fin n) 𝕜)ˣ :=
      ⟨Matrix.diagonal d, Matrix.diagonal dinv, hdd, hdinvd⟩
    let B : Matrix (Fin n) (Fin n) 𝕜 := P.val * T * P.inv
    have hsim : T.IsSimilar B := ⟨P, rfl⟩
    have hB_apply (i j : Fin n) : B i j = d i * T i j * dinv j := by
      change (Matrix.diagonal d * T * Matrix.diagonal dinv) i j = d i * T i j * dinv j
      simp [Matrix.diagonal_mul, Matrix.mul_diagonal]
    have hB_diag (i : Fin n) : B i i = T i i := by
      rw [hB_apply, mul_right_comm, inv_mul_cancel₀ (pow_ne_zero (i : ℕ) hεK_ne), one_mul]
    have hB_off (i j : Fin n) (hij : i ≠ j) : ‖B i j‖ ≤ ε * ‖T i j‖ := by
      rw [hB_apply]
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · have hnorm_ε : ‖(ε : 𝕜)‖ = ε := by
          rw [RCLike.norm_ofReal, abs_of_pos hε_pos]
        rw [norm_mul, norm_mul, mul_right_comm]
        have hpow_le : ‖d i‖ * ‖dinv j‖ ≤ ε := by
          dsimp [d, dinv]
          rw [norm_inv, norm_pow, norm_pow, hnorm_ε]
          have hlt_nat : (i : ℕ) < (j : ℕ) := hlt
          have hle_ij : (i : ℕ) ≤ (j : ℕ) := Nat.le_of_lt hlt_nat
          have hpow_split : ε ^ (j : ℕ) = ε ^ (i : ℕ) * ε ^ ((j : ℕ) - (i : ℕ)) := by
            rw [← pow_add, Nat.add_sub_of_le hle_ij]
          rw [hpow_split, inv_mul_cancel_left₀ (pow_ne_zero (i : ℕ) hε_pos.ne')]
          have hsub_pos : 1 ≤ (j : ℕ) - (i : ℕ) := by omega
          simpa using pow_le_pow_of_le_one hε_pos.le hε_le_one hsub_pos
        exact mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)
      · exact False.elim (hij rfl)
      · rw [htri hgt, mul_zero, zero_mul, norm_zero, mul_zero]
    refine ⟨B, hsim, ?_, ?_⟩
    · rw [Matrix.isStrictlyRowDiagDominant_iff]
      intro i
      rw [hB_diag]
      have hsum_le : B.offDiagRowSum i ≤ ε * T.offDiagRowSum i := by
        rw [Matrix.offDiagRowSum_def, Matrix.offDiagRowSum_def, Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        exact hB_off i j (Ne.symm (Finset.ne_of_mem_erase hj))
      have hlt_bound : ε * T.offDiagRowSum i < ‖T i i‖ := by
        have h1 := hε_le_bound i
        dsimp [bound] at h1
        have hdenom_pos : 0 < 2 * (T.offDiagRowSum i + T.offDiagColSum i + 1) := by
          have := T.offDiagRowSum_nonneg i
          have := T.offDiagColSum_nonneg i
          linarith
        have h2 : ε * (2 * (T.offDiagRowSum i + T.offDiagColSum i + 1)) ≤ ‖T i i‖ :=
          (le_div_iff₀ hdenom_pos).mp h1
        have := T.offDiagRowSum_nonneg i
        have := T.offDiagColSum_nonneg i
        nlinarith
      exact hsum_le.trans_lt hlt_bound
    · rw [Matrix.isStrictlyColDiagDominant_iff]
      intro j
      rw [hB_diag]
      have hsum_le : B.offDiagColSum j ≤ ε * T.offDiagColSum j := by
        rw [Matrix.offDiagColSum_def, Matrix.offDiagColSum_def, Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        exact hB_off i j (Finset.ne_of_mem_erase hi)
      have hlt_bound : ε * T.offDiagColSum j < ‖T j j‖ := by
        have h1 := hε_le_bound j
        dsimp [bound] at h1
        have hdenom_pos : 0 < 2 * (T.offDiagRowSum j + T.offDiagColSum j + 1) := by
          have := T.offDiagRowSum_nonneg j
          have := T.offDiagColSum_nonneg j
          linarith
        have h2 : ε * (2 * (T.offDiagRowSum j + T.offDiagColSum j + 1)) ≤ ‖T j j‖ :=
          (le_div_iff₀ hdenom_pos).mp h1
        have := T.offDiagRowSum_nonneg j
        have := T.offDiagColSum_nonneg j
        nlinarith
      exact hsum_le.trans_lt hlt_bound

end UpperTriangularScaling

/-! ### 2. Complex Similarity for General Non-Singular and Hurwitz Matrices (Theorems 3 and 4) -/

section ComplexSimilarityTheorems

/-- **Theorem 4 (`Hurwitz.tex:371-373`)**: Every real non-singular square matrix is complex
similar to a complex strictly row-diagonal dominant matrix, a complex strictly column-diagonal
dominant matrix, and a complex strictly diagonal dominant matrix. -/
theorem thm_nonsingular_complex_similar_strictlyDiagDominant
    {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A) :
    IsComplexSimilarToStrictlyRowDiagDominant A ∧
      IsComplexSimilarToStrictlyColDiagDominant A ∧
      IsComplexSimilarToStrictlyDiagDominant A := by
  let AC : Matrix (Fin n) (Fin n) ℂ := A.map (algebraMap ℝ ℂ)
  have hAC : IsUnit AC := hA.map (RingHom.mapMatrix (algebraMap ℝ ℂ))
  obtain ⟨p, r, μ, hsum, _, hsimJ⟩ := Matrix.exists_isSimilar_jordanNormalMatrix AC
  have htriJ : (Matrix.jordanNormalMatrix r μ hsum).IsUpperTriangular :=
    Matrix.isUpperTriangular_jordanNormalMatrix r μ hsum
  have hunitJ : IsUnit (Matrix.jordanNormalMatrix r μ hsum) :=
    hsimJ.isUnit_iff.mp hAC
  obtain ⟨B, hsimB, hrowB, hcolB⟩ :=
    exists_isSimilar_strictlyDiagDominant_of_isUpperTriangular htriJ hunitJ
  have hsimAB : IsComplexSimilar A B := isComplexSimilar_iff.mpr (hsimJ.trans hsimB)
  exact ⟨isComplexSimilarToStrictlyRowDiagDominant_iff.mpr ⟨B, hsimAB, hrowB⟩,
    isComplexSimilarToStrictlyColDiagDominant_iff.mpr ⟨B, hsimAB, hcolB⟩,
    isComplexSimilarToStrictlyDiagDominant_iff.mpr
      ⟨B, hsimAB, isStrictlyDiagDominant_iff.mpr (Or.inl hrowB)⟩⟩

/-- **Theorem 3 (`Hurwitz.tex:367-369`)**: Every real Hurwitz matrix is complex similar to a
complex strictly row-diagonal dominant matrix, a complex strictly column-diagonal dominant matrix,
and a complex strictly diagonal dominant matrix. -/
theorem thm_hurwitz_complex_similar_strictlyDiagDominant
    {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHurwitzStable) :
    IsComplexSimilarToStrictlyRowDiagDominant A ∧
      IsComplexSimilarToStrictlyColDiagDominant A ∧
      IsComplexSimilarToStrictlyDiagDominant A :=
  thm_nonsingular_complex_similar_strictlyDiagDominant (isUnit_of_isHurwitzStable hA)

end ComplexSimilarityTheorems

/-! ### 3. Block Triangularization and Block Diagonalization Helpers -/

section BlockReductionHelpers

private lemma isSimilar_toMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : Module.Basis (Fin n) ℝ (Fin n → ℝ)) :
    A.IsSimilar (LinearMap.toMatrix b b A.mulVecLin) := by
  let M := LinearMap.toMatrix b b A.mulVecLin
  let e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) := b.equiv (Pi.basisFun ℝ (Fin n)) (Equiv.refl _)
  have he_conj : e.conj A.mulVecLin = M.mulVecLin := by
    apply (Pi.basisFun ℝ (Fin n)).ext
    intro j
    rw [LinearEquiv.conj_apply_apply]
    have he_symm : e.symm (Pi.basisFun ℝ (Fin n) j) = b j := by
      dsimp only [e]
      rw [Module.Basis.equiv_symm, Module.Basis.equiv_apply]
      rfl
    rw [he_symm]
    have hrepr := LinearMap.toMatrix_mulVec_repr b b A.mulVecLin (b j)
    change M *ᵥ (b.repr (b j)) = _ at hrepr
    rw [b.repr_self] at hrepr
    have hmul_b : A.mulVecLin (b j) = ∑ i, M i j • b i := by
      rw [← b.sum_repr (A.mulVecLin (b j))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← hrepr, Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
      · simp
      · intro l _ hl
        simp [Finsupp.single_eq_of_ne hl]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ j))
    rw [hmul_b, map_sum]
    simp_rw [map_smul]
    have he_b (i : Fin n) : e (b i) = Pi.basisFun ℝ (Fin n) i := by
      dsimp only [e]
      rw [Module.Basis.equiv_apply]
      rfl
    simp_rw [he_b]
    ext i
    simp [Matrix.mulVec, dotProduct, Pi.basisFun_apply, Pi.single_apply]
  exact Matrix.IsSimilar.linearEquiv_conj.mpr ⟨e, he_conj⟩

private lemma exists_isSimilar_fromBlocks_of_isCompl
    {n k : ℕ} (hk : k ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin k → (Fin n → ℝ)) (hv : LinearIndependent ℝ v)
    (B₁ : Matrix (Fin k) (Fin k) ℝ)
    (hB₁ : ∀ j : Fin k, A *ᵥ v j = ∑ i : Fin k, B₁ i j • v i)
    (W : Submodule ℝ (Fin n → ℝ))
    (hcompl : IsCompl (Submodule.span ℝ (Set.range v)) W) :
    ∃ (C : Matrix (Fin k) (Fin (n - k)) ℝ) (A' : Matrix (Fin (n - k)) (Fin (n - k)) ℝ),
      A.IsSimilar ((Matrix.fromBlocks B₁ C 0 A').reindex
        (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk)))
        (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk)))) ∧
      ((∀ x ∈ W, A *ᵥ x ∈ W) → C = 0) := by
  let U : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ (Set.range v)
  let bU : Module.Basis (Fin k) ℝ U := Module.Basis.span hv
  have hfinU : Module.finrank ℝ U = k := by
    rw [Module.finrank_eq_card_basis bU, Fintype.card_fin]
  have hfinUW : Module.finrank ℝ U + Module.finrank ℝ W = n := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hcompl
    rw [Module.finrank_fin_fun] at h1
    exact h1
  have hfinW : Module.finrank ℝ W = n - k := by omega
  let bW : Module.Basis (Fin (n - k)) ℝ W := Module.finBasisOfFinrankEq ℝ W hfinW
  let b₀ : Module.Basis (Fin k ⊕ Fin (n - k)) ℝ (Fin n → ℝ) :=
    (bU.prod bW).map (U.prodEquivOfIsCompl W hcompl)
  have hb₀_inl (i : Fin k) : b₀ (Sum.inl i) = v i := by
    dsimp [b₀, bU]
    rw [Module.Basis.prod_apply]
    simp only [LinearMap.coe_inl, LinearMap.coe_inr, Sum.elim_inl, Function.comp_apply,
      ZeroMemClass.coe_zero, add_zero]
    exact congrArg Subtype.val (Module.Basis.span_apply hv i)
  have hb₀_inr (j : Fin (n - k)) : b₀ (Sum.inr j) = (bW j : Fin n → ℝ) := by
    dsimp [b₀]
    rw [Module.Basis.prod_apply]
    simp
  let M : Matrix (Fin k ⊕ Fin (n - k)) (Fin k ⊕ Fin (n - k)) ℝ :=
    LinearMap.toMatrix b₀ b₀ A.mulVecLin
  let C : Matrix (Fin k) (Fin (n - k)) ℝ := fun i j ↦ M (Sum.inl i) (Sum.inr j)
  let A' : Matrix (Fin (n - k)) (Fin (n - k)) ℝ := fun i j ↦ M (Sum.inr i) (Sum.inr j)
  have hM_inl (j : Fin k) :
      b₀.repr (A *ᵥ b₀ (Sum.inl j)) = ∑ l : Fin k, B₁ l j • Finsupp.single (Sum.inl l) 1 := by
    rw [hb₀_inl, hB₁ j]
    simp_rw [← hb₀_inl]
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_smul, b₀.repr_self]
  have hM_eq : M = Matrix.fromBlocks B₁ C 0 A' := by
    ext (i | i) (j | j)
    · simp only [M, fromBlocks_apply₁₁, LinearMap.toMatrix_apply, mulVecBilin_apply, hM_inl,
        Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.coe_finsetSum, Finset.sum_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro c _ hci
        exact Finsupp.single_eq_of_ne (fun h ↦ hci (Sum.inl.inj h.symm))
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ i))
    · rfl
    · simp only [M, fromBlocks_apply₂₁, LinearMap.toMatrix_apply, mulVecBilin_apply, hM_inl]
      simp
    · rfl
  let e_idx : Fin k ⊕ Fin (n - k) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))
  let b : Module.Basis (Fin n) ℝ (Fin n → ℝ) := b₀.reindex e_idx
  have htoMat_reindex : LinearMap.toMatrix b b A.mulVecLin = M.reindex e_idx e_idx := by
    ext i j
    simp only [b, M, LinearMap.toMatrix_apply, reindex_apply, submatrix_apply,
      Module.Basis.reindex_apply, Module.Basis.repr_reindex, Finsupp.equivMapDomain_apply]
  refine ⟨C, A', ?_, ?_⟩
  · rw [← hM_eq, ← htoMat_reindex]
    exact isSimilar_toMatrix A b
  · intro hW
    ext i j
    simp only [C, M, LinearMap.toMatrix_apply, mulVecBilin_apply, hb₀_inr]
    let w' : W := ⟨A *ᵥ (bW j : Fin n → ℝ), hW _ (bW j).2⟩
    have hw' : A *ᵥ (bW j : Fin n → ℝ) =
        ∑ l : Fin (n - k), bW.repr w' l • b₀ (Sum.inr l) := by
      have hsumW := (bW.sum_repr w').symm
      have hcoe := congrArg (Subtype.val : W → (Fin n → ℝ)) hsumW
      change A *ᵥ (bW j : Fin n → ℝ) = ↑(∑ l : Fin (n - k), bW.repr w' l • bW l) at hcoe
      rw [Submodule.coe_sum] at hcoe
      rw [hcoe]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [SetLike.val_smul, hb₀_inr]
    rw [hw', map_sum]
    simp_rw [map_smul, b₀.repr_self]
    simp

private lemma isSimilar_reindex {m n R : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [CommRing R] (e : m ≃ n) {A B : Matrix m m R}
    (h : A.IsSimilar B) : (A.reindex e e).IsSimilar (B.reindex e e) := by
  rcases h with ⟨P, rfl⟩
  have hval_inv : P.val.submatrix e.symm e.symm * P.inv.submatrix e.symm e.symm = 1 := by
    rw [submatrix_mul_equiv, P.val_inv, submatrix_one_equiv]
  have hinv_val : P.inv.submatrix e.symm e.symm * P.val.submatrix e.symm e.symm = 1 := by
    rw [submatrix_mul_equiv, P.inv_val, submatrix_one_equiv]
  let Pe : (Matrix n n R)ˣ :=
    ⟨P.val.submatrix e.symm e.symm, P.inv.submatrix e.symm e.symm, hval_inv, hinv_val⟩
  refine ⟨Pe, ?_⟩
  change P.val.submatrix e.symm e.symm * A.submatrix e.symm e.symm *
      P.inv.submatrix e.symm e.symm =
    (P.val * A * P.inv).submatrix e.symm e.symm
  rw [submatrix_mul_equiv, submatrix_mul_equiv]

private lemma isUnit_and_aeval_charpoly_of_isSimilar_fromBlocks
    {n k m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {B₁ : Matrix (Fin k) (Fin k) ℝ}
    {C : Matrix (Fin k) (Fin m) ℝ} {A' : Matrix (Fin m) (Fin m) ℝ}
    (e : Fin k ⊕ Fin m ≃ Fin n)
    (hsim : A.IsSimilar ((Matrix.fromBlocks B₁ C 0 A').reindex e e))
    (hA : IsUnit A) :
    IsUnit A' ∧ (∀ z : ℂ, aeval z A'.charpoly = 0 → aeval z A.charpoly = 0) := by
  have hdet_eq : A.det = B₁.det * A'.det := by
    rw [hsim.det_eq, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]
  have hchar_eq : A.charpoly = B₁.charpoly * A'.charpoly := by
    rw [hsim.charpoly_eq, Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₂₁]
  have hdetA_ne : A.det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det A).mp hA)
  have hdetA'_ne : A'.det ≠ 0 := right_ne_zero_of_mul (hdet_eq ▸ hdetA_ne)
  refine ⟨(Matrix.isUnit_iff_isUnit_det A').mpr (isUnit_iff_ne_zero.mpr hdetA'_ne), ?_⟩
  intro z hz
  rw [hchar_eq, map_mul, hz, mul_zero]

private lemma exists_isSimilar_strictlyRowDiagDominant_fromBlocks
    {n k m : ℕ} {B₁ : Matrix (Fin k) (Fin k) ℝ} {C : Matrix (Fin k) (Fin m) ℝ}
    {A' B' : Matrix (Fin m) (Fin m) ℝ} (e : Fin k ⊕ Fin m ≃ Fin n)
    (hB₁ : B₁.IsStrictlyRowDiagDominant) (hsim' : A'.IsSimilar B')
    (hB' : B'.IsStrictlyRowDiagDominant) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ,
      ((Matrix.fromBlocks B₁ C 0 A').reindex e e).IsSimilar B ∧ B.IsStrictlyRowDiagDominant := by
  rcases hsim' with ⟨P', rfl⟩
  by_cases hk : k = 0
  · subst hk
    let P : (Matrix (Fin 0 ⊕ Fin m) (Fin 0 ⊕ Fin m) ℝ)ˣ :=
      { val := Matrix.fromBlocks 1 0 0 P'.val
        inv := Matrix.fromBlocks 1 0 0 P'.inv
        val_inv := by simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
        inv_val := by simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_one] }
    let M : Matrix (Fin 0 ⊕ Fin m) (Fin 0 ⊕ Fin m) ℝ :=
      Matrix.fromBlocks B₁ (C * P'.inv) 0 (P'.val * A' * P'.inv)
    have hsimM : (Matrix.fromBlocks B₁ C 0 A').IsSimilar M := by
      refine ⟨P, ?_⟩
      dsimp [P, M]
      simp [Matrix.fromBlocks_multiply, Matrix.mul_assoc]
    have hrowM : M.IsStrictlyRowDiagDominant := by
      rw [Matrix.isStrictlyRowDiagDominant_iff]
      rintro (i | j)
      · exact Fin.elim0 i
      · rw [Matrix.offDiagRowSum_fromBlocks_inr]
        simpa [M] using (Matrix.isStrictlyRowDiagDominant_iff.mp hB') j
    refine ⟨M.reindex e e, isSimilar_reindex e hsimM, ?_⟩
    exact (Matrix.isStrictlyRowDiagDominant_submatrix_equiv M e.symm).mpr hrowM
  · have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hk)
    let D : Matrix (Fin k) (Fin m) ℝ := C * P'.inv
    let bound : Fin k → ℝ :=
      fun i ↦ (‖B₁ i i‖ - B₁.offDiagRowSum i) / (2 * ((∑ j : Fin m, ‖D i j‖) + 1))
    have hbound_pos : ∀ i : Fin k, 0 < bound i := by
      intro i
      have h1 : B₁.offDiagRowSum i < ‖B₁ i i‖ :=
        (Matrix.isStrictlyRowDiagDominant_iff.mp hB₁) i
      have h2 : 0 ≤ ∑ j : Fin m, ‖D i j‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      exact div_pos (sub_pos.mpr h1) (by linarith)
    let ε : ℝ := Finset.univ.inf' Finset.univ_nonempty bound
    have hε_pos : 0 < ε := by
      rw [Finset.lt_inf'_iff]
      intro i _
      exact hbound_pos i
    have hε_le : ∀ i : Fin k, ε ≤ bound i := fun i ↦
      Finset.inf'_le bound (Finset.mem_univ i)
    let P : (Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℝ)ˣ :=
      { val := Matrix.fromBlocks (ε • 1) 0 0 P'.val
        inv := Matrix.fromBlocks (ε⁻¹ • 1) 0 0 P'.inv
        val_inv := by
          simp [Matrix.fromBlocks_multiply, smul_smul, inv_mul_cancel₀ hε_pos.ne',
            Matrix.fromBlocks_one]
        inv_val := by
          simp [Matrix.fromBlocks_multiply, smul_smul, mul_inv_cancel₀ hε_pos.ne',
            Matrix.fromBlocks_one] }
    let M : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℝ :=
      Matrix.fromBlocks B₁ (ε • D) 0 (P'.val * A' * P'.inv)
    have hsimM : (Matrix.fromBlocks B₁ C 0 A').IsSimilar M := by
      refine ⟨P, ?_⟩
      dsimp [P, M, D]
      simp [Matrix.fromBlocks_multiply, smul_smul, inv_mul_cancel₀ hε_pos.ne', Matrix.mul_assoc]
    have hrowM : M.IsStrictlyRowDiagDominant := by
      rw [Matrix.isStrictlyRowDiagDominant_iff]
      rintro (i | j)
      · change (Matrix.fromBlocks B₁ (ε • D) 0 (P'.val * A' * P'.inv)).offDiagRowSum (Sum.inl i) <
          ‖B₁ i i‖
        rw [Matrix.offDiagRowSum_fromBlocks_inl]
        have hsum_smul :
            (∑ j : Fin m, ‖(ε • D) i j‖) = ε * ∑ j : Fin m, ‖D i j‖ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Matrix.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos]
        rw [hsum_smul]
        have hle := hε_le i
        dsimp [bound] at hle
        have hsum_nonneg : 0 ≤ ∑ j : Fin m, ‖D i j‖ :=
          Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
        have hdenom_pos : 0 < 2 * ((∑ j : Fin m, ‖D i j‖) + 1) := by linarith
        have hmul_le :
            ε * (2 * ((∑ j : Fin m, ‖D i j‖) + 1)) ≤ ‖B₁ i i‖ - B₁.offDiagRowSum i :=
          (le_div_iff₀ hdenom_pos).mp hle
        nlinarith
      · rw [Matrix.offDiagRowSum_fromBlocks_inr]
        simpa [M] using (Matrix.isStrictlyRowDiagDominant_iff.mp hB') j
    refine ⟨M.reindex e e, isSimilar_reindex e hsimM, ?_⟩
    exact (Matrix.isStrictlyRowDiagDominant_submatrix_equiv M e.symm).mpr hrowM

private lemma exists_isSimilar_rowDiagDominant_fromBlocks_zero
    {n k m : ℕ} {B₁ : Matrix (Fin k) (Fin k) ℝ}
    {A' B' : Matrix (Fin m) (Fin m) ℝ} (e : Fin k ⊕ Fin m ≃ Fin n)
    (hB₁ : B₁.IsRowDiagDominant) (hsim' : A'.IsSimilar B')
    (hB' : B'.IsRowDiagDominant) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ,
      ((Matrix.fromBlocks B₁ 0 0 A').reindex e e).IsSimilar B ∧ B.IsRowDiagDominant := by
  rcases hsim' with ⟨P', rfl⟩
  let P : (Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℝ)ˣ :=
    { val := Matrix.fromBlocks 1 0 0 P'.val
      inv := Matrix.fromBlocks 1 0 0 P'.inv
      val_inv := by simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
      inv_val := by simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_one] }
  let M : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℝ :=
    Matrix.fromBlocks B₁ 0 0 (P'.val * A' * P'.inv)
  have hsimM : (Matrix.fromBlocks B₁ 0 0 A').IsSimilar M := by
    refine ⟨P, ?_⟩
    dsimp [P, M]
    simp [Matrix.fromBlocks_multiply, Matrix.mul_assoc]
  have hrowM : M.IsRowDiagDominant := by
    rw [Matrix.isRowDiagDominant_iff]
    rintro (i | j)
    · rw [Matrix.offDiagRowSum_fromBlocks_inl]
      simpa [M] using (Matrix.isRowDiagDominant_iff.mp hB₁) i
    · rw [Matrix.offDiagRowSum_fromBlocks_inr]
      simpa [M] using (Matrix.isRowDiagDominant_iff.mp hB') j
  refine ⟨M.reindex e e, isSimilar_reindex e hsimM, ?_⟩
  exact (Matrix.isRowDiagDominant_submatrix_equiv M e.symm).mpr hrowM

private lemma exists_complex_root_charpoly {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ z : ℂ, aeval z A.charpoly = 0 := by
  let pC : ℂ[X] := A.charpoly.map (algebraMap ℝ ℂ)
  have hdeg : pC.natDegree = n := by
    rw [(Matrix.charpoly_monic A).natDegree_map (algebraMap ℝ ℂ),
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hpos : 0 < pC.degree :=
    Polynomial.natDegree_pos_iff_degree_pos.mp (hdeg ▸ hn)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root pC (ne_of_gt hpos)
  refine ⟨z, ?_⟩
  rw [Polynomial.aeval_def, ← Polynomial.eval_map]
  exact hz

private lemma root_ne_zero_of_isUnit {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    {z : ℂ} (hz : aeval z A.charpoly = 0) : z ≠ 0 := by
  rintro rfl
  have hmap : aeval (0 : ℂ) A.charpoly = algebraMap ℝ ℂ (A.charpoly.eval 0) := by
    simpa using Polynomial.aeval_algebraMap_apply ℂ (0 : ℝ) A.charpoly
  rw [hz] at hmap
  have heval0 : A.charpoly.eval 0 = 0 :=
    (RingHom.injective (algebraMap ℝ ℂ)) (by simpa using hmap.symm)
  have hdet_ne : A.det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det A).mp hA)
  rw [Matrix.eval_charpoly] at heval0
  simp only [Matrix.scalar_apply, Matrix.diagonal_zero, zero_sub, Matrix.det_neg,
    Fintype.card_fin] at heval0
  exact mul_ne_zero (pow_ne_zero n (by norm_num)) hdet_ne heval0

private lemma exists_real_eigenvector_of_im_eq_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {z : ℂ} (hz : aeval z A.charpoly = 0) (him : z.im = 0) :
    ∃ u : Fin n → ℝ, u ≠ 0 ∧ A *ᵥ u = z.re • u := by
  have hz_eq : z = (z.re : ℂ) := by
    apply Complex.ext <;> simp [him]
  rw [hz_eq] at hz
  have hmap : aeval (z.re : ℂ) A.charpoly = algebraMap ℝ ℂ (A.charpoly.eval z.re) := by
    simpa using Polynomial.aeval_algebraMap_apply ℂ z.re A.charpoly
  rw [hz] at hmap
  have heval : A.charpoly.eval z.re = 0 :=
    (RingHom.injective (algebraMap ℝ ℂ)) (by simpa using hmap.symm)
  rw [Matrix.eval_charpoly] at heval
  obtain ⟨u, hu_ne, hu_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr heval
  refine ⟨u, hu_ne, ?_⟩
  rw [Matrix.sub_mulVec, sub_eq_zero] at hu_eq
  rw [← hu_eq]
  ext i
  simp [Matrix.mulVec_diagonal]

private lemma exists_real_modal_pair_of_im_ne_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {z : ℂ} (hz : aeval z A.charpoly = 0) (him : z.im ≠ 0) :
    ∃ u v : Fin n → ℝ,
      LinearIndependent ℝ ![u, v] ∧
      2 ≤ n ∧
      A *ᵥ u = z.re • u - z.im • v ∧
      A *ᵥ v = z.im • u + z.re • v ∧
      (∀ j : Fin 2,
        A *ᵥ ![u, v] j = ∑ i : Fin 2, (Matrix.realModalBlock z.re z.im) i j • ![u, v] i) := by
  let AC : Matrix (Fin n) (Fin n) ℂ := A.map (algebraMap ℝ ℂ)
  have hevalC : AC.charpoly.eval z = 0 := by
    rw [Matrix.charpoly_map, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hz
  rw [Matrix.eval_charpoly] at hevalC
  obtain ⟨w, hw_ne, hw_eq0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hevalC
  rw [Matrix.sub_mulVec, sub_eq_zero] at hw_eq0
  have hw_eq : z • w = AC *ᵥ w := by
    rw [← hw_eq0]
    ext i
    simp [Matrix.mulVec_diagonal]
  let u : Fin n → ℝ := fun i ↦ (w i).re
  let v : Fin n → ℝ := fun i ↦ (w i).im
  have hAu : A *ᵥ u = z.re • u - z.im • v := by
    ext i
    have hi := congrArg Complex.re (congrFun hw_eq.symm i)
    simp only [AC, mulVec, dotProduct, Complex.coe_algebraMap, map_apply, Complex.re_sum,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Pi.smul_apply,
      smul_eq_mul, Pi.sub_apply] at hi ⊢
    exact hi
  have hAv : A *ᵥ v = z.im • u + z.re • v := by
    ext i
    have hi := congrArg Complex.im (congrFun hw_eq.symm i)
    simp only [AC, mulVec, dotProduct, Complex.coe_algebraMap, map_apply, Complex.im_sum,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Pi.smul_apply,
      smul_eq_mul, Pi.add_apply] at hi ⊢
    linarith
  have huv_ne : u ≠ 0 ∨ v ≠ 0 := by
    by_contra hnot
    push Not at hnot
    apply hw_ne
    ext i
    apply Complex.ext
    · exact congrFun hnot.1 i
    · exact congrFun hnot.2 i
  have hlin : LinearIndependent ℝ ![u, v] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_two] at hc
    dsimp at hc
    have hAc : A *ᵥ (c 0 • u + c 1 • v) = 0 := by
      rw [hc, Matrix.mulVec_zero]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hAu, hAv] at hAc
    have hrel : z.im • (c 1 • u - c 0 • v) = 0 := by
      ext i
      have hi := congrFun hAc i
      have hci := congrFun hc i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply,
        smul_eq_mul] at hi hci ⊢
      linear_combination hi - z.re * hci
    have hc2 : c 1 • u - c 0 • v = 0 := by
      ext i
      have hi := congrFun hrel i
      simp only [Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul,
        mul_eq_zero] at hi ⊢
      exact hi.resolve_left him
    have hsq_u : (c 0 ^ 2 + c 1 ^ 2) • u = 0 := by
      ext i
      have h1 := congrFun hc i
      have h2 := congrFun hc2 i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply,
        smul_eq_mul] at h1 h2 ⊢
      linear_combination c 0 * h1 + c 1 * h2
    have hsq_v : (c 0 ^ 2 + c 1 ^ 2) • v = 0 := by
      ext i
      have h1 := congrFun hc i
      have h2 := congrFun hc2 i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply,
        smul_eq_mul] at h1 h2 ⊢
      linear_combination c 1 * h1 - c 0 * h2
    have hsq_zero : c 0 ^ 2 + c 1 ^ 2 = 0 := by
      rcases huv_ne with hu_ne | hv_ne
      · by_contra hne
        exact hu_ne ((smul_eq_zero.mp hsq_u).resolve_left hne)
      · by_contra hne
        exact hv_ne ((smul_eq_zero.mp hsq_v).resolve_left hne)
    have hc0 : c 0 = 0 := by nlinarith [sq_nonneg (c 0), sq_nonneg (c 1)]
    have hc1 : c 1 = 0 := by nlinarith [sq_nonneg (c 0), sq_nonneg (c 1)]
    intro i
    fin_cases i
    · exact hc0
    · exact hc1
  have h2le : 2 ≤ n := by
    have hcard := hlin.fintype_card_le_finrank
    simpa [Fintype.card_fin, Module.finrank_fin_fun] using hcard
  refine ⟨u, v, hlin, h2le, hAu, hAv, ?_⟩
  intro j
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, hAu, Fin.sum_univ_two,
      Matrix.cons_val_one, Matrix.realModalBlock_apply]
    ext i
    simp [sub_eq_add_neg]
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, hAv,
      Fin.sum_univ_two, Matrix.realModalBlock_apply]

end BlockReductionHelpers

/-! ### 4. Theorem 2, Bullets 1 and 2 (`Hurwitz.tex:327-328`) -/

section TheoremTwoStrict

private lemma isRealSimilarToStrictlyRowDiagDominant_of_strict_eigenvalues :
    ∀ (n : ℕ) {A : Matrix (Fin n) (Fin n) ℝ}, IsUnit A →
      (∀ z : ℂ, aeval z A.charpoly = 0 → z.im ≠ 0 → |z.im| < |z.re|) →
      IsRealSimilarToStrictlyRowDiagDominant A := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A hA heig
    by_cases hn : n = 0
    · subst hn
      rw [isRealSimilarToStrictlyRowDiagDominant_iff]
      refine ⟨A, Matrix.IsSimilar.refl A, ?_⟩
      rw [Matrix.isStrictlyRowDiagDominant_iff]
      intro i
      exact Fin.elim0 i
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
      obtain ⟨z, hz⟩ := exists_complex_root_charpoly hn_pos A
      have hz_ne : z ≠ 0 := root_ne_zero_of_isUnit hA hz
      by_cases him : z.im = 0
      · obtain ⟨u, hu_ne, hAu⟩ := exists_real_eigenvector_of_im_eq_zero hz him
        have hre_ne : z.re ≠ 0 := by
          intro hre
          apply hz_ne
          apply Complex.ext <;> simp [hre, him]
        have hlin : LinearIndependent ℝ ![u] := by
          rw [Fintype.linearIndependent_iff]
          intro c hc i
          fin_cases i
          simpa [hu_ne] using hc
        let B₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.scalar (Fin 1) z.re
        have hB₁_act (j : Fin 1) : A *ᵥ ![u] j = ∑ i : Fin 1, B₁ i j • ![u] i := by
          fin_cases j
          simp [B₁, hAu]
        have hB₁_dom : B₁.IsStrictlyRowDiagDominant := by
          rw [Matrix.isStrictlyRowDiagDominant_iff]
          intro i
          fin_cases i
          simp [B₁, Matrix.offDiagRowSum_def, abs_pos.mpr hre_ne]
        obtain ⟨W, hcompl⟩ := (Submodule.span ℝ (Set.range ![u])).exists_isCompl
        obtain ⟨C, A', hsim_blk, _⟩ :=
          exists_isSimilar_fromBlocks_of_isCompl hn_pos A ![u] hlin B₁ hB₁_act W hcompl
        let e : Fin 1 ⊕ Fin (n - 1) ≃ Fin n :=
          finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hn_pos))
        obtain ⟨hA', hchar'⟩ :=
          isUnit_and_aeval_charpoly_of_isSimilar_fromBlocks e hsim_blk hA
        have heig' : ∀ w : ℂ, aeval w A'.charpoly = 0 → w.im ≠ 0 → |w.im| < |w.re| :=
          fun w hw ↦ heig w (hchar' w hw)
        have hIH := ih (n - 1) (Nat.sub_lt hn_pos zero_lt_one) hA' heig'
        rw [isRealSimilarToStrictlyRowDiagDominant_iff] at hIH ⊢
        rcases hIH with ⟨B', hsim', hB'⟩
        obtain ⟨B, hsimB, hrowB⟩ :=
          exists_isSimilar_strictlyRowDiagDominant_fromBlocks e hB₁_dom hsim' hB'
        exact ⟨B, hsim_blk.trans hsimB, hrowB⟩
      · obtain ⟨u, v, hlin, h2le, _, _, hB₁_act⟩ :=
          exists_real_modal_pair_of_im_ne_zero hz him
        let B₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.realModalBlock z.re z.im
        have hB₁_dom : B₁.IsStrictlyRowDiagDominant := by
          rw [isStrictlyRowDiagDominant_realModalBlock_iff]
          exact heig z hz him
        obtain ⟨W, hcompl⟩ := (Submodule.span ℝ (Set.range ![u, v])).exists_isCompl
        obtain ⟨C, A', hsim_blk, _⟩ :=
          exists_isSimilar_fromBlocks_of_isCompl h2le A ![u, v] hlin B₁ hB₁_act W hcompl
        let e : Fin 2 ⊕ Fin (n - 2) ≃ Fin n :=
          finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h2le))
        obtain ⟨hA', hchar'⟩ :=
          isUnit_and_aeval_charpoly_of_isSimilar_fromBlocks e hsim_blk hA
        have heig' : ∀ w : ℂ, aeval w A'.charpoly = 0 → w.im ≠ 0 → |w.im| < |w.re| :=
          fun w hw ↦ heig w (hchar' w hw)
        have hIH := ih (n - 2) (Nat.sub_lt hn_pos (by decide)) hA' heig'
        rw [isRealSimilarToStrictlyRowDiagDominant_iff] at hIH ⊢
        rcases hIH with ⟨B', hsim', hB'⟩
        obtain ⟨B, hsimB, hrowB⟩ :=
          exists_isSimilar_strictlyRowDiagDominant_fromBlocks e hB₁_dom hsim' hB'
        exact ⟨B, hsim_blk.trans hsimB, hrowB⟩

/-- **Theorem 2, Bullet 2 (`Hurwitz.tex:328`)**: If `A` is a real non-singular `n × n` matrix and
every non-real complex eigenvalue `z` of `A` satisfies `|z.im| < |z.re|`, then `A` is real similar
to a strictly row-diagonal dominant real matrix, a strictly column-diagonal dominant real matrix,
and a strictly diagonal dominant real matrix. -/
theorem thm_general_complex_strict
    {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    (heig : ∀ z : ℂ, aeval z A.charpoly = 0 → z.im ≠ 0 → |z.im| < |z.re|) :
    IsRealSimilarToStrictlyRowDiagDominant A ∧
      IsRealSimilarToStrictlyColDiagDominant A ∧
      IsRealSimilarToStrictlyDiagDominant A := by
  have hrow : IsRealSimilarToStrictlyRowDiagDominant A :=
    isRealSimilarToStrictlyRowDiagDominant_of_strict_eigenvalues n hA heig
  have hAT_unit : IsUnit Aᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det A).mp hA
  have heigT : ∀ z : ℂ, aeval z Aᵀ.charpoly = 0 → z.im ≠ 0 → |z.im| < |z.re| := by
    simpa only [Matrix.charpoly_transpose] using heig
  have hrowT : IsRealSimilarToStrictlyRowDiagDominant Aᵀ :=
    isRealSimilarToStrictlyRowDiagDominant_of_strict_eigenvalues n hAT_unit heigT
  have hcol : IsRealSimilarToStrictlyColDiagDominant A := by
    rw [isRealSimilarToStrictlyRowDiagDominant_iff] at hrowT
    rcases hrowT with ⟨B, hsimB, hB⟩
    rw [isRealSimilarToStrictlyColDiagDominant_iff]
    refine ⟨Bᵀ, ?_, Matrix.isStrictlyColDiagDominant_iff_transpose.mpr hB⟩
    simpa only [Matrix.transpose_transpose] using isSimilar_transpose hsimB
  exact ⟨hrow, hcol, (isRealSimilarToStrictlyDiagDominant_iff_or A).mpr (Or.inl hrow)⟩

/-- **Theorem 2, Bullet 1 (`Hurwitz.tex:327`)**: If `A` is a real non-singular `n × n` matrix and
all eigenvalues of `A` are real, then `A` is real similar to a strictly row-diagonal dominant real
matrix, a strictly column-diagonal dominant real matrix, and a strictly diagonal dominant real
matrix. -/
theorem thm_general_real_eigenvalues
    {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    (hreal : ∀ z : ℂ, aeval z A.charpoly = 0 → z.im = 0) :
    IsRealSimilarToStrictlyRowDiagDominant A ∧
      IsRealSimilarToStrictlyColDiagDominant A ∧
      IsRealSimilarToStrictlyDiagDominant A :=
  thm_general_complex_strict hA (fun z hz him ↦ False.elim (him (hreal z hz)))

end TheoremTwoStrict

/-! ### 5. Theorem 2, Bullet 3 (`Hurwitz.tex:329`, Non-Strict Case with Semisimple Boundary) -/

section TheoremTwoNonstrict

private lemma ker_sq_quadratic_eq_ker_of_isSemisimpleEigenvalue
    {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {z : ℂ}
    (him : z.im ≠ 0) (hsemi : (A.map (algebraMap ℝ ℂ)).IsSemisimpleEigenvalue z) :
    let G : Matrix (Fin n) (Fin n) ℝ := (A - z.re • 1) ^ 2 + (z.im ^ 2) • 1
    LinearMap.ker (G.mulVecLin ^ 2) = LinearMap.ker G.mulVecLin := by
  intro G
  refine le_antisymm ?_ (LinearMap.ker_le_ker_comp G.mulVecLin G.mulVecLin)
  intro x hx
  change G *ᵥ (G *ᵥ x) = 0 at hx
  change G *ᵥ x = 0
  let AC : Matrix (Fin n) (Fin n) ℂ := A.map (algebraMap ℝ ℂ)
  let toC : (Fin n → ℝ) → (Fin n → ℂ) := fun y i ↦ (y i : ℂ)
  have htoC_mulVec (y : Fin n → ℝ) : AC *ᵥ toC y = toC (A *ᵥ y) := by
    ext i
    simp [AC, toC, Matrix.mulVec, dotProduct]
  let Lz : (Fin n → ℂ) → (Fin n → ℂ) := fun w ↦ (AC - z • 1) *ᵥ w
  let Lsz : (Fin n → ℂ) → (Fin n → ℂ) := fun w ↦ (AC - star z • 1) *ᵥ w
  have hLz_comm (w : Fin n → ℂ) : Lz (Lsz w) = Lsz (Lz w) := by
    dsimp [Lz, Lsz]
    simp only [Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.smul_mulVec, Matrix.mulVec_smul,
      Matrix.one_mulVec, smul_sub, smul_smul]
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have htoC_G (y : Fin n → ℝ) : toC (G *ᵥ y) = Lz (Lsz (toC y)) := by
    have hGy : G *ᵥ y = A *ᵥ (A *ᵥ y) - (2 * z.re) • (A *ᵥ y) + (z.re ^ 2 + z.im ^ 2) • y := by
      dsimp [G]
      rw [sq, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      simp only [Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.smul_mulVec, Matrix.mulVec_smul,
        Matrix.one_mulVec, smul_sub, smul_smul]
      ext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    dsimp [Lz, Lsz]
    simp only [Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.smul_mulVec, Matrix.mulVec_smul,
      Matrix.one_mulVec, smul_sub, smul_smul, htoC_mulVec, hGy]
    ext i
    apply Complex.ext
    · simp only [toC, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.sub_re,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
      ring
    · simp only [toC, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.sub_im,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
      ring
  let w : Fin n → ℂ := Lsz (Lsz (toC x))
  have hw_sq : ((AC - z • 1) ^ 2) *ᵥ w = 0 := by
    rw [sq, ← Matrix.mulVec_mulVec]
    change Lz (Lz (Lsz (Lsz (toC x)))) = 0
    rw [hLz_comm (Lsz (toC x)), ← htoC_G, ← htoC_G, hx]
    rfl
  have hw_one : (AC - z • 1) *ᵥ w = 0 := by
    by_contra hne
    exact hsemi.not_isDefectiveEigenvalue
      ((Matrix.isDefectiveEigenvalue_iff_exists_mulVec_sq_eq_zero AC z).mpr ⟨w, hne, hw_sq⟩)
  have hLsz_Gx : Lsz (toC (G *ᵥ x)) = 0 := by
    rw [htoC_G, ← hLz_comm (Lsz (toC x))]
    exact hw_one
  dsimp [Lsz] at hLsz_Gx
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, htoC_mulVec] at hLsz_Gx
  ext i
  have him_i := congrArg Complex.im (congrFun hLsz_Gx i)
  simp only [toC, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, Complex.sub_im,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
    Complex.conj_im, Complex.zero_im, mul_zero, zero_sub, neg_mul] at him_i
  have hmul0 : z.im * (G *ᵥ x) i = 0 := by linarith
  exact (mul_eq_zero.mp hmul0).resolve_left him

private lemma exists_invt_isCompl_of_isSemisimpleEigenvalue
    {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {z : ℂ}
    (him : z.im ≠ 0) (hsemi : (A.map (algebraMap ℝ ℂ)).IsSemisimpleEigenvalue z)
    {u v : Fin n → ℝ} (hlin : LinearIndependent ℝ ![u, v])
    (hAu : A *ᵥ u = z.re • u - z.im • v) (hAv : A *ᵥ v = z.im • u + z.re • v) :
    ∃ W : Submodule ℝ (Fin n → ℝ),
      IsCompl (Submodule.span ℝ (Set.range ![u, v])) W ∧
      (∀ x ∈ W, A *ᵥ x ∈ W) := by
  let α : ℝ := z.re
  let β : ℝ := z.im
  let G : Matrix (Fin n) (Fin n) ℝ := (A - α • 1) ^ 2 + (β ^ 2) • 1
  have hker_eq : LinearMap.ker (G.mulVecLin ^ 2) = LinearMap.ker G.mulVecLin :=
    ker_sq_quadratic_eq_ker_of_isSemisimpleEigenvalue him hsemi
  have hrange_eq : LinearMap.range (G.mulVecLin ^ 2) = LinearMap.range G.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [sq]
      exact LinearMap.range_comp_le_range G.mulVecLin G.mulVecLin
    · have h1 := LinearMap.finrank_range_add_finrank_ker (G.mulVecLin ^ 2)
      have h2 := LinearMap.finrank_range_add_finrank_ker G.mulVecLin
      rw [hker_eq] at h1
      omega
  have hcompl0 : IsCompl (LinearMap.ker G.mulVecLin) (LinearMap.range G.mulVecLin) := by
    simpa only [pow_one] using
      LinearMap.isCompl_ker_pow_range_pow_of_stable (n := 1)
        (by simpa only [pow_one] using hker_eq)
        (by simpa only [pow_one] using hrange_eq)
  let W₀ : Submodule ℝ (Fin n → ℝ) := LinearMap.ker G.mulVecLin
  let R₀ : Submodule ℝ (Fin n → ℝ) := LinearMap.range G.mulVecLin
  have hAG_comm (x : Fin n → ℝ) : A *ᵥ (G *ᵥ x) = G *ᵥ (A *ᵥ x) := by
    dsimp [G]
    rw [sq, Matrix.add_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec_add, Matrix.sub_mulVec, Matrix.mulVec_sub,
      Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.one_mulVec]
  have hR₀_invt (x : Fin n → ℝ) (hx : x ∈ R₀) : A *ᵥ x ∈ R₀ := by
    rcases hx with ⟨y, rfl⟩
    refine ⟨A *ᵥ y, ?_⟩
    change G *ᵥ (A *ᵥ y) = A *ᵥ (G *ᵥ y)
    exact (hAG_comm y).symm
  let J : Matrix (Fin n) (Fin n) ℝ := β⁻¹ • (A - α • 1)
  have hJu : J *ᵥ u = -v := by
    dsimp [J, α, β]
    rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hAu]
    ext i
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul]
    have hβ : z.im ≠ 0 := him
    field_simp
    ring
  have hJv : J *ᵥ v = u := by
    dsimp [J, α, β]
    rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hAv]
    ext i
    simp only [add_sub_cancel_right, Pi.smul_apply, smul_eq_mul]
    have hβ : z.im ≠ 0 := him
    field_simp
  have hAJ (x : Fin n → ℝ) : A *ᵥ x = α • x + β • (J *ᵥ x) := by
    dsimp [J]
    rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      smul_smul, mul_inv_cancel₀ him, one_smul, add_sub_cancel]
  have hG_of_J (x : Fin n → ℝ) : G *ᵥ x = (β ^ 2) • (J *ᵥ (J *ᵥ x) + x) := by
    dsimp [G, J]
    rw [sq, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_add, smul_smul, smul_smul]
    have hβ2 : β ^ 2 * β⁻¹ * β⁻¹ = 1 := by
      have hβ : β ≠ 0 := him
      field_simp
    rw [hβ2, one_smul]
  have hJ2_of_mem_W₀ {w : Fin n → ℝ} (hw : w ∈ W₀) : J *ᵥ (J *ᵥ w) = -w := by
    have hGw : G *ᵥ w = 0 := hw
    rw [hG_of_J] at hGw
    have hadd : J *ᵥ (J *ᵥ w) + w = 0 :=
      (smul_eq_zero.mp hGw).resolve_left (pow_ne_zero 2 him)
    exact eq_neg_of_add_eq_zero_left hadd
  have hu_W₀ : u ∈ W₀ := by
    change G *ᵥ u = 0
    rw [hG_of_J, hJu, Matrix.mulVec_neg, hJv, neg_add_cancel, smul_zero]
  have hv_W₀ : v ∈ W₀ := by
    change G *ᵥ v = 0
    rw [hG_of_J, hJv, hJu, neg_add_cancel, smul_zero]
  have hJG_comm (w : Fin n → ℝ) (hw : w ∈ W₀) : J *ᵥ w ∈ W₀ := by
    change G *ᵥ (J *ᵥ w) = 0
    dsimp [J]
    rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_smul, Matrix.mulVec_sub, ← hAG_comm, Matrix.mulVec_smul]
    have hGw : G *ᵥ w = 0 := hw
    simp [hGw]
  let B_J : (Fin n → ℝ) → (Fin n → ℝ) → ℝ :=
    fun x y ↦ x ⬝ᵥ y + (J *ᵥ x) ⬝ᵥ (J *ᵥ y)
  have hBJ_add_right (x y₁ y₂ : Fin n → ℝ) :
      B_J x (y₁ + y₂) = B_J x y₁ + B_J x y₂ := by
    dsimp [B_J]
    rw [Matrix.mulVec_add, dotProduct_add, dotProduct_add]
    ring
  have hBJ_smul_right (x : Fin n → ℝ) (c : ℝ) (y : Fin n → ℝ) :
      B_J x (c • y) = c * B_J x y := by
    dsimp [B_J]
    rw [Matrix.mulVec_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hBJ_uv : B_J u v = 0 := by
    dsimp [B_J]
    rw [hJu, hJv, neg_dotProduct, dotProduct_comm v u, add_neg_cancel]
  have hBJ_vu : B_J v u = 0 := by
    dsimp [B_J]
    rw [hJv, hJu, dotProduct_neg, dotProduct_comm u v, add_neg_cancel]
  let γ : ℝ := B_J u u
  have hBJ_vv : B_J v v = γ := by
    dsimp [γ, B_J]
    rw [hJu, hJv, neg_dotProduct, dotProduct_neg, neg_neg, add_comm]
  have hγ_pos : 0 < γ := by
    have hu_ne : u ≠ 0 := by
      intro h0
      have hlin0 := hlin.ne_zero (0 : Fin 2)
      simp [h0] at hlin0
    obtain ⟨i, hi⟩ : ∃ i : Fin n, u i ≠ 0 := Function.ne_iff.mp hu_ne
    have hle1 : 0 < u i * u i := mul_self_pos.mpr hi
    have hle2 : u i * u i ≤ u ⬝ᵥ u := by
      dsimp [dotProduct]
      exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (u j)) (Finset.mem_univ i)
    have hle3 : 0 ≤ (J *ᵥ u) ⬝ᵥ (J *ᵥ u) := by
      dsimp [dotProduct]
      exact Finset.sum_nonneg fun j _ ↦ mul_self_nonneg ((J *ᵥ u) j)
    dsimp [γ, B_J]
    linarith
  let U' : Submodule ℝ (Fin n → ℝ) :=
    { carrier := {w | w ∈ W₀ ∧ B_J u w = 0 ∧ B_J v w = 0}
      add_mem' := by
        rintro w₁ w₂ ⟨hw₁, hu₁, hv₁⟩ ⟨hw₂, hu₂, hv₂⟩
        refine ⟨W₀.add_mem hw₁ hw₂, ?_, ?_⟩
        · rw [hBJ_add_right, hu₁, hu₂, add_zero]
        · rw [hBJ_add_right, hv₁, hv₂, add_zero]
      zero_mem' := by
        refine ⟨W₀.zero_mem, ?_, ?_⟩ <;> simp [B_J]
      smul_mem' := by
        rintro c w ⟨hw, hu, hv⟩
        refine ⟨W₀.smul_mem c hw, ?_, ?_⟩
        · rw [hBJ_smul_right, hu, mul_zero]
        · rw [hBJ_smul_right, hv, mul_zero] }
  have hU'_le_W₀ : U' ≤ W₀ := fun _ hw ↦ hw.1
  have hU'_J_invt {w : Fin n → ℝ} (hw : w ∈ U') : J *ᵥ w ∈ U' := by
    rcases hw with ⟨hw₀, huw, hvw⟩
    have hJ2w : J *ᵥ (J *ᵥ w) = -w := hJ2_of_mem_W₀ hw₀
    refine ⟨hJG_comm w hw₀, ?_, ?_⟩
    · dsimp [B_J] at hvw ⊢
      rw [hJu, hJ2w, neg_dotProduct, dotProduct_neg, neg_neg]
      rw [hJv] at hvw
      linarith
    · dsimp [B_J] at huw ⊢
      rw [hJv, hJ2w, dotProduct_neg]
      rw [hJu, neg_dotProduct] at huw
      linarith
  have hU'_A_invt {w : Fin n → ℝ} (hw : w ∈ U') : A *ᵥ w ∈ U' := by
    rw [hAJ w]
    exact U'.add_mem (U'.smul_mem α hw) (U'.smul_mem β (hU'_J_invt hw))
  let U : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ (Set.range ![u, v])
  have hu_U : u ∈ U := Submodule.subset_span ⟨0, rfl⟩
  have hv_U : v ∈ U := Submodule.subset_span ⟨1, rfl⟩
  have hU_le_W₀ : U ≤ W₀ := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hu_W₀
    · exact hv_W₀
  have hUU'_sup : U ⊔ U' = W₀ := by
    refine le_antisymm (sup_le hU_le_W₀ hU'_le_W₀) ?_
    intro w hw₀
    let cu : ℝ := γ⁻¹ * B_J u w
    let cv : ℝ := γ⁻¹ * B_J v w
    let p : Fin n → ℝ := cu • u + cv • v
    have hp_U : p ∈ U := U.add_mem (U.smul_mem cu hu_U) (U.smul_mem cv hv_U)
    have hwp_U' : w - p ∈ U' := by
      refine ⟨W₀.sub_mem hw₀ (hU_le_W₀ hp_U), ?_, ?_⟩
      · have h1 : w - p = w + ((-cu) • u + (-cv) • v) := by
          ext i; simp [p, sub_eq_add_neg]; ring
        rw [h1, hBJ_add_right, hBJ_add_right, hBJ_smul_right, hBJ_smul_right, hBJ_uv]
        dsimp [cu, γ]
        have hγ_ne : B_J u u ≠ 0 := hγ_pos.ne'
        field_simp
        ring
      · have h1 : w - p = w + ((-cu) • u + (-cv) • v) := by
          ext i; simp [p, sub_eq_add_neg]; ring
        rw [h1, hBJ_add_right, hBJ_add_right, hBJ_smul_right, hBJ_smul_right, hBJ_vu, hBJ_vv]
        dsimp [cv]
        have hγ_ne : γ ≠ 0 := hγ_pos.ne'
        field_simp
        ring
    have hw_eq : w = p + (w - p) := (add_sub_cancel p w).symm
    rw [hw_eq]
    exact Submodule.add_mem_sup hp_U hwp_U'
  have hUU'_disj : Disjoint U U' := by
    rw [Submodule.disjoint_def]
    intro x hxU hxU'
    change x ∈ Submodule.span ℝ (Set.range ![u, v]) at hxU
    have hrange : Set.range ![u, v] = {u, v} := by
      ext y
      simp [or_comm]
    rw [hrange, Submodule.mem_span_pair] at hxU
    rcases hxU with ⟨c₀, c₁, rfl⟩
    rcases hxU' with ⟨_, hu_orth, hv_orth⟩
    rw [hBJ_add_right, hBJ_smul_right, hBJ_smul_right, hBJ_uv, mul_zero, add_zero] at hu_orth
    rw [hBJ_add_right, hBJ_smul_right, hBJ_smul_right, hBJ_vu, hBJ_vv, mul_zero,
      zero_add] at hv_orth
    have hc₀ : c₀ = 0 := (mul_eq_zero.mp hu_orth).resolve_right hγ_pos.ne'
    have hc₁ : c₁ = 0 := (mul_eq_zero.mp hv_orth).resolve_right hγ_pos.ne'
    simp [hc₀, hc₁]
  let W : Submodule ℝ (Fin n → ℝ) := U' ⊔ R₀
  refine ⟨W, ⟨?_, ?_⟩, ?_⟩
  · rw [Submodule.disjoint_def]
    intro x hxU hxW
    rcases Submodule.mem_sup.mp hxW with ⟨u', hu', r, hr, hsum⟩
    have hr_W₀ : r ∈ W₀ := by
      have h1 : r = x - u' := eq_sub_of_add_eq' hsum
      rw [h1]
      exact W₀.sub_mem (hU_le_W₀ hxU) (hU'_le_W₀ hu')
    have hr0 : r = 0 := Submodule.disjoint_def.mp hcompl0.disjoint r hr_W₀ hr
    rw [hr0, add_zero] at hsum
    subst hsum
    exact Submodule.disjoint_def.mp hUU'_disj u' hxU hu'
  · rw [codisjoint_iff]
    change U ⊔ (U' ⊔ R₀) = ⊤
    rw [← sup_assoc, hUU'_sup, codisjoint_iff.mp hcompl0.codisjoint]
  · intro x hxW
    rcases Submodule.mem_sup.mp hxW with ⟨u', hu', r, hr, rfl⟩
    rw [Matrix.mulVec_add]
    exact Submodule.add_mem_sup (hU'_A_invt hu') (hR₀_invt r hr)

private lemma isSemisimpleEigenvalue_of_isSimilar_fromBlocks_zero
    {n k m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {B₁ : Matrix (Fin k) (Fin k) ℝ}
    {A' : Matrix (Fin m) (Fin m) ℝ} (e : Fin k ⊕ Fin m ≃ Fin n)
    (hsim : A.IsSimilar ((Matrix.fromBlocks B₁ 0 0 A').reindex e e))
    {w : ℂ} (hsemi : (A.map (algebraMap ℝ ℂ)).IsSemisimpleEigenvalue w)
    (hw : aeval w A'.charpoly = 0) :
    (A'.map (algebraMap ℝ ℂ)).IsSemisimpleEigenvalue w := by
  let A'C : Matrix (Fin m) (Fin m) ℂ := A'.map (algebraMap ℝ ℂ)
  have heval' : A'C.charpoly.eval w = 0 := by
    rw [Matrix.charpoly_map, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hw
  rw [Matrix.eval_charpoly] at heval'
  obtain ⟨v₀, hv₀_ne, hv₀_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr heval'
  rw [Matrix.sub_mulVec, sub_eq_zero] at hv₀_eq
  have hv₀_eig : A'C.toLin' v₀ = w • v₀ := by
    change A'C *ᵥ v₀ = w • v₀
    rw [← hv₀_eq]
    ext i
    simp [Matrix.mulVec_diagonal]
  have hhas : Module.End.HasEigenvalue A'C.toLin' w :=
    Module.End.hasEigenvalue_iff.mpr fun hbot ↦
      hv₀_ne ((Submodule.eq_bot_iff _).mp hbot v₀ (Module.End.mem_eigenspace_iff.mpr hv₀_eig))
  rcases hhas.isDefectiveEigenvalue_or_isSemisimpleEigenvalue with hdef' | hsemi'
  · exfalso
    have hdef_mat : A'C.IsDefectiveEigenvalue w :=
      (Matrix.isDefectiveEigenvalue_iff A'C w).mpr hdef'
    obtain ⟨h₂, hne₂, hsq₂⟩ :=
      (Matrix.isDefectiveEigenvalue_iff_exists_mulVec_sq_eq_zero A'C w).mp hdef_mat
    let M : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℝ := Matrix.fromBlocks B₁ 0 0 A'
    let MC : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℂ := M.map (algebraMap ℝ ℂ)
    have hMC_sub (x : Fin m → ℂ) :
        (MC - w • 1) *ᵥ (Sum.elim (0 : Fin k → ℂ) x) =
          Sum.elim (0 : Fin k → ℂ) ((A'C - w • 1) *ᵥ x) := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      ext (i | j)
      · simp [MC, M, Matrix.mulVec, dotProduct]
      · simp [MC, M, A'C, Matrix.mulVec, dotProduct]
    let hM : Fin n → ℂ := fun i ↦ Sum.elim (0 : Fin k → ℂ) h₂ (e.symm i)
    let MRe : Matrix (Fin n) (Fin n) ℂ := (M.reindex e e).map (algebraMap ℝ ℂ)
    have hMRe_sub (x : Fin m → ℂ) :
        (MRe - w • 1) *ᵥ (fun i ↦ Sum.elim (0 : Fin k → ℂ) x (e.symm i)) =
          fun i ↦ Sum.elim (0 : Fin k → ℂ) ((A'C - w • 1) *ᵥ x) (e.symm i) := by
      have h1 := congrArg (fun u : Fin k ⊕ Fin m → ℂ ↦ fun i : Fin n ↦ u (e.symm i)) (hMC_sub x)
      rw [← h1, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      ext i
      have hmul_i :
          (MRe *ᵥ (fun l ↦ Sum.elim (0 : Fin k → ℂ) x (e.symm l))) i =
            (MC *ᵥ Sum.elim (0 : Fin k → ℂ) x) (e.symm i) :=
        Equiv.sum_comp e.symm (fun j ↦ (algebraMap ℝ ℂ) (M (e.symm i) j) *
          Sum.elim (0 : Fin k → ℂ) x j)
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Pi.sub_apply, Pi.smul_apply, hmul_i]
    have hMRe_ne : (MRe - w • 1) *ᵥ hM ≠ 0 := by
      dsimp [hM]
      rw [hMRe_sub h₂]
      intro h0
      apply hne₂
      ext j
      have hj := congrFun h0 (e (Sum.inr j))
      simpa using hj
    have hsq₂' : (A'C - w • 1) *ᵥ ((A'C - w • 1) *ᵥ h₂) = 0 := by
      simpa only [sq, Matrix.mulVec_mulVec] using hsq₂
    have hMRe_sq : ((MRe - w • 1) ^ 2) *ᵥ hM = 0 := by
      rw [sq, ← Matrix.mulVec_mulVec]
      dsimp [hM]
      rw [hMRe_sub h₂, hMRe_sub ((A'C - w • 1) *ᵥ h₂), hsq₂']
      ext i
      cases e.symm i <;> rfl
    have hdef_MRe : MRe.IsDefectiveEigenvalue w :=
      (Matrix.isDefectiveEigenvalue_iff_exists_mulVec_sq_eq_zero MRe w).mpr
        ⟨hM, hMRe_ne, hMRe_sq⟩
    have hsimC : (A.map (algebraMap ℝ ℂ)).IsSimilar MRe :=
      isComplexSimilar_iff.mp (isComplexSimilar_of_isSimilar hsim)
    rcases hsimC.symm with ⟨P, hP⟩
    have hP_inv : (P : Matrix (Fin n) (Fin n) ℂ)⁻¹ = P.inv :=
      Matrix.inv_eq_right_inv P.val_inv
    rw [← hP_inv] at hP
    have hdef_AC : (A.map (algebraMap ℝ ℂ)).IsDefectiveEigenvalue w := by
      rw [← hP, Matrix.isDefectiveEigenvalue_conj_units]
      exact hdef_MRe
    exact hsemi.not_isDefectiveEigenvalue hdef_AC
  · exact (Matrix.isSemisimpleEigenvalue_iff A'C w).mpr hsemi'

private lemma isRealSimilarToRowDiagDominant_of_nonstrict_eigenvalues :
    ∀ (n : ℕ) {A : Matrix (Fin n) (Fin n) ℝ}, IsUnit A →
      (∀ z : ℂ, aeval z A.charpoly = 0 → z.im ≠ 0 → |z.im| ≤ |z.re|) →
      (∀ z : ℂ, aeval z A.charpoly = 0 → z.im ≠ 0 → |z.re| = |z.im| →
        (A.map (algebraMap ℝ ℂ)).IsSemisimpleEigenvalue z) →
      IsRealSimilarToRowDiagDominant A := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A hA heig hsemi
    by_cases hbdry : ∃ z : ℂ, aeval z A.charpoly = 0 ∧ z.im ≠ 0 ∧ |z.re| = |z.im|
    · rcases hbdry with ⟨z, hz, him, heq_abs⟩
      have hsemi_z : (A.map (algebraMap ℝ ℂ)).IsSemisimpleEigenvalue z :=
        hsemi z hz him heq_abs
      obtain ⟨u, v, hlin, h2le, hAu, hAv, hB₁_act⟩ :=
        exists_real_modal_pair_of_im_ne_zero hz him
      obtain ⟨W, hcompl, hW_invt⟩ :=
        exists_invt_isCompl_of_isSemisimpleEigenvalue him hsemi_z hlin hAu hAv
      let B₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.realModalBlock z.re z.im
      have hB₁_dom : B₁.IsRowDiagDominant := by
        rw [isRowDiagDominant_realModalBlock_iff]
        exact heq_abs.symm.le
      obtain ⟨C, A', hsim_blk, hC0⟩ :=
        exists_isSimilar_fromBlocks_of_isCompl h2le A ![u, v] hlin B₁ hB₁_act W hcompl
      have hC_eq : C = 0 := hC0 hW_invt
      subst hC_eq
      let e : Fin 2 ⊕ Fin (n - 2) ≃ Fin n :=
        finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h2le))
      obtain ⟨hA', hchar'⟩ :=
        isUnit_and_aeval_charpoly_of_isSimilar_fromBlocks e hsim_blk hA
      have heig' : ∀ w : ℂ, aeval w A'.charpoly = 0 → w.im ≠ 0 → |w.im| ≤ |w.re| :=
        fun w hw ↦ heig w (hchar' w hw)
      have hsemi' : ∀ w : ℂ, aeval w A'.charpoly = 0 → w.im ≠ 0 → |w.re| = |w.im| →
          (A'.map (algebraMap ℝ ℂ)).IsSemisimpleEigenvalue w :=
        fun w hw him_w heq_w ↦
          isSemisimpleEigenvalue_of_isSimilar_fromBlocks_zero e hsim_blk
            (hsemi w (hchar' w hw) him_w heq_w) hw
      have hn_pos : 0 < n := by omega
      have hIH := ih (n - 2) (Nat.sub_lt hn_pos (by decide)) hA' heig' hsemi'
      rw [isRealSimilarToRowDiagDominant_iff] at hIH ⊢
      rcases hIH with ⟨B', hsim', hB'⟩
      obtain ⟨B, hsimB, hrowB⟩ :=
        exists_isSimilar_rowDiagDominant_fromBlocks_zero e hB₁_dom hsim' hB'
      exact ⟨B, hsim_blk.trans hsimB, hrowB⟩
    · push Not at hbdry
      have hstrict : ∀ z : ℂ, aeval z A.charpoly = 0 → z.im ≠ 0 → |z.im| < |z.re| := by
        intro z hz him
        exact lt_of_le_of_ne (heig z hz him) (Ne.symm (hbdry z hz him))
      have hrow_strict :=
        isRealSimilarToStrictlyRowDiagDominant_of_strict_eigenvalues n hA hstrict
      rw [isRealSimilarToStrictlyRowDiagDominant_iff] at hrow_strict
      rcases hrow_strict with ⟨B, hsimB, hB⟩
      exact isRealSimilarToRowDiagDominant_iff.mpr ⟨B, hsimB, hB.isRowDiagDominant⟩

/-- **Theorem 2, Bullet 3 (`Hurwitz.tex:329`)**: If `A` is a real non-singular `n × n` matrix such
that every non-real complex eigenvalue `z` of `A` satisfies `|z.im| ≤ |z.re|` and every non-real
complex eigenvalue `z` with `|z.re| = |z.im|` is semisimple (its geometric multiplicity equals its
algebraic multiplicity), then `A` is real similar to a (non-strict) row-diagonal dominant real
matrix, a column-diagonal dominant real matrix, and a diagonal dominant real matrix. -/
theorem thm_general_complex_nonstrict
    {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    (heig : ∀ z : ℂ, aeval z A.charpoly = 0 → z.im ≠ 0 → |z.im| ≤ |z.re|)
    (hsemi : ∀ z : ℂ, aeval z A.charpoly = 0 → z.im ≠ 0 → |z.re| = |z.im| →
      (A.map (algebraMap ℝ ℂ)).IsSemisimpleEigenvalue z) :
    IsRealSimilarToRowDiagDominant A ∧
      IsRealSimilarToColDiagDominant A ∧
      IsRealSimilarToDiagDominant A := by
  have hrow : IsRealSimilarToRowDiagDominant A :=
    isRealSimilarToRowDiagDominant_of_nonstrict_eigenvalues n hA heig hsemi
  have hAT_unit : IsUnit Aᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det A).mp hA
  have heigT : ∀ z : ℂ, aeval z Aᵀ.charpoly = 0 → z.im ≠ 0 → |z.im| ≤ |z.re| := by
    simpa only [Matrix.charpoly_transpose] using heig
  have hsemiT : ∀ z : ℂ, aeval z Aᵀ.charpoly = 0 → z.im ≠ 0 → |z.re| = |z.im| →
      (Aᵀ.map (algebraMap ℝ ℂ)).IsSemisimpleEigenvalue z := by
    intro z hz him heq
    rw [Matrix.charpoly_transpose] at hz
    have hmapT : Aᵀ.map (algebraMap ℝ ℂ) = (A.map (algebraMap ℝ ℂ))ᵀ :=
      Matrix.transpose_map
    rw [hmapT, Matrix.isSemisimpleEigenvalue_transpose_iff]
    exact hsemi z hz him heq
  have hrowT : IsRealSimilarToRowDiagDominant Aᵀ :=
    isRealSimilarToRowDiagDominant_of_nonstrict_eigenvalues n hAT_unit heigT hsemiT
  have hcol : IsRealSimilarToColDiagDominant A := by
    rw [isRealSimilarToRowDiagDominant_iff] at hrowT
    rcases hrowT with ⟨B, hsimB, hB⟩
    rw [isRealSimilarToColDiagDominant_iff]
    refine ⟨Bᵀ, ?_, Matrix.isColDiagDominant_iff_transpose.mpr hB⟩
    simpa only [Matrix.transpose_transpose] using isSimilar_transpose hsimB
  exact ⟨hrow, hcol, (isRealSimilarToDiagDominant_iff_or A).mpr (Or.inl hrow)⟩

end TheoremTwoNonstrict

/-! ### 6. Theorem 2, Bullet 4: Sharp $2 \times 2$ Impossibility and $3 \times 3$ Counterexample -/

section TheoremTwoBulletFour

private lemma not_isRowDiagDominant_fin_two_of_lt_im
    {M : Matrix (Fin 2) (Fin 2) ℝ} {z : ℂ}
    (hz : aeval z M.charpoly = 0) (hlt : |z.re| < |z.im|) :
    ¬ M.IsRowDiagDominant := by
  intro hM
  rw [Matrix.charpoly_fin_two] at hz
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C,
    Complex.coe_algebraMap] at hz
  have him_ne : z.im ≠ 0 := by
    have := abs_nonneg z.re
    intro h0
    simp [h0] at hlt
    linarith
  have hz_im : (2 * z.re - M.trace) * z.im = 0 := by
    have h := congrArg Complex.im hz
    simp only [sq, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.zero_im, add_zero] at h
    linarith
  have hz_re : z.re * z.re - z.im * z.im - M.trace * z.re + M.det = 0 := by
    have h := congrArg Complex.re hz
    simp only [sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.zero_re] at h
    linarith
  have htr : M.trace = 2 * z.re := by
    have h2 : 2 * z.re - M.trace = 0 := (mul_eq_zero.mp hz_im).resolve_right him_ne
    linarith
  have hdet : M.det = z.re * z.re + z.im * z.im := by
    linear_combination hz_re + z.re * htr
  rw [Matrix.trace_fin_two] at htr
  rw [Matrix.det_fin_two] at hdet
  have hrow0 : |M 0 1| ≤ |M 0 0| := by
    simpa [Matrix.offDiagRowSum_def, Fin.univ_succ] using
      (Matrix.isRowDiagDominant_iff.mp hM) 0
  have hrow1 : |M 1 0| ≤ |M 1 1| := by
    simpa [Matrix.offDiagRowSum_def, Fin.univ_succ] using
      (Matrix.isRowDiagDominant_iff.mp hM) 1
  have hmul_abs : |M 0 1| * |M 1 0| ≤ |M 0 0| * |M 1 1| :=
    mul_le_mul hrow0 hrow1 (abs_nonneg _) (abs_nonneg _)
  have hle_prod : -(M 0 1 * M 1 0) ≤ |M 0 1| * |M 1 0| := by
    rw [← abs_mul]
    exact neg_le_abs (M 0 1 * M 1 0)
  have hsq0 : |M 0 0| * |M 0 0| = M 0 0 * M 0 0 := by simp [← sq]
  have hsq1 : |M 1 1| * |M 1 1| = M 1 1 * M 1 1 := by simp [← sq]
  have hamgm : 2 * (|M 0 0| * |M 1 1|) ≤ M 0 0 * M 0 0 + M 1 1 * M 1 1 := by
    have := mul_self_nonneg (|M 0 0| - |M 1 1|)
    linarith
  have htr_sq : (M 0 0 + M 1 1) * (M 0 0 + M 1 1) = 4 * (z.re * z.re) := by
    linear_combination (M 0 0 + M 1 1 + 2 * z.re) * htr
  have hlt_sq : z.re * z.re < z.im * z.im := by
    have h1 : |z.re| * |z.re| < |z.im| * |z.im| :=
      mul_self_lt_mul_self (abs_nonneg z.re) hlt
    have h2 : |z.re| * |z.re| = z.re * z.re := by simp [← sq]
    have h3 : |z.im| * |z.im| = z.im * z.im := by simp [← sq]
    linarith
  linarith

/-- **Theorem 2, Bullet 4 ($2 \times 2$ impossibility, `Hurwitz.tex:330, 358`)**: If a real
$2 \times 2$ matrix `A` has a complex eigenvalue `z` with `|z.re| < |z.im|`, then `A` is not real
similar to any (row or column) diagonal dominant real matrix. -/
theorem thm_general_impossible_fin_two
    {A : Matrix (Fin 2) (Fin 2) ℝ} {z : ℂ}
    (hz : aeval z A.charpoly = 0) (hlt : |z.re| < |z.im|) :
    ¬ IsRealSimilarToDiagDominant A := by
  rw [isRealSimilarToDiagDominant_iff]
  rintro ⟨B, hsim, hB⟩
  rw [isDiagDominant_iff] at hB
  have hzB : aeval z B.charpoly = 0 := by
    rw [← hsim.charpoly_eq]
    exact hz
  rcases hB with hrow | hcol
  · exact not_isRowDiagDominant_fin_two_of_lt_im hzB hlt hrow
  · have hzBT : aeval z Bᵀ.charpoly = 0 := by
      rw [Matrix.charpoly_transpose]
      exact hzB
    exact not_isRowDiagDominant_fin_two_of_lt_im hzBT hlt
      (Matrix.isColDiagDominant_iff_transpose.mp hcol)

/-- The $3 \times 3$ strictly row- and column-diagonal dominant real Hurwitz matrix
$$A_{\mathrm{ce}} = \begin{bmatrix} -5 & 4 & 0 \\ 0 & -5 & 4 \\ -4 & 0 & -5 \end{bmatrix}$$
whose complex eigenvalue pair $-3 \pm 2\sqrt{3}\,i$ satisfies $|-3| < |2\sqrt{3}|$, providing a
concrete $3 \times 3$ counterexample to the unrestricted statement of Theorem 2, Bullet 4 for
$n \ge 3$ (`Hurwitz.tex:330, 358`). -/
def counterexampleMatrixThree : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![-5, 4, 0], ![0, -5, 4], ![-4, 0, -5]]

/-- Definitional expansion of `counterexampleMatrixThree`. -/
theorem counterexampleMatrixThree_def :
    counterexampleMatrixThree = Matrix.of ![![-5, 4, 0], ![0, -5, 4], ![-4, 0, -5]] := by
  rfl

/-- Entrywise evaluation of `counterexampleMatrixThree`. -/
@[simp]
theorem counterexampleMatrixThree_apply (i j : Fin 3) :
    counterexampleMatrixThree i j = ![![-5, 4, 0], ![0, -5, 4], ![-4, 0, -5]] i j := by
  rfl

/-- **Counterexample to Theorem 2, Bullet 4 for $n = 3$ (`Hurwitz.tex:330, 358`)**:
`counterexampleMatrixThree` is a non-singular real Hurwitz matrix with determinant `-189`,
characteristic polynomial `(X + 9)((X + 3)² + 12)`, and complex eigenvalue
`z₀ = -3 + 2√3 i` satisfying `|z₀.re| < |z₀.im|`, yet `counterexampleMatrixThree` is already
strictly row- and column-diagonal dominant (and therefore real similar to a strictly diagonal
dominant real matrix and to a diagonal dominant real matrix). -/
theorem counterexample_thm_general_bullet4_fin_three :
    counterexampleMatrixThree.det = -189 ∧
      IsUnit counterexampleMatrixThree ∧
      counterexampleMatrixThree.charpoly = (X + C 9) * ((X + C 3) ^ 2 + C 12) ∧
      counterexampleMatrixThree.IsHurwitzStable ∧
      (let z₀ : ℂ := (-3 : ℂ) + ((2 * Real.sqrt 3 : ℝ) : ℂ) * Complex.I
       aeval z₀ counterexampleMatrixThree.charpoly = 0 ∧ z₀.im ≠ 0 ∧ |z₀.re| < |z₀.im|) ∧
      counterexampleMatrixThree.IsStrictlyRowDiagDominant ∧
      counterexampleMatrixThree.IsStrictlyColDiagDominant ∧
      IsRealSimilarToStrictlyDiagDominant counterexampleMatrixThree ∧
      IsRealSimilarToDiagDominant counterexampleMatrixThree := by
  have hdet : counterexampleMatrixThree.det = -189 := by
    rw [Matrix.det_fin_three]
    simp [counterexampleMatrixThree_apply]
    norm_num
  have hunit : IsUnit counterexampleMatrixThree := by
    rw [Matrix.isUnit_iff_isUnit_det, hdet]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hchar : counterexampleMatrixThree.charpoly = (X + C 9) * ((X + C 3) ^ 2 + C 12) := by
    rw [Matrix.charpoly, Matrix.det_fin_three]
    simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, counterexampleMatrixThree_apply,
      Fin.isValue, Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_neg, map_ofNat, map_zero,
      sub_neg_eq_add]
    ring
  have hhurwitz : counterexampleMatrixThree.IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_iff]
    intro z hz
    rw [hchar, map_mul, mul_eq_zero] at hz
    rcases hz with hz1 | hz2
    · have hre : z.re + 9 = 0 := by
        simpa using congrArg Complex.re hz1
      linarith
    · have him : (z.re + 3) * z.im + z.im * (z.re + 3) = 0 := by
        simpa [sq] using congrArg Complex.im hz2
      have hre : (z.re + 3) * (z.re + 3) - z.im * z.im + 12 = 0 := by
        simpa [sq] using congrArg Complex.re hz2
      have hprod : (z.re + 3) * z.im = 0 := by linarith
      rcases mul_eq_zero.mp hprod with hre3 | him0
      · linarith
      · exfalso
        rw [him0] at hre
        nlinarith [sq_nonneg (z.re + 3)]
  have hz₀_props :
      let z₀ : ℂ := (-3 : ℂ) + ((2 * Real.sqrt 3 : ℝ) : ℂ) * Complex.I
      aeval z₀ counterexampleMatrixThree.charpoly = 0 ∧ z₀.im ≠ 0 ∧ |z₀.re| < |z₀.im| := by
    dsimp only
    let z₀ : ℂ := (-3 : ℂ) + ((2 * Real.sqrt 3 : ℝ) : ℂ) * Complex.I
    have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hsqrt_sq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have hz₀_re : z₀.re = -3 := by simp [z₀]
    have hz₀_im : z₀.im = 2 * Real.sqrt 3 := by simp [z₀]
    refine ⟨?_, ?_, ?_⟩
    · rw [hchar, map_mul]
      suffices aeval z₀ ((X + C 3) ^ 2 + C 12 : ℝ[X]) = 0 by
        rw [this, mul_zero]
      have hz₀_add : z₀ + 3 = ((2 * Real.sqrt 3 : ℝ) : ℂ) * Complex.I := by simp [z₀]
      have hsq_C : (((2 * Real.sqrt 3 : ℝ) : ℂ) * Complex.I) ^ 2 = (-12 : ℂ) := by
        calc
          (((2 * Real.sqrt 3 : ℝ) : ℂ) * Complex.I) ^ 2
              = ((2 * Real.sqrt 3 : ℝ) : ℂ) ^ 2 * Complex.I ^ 2 := mul_pow _ _ 2
          _ = (((2 * Real.sqrt 3) * (2 * Real.sqrt 3) : ℝ) : ℂ) * (-1) := by
              rw [Complex.I_sq, sq, ← Complex.ofReal_mul]
          _ = ((12 : ℝ) : ℂ) * (-1) := by
              congr 2
              nlinarith [hsqrt_sq]
          _ = (-12 : ℂ) := by norm_num
      simp only [map_add, map_pow, aeval_X, map_ofNat, hz₀_add, hsq_C, neg_add_cancel]
    · rw [hz₀_im]
      linarith
    · rw [hz₀_re, hz₀_im, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3),
        abs_of_pos (by linarith : 0 < 2 * Real.sqrt 3)]
      nlinarith [hsqrt_sq, hsqrt_pos]
  have hrow : counterexampleMatrixThree.IsStrictlyRowDiagDominant := by
    rw [Matrix.isStrictlyRowDiagDominant_iff]
    intro i
    fin_cases i <;>
      · simp [Matrix.offDiagRowSum_def, Fin.univ_succ, counterexampleMatrixThree_apply]
        norm_num
  have hcol : counterexampleMatrixThree.IsStrictlyColDiagDominant := by
    rw [Matrix.isStrictlyColDiagDominant_iff]
    intro j
    fin_cases j <;>
      · simp [Matrix.offDiagColSum_def, Fin.univ_succ, counterexampleMatrixThree_apply]
        norm_num
  have hsim_strict : IsRealSimilarToStrictlyDiagDominant counterexampleMatrixThree :=
    isRealSimilarToStrictlyDiagDominant_iff.mpr
      ⟨counterexampleMatrixThree, Matrix.IsSimilar.refl _,
        isStrictlyDiagDominant_iff.mpr (Or.inl hrow)⟩
  exact ⟨hdet, hunit, hchar, hhurwitz, hz₀_props, hrow, hcol, hsim_strict,
    hsim_strict.isRealSimilarToDiagDominant⟩

/-- **Disproof of Theorem 2, Bullet 4 for general $n$ (`\label{thm:general}`, `Hurwitz.tex:330`)**:
there is no universal impossibility for $n \times n$ non-singular real matrices having a complex
eigenvalue with $|z.\mathrm{re}| < |z.\mathrm{im}|$; `counterexampleMatrixThree` refutes the claim
already for $n = 3$ (even among Hurwitz matrices). -/
theorem disproof_thm_general_bullet4 :
    ¬ (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
      IsUnit A →
      (∃ z : ℂ, aeval z A.charpoly = 0 ∧ z.im ≠ 0 ∧ |z.re| < |z.im|) →
      ¬ IsRealSimilarToDiagDominant A) := by
  intro hall
  obtain ⟨_, hunit, _, _, hz₀, _, _, _, hdd⟩ := counterexample_thm_general_bullet4_fin_three
  exact hall 3 counterexampleMatrixThree hunit ⟨_, hz₀⟩ hdd

end TheoremTwoBulletFour

end Papers.arxiv_2302_11678
