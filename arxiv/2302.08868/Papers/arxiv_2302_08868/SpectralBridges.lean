module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Stotsky, "Richardson Approach or
   Direct Methods? What to Apply in the Ill-Conditioned Least Squares Problem",
   arXiv:2302.08868, https://arxiv.org/abs/2302.08868. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.TridiagonalSpectrum
public import PaperLib.LinearAlgebra.Matrix.PerronSensitivity
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Canonical Matrix Norm, Eigenvalue, and Spectral-Radius Bridges

Shared bridge lemmas connecting canonical `Mathlib`, `TauCeti`, and `PaperLib` matrix norm and
spectral-radius APIs (`Matrix.linftyOpNorm`, `Matrix.IsHermitian.spectralRadius`,
`Matrix.IsSymm.minEigenvalue`, `Matrix.IsSymm.maxEigenvalue`, `Matrix.toEuclideanCLM`, scoped
`Matrix.Norms.L2Operator` / `Matrix.Norms.Frobenius`, and `spectralRadius ℝ` / `spectralRadius ℂ`),
Gershgorin row-sum eigenvalue bounds, and exact spectral-radius formulas for `1 - α • A`.
-/

public section

open scoped Matrix NNReal ENNReal InnerProductSpace

namespace Papers.arxiv_2302_08868

private lemma isHermitian_eigenvalues_congr_decEq {I : Type*} [Fintype I] {A : Matrix I I ℝ}
    (hH : A.IsHermitian) (d₁ d₂ : DecidableEq I) :
    @Matrix.IsHermitian.eigenvalues _ _ _ _ A d₁ hH =
      @Matrix.IsHermitian.eigenvalues _ _ _ _ A d₂ hH := by
  have hd : d₁ = d₂ := funext₂ fun _ _ ↦ Subsingleton.elim _ _
  subst hd
  rfl

/-- Compatibility between `Matrix.IsSymm.minEigenvalue` and `Matrix.IsHermitian.minEigenvalue`. -/
theorem isSymm_minEigenvalue_eq {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {A : Matrix I I ℝ} (hA : A.IsHermitian) :
    hA.isSymm.minEigenvalue = hA.minEigenvalue := by
  refine le_antisymm ?_ ?_
  · obtain ⟨i, hi⟩ := hA.isLeast_range_eigenvalues_minEigenvalue.1
    have hv_ne : (⇑(hA.eigenvectorBasis i) : I → ℝ) ≠ 0 := by
      intro h0
      have h1 := hA.eigenvectorBasis.norm_eq_one i
      have hz : hA.eigenvectorBasis i = 0 := WithLp.ofLp_injective 2 h0
      rw [hz, norm_zero] at h1
      exact zero_ne_one h1
    exact hi ▸ (hA.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul hv_ne
      (hA.mulVec_eigenvectorBasis i)).1
  · obtain ⟨v, hv1, heig⟩ := hA.isSymm.exists_unit_eigenvector_minEigenvalue
    let ve : EuclideanSpace ℝ I := WithLp.toLp 2 v
    have hve_norm : ‖ve‖ = 1 := by
      have hsq : ‖ve‖ ^ 2 = 1 ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        simpa [ve, dotProduct, sq] using hv1
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
    have hquad := hA.minEigenvalue_mul_norm_sq_le_re_inner ve
    have hinner : RCLike.re ⟪ve, A.toEuclideanLin ve⟫_ℝ = hA.isSymm.minEigenvalue := by
      rw [RCLike.re_to_real, EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
      change dotProduct v (A *ᵥ v) = hA.isSymm.minEigenvalue
      rw [heig, dotProduct_smul, smul_eq_mul, hv1, mul_one]
    rw [hve_norm, one_pow, mul_one, hinner] at hquad
    exact hquad

/-- Compatibility between `Matrix.IsSymm.maxEigenvalue` and `Matrix.IsHermitian.maxEigenvalue`. -/
theorem isSymm_maxEigenvalue_eq {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {A : Matrix I I ℝ} (hA : A.IsHermitian) :
    hA.isSymm.maxEigenvalue = hA.maxEigenvalue := by
  refine le_antisymm ?_ ?_
  · obtain ⟨v, hv1, heig⟩ := hA.isSymm.exists_unit_eigenvector_maxEigenvalue
    let ve : EuclideanSpace ℝ I := WithLp.toLp 2 v
    have hve_norm : ‖ve‖ = 1 := by
      have hsq : ‖ve‖ ^ 2 = 1 ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        simpa [ve, dotProduct, sq] using hv1
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
    have hquad := hA.re_inner_le_maxEigenvalue_mul_norm_sq ve
    have hinner : RCLike.re ⟪ve, A.toEuclideanLin ve⟫_ℝ = hA.isSymm.maxEigenvalue := by
      rw [RCLike.re_to_real, EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
      change dotProduct v (A *ᵥ v) = hA.isSymm.maxEigenvalue
      rw [heig, dotProduct_smul, smul_eq_mul, hv1, mul_one]
    rw [hve_norm, one_pow, mul_one, hinner] at hquad
    exact hquad
  · obtain ⟨i, hi⟩ := hA.isGreatest_range_eigenvalues_maxEigenvalue.1
    have hv_ne : (⇑(hA.eigenvectorBasis i) : I → ℝ) ≠ 0 := by
      intro h0
      have h1 := hA.eigenvectorBasis.norm_eq_one i
      have hz : hA.eigenvectorBasis i = 0 := WithLp.ofLp_injective 2 h0
      rw [hz, norm_zero] at h1
      exact zero_ne_one h1
    exact hi ▸ (hA.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul hv_ne
      (hA.mulVec_eigenvectorBasis i)).2

/-- Every row `ℓ₁` sum `∑ j, |A i j|` is bounded by `A.linftyOpNorm`. -/
theorem sum_abs_row_le_linftyOpNorm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (i : m) :
    (∑ j : n, |A i j|) ≤ A.linftyOpNorm := by
  have : Nonempty m := ⟨i⟩
  rw [Matrix.linftyOpNorm_eq_sup'_rowSum]
  exact Finset.le_sup' (fun r : m ↦ ∑ j : n, |A r j|) (Finset.mem_univ i)

/-- Every entry `|A i j|` is bounded by `A.linftyOpNorm`. -/
theorem abs_apply_le_linftyOpNorm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (i : m) (j : n) :
    |A i j| ≤ A.linftyOpNorm :=
  (Finset.single_le_sum (fun c _ ↦ abs_nonneg (A i c)) (Finset.mem_univ j)).trans
    (sum_abs_row_le_linftyOpNorm A i)

/-- The `ℓ∞` operator norm of the zero matrix is `0`. -/
@[simp, grind =]
theorem linftyOpNorm_zero {m n : Type*} [Fintype m] [Fintype n] :
    (0 : Matrix m n ℝ).linftyOpNorm = 0 := by
  rw [Matrix.linftyOpNorm_def]
  simp

/-- The `ℓ∞` operator norm of the identity matrix on a nonempty finite index set is `1`. -/
@[simp, grind =]
theorem linftyOpNorm_one {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] :
    (1 : Matrix I I ℝ).linftyOpNorm = 1 := by
  rw [Matrix.linftyOpNorm_eq_sup'_rowSum]
  have hrow : ∀ i : I, ∑ j : I, |(1 : Matrix I I ℝ) i j| = 1 := fun i ↦ by
    rw [← Finset.add_sum_erase Finset.univ (fun j : I ↦ |(1 : Matrix I I ℝ) i j|)
      (Finset.mem_univ i)]
    have hrest : (∑ j ∈ Finset.univ.erase i, |(1 : Matrix I I ℝ) i j|) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [Matrix.one_apply_ne (Finset.ne_of_mem_erase hj).symm, abs_zero]
    rw [Matrix.one_apply_eq, abs_one, hrest, add_zero]
  rw [Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ hrow i, Finset.sup'_const]

open scoped Matrix.Norms.Frobenius in
/-- The squared Frobenius norm of a real matrix equals the sum of squares of its entries. -/
theorem frobenius_norm_sq_eq_sum_sq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, A i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (A i j)).symm

open scoped Matrix.Norms.L2Operator in
/-- Operator norm of `M.toEuclideanLin.toContinuousLinearMap` agrees with `‖M‖`. -/
theorem norm_toEuclideanCLM_eq_l2_opNorm {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) :
    ‖M.toEuclideanLin.toContinuousLinearMap‖ = ‖M‖ := by
  have hclm : M.toEuclideanLin.toContinuousLinearMap = Matrix.toEuclideanCLM (𝕜 := ℝ) M :=
    ContinuousLinearMap.ext fun x ↦ by simp
  rw [hclm, Matrix.l2_opNorm_toEuclideanCLM]

private lemma symm_minEigenvalue_le_eigenvalue {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : A.IsSymm) (i : I) :
    hA.minEigenvalue ≤ (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i := by
  rw [Matrix.IsSymm.minEigenvalue_def,
    isHermitian_eigenvalues_congr_decEq _ (Classical.decEq I) ‹DecidableEq I›]
  exact csInf_le (Set.finite_range _).bddBelow ⟨i, rfl⟩

private lemma symm_eigenvalue_le_maxEigenvalue {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : A.IsSymm) (i : I) :
    (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i ≤ hA.maxEigenvalue := by
  rw [Matrix.IsSymm.maxEigenvalue_def,
    isHermitian_eigenvalues_congr_decEq _ (Classical.decEq I) ‹DecidableEq I›]
  exact le_csSup (Set.finite_range _).bddAbove ⟨i, rfl⟩

private lemma symm_exists_eq_minEigenvalue {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {A : Matrix I I ℝ} (hA : A.IsSymm) :
    ∃ i : I, (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i = hA.minEigenvalue := by
  rw [Matrix.IsSymm.minEigenvalue_def,
    isHermitian_eigenvalues_congr_decEq _ (Classical.decEq I) ‹DecidableEq I›]
  exact (Set.range_nonempty _).csInf_mem (Set.finite_range _)

private lemma symm_exists_eq_maxEigenvalue {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {A : Matrix I I ℝ} (hA : A.IsSymm) :
    ∃ i : I, (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i = hA.maxEigenvalue := by
  rw [Matrix.IsSymm.maxEigenvalue_def,
    isHermitian_eigenvalues_congr_decEq _ (Classical.decEq I) ‹DecidableEq I›]
  exact (Set.range_nonempty _).csSup_mem (Set.finite_range _)

/-- Expresses `(Matrix.isHermitian_iff_isSymm.mpr hA).spectralRadius` in terms of
`hA.minEigenvalue` and `hA.maxEigenvalue`. -/
theorem isSymm_spectralRadius_eq_max {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {A : Matrix I I ℝ} (hA : A.IsSymm) :
    (Matrix.isHermitian_iff_isSymm.mpr hA).spectralRadius =
      max |hA.minEigenvalue| |hA.maxEigenvalue| := by
  rw [Matrix.IsHermitian.spectralRadius_def, Matrix.IsSymm.minEigenvalue_def,
    Matrix.IsSymm.maxEigenvalue_def,
    (Matrix.isHermitian_iff_isSymm.mpr hA).minEigenvalue_eq_sInf_range,
    (Matrix.isHermitian_iff_isSymm.mpr hA).maxEigenvalue_eq_sSup_range,
    isHermitian_eigenvalues_congr_decEq _ (Classical.decEq I) ‹DecidableEq I›, max_comm]

/-- For a real symmetric matrix on a nonempty finite index type,
`‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖` equals `(Matrix.isHermitian_iff_isSymm.mpr hA).spectralRadius`.
-/
theorem IsSymm.toEuclideanCLM_norm_eq_spectralRadius {I : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] {A : Matrix I I ℝ} (hA : A.IsSymm) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ =
      (Matrix.isHermitian_iff_isSymm.mpr hA).spectralRadius := by
  open scoped Matrix.Norms.L2Operator in
  rw [Matrix.l2_opNorm_toEuclideanCLM A,
    (Matrix.isHermitian_iff_isSymm.mpr hA).spectralRadius_eq_l2_opNorm]

private lemma sup'_abs_eigenvalues_eq_spectralRadius {I : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] {A : Matrix I I ℝ} (hA : A.IsSymm) :
    (Finset.univ.sup' Finset.univ_nonempty fun i : I ↦
      |(Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i|) =
      (Matrix.isHermitian_iff_isSymm.mpr hA).spectralRadius := by
  let hH := Matrix.isHermitian_iff_isSymm.mpr hA
  rw [isSymm_spectralRadius_eq_max hA]
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ abs_le.mpr
    ⟨by linarith [symm_minEigenvalue_le_eigenvalue hA i, neg_abs_le hA.minEigenvalue,
        le_max_left |hA.minEigenvalue| |hA.maxEigenvalue|],
     by linarith [symm_eigenvalue_le_maxEigenvalue hA i, le_abs_self hA.maxEigenvalue,
        le_max_right |hA.minEigenvalue| |hA.maxEigenvalue|]⟩) ?_
  obtain ⟨i₁, hi₁⟩ := symm_exists_eq_minEigenvalue hA
  obtain ⟨i₂, hi₂⟩ := symm_exists_eq_maxEigenvalue hA
  exact max_le (hi₁ ▸ Finset.le_sup' (fun i : I ↦ |hH.eigenvalues i|) (Finset.mem_univ i₁))
    (hi₂ ▸ Finset.le_sup' (fun i : I ↦ |hH.eigenvalues i|) (Finset.mem_univ i₂))

/-- For a real symmetric matrix on a nonempty finite index type, `spectralRadius ℝ A` equals
`ENNReal.ofReal (Matrix.isHermitian_iff_isSymm.mpr hA).spectralRadius`. -/
theorem spectralRadius_real_of_isSymm {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {A : Matrix I I ℝ} (hA : A.IsSymm) :
    spectralRadius ℝ A =
      ENNReal.ofReal (Matrix.isHermitian_iff_isSymm.mpr hA).spectralRadius := by
  let hH := Matrix.isHermitian_iff_isSymm.mpr hA
  rw [spectralRadius_eq_of_unital, hH.spectrum_real_eq_range_eigenvalues]
  refine le_antisymm (iSup₂_le fun μ ⟨i, hi⟩ ↦ ?_) ?_
  · subst hi; rw [ENNReal.coe_nnreal_eq, coe_nnNorm, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal ((sup'_abs_eigenvalues_eq_spectralRadius hA) ▸
      Finset.le_sup' (fun j : I ↦ |hH.eigenvalues j|) (Finset.mem_univ i))
  · rw [← sup'_abs_eigenvalues_eq_spectralRadius hA]
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i : I ↦ |hH.eigenvalues i|)
    rw [hi₀, ← Real.norm_eq_abs, ← coe_nnNorm, ← ENNReal.coe_nnreal_eq]
    exact le_iSup₂_of_le (hH.eigenvalues i₀) ⟨i₀, rfl⟩ le_rfl

/-- For a real symmetric matrix on a nonempty finite index type,
`spectralRadius ℂ (A.map Complex.ofReal)` equals
`ENNReal.ofReal (Matrix.isHermitian_iff_isSymm.mpr hA).spectralRadius`. -/
theorem spectralRadius_complex_of_isSymm {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {A : Matrix I I ℝ} (hA : A.IsSymm) :
    spectralRadius ℂ (A.map Complex.ofReal) =
      ENNReal.ofReal (Matrix.isHermitian_iff_isSymm.mpr hA).spectralRadius := by
  let hH := Matrix.isHermitian_iff_isSymm.mpr hA
  have hchar : (A.map Complex.ofRealHom : Matrix I I ℂ).charpoly =
      ∏ i : I, (Polynomial.X - Polynomial.C (hH.eigenvalues i : ℂ)) := by
    rw [Matrix.charpoly_map, hH.charpoly_eq, Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]; rfl
  rw [show A.map Complex.ofReal = A.map Complex.ofRealHom from rfl, spectralRadius_eq_of_unital]
  refine le_antisymm (iSup₂_le fun μ hμ ↦ ?_) ?_
  · have hroot := Matrix.mem_spectrum_iff_isRoot_charpoly.mp hμ
    rw [Polynomial.IsRoot, hchar, Polynomial.eval_prod] at hroot
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Finset.prod_eq_zero_iff, Finset.mem_univ, true_and] at hroot
    obtain ⟨i, hi⟩ := hroot
    rw [sub_eq_zero.mp hi, Complex.nnNorm_real, ENNReal.coe_nnreal_eq, coe_nnNorm, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal ((sup'_abs_eigenvalues_eq_spectralRadius hA) ▸
      Finset.le_sup' (fun j : I ↦ |hH.eigenvalues j|) (Finset.mem_univ i))
  · rw [← sup'_abs_eigenvalues_eq_spectralRadius hA]
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i : I ↦ |hH.eigenvalues i|)
    have hmem : (hH.eigenvalues i₀ : ℂ) ∈ spectrum ℂ (A.map Complex.ofRealHom : Matrix I I ℂ) := by
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, hchar, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp)
    rw [hi₀, ← Real.norm_eq_abs, ← coe_nnNorm, ← Complex.nnNorm_real, ← ENNReal.coe_nnreal_eq]
    exact le_iSup₂_of_le (hH.eigenvalues i₀ : ℂ) hmem le_rfl

private lemma abs_le_linftyOpNorm_of_mulVec_eq_smul {I : Type*} [Fintype I]
    {A : Matrix I I ℝ} {μ : ℝ} {v : I → ℝ} (hv : v ≠ 0) (hAv : A *ᵥ v = μ • v) :
    |μ| ≤ A.linftyOpNorm := by
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup' ⟨j₀, Finset.mem_univ j₀⟩ (fun i : I ↦ |v i|)
  have hvi₀ : 0 < |v i₀| := (abs_pos.mpr hj₀).trans_le
    (hi₀ ▸ Finset.le_sup' (fun i : I ↦ |v i|) (Finset.mem_univ j₀))
  have hrow : |μ| * |v i₀| ≤ A.linftyOpNorm * |v i₀| := by
    calc |μ| * |v i₀|
        = |(A *ᵥ v) i₀| := by rw [← abs_mul, congrFun hAv i₀, Pi.smul_apply, smul_eq_mul]
      _ ≤ ∑ j : I, |A i₀ j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : I, |A i₀ j| * |v j| := Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
      _ ≤ ∑ j : I, |A i₀ j| * |v i₀| := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left
            (hi₀ ▸ Finset.le_sup' (fun i : I ↦ |v i|) (Finset.mem_univ j)) (abs_nonneg _)
      _ ≤ A.linftyOpNorm * |v i₀| := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (sum_abs_row_le_linftyOpNorm A i₀) (abs_nonneg _)
  exact le_of_mul_le_mul_right hrow hvi₀

/-- **Gershgorin row-sum eigenvalue bound**: every eigenvalue of a real symmetric matrix `A` has
absolute value at most `A.linftyOpNorm`. -/
theorem IsSymm.abs_eigenvalue_le_linftyOpNorm {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : A.IsSymm) (i : I) :
    |(Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i| ≤ A.linftyOpNorm := by
  let hH := Matrix.isHermitian_iff_isSymm.mpr hA
  have hv : (hH.eigenvectorBasis i).ofLp ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.2 (hH.eigenvectorBasis.orthonormal.ne_zero i)
  exact abs_le_linftyOpNorm_of_mulVec_eq_smul hv (hH.mulVec_eigenvectorBasis i)

/-- The largest eigenvalue of a real symmetric matrix `A` is at most `A.linftyOpNorm`. -/
theorem IsSymm.maxEigenvalue_le_linftyOpNorm {I : Type*} [Fintype I]
    {A : Matrix I I ℝ} (hA : A.IsSymm) :
    hA.maxEigenvalue ≤ A.linftyOpNorm := by
  rcases isEmpty_or_nonempty I with hEmpty | hNonempty
  · rw [Matrix.IsSymm.maxEigenvalue_def, Set.range_eq_empty, Real.sSup_empty]
    exact Matrix.linftyOpNorm_nonneg A
  · obtain ⟨v, hv1, heig⟩ := hA.exists_unit_eigenvector_maxEigenvalue
    have hv : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
    exact (le_abs_self hA.maxEigenvalue).trans (abs_le_linftyOpNorm_of_mulVec_eq_smul hv heig)

/-- For a real symmetric positive definite matrix on a nonempty finite index type,
`0 < A.linftyOpNorm`. -/
theorem PosDef.linftyOpNorm_pos {I : Type*} [Fintype I] [Nonempty I]
    {A : Matrix I I ℝ} (hA : A.PosDef) :
    0 < A.linftyOpNorm :=
  hA.maxEigenvalue_pos.trans_le (IsSymm.maxEigenvalue_le_linftyOpNorm hA.isHermitian.isSymm)

open scoped Matrix.Norms.L2Operator in
/-- Exact Euclidean operator norm formula for the Richardson iteration matrix `1 - α • A` of a
real symmetric matrix `A`. -/
theorem IsSymm.l2_opNorm_one_sub_smul_eq {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {A : Matrix I I ℝ} (hA : A.IsSymm) (α : ℝ) :
    ‖1 - α • A‖ = max |1 - α * hA.minEigenvalue| |1 - α * hA.maxEigenvalue| := by
  let hH := Matrix.isHermitian_iff_isSymm.mpr hA
  have hdiag : (1 : Matrix I I ℝ) - α • A =
      Unitary.conjStarAlgAut ℝ (Matrix I I ℝ) hH.eigenvectorUnitary
        (Matrix.diagonal fun j ↦ 1 - α * hH.eigenvalues j) :=
    hH.one_sub_smul_eq_conjStarAlgAut_diagonal α
  rw [hdiag, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (le_max_of_le_left (abs_nonneg _))).mpr
    fun j ↦ ?_) ?_
  · have hmin := symm_minEigenvalue_le_eigenvalue hA j
    have hmax := symm_eigenvalue_le_maxEigenvalue hA j
    rw [Real.norm_eq_abs, abs_le]
    rcases le_or_gt 0 α with hα | hα
    · exact ⟨by nlinarith [hmax, neg_abs_le (1 - α * hA.maxEigenvalue),
          le_max_right |1 - α * hA.minEigenvalue| |1 - α * hA.maxEigenvalue|],
        by nlinarith [hmin, le_abs_self (1 - α * hA.minEigenvalue),
          le_max_left |1 - α * hA.minEigenvalue| |1 - α * hA.maxEigenvalue|]⟩
    · exact ⟨by nlinarith [hmin, hmax, neg_abs_le (1 - α * hA.minEigenvalue),
          le_max_left |1 - α * hA.minEigenvalue| |1 - α * hA.maxEigenvalue|],
        by nlinarith [hmin, hmax, le_abs_self (1 - α * hA.maxEigenvalue),
          le_max_right |1 - α * hA.minEigenvalue| |1 - α * hA.maxEigenvalue|]⟩
  · obtain ⟨i_min, hi_min⟩ := symm_exists_eq_minEigenvalue hA
    obtain ⟨i_max, hi_max⟩ := symm_exists_eq_maxEigenvalue hA
    have h1 : |1 - α * hA.minEigenvalue| ≤ ‖fun j : I ↦ 1 - α * hH.eigenvalues j‖ := by
      simpa only [hi_min, Real.norm_eq_abs] using
        norm_le_pi_norm (fun j : I ↦ 1 - α * hH.eigenvalues j) i_min
    have h2 : |1 - α * hA.maxEigenvalue| ≤ ‖fun j : I ↦ 1 - α * hH.eigenvalues j‖ := by
      simpa only [hi_max, Real.norm_eq_abs] using
        norm_le_pi_norm (fun j : I ↦ 1 - α * hH.eigenvalues j) i_max
    exact max_le h1 h2

/-- Exact `Matrix.toEuclideanCLM` operator norm formula for the Richardson iteration matrix
`1 - α • A` of a real symmetric matrix `A`. -/
theorem IsSymm.toEuclideanCLM_norm_one_sub_smul_eq {I : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] {A : Matrix I I ℝ} (hA : A.IsSymm) (α : ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := I) (1 - α • A)‖ =
      max |1 - α * hA.minEigenvalue| |1 - α * hA.maxEigenvalue| := by
  open scoped Matrix.Norms.L2Operator in
  exact (Matrix.l2_opNorm_toEuclideanCLM (𝕜 := ℝ) (n := I) (1 - α • A)).trans
    (IsSymm.l2_opNorm_one_sub_smul_eq hA α)

/-- Exact symmetric spectral radius formula for the Richardson iteration matrix `1 - α • A` of
a real symmetric matrix `A`. -/
theorem IsSymm.spectralRadius_one_sub_smul_eq {I : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] {A : Matrix I I ℝ} (hA : A.IsSymm) (α : ℝ) :
    (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.sub (hA.smul α))).spectralRadius =
      max |1 - α * hA.minEigenvalue| |1 - α * hA.maxEigenvalue| := by
  open scoped Matrix.Norms.L2Operator in
  rw [(Matrix.isHermitian_iff_isSymm.mpr
    (Matrix.isSymm_one.sub (hA.smul α))).spectralRadius_eq_l2_opNorm]
  exact IsSymm.l2_opNorm_one_sub_smul_eq hA α

/-- Characterization of strict spectral contraction `ρ(1 - α • A) < 1` for a positive definite
matrix `A` and `α > 0`: equivalent to `α * λ_max(A) < 2`. -/
theorem IsSymm.spectralRadius_one_sub_smul_lt_one_iff {I : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] {A : Matrix I I ℝ} (hA : A.PosDef) {α : ℝ} (hα : 0 < α) :
    (Matrix.isHermitian_iff_isSymm.mpr
        (Matrix.isSymm_one.sub (hA.isHermitian.isSymm.smul α))).spectralRadius < 1 ↔
      α * hA.isHermitian.isSymm.maxEigenvalue < 2 := by
  rw [IsSymm.spectralRadius_one_sub_smul_eq hA.isHermitian.isSymm α]
  set lamMin := hA.isHermitian.isSymm.minEigenvalue
  set lamMax := hA.isHermitian.isSymm.maxEigenvalue
  have hmin_pos : 0 < lamMin := hA.isSymm_minEigenvalue_pos
  have hle : lamMin ≤ lamMax := hA.isHermitian.isSymm.minEigenvalue_le_maxEigenvalue
  have h1 : 1 - α * lamMin < 1 := by nlinarith
  have h2 : 1 - α * lamMax ≤ 1 - α * lamMin := by nlinarith
  rw [max_lt_iff, abs_lt, abs_lt]
  exact ⟨fun ⟨_, hlo, _⟩ ↦ by linarith,
    fun hlt ↦ ⟨⟨by linarith, h1⟩, ⟨by linarith, by linarith⟩⟩⟩

/-- Strict Euclidean operator-norm contraction
`‖(1 - α • A).toEuclideanLin.toContinuousLinearMap‖ < 1` for a positive definite matrix `A` and
`α ∈ Set.Ioo 0 (2 / λ_max(A))`. -/
theorem opNorm_one_sub_smul_lt_one_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {A : Matrix n n ℝ} (hA : A.PosDef) {α : ℝ}
    (hα : α ∈ Set.Ioo 0 (2 / hA.isHermitian.isSymm.maxEigenvalue)) :
    ‖(1 - α • A).toEuclideanLin.toContinuousLinearMap‖ < 1 := by
  open scoped Matrix.Norms.L2Operator in
  rw [norm_toEuclideanCLM_eq_l2_opNorm,
    ← (Matrix.isHermitian_iff_isSymm.mpr
      (Matrix.isSymm_one.sub (hA.isHermitian.isSymm.smul α))).spectralRadius_eq_l2_opNorm,
    IsSymm.spectralRadius_one_sub_smul_lt_one_iff hA hα.1]
  exact (lt_div_iff₀ hA.maxEigenvalue_pos).mp hα.2

end Papers.arxiv_2302_08868

end
