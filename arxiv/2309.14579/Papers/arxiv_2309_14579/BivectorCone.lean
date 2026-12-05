module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Albouy, Holger R. Dullin, "Bounded
   orbits for 3 bodies in $\mathbb{R}^4$", arXiv:2309.14579, https://arxiv.org/abs/2309.14579,
   DOI: https://doi.org/10.1142/S2972458924500035. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_14579.Defs
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Basic

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Tactic
import TauCeti.Analysis.InnerProductSpace.HodgeStar.Isometry
import TauCeti.Geometry.Manifold.MFDeriv.Opens

/-!
# Bivector Normal Form, the Smooth 5-Manifold `rankTwoCone`, and `lem:below`

Formalization of the bivector geometry in Section 2 of Alain Albouy and Holger R. Dullin,
*Bounded orbits for 3 bodies in $\mathbb{R}^4$* (`arXiv:2309.14579`):

1. Skew-adjoint bivector normal form (`CritPtsInfty4D_corrAA.tex:70`): contraction, characteristic
   polynomial, norm-squared and Plücker-form identities on an orthonormal basis, existence of a
   normal-form orthonormal basis for rank-4 bivectors, and uniqueness of ordered skew eigenvalues.
2. Hodge star on `⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))`, the smooth 5-dimensional manifold
   `rankTwoConeSub` of nonzero decomposable bivectors, its Gauss map `coneGaussMap`, and
   `lemma_gauss` (`lem:Gauss`, `CritPtsInfty4D_corrAA.tex:103-108`).
3. The distance lower bound `lemma_below_cone` and `lemma_below` (`lem:below`,
   `CritPtsInfty4D_corrAA.tex:114-119`), together with a non-vacuity witness.
-/

public section

namespace Papers.arxiv_2309_14579

open exteriorPower Matrix
open scoped Manifold RealInnerProductSpace

/-! ### 1. Skew-Adjoint Bivector Normal Form -/

/-- Contraction of a pure wedge `u ∧ w` with `x` equals `⟪u, x⟫ • w - ⟪w, x⟫ • u`. -/
theorem twoVectorContraction_ιMulti (u w x : EuclideanSpace ℝ (Fin 4)) :
    TauCeti.twoVectorContraction (ιMulti ℝ 2 ![u, w]) x = ⟪u, x⟫ • w - ⟪w, x⟫ • u := by
  refine ext_inner_right ℝ fun z ↦ ?_
  rw [TauCeti.inner_twoVectorContraction_apply, inner_ιMulti_two, inner_sub_left,
    real_inner_smul_left, real_inner_smul_left]; ring

/-- Action of `TauCeti.twoVectorContraction` on the canonical bivector normal form
`l₁ • e₀ ∧ e₁ + l₂ • e₂ ∧ e₃` for an orthonormal basis `e`. -/
theorem twoVectorContraction_skewNormalForm
    (e : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4))) (l₁ l₂ : ℝ) :
    let L := l₁ • ιMulti ℝ 2 ![e 0, e 1] + l₂ • ιMulti ℝ 2 ![e 2, e 3]
    TauCeti.twoVectorContraction L (e 0) = l₁ • e 1 ∧
      TauCeti.twoVectorContraction L (e 1) = (-l₁) • e 0 ∧
      TauCeti.twoVectorContraction L (e 2) = l₂ • e 3 ∧
      TauCeti.twoVectorContraction L (e 3) = (-l₂) • e 2 := by
  intro L
  simp only [L, TauCeti.twoVectorContraction_add, TauCeti.twoVectorContraction_smul,
    LinearMap.add_apply, LinearMap.smul_apply, twoVectorContraction_ιMulti, e.inner_eq_ite]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [neg_smul]

private lemma toMatrix_skewNormalForm
    (e : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4))) (l₁ l₂ : ℝ) :
    LinearMap.toMatrix e.toBasis e.toBasis
      (TauCeti.twoVectorContraction
        (l₁ • ιMulti ℝ 2 ![e 0, e 1] + l₂ • ιMulti ℝ 2 ![e 2, e 3])) =
      !![0, -l₁, 0, 0; l₁, 0, 0, 0; 0, 0, 0, -l₂; 0, 0, l₂, 0] := by
  rcases twoVectorContraction_skewNormalForm e l₁ l₂ with ⟨h0, h1, h2, h3⟩
  ext i j
  rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, e.repr_apply_apply]
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h0, h1, h2, h3,
    real_inner_smul_right, e.inner_eq_ite] <;> fin_cases i <;> simp

/-- Characteristic polynomial of `l₁ • e₀ ∧ e₁ + l₂ • e₂ ∧ e₃` is
`(X^2 + C (l₁^2)) * (X^2 + C (l₂^2))`. -/
theorem bivectorCharpoly_orthonormalBasis
    (e : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4))) (l₁ l₂ : ℝ) :
    bivectorCharpoly (l₁ • ιMulti ℝ 2 ![e 0, e 1] + l₂ • ιMulti ℝ 2 ![e 2, e 3]) =
      (Polynomial.X ^ 2 + Polynomial.C (l₁ ^ 2)) *
        (Polynomial.X ^ 2 + Polynomial.C (l₂ ^ 2)) := by
  rw [bivectorCharpoly_def, ← LinearMap.charpoly_toMatrix _ e.toBasis, toMatrix_skewNormalForm,
    Matrix.charpoly, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.charmatrix_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.submatrix_apply, Matrix.det_fin_three,
    Fin.succAbove]
  norm_num [Polynomial.C_neg]; ring

/-- The normal-form bivector `l₁ • e₀ ∧ e₁ + l₂ • e₂ ∧ e₃` has skew eigenvalues
`(l₁, l₂)`. -/
theorem hasSkewEigenvalues_orthonormalBasis
    (e : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4))) (l₁ l₂ : ℝ) :
    HasSkewEigenvalues (l₁ • ιMulti ℝ 2 ![e 0, e 1] + l₂ • ιMulti ℝ 2 ![e 2, e 3]) l₁ l₂ :=
  hasSkewEigenvalues_iff_charpoly.mpr (bivectorCharpoly_orthonormalBasis e l₁ l₂)

/-- Squared norm of `l₁ • e₀ ∧ e₁ + l₂ • e₂ ∧ e₃` for an orthonormal basis `e`. -/
theorem norm_sq_orthonormalBasis
    (e : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4))) (l₁ l₂ : ℝ) :
    ‖l₁ • ιMulti ℝ 2 ![e 0, e 1] + l₂ • ιMulti ℝ 2 ![e 2, e 3]‖ ^ 2 = l₁ ^ 2 + l₂ ^ 2 := by
  rw [e.norm_sq_eq_sum_sq_inner_ιMulti_two]
  simp only [inner_add_left, real_inner_smul_left, inner_ιMulti_two, e.inner_eq_ite]; norm_num

/-- Determinant of `TauCeti.twoVectorContraction L` equals `(pluckerForm L) ^ 2`. -/
theorem det_twoVectorContraction (L : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))) :
    LinearMap.det (TauCeti.twoVectorContraction L) = (pluckerForm L) ^ 2 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (TauCeti.twoVectorContraction L), ← bivectorToMatrix_def, det_bivectorToMatrix]

/-- Absolute value of `pluckerForm` on `l₁ • e₀ ∧ e₁ + l₂ • e₂ ∧ e₃` is `|l₁| * |l₂|`. -/
theorem abs_pluckerForm_orthonormalBasis
    (e : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4))) (l₁ l₂ : ℝ) :
    |pluckerForm (l₁ • ιMulti ℝ 2 ![e 0, e 1] + l₂ • ιMulti ℝ 2 ![e 2, e 3])| = |l₁| * |l₂| := by
  have hdet : (pluckerForm (l₁ • ιMulti ℝ 2 ![e 0, e 1] +
      l₂ • ιMulti ℝ 2 ![e 2, e 3])) ^ 2 = (l₁ * l₂) ^ 2 := by
    rw [← det_twoVectorContraction, ← LinearMap.det_toMatrix e.toBasis _,
      toMatrix_skewNormalForm, Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp [Matrix.submatrix_apply, Matrix.det_fin_three, Fin.succAbove]; ring
  rw [← abs_mul, ← sq_eq_sq_iff_abs_eq_abs]; exact hdet

private lemma twoVectorContraction_injective_of_isRankFour
    {L : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))} (hL : IsRankFourBivector L) :
    Function.Injective (TauCeti.twoVectorContraction L) := by
  rw [← toEuclideanLin_bivectorToMatrix L]
  intro u v huv
  have hmul : (bivectorToMatrix L).mulVec u.ofLp = (bivectorToMatrix L).mulVec v.ofLp := by
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using congrArg WithLp.ofLp huv
  ext i
  exact congr_fun
    (Matrix.mulVec_injective_of_det_ne_zero (isRankFourBivector_iff_det_ne_zero.mp hL) hmul) i

private noncomputable def orthonormalBasisOfFour {v : Fin 4 → EuclideanSpace ℝ (Fin 4)}
    (hv : Orthonormal ℝ v) : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)) :=
  (basisOfOrthonormalOfCardEqFinrank hv (by simp)).toOrthonormalBasis
    (by simpa [coe_basisOfOrthonormalOfCardEqFinrank] using hv)

private lemma orthonormalBasisOfFour_apply {v : Fin 4 → EuclideanSpace ℝ (Fin 4)}
    (hv : Orthonormal ℝ v) (i : Fin 4) : orthonormalBasisOfFour hv i = v i := by
  simp [orthonormalBasisOfFour, Module.Basis.coe_toOrthonormalBasis,
    coe_basisOfOrthonormalOfCardEqFinrank]

private lemma exists_orthonormal_skewBasis_pos
    {L : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))} (hL : IsRankFourBivector L) :
    ∃ (e : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4))) (l₁ l₂ : ℝ),
      0 < l₁ ∧ 0 < l₂ ∧ L = l₁ • ιMulti ℝ 2 ![e 0, e 1] + l₂ • ιMulti ℝ 2 ![e 2, e 3] := by
  let A := TauCeti.twoVectorContraction L
  have hAinj : Function.Injective A := twoVectorContraction_injective_of_isRankFour hL
  let S : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) := -(A ∘ₗ A)
  have hS : S.IsSymmetric := fun u w ↦ by
    simp only [S, LinearMap.neg_apply, LinearMap.comp_apply, inner_neg_left, inner_neg_right, A]
    rw [TauCeti.inner_twoVectorContraction_apply_left,
      TauCeti.inner_twoVectorContraction_apply_left, neg_neg]
  let bS := hS.eigenvectorBasis (finrank_euclideanSpace_fin (n := 4))
  let e₀ := bS 0
  let μ₀ := hS.eigenvalues (finrank_euclideanSpace_fin (n := 4)) 0
  have he₀_norm : ‖e₀‖ = 1 := bS.orthonormal.1 0
  have he₀_ne : e₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [he₀_norm]; exact one_ne_zero)
  have hSe₀ : S e₀ = μ₀ • e₀ := hS.apply_eigenvectorBasis (finrank_euclideanSpace_fin (n := 4)) 0
  let l₁ : ℝ := ‖A e₀‖
  have hl₁ : 0 < l₁ := norm_pos_iff.mpr fun h ↦ he₀_ne (hAinj (h.trans (map_zero A).symm))
  let e₁ : EuclideanSpace ℝ (Fin 4) := l₁⁻¹ • A e₀
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hl₁.le), inv_mul_cancel₀ hl₁.ne']
  have he₀₁ : ⟪e₀, e₁⟫ = 0 := by
    rw [real_inner_smul_right, real_inner_comm, TauCeti.inner_twoVectorContraction_apply_self,
      mul_zero]
  have hμ₀ : μ₀ = l₁ ^ 2 := by
    have h1 : ⟪e₀, S e₀⟫ = μ₀ := by
      rw [hSe₀, real_inner_smul_right, real_inner_self_eq_norm_sq, he₀_norm, one_pow, mul_one]
    have h2 : ⟪e₀, S e₀⟫ = l₁ ^ 2 := by
      simp only [S, LinearMap.neg_apply, LinearMap.comp_apply, inner_neg_right, A]
      rw [real_inner_comm, TauCeti.inner_twoVectorContraction_apply_left, neg_neg,
        real_inner_self_eq_norm_sq]
    exact h1.symm.trans h2
  have hAe₀ : A e₀ = l₁ • e₁ := by simp [e₁, smul_smul, hl₁.ne']
  have hAe₁ : A e₁ = (-l₁) • e₀ := by
    have hAAe₀ : A (A e₀) = -(l₁ ^ 2) • e₀ := by
      have h1 : -(A (A e₀)) = l₁ ^ 2 • e₀ := by simpa [S, hμ₀] using hSe₀
      rw [← neg_neg (A (A e₀)), h1, neg_smul]
    rw [show e₁ = l₁⁻¹ • A e₀ from rfl, map_smul, hAAe₀, smul_smul]
    congr 1; field_simp [hl₁.ne']
  let U := Submodule.span ℝ (Set.range ![e₀, e₁]); let W := Uᗮ
  have hpair_ortho : Orthonormal ℝ ![e₀, e₁] := ⟨fun i ↦ by fin_cases i <;> assumption,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;>
      (first | exact absurd rfl hij | exact he₀₁ | exact (real_inner_comm _ _).trans he₀₁)⟩
  have hfinW : Module.finrank ℝ W = 2 := by
    have hfinU : Module.finrank ℝ U = 2 := by
      simpa [U] using finrank_span_eq_card hpair_ortho.linearIndependent
    have hsum := U.finrank_add_finrank_orthogonal
    change Module.finrank ℝ U + Module.finrank ℝ W =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) at hsum
    rw [hfinU, finrank_euclideanSpace_fin] at hsum; omega
  have horth_U : ∀ w ∈ W, ⟪e₀, w⟫ = 0 ∧ ⟪e₁, w⟫ = 0 := fun w hw ↦
    ⟨(Submodule.mem_orthogonal U w).mp hw e₀ (Submodule.subset_span ⟨0, rfl⟩),
      (Submodule.mem_orthogonal U w).mp hw e₁ (Submodule.subset_span ⟨1, rfl⟩)⟩
  have hAW : ∀ w ∈ W, A w ∈ W := by
    intro w hw; rw [Submodule.mem_orthogonal]; intro z hz
    dsimp only [U] at hz; rw [Submodule.mem_span_range_iff_exists_fun] at hz
    obtain ⟨c, rfl⟩ := hz
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, inner_add_left,
      real_inner_smul_left, A]
    rw [real_inner_comm _ e₀, real_inner_comm _ e₁,
      TauCeti.inner_twoVectorContraction_apply_left,
      TauCeti.inner_twoVectorContraction_apply_left]
    change c 0 * -⟪w, A e₀⟫ + c 1 * -⟪w, A e₁⟫ = 0
    rw [hAe₀, hAe₁, real_inner_smul_right, real_inner_comm e₁ w, (horth_U w hw).2, mul_zero,
      real_inner_smul_right, real_inner_comm e₀ w, (horth_U w hw).1]; ring
  let bW := (stdOrthonormalBasis ℝ W).reindex (finCongr hfinW)
  let e₂ : EuclideanSpace ℝ (Fin 4) := bW 0; let e₃ : EuclideanSpace ℝ (Fin 4) := bW 1
  have he₂_norm : ‖e₂‖ = 1 := bW.orthonormal.1 0
  have he₃_norm : ‖e₃‖ = 1 := bW.orthonormal.1 1
  have hW_exp : ∀ w ∈ W, w = ⟪e₂, w⟫ • e₂ + ⟪e₃, w⟫ • e₃ := fun w hw ↦ by
    have hcoe := congrArg (Subtype.val : W → EuclideanSpace ℝ (Fin 4)) (bW.sum_repr ⟨w, hw⟩)
    simpa [Fin.sum_univ_two, bW.repr_apply_apply] using hcoe.symm
  have hAe₂_eq : A e₂ = ⟪e₃, A e₂⟫ • e₃ := by
    have h := hW_exp (A e₂) (hAW e₂ (bW 0).2)
    have hself : ⟪e₂, A e₂⟫ = 0 := by
      rw [real_inner_comm, TauCeti.inner_twoVectorContraction_apply_self]
    rwa [hself, zero_smul, zero_add] at h
  let l₂ : ℝ := ⟪e₃, A e₂⟫
  have hl₂_ne : l₂ ≠ 0 := fun h0 ↦
    (norm_ne_zero_iff.mp (by rw [he₂_norm]; exact one_ne_zero))
      (hAinj (by rw [hAe₂_eq, show ⟪e₃, A e₂⟫ = l₂ from rfl, h0, zero_smul, map_zero]))
  have hAe₃_eq : A e₃ = (-l₂) • e₂ := by
    have h := hW_exp (A e₃) (hAW e₃ (bW 1).2)
    have hself : ⟪e₃, A e₃⟫ = 0 := by
      rw [real_inner_comm, TauCeti.inner_twoVectorContraction_apply_self]
    have hcross : ⟪e₂, A e₃⟫ = -l₂ := by
      dsimp only [A]; rw [real_inner_comm _ e₂, TauCeti.inner_twoVectorContraction_apply_left]
    rwa [hcross, hself, zero_smul, add_zero] at h
  let sign : ℝ := if 0 < l₂ then 1 else -1
  have hsign_sq : sign * sign = 1 := by by_cases h : 0 < l₂ <;> simp [sign, h]
  let e₃' : EuclideanSpace ℝ (Fin 4) := sign • e₃; let l₂' : ℝ := sign * l₂
  have hl₂'_pos : 0 < l₂' := by
    by_cases h : 0 < l₂
    · simp [l₂', sign, h]
    · exact mul_pos_of_neg_of_neg (by simp [sign, h]) (lt_of_le_of_ne (not_lt.mp h) hl₂_ne)
  let v : Fin 4 → EuclideanSpace ℝ (Fin 4) := ![e₀, e₁, e₂, e₃']
  have hv : Orthonormal ℝ v := by
    have hw2 := horth_U e₂ (bW 0).2
    have hw3 := horth_U e₃ (bW 1).2
    have hw23 : ⟪e₂, e₃⟫ = 0 := bW.orthonormal.2 (by decide)
    have he₃'_norm : ‖e₃'‖ = 1 := by
      have hs : |sign| = 1 := by by_cases h : 0 < l₂ <;> simp [sign, h]
      rw [norm_smul, Real.norm_eq_abs, hs, one_mul, he₃_norm]
    have hlt (i j : Fin 4) (hij : i < j) : ⟪v i, v j⟫ = 0 := by
      fin_cases i <;> fin_cases j <;> first
        | exact absurd hij (by decide)
        | simp [v, e₃', real_inner_smul_right, he₀₁, hw2.1, hw2.2, hw3.1, hw3.2, hw23]
    refine ⟨fun i ↦ by
      fin_cases i <;> first | exact he₀_norm | exact he₁_norm | exact he₂_norm | exact he₃'_norm,
      fun i j hij ↦ ?_⟩
    rcases lt_or_gt_of_ne hij with h | h
    · exact hlt _ _ h
    · exact (real_inner_comm _ _).trans (hlt _ _ h)
  let e := orthonormalBasisOfFour hv
  have he_eq := orthonormalBasisOfFour_apply hv
  refine ⟨e, l₁, l₂', hl₁, hl₂'_pos, ?_⟩
  let L' := l₁ • ιMulti ℝ 2 ![e 0, e 1] + l₂' • ιMulti ℝ 2 ![e 2, e 3]
  have hL'_act := twoVectorContraction_skewNormalForm e l₁ l₂'
  dsimp only at hL'_act
  have hAA : A = TauCeti.twoVectorContraction L' := by
    refine e.toBasis.ext fun i ↦ ?_; simp only [OrthonormalBasis.coe_toBasis]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rw [hL'_act.1, he_eq 0, he_eq 1]; dsimp only [v]; exact hAe₀
    · rw [hL'_act.2.1, he_eq 1, he_eq 0]; dsimp only [v]; exact hAe₁
    · rw [hL'_act.2.2.1, he_eq 2, he_eq 3, show v 2 = e₂ from rfl]
      rw [show v 3 = sign • e₃ from rfl, hAe₂_eq]
      simp only [l₂', l₂, smul_smul]; congr 1; rw [mul_right_comm, hsign_sq, one_mul]
    · rw [hL'_act.2.2.2, he_eq 3, he_eq 2, show v 3 = sign • e₃ from rfl]
      rw [show v 2 = e₂ from rfl, map_smul, hAe₃_eq, smul_smul]
      congr 1; dsimp only [l₂']; ring
  refine exteriorPower.ext_inner_ιMulti_two fun u w ↦ ?_
  rw [← TauCeti.inner_twoVectorContraction_apply L u w,
    ← TauCeti.inner_twoVectorContraction_apply L' u w]
  exact congrArg (fun f : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) ↦ ⟪f u, w⟫) hAA

/-- For every rank-4 bivector `L`, there exists an orthonormal basis `e` and positive skew
eigenvalues `0 < l₁ ≤ l₂` putting `L` in skew normal form
`L = l₁ • wedgeCLM (e 0) (e 1) + l₂ • wedgeCLM (e 2) (e 3)`. -/
theorem exists_orthonormalBasis_skewNormalForm
    {L : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))} (hL : IsRankFourBivector L) :
    ∃ (e : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4))) (l₁ l₂ : ℝ),
      0 < l₁ ∧ l₁ ≤ l₂ ∧
        L = l₁ • wedgeCLM (e 0) (e 1) + l₂ • wedgeCLM (e 2) (e 3) ∧
        HasSkewEigenvalues L l₁ l₂ := by
  obtain ⟨e, l₁, l₂, hl₁, hl₂, hdecomp⟩ := exists_orthonormal_skewBasis_pos hL
  by_cases hle : l₁ ≤ l₂
  · exact ⟨e, l₁, l₂, hl₁, hle, by simpa [wedgeCLM_apply] using hdecomp,
      hdecomp ▸ hasSkewEigenvalues_orthonormalBasis e l₁ l₂⟩
  · let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
    let e' := e.reindex σ
    have he' (i j : Fin 4) (h : σ.symm i = j) : e' i = e j := by
      rw [OrthonormalBasis.reindex_apply, h]
    have hdecomp' : L = l₂ • ιMulti ℝ 2 ![e' 0, e' 1] + l₁ • ιMulti ℝ 2 ![e' 2, e' 3] := by
      rw [he' 0 2 (by decide), he' 1 3 (by decide), he' 2 0 (by decide), he' 3 1 (by decide),
        add_comm]
      exact hdecomp
    exact ⟨e', l₂, l₁, hl₂, le_of_not_ge hle, by simpa [wedgeCLM_apply] using hdecomp',
      hdecomp' ▸ hasSkewEigenvalues_orthonormalBasis e' l₂ l₁⟩

/-- Ordered nonnegative skew eigenvalues `(0 ≤ l₁ ≤ l₂)` of a bivector `L` are unique. -/
theorem skewEigenvalues_unique {L : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))}
    {l₁ l₂ l₁' l₂' : ℝ} (h1 : HasSkewEigenvalues L l₁ l₂)
    (h2 : HasSkewEigenvalues L l₁' l₂') (hl₁ : 0 ≤ l₁) (hle : l₁ ≤ l₂)
    (hl₁' : 0 ≤ l₁') (hle' : l₁' ≤ l₂') : l₁ = l₁' ∧ l₂ = l₂' := by
  have hpoly : (Polynomial.X ^ 2 + Polynomial.C (l₁ ^ 2)) *
      (Polynomial.X ^ 2 + Polynomial.C (l₂ ^ 2)) = (Polynomial.X ^ 2 + Polynomial.C (l₁' ^ 2)) *
      (Polynomial.X ^ 2 + Polynomial.C (l₂' ^ 2)) :=
    (hasSkewEigenvalues_iff_charpoly.mp h1).symm.trans (hasSkewEigenvalues_iff_charpoly.mp h2)
  have hcoeff0 := congrArg (fun p : Polynomial ℝ ↦ p.coeff 0) hpoly
  have hcoeff2 := congrArg (fun p : Polynomial ℝ ↦ p.coeff 2) hpoly
  simp only [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C,
    Nat.reduceEqDiff, ite_false, zero_add, add_zero] at hcoeff0 hcoeff2
  norm_num at hcoeff0 hcoeff2
  have hsum : l₁ ^ 2 + l₂ ^ 2 = l₁' ^ 2 + l₂' ^ 2 := by linarith
  have hprod : l₁ ^ 2 * l₂ ^ 2 = l₁' ^ 2 * l₂' ^ 2 := by linarith
  have hdiff_sq : (l₂ ^ 2 - l₁ ^ 2) ^ 2 = (l₂' ^ 2 - l₁' ^ 2) ^ 2 := by
    linear_combination (l₁ ^ 2 + l₂ ^ 2 + l₁' ^ 2 + l₂' ^ 2) * hsum - 4 * hprod
  have hdiff : l₂ ^ 2 - l₁ ^ 2 = l₂' ^ 2 - l₁' ^ 2 := by
    have hd1 : 0 ≤ l₂ ^ 2 - l₁ ^ 2 := sub_nonneg.mpr (sq_le_sq' (by linarith) hle)
    have hd2 : 0 ≤ l₂' ^ 2 - l₁' ^ 2 := sub_nonneg.mpr (sq_le_sq' (by linarith) hle')
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hdiff_sq with h | h <;> linarith
  exact ⟨(sq_eq_sq₀ hl₁ hl₁').mp (by linarith),
    (sq_eq_sq₀ (hl₁.trans hle) (hl₁'.trans hle')).mp (by linarith)⟩

/-! ### 2. Hodge Star, Smooth 5-Manifold `rankTwoConeSub`, and `lem:Gauss` -/

/-- Standard orientation on `EuclideanSpace ℝ (Fin 4)` induced by `EuclideanSpace.basisFun`. -/
noncomputable def stdOrientation : Orientation ℝ (EuclideanSpace ℝ (Fin 4)) (Fin 4) :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation

/-- Definitional unfolding of `stdOrientation`. -/
theorem stdOrientation_def :
    stdOrientation = (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation := by
  unfold stdOrientation; rfl

/-- Hodge star operator on `⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))` with respect to
`stdOrientation`. -/
noncomputable def hodge2 :
    ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4)) ≃ₗ[ℝ] ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4)) :=
  @Orientation.hodgeStar _ _ _ _ 4 ⟨finrank_euclideanSpace_fin⟩ stdOrientation 2 2
    (by rw [finrank_euclideanSpace_fin])

/-- Definitional unfolding of `hodge2`. -/
theorem hodge2_def :
    hodge2 = @Orientation.hodgeStar _ _ _ _ 4 ⟨finrank_euclideanSpace_fin⟩ stdOrientation 2 2
      (by rw [finrank_euclideanSpace_fin]) := by unfold hodge2; rfl

private lemma inner_hodge2_ιMulti_two
    (hinst : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4))
    (a b c d : EuclideanSpace ℝ (Fin 4)) :
    ⟪hodge2 (ιMulti ℝ 2 ![a, b]), ιMulti ℝ 2 ![c, d]⟫ =
      @Orientation.volumeForm _ _ _ 4 hinst stdOrientation ![a, b, c, d] :=
  hodge2_def ▸ @Orientation.inner_hodgeStar_ιMulti_two _ _ _ _ hinst stdOrientation
    (by rw [finrank_euclideanSpace_fin]) a b c d

/-- The Hodge star `hodge2` is symmetric with respect to the inner product. -/
theorem inner_hodge2_left (x y : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))) :
    ⟪hodge2 x, y⟫ = ⟪x, hodge2 y⟫ :=
  hodge2_def ▸ @Orientation.isSymmetric_hodgeStar_of_even _ _ _ _ 4
    ⟨finrank_euclideanSpace_fin⟩ stdOrientation 2 even_two _ x y

/-- The Hodge star `hodge2` is an involution on `⋀^2 (EuclideanSpace ℝ (Fin 4))`. -/
@[simp]
theorem hodge2_hodge2 (x : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))) : hodge2 (hodge2 x) = x :=
  hodge2_def ▸ @Orientation.hodgeStar_hodgeStar_of_even _ _ _ _ 4 ⟨finrank_euclideanSpace_fin⟩
    stdOrientation 2 even_two _ x

/-- The Hodge star `hodge2` is an orthogonal operator on `⋀^2 (EuclideanSpace ℝ (Fin 4))`. -/
theorem inner_hodge2_hodge2 (x y : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))) :
    ⟪hodge2 x, hodge2 y⟫ = ⟪x, y⟫ :=
  hodge2_def ▸ @Orientation.inner_hodgeStar_hodgeStar _ _ _ _ 4
    ⟨finrank_euclideanSpace_fin⟩ stdOrientation 2 2 _ x y

private lemma norm_hodge2 (x : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))) : ‖hodge2 x‖ = ‖x‖ :=
  hodge2_def ▸ @Orientation.norm_hodgeStar _ _ _ _ 4 ⟨finrank_euclideanSpace_fin⟩
    stdOrientation 2 2 _ x

private lemma bivector_inner_smul_left (c : ℝ)
    (x y : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))) : ⟪c • x, y⟫ = c * ⟪x, y⟫ :=
  real_inner_smul_left x y c

private lemma bivector_inner_smul_right (c : ℝ)
    (x y : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))) : ⟪x, c • y⟫ = c * ⟪x, y⟫ :=
  real_inner_smul_right x y c

/-- Identity `⟪x, hodge2 x⟫ = 2 * pluckerForm x`. -/
theorem inner_hodge2_self_eq_two_mul_pluckerForm
    (x : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))) : ⟪x, hodge2 x⟫ = 2 * pluckerForm x := by
  let e := EuclideanSpace.basisFun (Fin 4) ℝ; let b := e.toBasis
  have hinst : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hb (i j : Fin 4) : b.bivector i j = ιMulti ℝ 2 ![e i, e j] := by
    rw [b.bivector_def, OrthonormalBasis.coe_toBasis]
  have h01 : hodge2 (b.bivector 0 1) = b.bivector 2 3 := by
    rw [hodge2_def, hb, hb]; exact stdOrientation.hodgeStar_ιMulti_zero_one (e := e)
      (by rw [finrank_euclideanSpace_fin]) stdOrientation_def.symm
  have h02 : hodge2 (b.bivector 0 2) = -b.bivector 1 3 := by
    rw [hodge2_def, hb, hb]; exact stdOrientation.hodgeStar_ιMulti_zero_two (e := e)
      (by rw [finrank_euclideanSpace_fin]) stdOrientation_def.symm
  have h03 : hodge2 (b.bivector 0 3) = b.bivector 1 2 := by
    rw [hodge2_def, hb, hb]; exact stdOrientation.hodgeStar_ιMulti_zero_three (e := e)
      (by rw [finrank_euclideanSpace_fin]) stdOrientation_def.symm
  have h23 : hodge2 (b.bivector 2 3) = b.bivector 0 1 := by rw [← h01, hodge2_hodge2]
  have h13 : hodge2 (b.bivector 1 3) = -b.bivector 0 2 := by
    rw [← neg_inj, neg_neg, ← map_neg, ← h02, hodge2_hodge2]
  have h12 : hodge2 (b.bivector 1 2) = b.bivector 0 3 := by rw [← h03, hodge2_hodge2]
  conv_lhs => rw [b.eq_sum_bivectorCoord_smul_bivector x]
  simp only [map_add, map_smul, h01, h02, h03, h12, h13, h23]
  simp only [inner_add_left, inner_add_right, bivector_inner_smul_left,
    bivector_inner_smul_right, inner_neg_right, hb, inner_ιMulti_two, e.inner_eq_ite]
  rw [pluckerForm_def, b.pluckerQuadraticForm_apply]; norm_num; ring

/-- Invariance of `pluckerForm` under the Hodge star `hodge2`. -/
theorem pluckerForm_hodge2 (x : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))) :
    pluckerForm (hodge2 x) = pluckerForm x := by
  have h1 : 2 * pluckerForm (hodge2 x) = ⟪hodge2 x, hodge2 (hodge2 x)⟫ :=
    (inner_hodge2_self_eq_two_mul_pluckerForm (hodge2 x)).symm
  rw [hodge2_hodge2, real_inner_comm, inner_hodge2_self_eq_two_mul_pluckerForm] at h1; linarith

private lemma pluckerForm_eq_half_inner_hodge2 :
    (pluckerForm : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4)) → ℝ) =
      fun y ↦ (1 / 2 : ℝ) * ⟪y, hodge2.toLinearMap.toContinuousLinearMap y⟫ := by
  ext y; change pluckerForm y = (1 / 2 : ℝ) * ⟪y, hodge2 y⟫
  rw [inner_hodge2_self_eq_two_mul_pluckerForm]; ring

/-- Fréchet derivative of `pluckerForm` at `x` is `innerSL ℝ (hodge2 x)`. -/
theorem hasFDerivAt_pluckerForm (x : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))) :
    HasFDerivAt pluckerForm (innerSL ℝ (hodge2 x)) x := by
  let h2CLM := hodge2.toLinearMap.toContinuousLinearMap
  have hd := (HasFDerivAt.inner ℝ (hasFDerivAt_id x) h2CLM.hasFDerivAt).const_mul (1 / 2 : ℝ)
  have hder : (1 / 2 : ℝ) • ((fderivInnerCLM ℝ (x, h2CLM x)).comp
      ((ContinuousLinearMap.id ℝ _).prod h2CLM)) = innerSL ℝ (hodge2 x) := by
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
      innerSL_apply_apply, smul_eq_mul]
    change (1 / 2 : ℝ) * (⟪x, hodge2 v⟫ + ⟪v, hodge2 x⟫) = ⟪hodge2 x, v⟫
    rw [← inner_hodge2_left x v, real_inner_comm (hodge2 x) v]; ring
  rw [pluckerForm_eq_half_inner_hodge2, ← hder]; exact hd

/-- `pluckerForm` is analytic (`ContDiff ℝ ⊤`). -/
theorem contDiff_pluckerForm :
    ContDiff ℝ ⊤ (pluckerForm : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4)) → ℝ) := by
  rw [pluckerForm_eq_half_inner_hodge2]
  exact contDiff_const.mul
    (ContDiff.inner ℝ contDiff_id hodge2.toLinearMap.toContinuousLinearMap.contDiff)

/-- Open submanifold `⋀^2 E \ {0}` of nonzero bivectors in `⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))`. -/
@[expose] def BivectorNonzero : TopologicalSpace.Opens (⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))) :=
  ⟨{x | x ≠ 0}, isOpen_ne⟩

/-- Definitional unfolding of `BivectorNonzero`. -/
theorem bivectorNonzero_def :
    BivectorNonzero = ⟨{x : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4)) | x ≠ 0}, isOpen_ne⟩ := rfl

/-- Membership characterization for `BivectorNonzero`. -/
@[simp, grind =]
theorem mem_bivectorNonzero_iff {x : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))} :
    x ∈ BivectorNonzero ↔ x ≠ 0 := Iff.rfl

/-- Smooth 5-dimensional manifold model of the rank-2 cone `{π ≠ 0 | pluckerForm π = 0}`. -/
abbrev rankTwoConeSub : Type := {x : BivectorNonzero // pluckerForm x.1 = 0}

/-- Definitional unfolding of `rankTwoConeSub`. -/
theorem rankTwoConeSub_def : rankTwoConeSub = {x : BivectorNonzero // pluckerForm x.1 = 0} := rfl

/-- Zero is a regular value of `pluckerForm` restricted to `BivectorNonzero`. -/
theorem isRegularValue_pluckerForm_nonzero :
    TauCeti.IsRegularValue 𝓘(ℝ, ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))) 𝓘(ℝ)
      (fun x : BivectorNonzero ↦ pluckerForm x.1) 0 := by
  rw [TauCeti.isRegularValue_iff]; intro x _
  have hhne : hodge2 x.1 ≠ 0 := hodge2.map_ne_zero_iff.mpr x.2
  have hsurj : Function.Surjective (fderiv ℝ pluckerForm x.1) := by
    rw [(hasFDerivAt_pluckerForm x.1).fderiv]; intro r
    refine ⟨(r / ‖hodge2 x.1‖ ^ 2) • hodge2 x.1, ?_⟩
    simp only [innerSL_apply_apply, bivector_inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hhne))]
  exact (TauCeti.isRegularPoint_iff_surjective_fderiv.mpr hsurj).comp
    (TauCeti.isRegularPoint_subtype_val x)

/-- Restriction of `pluckerForm` to `BivectorNonzero` is smooth (`ContMDiff`). -/
theorem contMDiff_pluckerForm_nonzero :
    ContMDiff 𝓘(ℝ, ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))) 𝓘(ℝ) ⊤
      (fun x : BivectorNonzero ↦ pluckerForm x.1) :=
  (contDiff_pluckerForm.contMDiff).comp contMDiff_subtype_val

/-- Dimension calculation `dim ⋀^2 ℝ^4 - dim ℝ = 5`. -/
theorem finrank_bivector_sub_one :
    Module.finrank ℝ (⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))) - Module.finrank ℝ ℝ = 5 := by
  rw [finrank_eq, finrank_euclideanSpace_fin, Module.finrank_self]; decide

noncomputable instance instChartedSpaceRankTwoConeSub :
    ChartedSpace (Fin 5 → ℝ) rankTwoConeSub :=
  TauCeti.regularLevelChartedSpace
    (fun x _ ↦ (contMDiff_pluckerForm_nonzero x).of_le le_top)
    isRegularValue_pluckerForm_nonzero finrank_bivector_sub_one

/-- `rankTwoConeSub` is a smooth 5-dimensional manifold modelled on `Fin 5 → ℝ`. -/
theorem rankTwoConeSub_isManifold :
    IsManifold 𝓘(ℝ, Fin 5 → ℝ) ⊤ rankTwoConeSub :=
  TauCeti.isManifold_regularLevel le_top (fun x _ ↦ contMDiff_pluckerForm_nonzero x)
    isRegularValue_pluckerForm_nonzero finrank_bivector_sub_one

noncomputable instance instIsManifoldRankTwoConeSub :
    IsManifold 𝓘(ℝ, Fin 5 → ℝ) ⊤ rankTwoConeSub := rankTwoConeSub_isManifold

/-- Every point of `rankTwoConeSub` lies in `rankTwoCone`. -/
theorem coe_rankTwoConeSub_mem_rankTwoCone (π : rankTwoConeSub) : π.1.1 ∈ rankTwoCone :=
  mem_rankTwoCone_iff.mpr ⟨π.1.2, π.2⟩

/-- Homeomorphism between the smooth submanifold `rankTwoConeSub` and `rankTwoCone`. -/
def rankTwoConeSubHomeomorph : rankTwoConeSub ≃ₜ rankTwoCone where
  toFun π := ⟨π.1.1, coe_rankTwoConeSub_mem_rankTwoCone π⟩
  invFun π := ⟨⟨π.1, (mem_rankTwoCone_iff.mp π.2).1⟩, (mem_rankTwoCone_iff.mp π.2).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- Unit Gauss map on the smooth 5-manifold `rankTwoConeSub`, sending `π` to `‖π‖⁻¹ • ⋆π`. -/
noncomputable def coneGaussMap (π : rankTwoConeSub) : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4)) :=
  ‖π.1.1‖⁻¹ • hodge2 π.1.1

/-- Definitional unfolding of `coneGaussMap`. -/
theorem coneGaussMap_def (π : rankTwoConeSub) :
    coneGaussMap π = ‖π.1.1‖⁻¹ • hodge2 π.1.1 := by unfold coneGaussMap; rfl

/-- `coneGaussMap π` is a unit bivector. -/
theorem norm_coneGaussMap (π : rankTwoConeSub) : ‖coneGaussMap π‖ = 1 := by
  rw [coneGaussMap_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    norm_hodge2, inv_mul_cancel₀ (norm_ne_zero_iff.mpr π.1.2)]

private lemma mem_range_mfderiv_rankTwoConeSub_iff (π : rankTwoConeSub)
    (w : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))) :
    w ∈ LinearMap.range (mfderiv 𝓘(ℝ, Fin 5 → ℝ) 𝓘(ℝ, ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4)))
        (fun p : rankTwoConeSub ↦ p.1.1) π).toLinearMap ↔ ⟪hodge2 π.1.1, w⟫ = 0 := by
  let ι₁ : rankTwoConeSub → BivectorNonzero := Subtype.val
  have hrange :
      (mfderiv 𝓘(ℝ, Fin 5 → ℝ) 𝓘(ℝ, ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))) ι₁ π).range =
        (mfderiv 𝓘(ℝ, ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))) 𝓘(ℝ)
          (fun x : BivectorNonzero ↦ pluckerForm x.1) π.1).ker :=
    TauCeti.range_mfderiv_coe_regularLevel
      (fun x _ ↦ (contMDiff_pluckerForm_nonzero x).of_le le_top)
      isRegularValue_pluckerForm_nonzero finrank_bivector_sub_one π
  have hcomp (v : TangentSpace 𝓘(ℝ, Fin 5 → ℝ) π) :
      mfderiv 𝓘(ℝ, Fin 5 → ℝ) 𝓘(ℝ, ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4)))
        (fun p : rankTwoConeSub ↦ p.1.1) π v =
      mfderiv 𝓘(ℝ, Fin 5 → ℝ) 𝓘(ℝ, ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))) ι₁ π v :=
    TauCeti.Manifold.mfderiv_subtype_val_comp_apply (U := BivectorNonzero) (f := ι₁) v
  have hker (y : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))) :
      mfderiv 𝓘(ℝ, ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))) 𝓘(ℝ)
        (fun x : BivectorNonzero ↦ pluckerForm x.1) π.1 y = ⟪hodge2 π.1.1, y⟫ :=
    (TauCeti.Manifold.mfderiv_comp_subtype_val_apply
      (J := 𝓘(ℝ, ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4)))) (I := 𝓘(ℝ))
      (U := BivectorNonzero) (f := pluckerForm) (x := π.1) y).trans
      (DFunLike.congr_fun (hasFDerivAt_pluckerForm π.1.1).hasMFDerivAt.mfderiv y)
  constructor
  · rintro ⟨v, hv⟩
    let z : TangentSpace 𝓘(ℝ, ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))) π.1 :=
      mfderiv 𝓘(ℝ, Fin 5 → ℝ) 𝓘(ℝ, ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))) ι₁ π v
    have hzw : (z : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))) = w := (hcomp v).symm.trans hv
    have hrz : z ∈ (mfderiv 𝓘(ℝ, Fin 5 → ℝ) 𝓘(ℝ, ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))) ι₁ π).range :=
      ⟨v, rfl⟩
    rw [hrange, LinearMap.mem_ker] at hrz; rw [← hzw]; exact (hker z).symm.trans hrz
  · intro hw
    have hkw : (w : TangentSpace 𝓘(ℝ, ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))) π.1) ∈
        (mfderiv 𝓘(ℝ, ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))) 𝓘(ℝ)
          (fun x : BivectorNonzero ↦ pluckerForm x.1) π.1).ker := (hker w).trans hw
    rw [← hrange] at hkw; obtain ⟨v, hv⟩ := hkw; exact ⟨v, (hcomp v).trans hv⟩

/-- The Gauss map sends `rankTwoConeSub` into `rankTwoCone`. -/
theorem coneGaussMap_mem_rankTwoCone (π : rankTwoConeSub) : coneGaussMap π ∈ rankTwoCone := by
  rw [mem_rankTwoCone_iff]
  refine ⟨norm_ne_zero_iff.mp (by rw [norm_coneGaussMap]; exact one_ne_zero), ?_⟩
  rw [coneGaussMap_def, pluckerForm_smul, pluckerForm_hodge2, π.2, mul_zero]

/-- `coneGaussMap π` is orthogonal to the tangent space of `rankTwoConeSub` at `π`. -/
theorem inner_coneGaussMap_mfderiv_eq_zero (π : rankTwoConeSub) (v : Fin 5 → ℝ) :
    ⟪coneGaussMap π,
      mfderiv 𝓘(ℝ, Fin 5 → ℝ) 𝓘(ℝ, ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4)))
        (fun p : rankTwoConeSub ↦ p.1.1) π v⟫ = 0 := by
  let w : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4)) :=
    mfderiv 𝓘(ℝ, Fin 5 → ℝ) 𝓘(ℝ, ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4)))
      (fun p : rankTwoConeSub ↦ p.1.1) π v
  have hmem : ⟪hodge2 π.1.1, w⟫ = 0 := (mem_range_mfderiv_rankTwoConeSub_iff π w).mp ⟨v, rfl⟩
  change ⟪coneGaussMap π, w⟫ = 0; rw [coneGaussMap_def, bivector_inner_smul_left, hmem, mul_zero]

/-- **Lemma (`lem:Gauss`, Gauss map image)**: `coneGaussMap π` lies in `rankTwoCone` and is
orthogonal to the tangent space of `rankTwoConeSub` at `π`. -/
theorem lemma_gauss_map (π : rankTwoConeSub) :
    coneGaussMap π ∈ rankTwoCone ∧
      ∀ v : Fin 5 → ℝ,
        ⟪coneGaussMap π,
          mfderiv 𝓘(ℝ, Fin 5 → ℝ) 𝓘(ℝ, ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4)))
            (fun p : rankTwoConeSub ↦ p.1.1) π v⟫ = 0 :=
  ⟨coneGaussMap_mem_rankTwoCone π, inner_coneGaussMap_mfderiv_eq_zero π⟩

/-- **Lemma (`lem:Gauss`, normal characterization)**: any nonzero bivector `η` orthogonal to
the tangent space of `rankTwoConeSub` at `π` is a nonzero scalar multiple of `hodge2 π.1.1`,
and hence lies in `rankTwoCone`. -/
theorem lemma_gauss (π : rankTwoConeSub) {η : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))}
    (hη : η ≠ 0)
    (horth : ∀ v : Fin 5 → ℝ,
      ⟪η, mfderiv 𝓘(ℝ, Fin 5 → ℝ) 𝓘(ℝ, ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4)))
        (fun p : rankTwoConeSub ↦ p.1.1) π v⟫ = 0) :
    (∃ c : ℝ, c ≠ 0 ∧ η = c • hodge2 π.1.1) ∧ η ∈ rankTwoCone := by
  let u := hodge2 π.1.1; have hu : u ≠ 0 := hodge2.map_ne_zero_iff.mpr π.1.2
  let c : ℝ := ⟪η, u⟫ / ‖u‖ ^ 2; let w : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4)) := η - c • u
  have huw : ⟪u, w⟫ = 0 := by
    simp only [w, inner_sub_right, bivector_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm η u, c, div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)),
      sub_self]
  obtain ⟨v, hv⟩ := (mem_range_mfderiv_rankTwoConeSub_iff π w).mpr huw
  have hv' : mfderiv 𝓘(ℝ, Fin 5 → ℝ) 𝓘(ℝ, ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4)))
      (fun p : rankTwoConeSub ↦ p.1.1) π v = w := hv
  have hηw : ⟪η, w⟫ = 0 := by rw [← hv']; exact horth v
  have hww : ⟪w, w⟫ = 0 := by
    rw [show ⟪w, w⟫ = ⟪η - c • u, w⟫ from rfl, inner_sub_left, bivector_inner_smul_left,
      hηw, huw]; ring
  have hη_eq : η = c • u := sub_eq_zero.mp (inner_self_eq_zero.mp hww)
  have hc : c ≠ 0 := fun hc0 ↦ hη (by rw [hη_eq, hc0, zero_smul])
  refine ⟨⟨c, hc, hη_eq⟩, mem_rankTwoCone_iff.mpr ⟨hη, ?_⟩⟩
  rw [hη_eq, pluckerForm_smul, pluckerForm_hodge2, π.2, mul_zero]

private lemma span_orthogonal_bivector_of_ortho
    {u w : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))}
    (e : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)))
    {f : Fin 4 → EuclideanSpace ℝ (Fin 4)}
    (he_to_f : ∀ i j : Fin 4,
      ιMulti ℝ 2 ![e i, e j] = (‖f i‖ * ‖f j‖)⁻¹ • wedgeCLM (f i) (f j))
    (h0 : ∀ i j : Fin 4, i = 0 ∨ i = 1 → ⟪u, wedgeCLM (f i) (f j)⟫ = 0)
    (h23_nz : ⟪u, ιMulti ℝ 2 ![e 2, e 3]⟫ ≠ 0) (hperp : ⟪u, w⟫ = 0) :
    w ∈ Submodule.span ℝ {wedgeCLM (f 0) (f 1), wedgeCLM (f 0) (f 2), wedgeCLM (f 0) (f 3),
      wedgeCLM (f 1) (f 2), wedgeCLM (f 1) (f 3)} := by
  have hw_exp : w =
      ⟪w, ιMulti ℝ 2 ![e 0, e 1]⟫ • ιMulti ℝ 2 ![e 0, e 1] +
      ⟪w, ιMulti ℝ 2 ![e 0, e 2]⟫ • ιMulti ℝ 2 ![e 0, e 2] +
      ⟪w, ιMulti ℝ 2 ![e 0, e 3]⟫ • ιMulti ℝ 2 ![e 0, e 3] +
      ⟪w, ιMulti ℝ 2 ![e 1, e 2]⟫ • ιMulti ℝ 2 ![e 1, e 2] +
      ⟪w, ιMulti ℝ 2 ![e 1, e 3]⟫ • ιMulti ℝ 2 ![e 1, e 3] +
      ⟪w, ιMulti ℝ 2 ![e 2, e 3]⟫ • ιMulti ℝ 2 ![e 2, e 3] := by
    refine exteriorPower.ext_inner_ιMulti_two fun x y ↦ ?_
    rw [e.inner_ιMulti_two_eq_sum w x y]
    simp only [inner_add_left, bivector_inner_smul_left, inner_ιMulti_two, ← e.repr_apply_apply]
    ring
  have hc23 : ⟪w, ιMulti ℝ 2 ![e 2, e 3]⟫ = 0 := by
    have hsum : ⟪u, w⟫ = ⟪w, ιMulti ℝ 2 ![e 2, e 3]⟫ * ⟪u, ιMulti ℝ 2 ![e 2, e 3]⟫ := by
      have hp (i j : Fin 4) (hij : i = 0 ∨ i = 1) : ⟪u, ιMulti ℝ 2 ![e i, e j]⟫ = 0 := by
        rw [he_to_f i j, bivector_inner_smul_right, h0 i j hij, mul_zero]
      conv_lhs => rw [hw_exp]
      simp only [inner_add_right, bivector_inner_smul_right, hp 0 1 (Or.inl rfl),
        hp 0 2 (Or.inl rfl), hp 0 3 (Or.inl rfl), hp 1 2 (Or.inr rfl), hp 1 3 (Or.inr rfl),
        mul_zero, zero_add]
    rw [hperp] at hsum; exact (mul_eq_zero.mp hsum.symm).resolve_right h23_nz
  rw [hw_exp, hc23, zero_smul, add_zero]
  let S := Submodule.span ℝ {wedgeCLM (f 0) (f 1), wedgeCLM (f 0) (f 2), wedgeCLM (f 0) (f 3),
    wedgeCLM (f 1) (f 2), wedgeCLM (f 1) (f 3)}
  have hmem (i j : Fin 4) (h : wedgeCLM (f i) (f j) ∈ S) :
      ⟪w, ιMulti ℝ 2 ![e i, e j]⟫ • ιMulti ℝ 2 ![e i, e j] ∈ S := by
    rw [he_to_f i j]; exact S.smul_mem _ (S.smul_mem _ h)
  exact S.add_mem (S.add_mem (S.add_mem (S.add_mem
    (hmem 0 1 (Submodule.subset_span (by simp))) (hmem 0 2 (Submodule.subset_span (by simp))))
    (hmem 0 3 (Submodule.subset_span (by simp)))) (hmem 1 2 (Submodule.subset_span (by simp))))
    (hmem 1 3 (Submodule.subset_span (by simp)))

/-- Explicit orthogonal-frame basis of the 5-dimensional tangent space to `rankTwoConeSub` at
`π = f₀ ∧ f₁`: it equals the span of `f₀∧f₁, f₀∧f₂, f₀∧f₃, f₁∧f₂, f₁∧f₃`. -/
theorem tangentSpace_rankTwoConeSub_eq_span_orthogonalFrame (π : rankTwoConeSub)
    {f : Fin 4 → EuclideanSpace ℝ (Fin 4)} (hf_orth : Pairwise fun i j ↦ ⟪f i, f j⟫ = 0)
    (hf_ne : ∀ i, f i ≠ 0) (hπ : π.1.1 = wedgeCLM (f 0) (f 1)) :
    LinearMap.range (mfderiv 𝓘(ℝ, Fin 5 → ℝ) 𝓘(ℝ, ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4)))
        (fun p : rankTwoConeSub ↦ p.1.1) π).toLinearMap =
      Submodule.span ℝ {wedgeCLM (f 0) (f 1), wedgeCLM (f 0) (f 2), wedgeCLM (f 0) (f 3),
        wedgeCLM (f 1) (f 2), wedgeCLM (f 1) (f 3)} := by
  have hinst : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hvol_pair (i j : Fin 4) :
      ⟪hodge2 π.1.1, wedgeCLM (f i) (f j)⟫ = stdOrientation.volumeForm ![f 0, f 1, f i, f j] := by
    rw [hπ, wedgeCLM_apply, wedgeCLM_apply, inner_hodge2_ιMulti_two hinst]
  have hz_pair (i j : Fin 4) (hij : i = 0 ∨ i = 1) :
      ⟪hodge2 π.1.1, wedgeCLM (f i) (f j)⟫ = 0 := by
    rw [hvol_pair]
    rcases hij with rfl | rfl
    · exact stdOrientation.volumeForm.map_eq_zero_of_eq _ (i := 0) (j := 2) rfl (by decide)
    · exact stdOrientation.volumeForm.map_eq_zero_of_eq _ (i := 1) (j := 2) rfl (by decide)
  refine Submodule.ext fun (w : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))) ↦ ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
  · have hperp : ⟪hodge2 π.1.1, w⟫ = 0 := (mem_range_mfderiv_rankTwoConeSub_iff π w).mp hw
    let u : Fin 4 → EuclideanSpace ℝ (Fin 4) := fun i ↦ ‖f i‖⁻¹ • f i
    have hu : Orthonormal ℝ u := ⟨fun i ↦ by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hf_ne i))],
      fun i j hij ↦ by simp [u, real_inner_smul_left, real_inner_smul_right, hf_orth hij]⟩
    let e := orthonormalBasisOfFour hu; have he_eq := orthonormalBasisOfFour_apply hu
    have he_to_f (i j : Fin 4) :
        ιMulti ℝ 2 ![e i, e j] = (‖f i‖ * ‖f j‖)⁻¹ • wedgeCLM (f i) (f j) := by
      rw [he_eq i, he_eq j, ← wedgeCLM_apply]
      dsimp only [u]; rw [map_smul, map_smul, smul_apply, smul_smul, ← mul_inv, mul_comm ‖f j‖]
    have hvol_nz : stdOrientation.volumeForm ![f 0, f 1, f 2, f 3] ≠ 0 := by
      have hf_eq : ![f 0, f 1, f 2, f 3] = f := funext fun i ↦ by fin_cases i <;> rfl
      rw [← abs_ne_zero, hf_eq,
        stdOrientation.abs_volumeForm_apply_of_pairwise_orthogonal hf_orth]
      exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ norm_ne_zero_iff.mpr (hf_ne i)
    have hι_nz : ⟪hodge2 π.1.1, ιMulti ℝ 2 ![e 2, e 3]⟫ ≠ 0 := by
      rw [he_to_f, bivector_inner_smul_right, hvol_pair]
      exact mul_ne_zero (inv_ne_zero (mul_ne_zero (norm_ne_zero_iff.mpr (hf_ne 2))
        (norm_ne_zero_iff.mpr (hf_ne 3)))) hvol_nz
    exact span_orthogonal_bivector_of_ortho e he_to_f hz_pair hι_nz hperp
  · refine (mem_range_mfderiv_rankTwoConeSub_iff π w).mpr ?_
    refine Submodule.span_induction (p := fun x _ ↦ ⟪hodge2 π.1.1, x⟫ = 0)
      (fun x hx ↦ by
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact hz_pair _ _ (by decide))
      (inner_zero_right _) (fun _ _ _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
      (fun c _ _ hx ↦ by rw [bivector_inner_smul_right, hx, mul_zero]) hw

/-! ### 3. `lem:below` -/

private lemma mfderiv_eq_zero_of_isLocalMin_chart {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin 5 → ℝ) M] {f : M → ℝ} {p₀ : M}
    (hf : MDifferentiableAt 𝓘(ℝ, Fin 5 → ℝ) 𝓘(ℝ) f p₀)
    (hmin : IsLocalMin (writtenInExtChartAt 𝓘(ℝ, Fin 5 → ℝ) 𝓘(ℝ) p₀ f)
      (extChartAt 𝓘(ℝ, Fin 5 → ℝ) p₀ p₀)) :
    mfderiv 𝓘(ℝ, Fin 5 → ℝ) 𝓘(ℝ) f p₀ = 0 := by
  have hfz : fderivWithin ℝ (writtenInExtChartAt 𝓘(ℝ, Fin 5 → ℝ) 𝓘(ℝ) p₀ f)
      (Set.range 𝓘(ℝ, Fin 5 → ℝ)) (extChartAt 𝓘(ℝ, Fin 5 → ℝ) p₀ p₀) = 0 := by
    rw [ModelWithCorners.range_eq_univ (I := 𝓘(ℝ, Fin 5 → ℝ)), fderivWithin_univ,
      IsLocalMin.fderiv_eq_zero hmin]
  rw [hf.mfderiv, hfz, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]

private lemma orth_of_isLocalMin_comp {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin 5 → ℝ) M] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {p₀ : M} {ι : M → F} {φ : F → ℝ} {L : F}
    (hι : MDifferentiableAt 𝓘(ℝ, Fin 5 → ℝ) 𝓘(ℝ, F) ι p₀)
    (hφ : HasFDerivAt φ ((2 : ℝ) • innerSL ℝ (ι p₀ - L)) (ι p₀))
    (hmin : IsLocalMin (writtenInExtChartAt 𝓘(ℝ, Fin 5 → ℝ) 𝓘(ℝ) p₀ (φ ∘ ι))
      (extChartAt 𝓘(ℝ, Fin 5 → ℝ) p₀ p₀)) (v : TangentSpace 𝓘(ℝ, Fin 5 → ℝ) p₀) :
    ⟪L - ι p₀, mfderiv 𝓘(ℝ, Fin 5 → ℝ) 𝓘(ℝ, F) ι p₀ v⟫ = 0 := by
  have hφm : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ) φ (ι p₀) := hφ.differentiableAt.mdifferentiableAt
  have h0 := mfderiv_eq_zero_of_isLocalMin_chart (hφm.comp p₀ hι) hmin
  have hv : (mfderiv 𝓘(ℝ, Fin 5 → ℝ) 𝓘(ℝ) (φ ∘ ι) p₀) v = 0 := by rw [h0]; rfl
  rw [mfderiv_comp p₀ hφm hι, ContinuousLinearMap.comp_apply] at hv
  let w : F := mfderiv 𝓘(ℝ, Fin 5 → ℝ) 𝓘(ℝ, F) ι p₀ v
  have hw : ((2 : ℝ) • innerSL ℝ (ι p₀ - L)) w = 0 :=
    (DFunLike.congr_fun hφ.hasMFDerivAt.mfderiv
      (mfderiv 𝓘(ℝ, Fin 5 → ℝ) 𝓘(ℝ, F) ι p₀ v)).symm.trans hv
  rw [smul_apply, innerSL_apply_apply, smul_eq_mul] at hw
  have hsub : ⟪ι p₀ - L, w⟫ = 0 := by linarith
  change ⟪L - ι p₀, w⟫ = 0
  rwa [← neg_sub L (ι p₀), inner_neg_left, neg_eq_zero] at hsub

private lemma mdifferentiableAt_rankTwoConeSub_val (p : rankTwoConeSub) :
    MDifferentiableAt 𝓘(ℝ, Fin 5 → ℝ) 𝓘(ℝ, ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4)))
      (fun q : rankTwoConeSub ↦ q.1.1) p :=
  ((contMDiff_subtype_val.comp (TauCeti.isImmersionOfComplement_coe_regularLevel le_top
    (fun x _ ↦ contMDiff_pluckerForm_nonzero x) isRegularValue_pluckerForm_nonzero
    finrank_bivector_sub_one).isImmersion.contMDiff) p).mdifferentiableAt (by simp)

/-- Distance from a rank-4 bivector `L` with skew eigenvalues `0 < l₁ ≤ l₂` to the cone
`{π | pluckerForm π = 0}` is at least `l₁`. -/
theorem lemma_below_cone {L : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))}
    (hL : IsRankFourBivector L) {l₁ l₂ : ℝ} (hl₁ : 0 < l₁) (hle : l₁ ≤ l₂)
    (heig : HasSkewEigenvalues L l₁ l₂)
    {π : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))} (hπ : pluckerForm π = 0) :
    l₁ ≤ ‖L - π‖ := by
  obtain ⟨e, l₁', l₂', hl₁', hle', hL_eq, heig'⟩ := exists_orthonormalBasis_skewNormalForm hL
  obtain ⟨rfl, rfl⟩ := skewEigenvalues_unique heig heig' hl₁.le hle hl₁'.le hle'
  let Z : Set (⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))) := {x | pluckerForm x = 0}
  have hZ_closed : IsClosed Z := isClosed_singleton.preimage continuous_pluckerForm
  have h0Z : (0 : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))) ∈ Z := by simp [Z, pluckerForm_def]
  obtain ⟨π₀, hπ₀K, hπ₀_min⟩ := ((isCompact_closedBall L ‖L‖).inter_left hZ_closed).exists_isMinOn
    ⟨0, h0Z, by simp [dist_eq_norm]⟩ (continuous_const.sub continuous_id).norm.continuousOn
  have hπ₀Z : pluckerForm π₀ = 0 := hπ₀K.1
  have hmin_all (x : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))) (hx : pluckerForm x = 0) :
      ‖L - π₀‖ ≤ ‖L - x‖ := by
    by_cases hbx : ‖L - x‖ ≤ ‖L‖
    · exact hπ₀_min ⟨hx, by simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hbx⟩
    · have hle0 : ‖L - π₀‖ ≤ ‖L - 0‖ := hπ₀_min ⟨h0Z, by simp [dist_eq_norm]⟩
      rw [sub_zero] at hle0; exact hle0.trans (le_of_not_ge hbx)
  have hL_norm : ‖L‖ ^ 2 = l₁ ^ 2 + l₂ ^ 2 := by
    rw [hL_eq]; simpa [wedgeCLM_apply] using norm_sq_orthonormalBasis e l₁ l₂
  have hL_plucker : |pluckerForm L| = l₁ * l₂ := by
    rw [hL_eq]
    simpa [wedgeCLM_apply, abs_of_pos hl₁, abs_of_pos (hl₁.trans_le hle)] using
      abs_pluckerForm_orthonormalBasis e l₁ l₂
  let π₁ : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4)) := l₂ • wedgeCLM (e 2) (e 3)
  have hπ₁Z : pluckerForm π₁ = 0 := by
    rw [show π₁ = l₂ • ιMulti ℝ 2 ![e 2, e 3] by simp [π₁, wedgeCLM_apply],
      pluckerForm_smul, pluckerForm_ιMulti, mul_zero]
  have hdist₁ : ‖L - π₁‖ = l₁ := by
    have hsub : L - π₁ = l₁ • ιMulti ℝ 2 ![e 0, e 1] := by rw [hL_eq]; simp [π₁, wedgeCLM_apply]
    have h1 : ‖ιMulti ℝ 2 ![e 0, e 1]‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq,
        inner_ιMulti_two, e.inner_eq_ite]; norm_num
    rw [hsub, norm_smul, Real.norm_of_nonneg hl₁.le, h1, mul_one]
  have hπ₀_ne : π₀ ≠ 0 := fun h0 ↦ by
    have hle1 : ‖L - π₀‖ ≤ ‖L - π₁‖ := hmin_all π₁ hπ₁Z
    rw [h0, sub_zero, hdist₁] at hle1
    have hsq : ‖L‖ ^ 2 ≤ l₁ ^ 2 := sq_le_sq' (by linarith [norm_nonneg L]) hle1
    rw [hL_norm] at hsq; nlinarith [hl₁.trans_le hle]
  let p₀ : rankTwoConeSub := ⟨⟨π₀, hπ₀_ne⟩, hπ₀Z⟩
  let ι : rankTwoConeSub → ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4)) := fun p ↦ p.1.1
  let φ : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4)) → ℝ := fun x ↦ ‖x - L‖ ^ 2
  have hmin_chart :
      IsLocalMin (writtenInExtChartAt 𝓘(ℝ, Fin 5 → ℝ) 𝓘(ℝ) p₀ (φ ∘ ι))
        (extChartAt 𝓘(ℝ, Fin 5 → ℝ) p₀ p₀) :=
    Filter.Eventually.of_forall fun y ↦ by
      simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_model_space_eq_id,
        PartialEquiv.refl_coe, id_eq]
      rw [(extChartAt 𝓘(ℝ, Fin 5 → ℝ) p₀).left_inv (mem_extChartAt_source p₀)]
      change ‖ι p₀ - L‖ ^ 2 ≤ ‖ι ((extChartAt 𝓘(ℝ, Fin 5 → ℝ) p₀).symm y) - L‖ ^ 2
      rw [norm_sub_rev (ι p₀) L, norm_sub_rev (ι ((extChartAt 𝓘(ℝ, Fin 5 → ℝ) p₀).symm y)) L]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (hmin_all _ ((extChartAt 𝓘(ℝ, Fin 5 → ℝ) p₀).symm y).2) 2
  have hφ_fderiv : HasFDerivAt φ ((2 : ℝ) • innerSL ℝ (ι p₀ - L)) (ι p₀) := by
    have hφ_eq : φ = fun x ↦ ⟪x - L, x - L⟫ := by ext x; rw [real_inner_self_eq_norm_sq]
    have hd := HasFDerivAt.inner ℝ ((hasFDerivAt_id π₀).sub_const L)
      ((hasFDerivAt_id π₀).sub_const L)
    rw [hφ_eq]; refine hd.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [id_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, map_sub, smul_apply, sub_apply,
      coe_innerSL_apply, smul_eq_mul]
    rw [inner_sub_left, inner_sub_right, real_inner_comm v π₀, real_inner_comm v L]; ring
  have horth : ∀ v : Fin 5 → ℝ,
      ⟪L - π₀, mfderiv 𝓘(ℝ, Fin 5 → ℝ) 𝓘(ℝ, ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))) ι p₀ v⟫ = 0 :=
    orth_of_isLocalMin_comp (mdifferentiableAt_rankTwoConeSub_val p₀) hφ_fderiv hmin_chart
  have hη_ne : L - π₀ ≠ 0 := fun h0 ↦ isRankFourBivector_iff.mp hL ((sub_eq_zero.mp h0) ▸ hπ₀Z)
  obtain ⟨⟨c, _, hc_eq⟩, _⟩ := lemma_gauss p₀ hη_ne horth
  have hπ₀_orth : ⟪π₀, L - π₀⟫ = 0 := by
    rw [hc_eq, bivector_inner_smul_right, inner_hodge2_self_eq_two_mul_pluckerForm, hπ₀Z]; ring
  have hsum_sq : ‖π₀‖ ^ 2 + ‖L - π₀‖ ^ 2 = l₁ ^ 2 + l₂ ^ 2 := by
    have h1 : ‖L‖ ^ 2 = ‖π₀‖ ^ 2 + ‖L - π₀‖ ^ 2 := by
      conv_lhs => rw [← add_sub_cancel π₀ L]
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hπ₀_orth,
        real_inner_comm π₀ (L - π₀), hπ₀_orth]; ring
    linarith [h1, hL_norm]
  have hplucker_eq : pluckerForm L = c * ‖π₀‖ ^ 2 := by
    have h2 : 2 * pluckerForm L = 2 * c * ‖π₀‖ ^ 2 := by
      rw [← inner_hodge2_self_eq_two_mul_pluckerForm,
        show L = π₀ + c • hodge2 π₀ by rw [← hc_eq]; exact (add_sub_cancel π₀ L).symm,
        map_add, map_smul, hodge2_hodge2, inner_add_left, inner_add_right, inner_add_right,
        bivector_inner_smul_left, bivector_inner_smul_right, bivector_inner_smul_right,
        bivector_inner_smul_left, inner_hodge2_self_eq_two_mul_pluckerForm, hπ₀Z,
        real_inner_comm π₀ (hodge2 π₀), inner_hodge2_self_eq_two_mul_pluckerForm, hπ₀Z,
        inner_hodge2_hodge2, real_inner_self_eq_norm_sq]; ring
    linarith
  have hprod : ‖π₀‖ * ‖L - π₀‖ = l₁ * l₂ := by
    rw [hc_eq, norm_smul, Real.norm_eq_abs, norm_hodge2, ← mul_assoc, mul_comm ‖π₀‖ |c|,
      mul_assoc, ← pow_two, ← abs_of_nonneg (sq_nonneg ‖π₀‖), ← abs_mul, ← hplucker_eq,
      hL_plucker]
  have hpoly : (‖L - π₀‖ ^ 2 - l₁ ^ 2) * (‖L - π₀‖ ^ 2 - l₂ ^ 2) = 0 := by
    linear_combination ‖L - π₀‖ ^ 2 * hsum_sq - (‖π₀‖ * ‖L - π₀‖ + l₁ * l₂) * hprod
  have hl1_sq_le : l₁ ^ 2 ≤ ‖L - π₀‖ ^ 2 := by
    rcases mul_eq_zero.mp hpoly with h | h
    · exact le_of_eq (sub_eq_zero.mp h).symm
    · rw [sub_eq_zero.mp h]; exact pow_le_pow_left₀ hl₁.le hle 2
  exact ((sq_le_sq₀ hl₁.le (norm_nonneg _)).mp hl1_sq_le).trans (hmin_all π hπ)

/-- **Lemma (`lem:below`)**: for any decomposition `L = a ∧ b + A ∧ B` of a rank-4 bivector `L`
with skew eigenvalues `0 < l₁ ≤ l₂`, we have `l₁ ≤ ‖a ∧ b‖`. -/
theorem lemma_below {L : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))}
    (hL : IsRankFourBivector L) {a b A B : EuclideanSpace ℝ (Fin 4)}
    (hdecomp : L = wedgeCLM a b + wedgeCLM A B) {l₁ l₂ : ℝ}
    (hl₁ : 0 < l₁) (hle : l₁ ≤ l₂) (heig : HasSkewEigenvalues L l₁ l₂) :
    l₁ ≤ ‖wedgeCLM a b‖ := by
  rw [show wedgeCLM a b = L - wedgeCLM A B by rw [hdecomp, add_sub_cancel_right]]
  exact lemma_below_cone hL hl₁ hle heig (by simp)

/-- Non-vacuity witness for `lemma_below` on `e₀ ∧ e₁ + 2 • e₂ ∧ e₃`. -/
theorem lemma_below_nonvacuous :
    let e := EuclideanSpace.basisFun (Fin 4) ℝ
    let L := wedgeCLM (e 0) (e 1) + (2 : ℝ) • wedgeCLM (e 2) (e 3)
    IsRankFourBivector L ∧ L = wedgeCLM (e 0) (e 1) + wedgeCLM ((2 : ℝ) • e 2) (e 3) ∧
      (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 2 ∧ HasSkewEigenvalues L 1 2 ∧
      (1 : ℝ) ≤ ‖wedgeCLM (e 0) (e 1)‖ := by
  intro e L
  have hdecomp : L = wedgeCLM (e 0) (e 1) + wedgeCLM ((2 : ℝ) • e 2) (e 3) := by simp [L]
  have hL_norm : L = (1 : ℝ) • ιMulti ℝ 2 ![e 0, e 1] + (2 : ℝ) • ιMulti ℝ 2 ![e 2, e 3] := by
    simp [L, wedgeCLM_apply]
  have hrank : IsRankFourBivector L := by
    rw [isRankFourBivector_iff, ← abs_ne_zero, hL_norm, abs_pluckerForm_orthonormalBasis e 1 2]
    norm_num
  have heig : HasSkewEigenvalues L 1 2 := hL_norm ▸ hasSkewEigenvalues_orthonormalBasis e 1 2
  exact ⟨hrank, hdecomp, zero_lt_one, one_le_two, heig,
    lemma_below hrank hdecomp zero_lt_one one_le_two heig⟩

end Papers.arxiv_2309_14579

end
