module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Bock, Martin S. Andersen,
   "Preconditioner Design via the Bregman Divergence", arXiv:2304.12162,
   https://arxiv.org/abs/2304.12162. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.LogDetDivergenceExt
public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.Analysis.Matrix.SpectralPseudoinverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.LinearAlgebra.Matrix.PseudoinverseProj
public import Mathlib.Analysis.Matrix.Order

/-!
# Shared Definitions for `arxiv-2304.12162`

Core definitions and definitional/`@[simp]` API for Andreas Bock and Martin S. Andersen,
*Preconditioner Design via the Bregman Divergence* (`arXiv:2304.12162`):

1. **Matrix cones, spectral condition number, and induced vector norm**
   (`introduction.tex`, Section 1.2): `hermitianSet`, `posSemidefSet`, `posDefSet`, `cond2`, and
   `weightedNormSq`.
2. **Scaled and unscaled low-rank preconditioners** (`introduction.tex`, Section 1;
   `preconditioning.tex`, Sections 2–3): `scaledMat` ($G = Q^{-1} B Q^{-*}$), `nonscaledPrecond`
   ($\tilde{S}_r = A + B_r$), `scaledPrecond` ($\widehat{S}_r = Q(I + G_r)Q^*$),
   `precondFromFactor` ($\mathcal{P} = Q(I + X)Q^*$), `precondCongruence`
   ($(I + X)^{-1/2} (Q^{-1} S Q^{-*}) (I + X)^{-1/2}$), and `liftedPrecond`
   ($Q(I + G_r + \alpha(I - V_r V_r^*))Q^*$).
3. **Splitting and block-Jacobi preconditioners** (`preconditioning.tex`, Sections 3.1–3.2):
   `splittingAdmissibleSet` and `blockDiagPrecond`.
4. **Range-finder, Nyström, power-range, and single-pass approximations**
   (`preconditioning.tex`, Section 4; `rsvd.tex`, Section 5): `orthProjApprox`, `rangeProjApprox`,
   `nystromApprox`, `powerRangeSketch`, `scaledRandPrecond`, `scaledRandPowerPrecond`,
   `scaledNystromPrecond`, `nonscaledNystromPrecond`, and `singlePassApprox`.
5. **Algebraic preconditioners and 4D-VAR Gauss–Newton Hessian** (`numerical_results.tex`,
   Section 6.1; `var.tex`, Section 6.3): `partialCholeskyPrecond`, `sgsPrecond`, `fourDVarD`,
   `fourDVarL`, `fourDVarR`, `fourDVarH`, and `fourDVarHessian`.

## Source correspondence

- `introduction.tex`: Section 1 (`eq:S_preconditioners`) and Section 1.2 (Notation & Preliminaries).
- `preconditioning.tex`: Sections 2, 3, and 4 (`eq:whSS`, `eq:kappa2_minimisation`,
  `eq:fullrankG`, `eq:whSS_general`, `eq:blkdiag_form`, `eq:range_approximated_matrix`,
  `eq:Nystrom_W`).
- `rsvd.tex`: Section 5 (`eq:Gr_Theta`, `eq:widehatS_practical`, `eq:scaledrandpower`,
  `eq:scaledNys`, `eq:nonscaledNys`, `eq:Gr_Theta:single_pass`).
- `numerical_results.tex` & `var.tex`: Section 6.1 (`P_pchol`, `P_SGS`) and Section 6.3
  (`eq:boldmatrices`, `eq:Schur`).
-/

public section

noncomputable section

open Matrix
open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2304_12162

/-! ### 1. Matrix Cones, Spectral Condition Number, and Weighted Norm -/

section ConesAndNorms

/-- The set `ℍⁿ` of Hermitian `n × n` matrices over `𝕜` (`introduction.tex`, Section 1.2). -/
def hermitianSet (n 𝕜 : Type*) [RCLike 𝕜] : Set (Matrix n n 𝕜) :=
  {A | A.IsHermitian}

theorem hermitianSet_def (n 𝕜 : Type*) [RCLike 𝕜] : hermitianSet n 𝕜 = {A | A.IsHermitian} := by
  rw [hermitianSet]

@[simp]
theorem mem_hermitianSet_iff {n 𝕜 : Type*} [RCLike 𝕜] {A : Matrix n n 𝕜} :
    A ∈ hermitianSet n 𝕜 ↔ A.IsHermitian := by
  rw [hermitianSet_def, Set.mem_ofPred_eq]

/-- The cone `ℍⁿ₊` of Hermitian positive semidefinite `n × n` matrices over `𝕜`
(`introduction.tex`, Section 1.2). -/
def posSemidefSet (n 𝕜 : Type*) [RCLike 𝕜] : Set (Matrix n n 𝕜) :=
  {A | A.PosSemidef}

theorem posSemidefSet_def (n 𝕜 : Type*) [RCLike 𝕜] : posSemidefSet n 𝕜 = {A | A.PosSemidef} := by
  rw [posSemidefSet]

@[simp]
theorem mem_posSemidefSet_iff {n 𝕜 : Type*} [RCLike 𝕜] {A : Matrix n n 𝕜} :
    A ∈ posSemidefSet n 𝕜 ↔ A.PosSemidef := by
  rw [posSemidefSet_def, Set.mem_ofPred_eq]

/-- The cone `ℍⁿ₊₊` of Hermitian positive definite `n × n` matrices over `𝕜`
(`introduction.tex`, Section 1.2). -/
def posDefSet (n 𝕜 : Type*) [RCLike 𝕜] : Set (Matrix n n 𝕜) :=
  {A | A.PosDef}

theorem posDefSet_def (n 𝕜 : Type*) [RCLike 𝕜] : posDefSet n 𝕜 = {A | A.PosDef} := by
  rw [posDefSet]

@[simp]
theorem mem_posDefSet_iff {n 𝕜 : Type*} [RCLike 𝕜] {A : Matrix n n 𝕜} :
    A ∈ posDefSet n 𝕜 ↔ A.PosDef := by
  rw [posDefSet_def, Set.mem_ofPred_eq]

variable {𝕜 n : Type*} [RCLike 𝕜]

/-- The `ℓ₂` condition number `κ₂(A) = ‖A‖₂ ‖A⁻¹‖₂` (`introduction.tex`, Section 1.2). -/
def cond2 [Fintype n] [DecidableEq n] (A : Matrix n n 𝕜) : ℝ :=
  Matrix.l2CondNumber A

theorem cond2_def [Fintype n] [DecidableEq n] (A : Matrix n n 𝕜) :
    cond2 A = Matrix.l2CondNumber A := by
  rw [cond2]

@[simp]
theorem cond2_eq_l2CondNumber [Fintype n] [DecidableEq n] (A : Matrix n n 𝕜) :
    cond2 A = A.l2CondNumber := by
  rw [cond2_def]

/-- The squared `A`-weighted vector norm `‖x‖_A² = Re ⟪x, A x⟫` (`introduction.tex`,
Section 1.2). -/
def weightedNormSq [Fintype n] [DecidableEq n] (A : Matrix n n 𝕜) (x : EuclideanSpace 𝕜 n) : ℝ :=
  RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜

theorem weightedNormSq_def [Fintype n] [DecidableEq n] (A : Matrix n n 𝕜)
    (x : EuclideanSpace 𝕜 n) :
    weightedNormSq A x = RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 := by
  rw [weightedNormSq]

end ConesAndNorms

/-! ### 2. Scaled and Unscaled Low-Rank Preconditioners -/

section Preconditioners

variable {𝕜 n r : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The congruence-scaled semidefinite matrix `G = Q⁻¹ B Q⁻ᴴ` (`introduction.tex`, Section 1). -/
def scaledMat (Q B : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  Q⁻¹ * B * Q⁻¹ᴴ

theorem scaledMat_def (Q B : Matrix n n 𝕜) : scaledMat Q B = Q⁻¹ * B * Q⁻¹ᴴ := by
  rw [scaledMat]

@[simp]
theorem scaledMat_apply (Q B : Matrix n n 𝕜) (i j : n) :
    scaledMat Q B i j = (Q⁻¹ * B * Q⁻¹ᴴ) i j := by
  rw [scaledMat_def]

/-- Congruence scaling preserves positive semidefiniteness: if `B.PosSemidef`, then
`(scaledMat Q B).PosSemidef`. -/
theorem posSemidef_scaledMat (Q : Matrix n n 𝕜) {B : Matrix n n 𝕜} (hB : B.PosSemidef) :
    (scaledMat Q B).PosSemidef := by
  rw [scaledMat_def]; exact hB.mul_mul_conjTranspose_same Q⁻¹

/-- For any invertible matrix `Q`, the Gram product `Q * Qᴴ` is positive definite. -/
theorem posDef_mul_conjTranspose_self_of_isUnit {Q : Matrix n n 𝕜} (hQ : IsUnit Q) :
    (Q * Qᴴ).PosDef := by
  have hQh : IsUnit Qᴴ := by rw [← star_eq_conjTranspose]; exact hQ.star
  simpa [Matrix.mul_one] using
    PosDef.one.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.mpr hQh)

private lemma rightSingularBasis_eigenvector_of_posSemidef {B : Matrix n n 𝕜}
    (hB : B.PosSemidef) (i : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n))) :
    B.toEuclideanLin (B.toEuclideanLin.rightSingularBasis i) =
      ((B.toEuclideanLin.singularValues i : ℝ) : 𝕜) •
        B.toEuclideanLin.rightSingularBasis i := by
  let L := B.toEuclideanLin; let v := L.rightSingularBasis; let σ := L.singularValues i
  rcases (L.singularValues_nonneg i).eq_or_lt with hσ0 | hσpos
  · rw [norm_eq_zero.mp ((L.norm_apply_rightSingularBasis i).trans hσ0.symm), ← hσ0,
      RCLike.ofReal_zero, zero_smul]
  · have hsq : L (L (v i)) = ((σ ^ 2 : ℝ) : 𝕜) • v i := by
      simpa [LinearMap.comp_apply, show LinearMap.adjoint L = L from
        by rw [← toEuclideanLin_conjTranspose_eq_adjoint, hB.isHermitian.eq]] using
        L.adjoint_comp_self_rightSingularBasis i
    let y : EuclideanSpace 𝕜 n := L (v i) - (σ : 𝕜) • v i
    have hy_eq : L y + (σ : 𝕜) • y = 0 := by
      dsimp only [y]; rw [map_sub, map_smul, smul_sub, hsq, smul_smul, ← RCLike.ofReal_mul, ← sq]
      abel
    have hre_nn : 0 ≤ RCLike.re ⟪y, L y⟫_𝕜 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, toLpLin_apply]
      exact hB.re_dotProduct_nonneg y.ofLp
    have hre_sum : RCLike.re ⟪y, L y⟫_𝕜 + σ * ‖y‖ ^ 2 = 0 := by
      have h0 : RCLike.re ⟪y, L y + (σ : 𝕜) • y⟫_𝕜 = 0 := by rw [hy_eq, inner_zero_right, map_zero]
      rwa [inner_add_right, inner_smul_right, map_add, RCLike.mul_re, RCLike.ofReal_re,
        RCLike.ofReal_im, zero_mul, sub_zero, inner_self_eq_norm_sq] at h0
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖y‖])))

private lemma toEuclideanLin_truncatedSVD_rightSingularBasis_aux {B : Matrix n n 𝕜}
    (hB : B.PosSemidef) (k : ℕ) (i : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n))) :
    (B.truncatedSVD k).toEuclideanLin (B.toEuclideanLin.rightSingularBasis i) =
      ((if (i : ℕ) < k then B.toEuclideanLin.singularValues i else 0 : ℝ) : 𝕜) •
        B.toEuclideanLin.rightSingularBasis i := by
  let v := B.toEuclideanLin.rightSingularBasis; let V := v.spanIndices {j | (j : ℕ) < k}
  rw [show toEuclideanLin (B.truncatedSVD k) = B.toEuclideanLin ∘ₗ (V.starProjection : _ →ₗ[𝕜] _)
    from by rw [Matrix.truncatedSVD_def, toEuclideanLin.apply_symm_apply], LinearMap.comp_apply]
  by_cases hi : (i : ℕ) < k
  · rw [ContinuousLinearMap.coe_coe,
      Submodule.starProjection_eq_self_iff.mpr (v.mem_spanIndices_of_mem hi),
      ite_eq_left_iff.mpr (fun h ↦ absurd hi h),
      rightSingularBasis_eigenvector_of_posSemidef hB i]
  · rw [ContinuousLinearMap.coe_coe, (Submodule.starProjection_apply_eq_zero_iff V).mpr
        (v.orthogonal_spanIndices _ ▸ v.mem_spanIndices_of_mem hi),
      map_zero, ite_eq_right_iff.mpr (fun h ↦ absurd h hi), RCLike.ofReal_zero, zero_smul]

private lemma posSemidef_of_eigenbasis_aux {M : Matrix n n 𝕜} {m : ℕ}
    (v : OrthonormalBasis (Fin m) 𝕜 (EuclideanSpace 𝕜 n)) (μ : Fin m → ℝ)
    (hμ_nn : ∀ i, 0 ≤ μ i) (hv : ∀ i, M.toEuclideanLin (v i) = (μ i : 𝕜) • v i) :
    M.PosSemidef := by
  have hsymm : M.toEuclideanLin.IsSymmetric := fun x y ↦ by
    conv_lhs => rw [← v.sum_repr' x, ← v.sum_repr' y]
    conv_rhs => rw [← v.sum_repr' x, ← v.sum_repr' y]
    simp only [map_sum, map_smul, hv, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      RCLike.conj_ofReal, orthonormal_iff_ite.mp v.orthonormal]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      simp only [mul_one, mul_zero, mul_ite, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
  have hHerm : M.IsHermitian := isSymmetric_toEuclideanLin_iff.mp hsymm
  refine PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x ↦ RCLike.nonneg_iff.mpr
    ⟨?_, hHerm.im_star_dotProduct_mulVec_self x⟩
  let y : EuclideanSpace 𝕜 n := WithLp.toLp 2 x
  rw [show RCLike.re (star x ⬝ᵥ M *ᵥ x) = RCLike.re ⟪M.toEuclideanLin y, y⟫_𝕜 from by
      rw [hsymm y y]; simp [y, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm],
    LinearMap.re_inner_apply_self_eq_sum_of_eigenbasis M.toEuclideanLin v hv y]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hμ_nn i) (sq_nonneg _)

/-- The rank-`k` truncated SVD of a positive semidefinite matrix is positive semidefinite. -/
theorem posSemidef_truncatedSVD {B : Matrix n n 𝕜} (hB : B.PosSemidef) (k : ℕ) :
    (B.truncatedSVD k).PosSemidef :=
  posSemidef_of_eigenbasis_aux B.toEuclideanLin.rightSingularBasis
    (fun i ↦ if (i : ℕ) < k then B.toEuclideanLin.singularValues i else 0)
    (fun i ↦ by split_ifs; exacts [B.toEuclideanLin.singularValues_nonneg i, le_rfl])
    (toEuclideanLin_truncatedSVD_rightSingularBasis_aux hB k)

/-- The unscaled low-rank preconditioner `S̃_r = A + B_r` (`eq:S_preconditioners:nonscaled`),
where `B_r = B.truncatedSVD k` is the rank-`k` truncated SVD of `B`. -/
def nonscaledPrecond (A B : Matrix n n 𝕜) (k : ℕ) : Matrix n n 𝕜 :=
  A + B.truncatedSVD k

theorem nonscaledPrecond_def (A B : Matrix n n 𝕜) (k : ℕ) :
    nonscaledPrecond A B k = A + B.truncatedSVD k := by
  rw [nonscaledPrecond]

@[simp]
theorem nonscaledPrecond_apply (A B : Matrix n n 𝕜) (k : ℕ) (i j : n) :
    nonscaledPrecond A B k i j = (A + B.truncatedSVD k) i j := by
  rw [nonscaledPrecond_def]

/-- The congruence-scaled low-rank preconditioner `Ŝ_r = Q (I + G_r) Qᴴ`
(`eq:S_preconditioners:scaled`), where `G = Q⁻¹ B Q⁻ᴴ` and `G_r = G.truncatedSVD k`. -/
def scaledPrecond (Q B : Matrix n n 𝕜) (k : ℕ) : Matrix n n 𝕜 :=
  Q * (1 + (scaledMat Q B).truncatedSVD k) * Qᴴ

theorem scaledPrecond_def (Q B : Matrix n n 𝕜) (k : ℕ) :
    scaledPrecond Q B k = Q * (1 + (scaledMat Q B).truncatedSVD k) * Qᴴ := by
  rw [scaledPrecond]

@[simp]
theorem scaledPrecond_apply (Q B : Matrix n n 𝕜) (k : ℕ) (i j : n) :
    scaledPrecond Q B k i j = (Q * (1 + (scaledMat Q B).truncatedSVD k) * Qᴴ) i j := by
  rw [scaledPrecond_def]

/-- Parametric preconditioner `𝒫 = Q (I + X) Qᴴ` (`eq:P_choice`, `eq:kappa2_minimisation:P`). -/
def precondFromFactor (Q X : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  Q * (1 + X) * Qᴴ

theorem precondFromFactor_def (Q X : Matrix n n 𝕜) :
    precondFromFactor Q X = Q * (1 + X) * Qᴴ := by
  rw [precondFromFactor]

@[simp]
theorem precondFromFactor_apply (Q X : Matrix n n 𝕜) (i j : n) :
    precondFromFactor Q X i j = (Q * (1 + X) * Qᴴ) i j := by
  rw [precondFromFactor_def]

theorem scaledPrecond_eq_precondFromFactor (Q B : Matrix n n 𝕜) (k : ℕ) :
    scaledPrecond Q B k = precondFromFactor Q ((scaledMat Q B).truncatedSVD k) := by
  rw [scaledPrecond_def, precondFromFactor_def]

/-- The Hermitian similarity representative `(I + X)⁻¹/² (Q⁻¹ S Q⁻ᴴ) (I + X)⁻¹/²` of the
preconditioned operator `𝒫⁻¹ S` for `𝒫 = Q (I + X) Qᴴ`. -/
def precondCongruence (Q X S : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  (CFC.sqrt (1 + X))⁻¹ * (Q⁻¹ * S * Q⁻¹ᴴ) * (CFC.sqrt (1 + X))⁻¹

theorem precondCongruence_def (Q X S : Matrix n n 𝕜) :
    precondCongruence Q X S =
      (CFC.sqrt (1 + X))⁻¹ * (Q⁻¹ * S * Q⁻¹ᴴ) * (CFC.sqrt (1 + X))⁻¹ := by
  rw [precondCongruence]

@[simp]
theorem precondCongruence_apply (Q X S : Matrix n n 𝕜) (i j : n) :
    precondCongruence Q X S i j =
      ((CFC.sqrt (1 + X))⁻¹ * (Q⁻¹ * S * Q⁻¹ᴴ) * (CFC.sqrt (1 + X))⁻¹) i j := by
  rw [precondCongruence_def]

/-- The full-rank lifted preconditioner `Q (I + G_r + α (I - V_r V_rᴴ)) Qᴴ` (`eq:fullrankG`),
where `V_r : Matrix n r 𝕜` has orthonormal columns spanning the dominant `r`-subspace. -/
def liftedPrecond [Fintype r] (Q G : Matrix n n 𝕜) (V : Matrix n r 𝕜) (k : ℕ) (α : ℝ) :
    Matrix n n 𝕜 :=
  Q * (1 + G.truncatedSVD k + (α : 𝕜) • (1 - V * Vᴴ)) * Qᴴ

theorem liftedPrecond_def [Fintype r] (Q G : Matrix n n 𝕜) (V : Matrix n r 𝕜) (k : ℕ) (α : ℝ) :
    liftedPrecond Q G V k α = Q * (1 + G.truncatedSVD k + (α : 𝕜) • (1 - V * Vᴴ)) * Qᴴ := by
  rw [liftedPrecond]

@[simp]
theorem liftedPrecond_apply [Fintype r] (Q G : Matrix n n 𝕜) (V : Matrix n r 𝕜) (k : ℕ) (α : ℝ)
    (i j : n) :
    liftedPrecond Q G V k α i j =
      ((Q * (1 + G.truncatedSVD k + (α : 𝕜) • (1 - V * Vᴴ)) * Qᴴ : Matrix n n 𝕜)) i j := by
  rw [liftedPrecond_def]

end Preconditioners

/-! ### 3. Splitting and Block-Jacobi Preconditioners -/

section SplittingAndBlockJacobi

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The admissible set `{X : Matrix n n 𝕜 | ∃ V ∈ 𝒞, ∃ W : Matrix n n 𝕜, W.IsHermitian ∧
W.rank ≤ r ∧ X = V + W}` for the general splitting problem (`eq:whSS_general`). -/
def splittingAdmissibleSet {n : Type*} [Fintype n] (𝒞 : Set (Matrix n n 𝕜)) (r : ℕ) :
    Set (Matrix n n 𝕜) :=
  {X | ∃ V ∈ 𝒞, ∃ W : Matrix n n 𝕜, W.IsHermitian ∧ W.rank ≤ r ∧ X = V + W}

theorem splittingAdmissibleSet_def {n : Type*} [Fintype n] (𝒞 : Set (Matrix n n 𝕜)) (r : ℕ) :
    splittingAdmissibleSet 𝒞 r =
      {X | ∃ V ∈ 𝒞, ∃ W : Matrix n n 𝕜, W.IsHermitian ∧ W.rank ≤ r ∧ X = V + W} := by
  rw [splittingAdmissibleSet]

@[simp]
theorem mem_splittingAdmissibleSet_iff {n : Type*} [Fintype n]
    {𝒞 : Set (Matrix n n 𝕜)} {r : ℕ} {X : Matrix n n 𝕜} :
    X ∈ splittingAdmissibleSet 𝒞 r ↔
      ∃ V ∈ 𝒞, ∃ W : Matrix n n 𝕜, W.IsHermitian ∧ W.rank ≤ r ∧ X = V + W := by
  rw [splittingAdmissibleSet_def, Set.mem_ofPred_eq]

/-- Block-diagonal preconditioner `blkdiag(D₁, …, D_b)` (`eq:blkdiag_form`) represented via
`Matrix.blockDiagonal'`. -/
def blockDiagPrecond {ι : Type*} {α : ι → Type*} [DecidableEq ι]
    (D : ∀ i, Matrix (α i) (α i) 𝕜) : Matrix (Σ i, α i) (Σ i, α i) 𝕜 :=
  Matrix.blockDiagonal' D

theorem blockDiagPrecond_def {ι : Type*} {α : ι → Type*} [DecidableEq ι]
    (D : ∀ i, Matrix (α i) (α i) 𝕜) :
    blockDiagPrecond D = Matrix.blockDiagonal' D := by
  rw [blockDiagPrecond]

@[simp]
theorem blockDiagPrecond_apply_eq {ι : Type*} {α : ι → Type*} [DecidableEq ι]
    (D : ∀ i, Matrix (α i) (α i) 𝕜) (i : ι) (a b : α i) :
    blockDiagPrecond D ⟨i, a⟩ ⟨i, b⟩ = D i a b := by
  rw [blockDiagPrecond_def, Matrix.blockDiagonal'_apply_eq]

@[simp]
theorem blockDiagPrecond_apply_ne {ι : Type*} {α : ι → Type*} [DecidableEq ι]
    (D : ∀ i, Matrix (α i) (α i) 𝕜) {i j : ι}
    (a : α i) (b : α j) (h : i ≠ j) :
    blockDiagPrecond D ⟨i, a⟩ ⟨j, b⟩ = 0 := by
  rw [blockDiagPrecond_def, Matrix.blockDiagonal'_apply_ne D a b h]

end SplittingAndBlockJacobi

/-! ### 4. Range-Finder, Nyström, Power-Range, and Single-Pass Approximations -/

section RandomizedAndNystrom

variable {𝕜 n k : Type*} [RCLike 𝕜] [Fintype n]

/-- Two-sided orthogonal projection approximation `Θ Θᴴ H Θ Θᴴ` (`eq:range_approximated_matrix`,
`eq:Gr_Theta`) for an orthonormal-column matrix `Θ : Matrix n k 𝕜`. -/
def orthProjApprox [Fintype k] (Θ : Matrix n k 𝕜) (H : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  (Θ * Θᴴ) * H * (Θ * Θᴴ)

theorem orthProjApprox_def [Fintype k] (Θ : Matrix n k 𝕜) (H : Matrix n n 𝕜) :
    orthProjApprox Θ H = (Θ * Θᴴ) * H * (Θ * Θᴴ) := by
  rw [orthProjApprox]

@[simp]
theorem orthProjApprox_apply [Fintype k] (Θ : Matrix n k 𝕜) (H : Matrix n n 𝕜) (i j : n) :
    orthProjApprox Θ H i j = ((Θ * Θᴴ) * H * (Θ * Θᴴ)) i j := by
  rw [orthProjApprox_def]

/-- Real range-projector approximation `P_Y H P_Y` where `P_Y = Y.pinvProjLeft = Y Y⁺`
(`eq:range_approximated_matrix` over `ℝ`, matching `GaussianRangeFinder.lean`). -/
def rangeProjApprox [Fintype k] (Y : Matrix n k ℝ) (H : Matrix n n ℝ) : Matrix n n ℝ :=
  Y.pinvProjLeft * H * Y.pinvProjLeft

theorem rangeProjApprox_def [Fintype k] (Y : Matrix n k ℝ) (H : Matrix n n ℝ) :
    rangeProjApprox Y H = Y.pinvProjLeft * H * Y.pinvProjLeft := by
  rw [rangeProjApprox]

@[simp]
theorem rangeProjApprox_apply [Fintype k] (Y : Matrix n k ℝ) (H : Matrix n n ℝ) (i j : n) :
    rangeProjApprox Y H i j = (Y.pinvProjLeft * H * Y.pinvProjLeft) i j := by
  rw [rangeProjApprox_def]

/-- The Nyström approximation `H^Nys⟨Ω⟩ = (H Ω) (Ωᴴ H Ω)⁺ (H Ω)ᴴ` (`prop:frob_minimiser`,
`eq:Nystrom_W`) using `Matrix.hermitianPseudoInverse` over `[RCLike 𝕜]`. -/
def nystromApprox [Fintype k] [DecidableEq k] (H : Matrix n n 𝕜) (Ω : Matrix n k 𝕜) :
    Matrix n n 𝕜 :=
  (H * Ω) * (Ωᴴ * H * Ω).hermitianPseudoInverse * (H * Ω)ᴴ

theorem nystromApprox_def [Fintype k] [DecidableEq k] (H : Matrix n n 𝕜) (Ω : Matrix n k 𝕜) :
    nystromApprox H Ω = (H * Ω) * (Ωᴴ * H * Ω).hermitianPseudoInverse * (H * Ω)ᴴ := by
  rw [nystromApprox]

@[simp]
theorem nystromApprox_apply [Fintype k] [DecidableEq k] (H : Matrix n n 𝕜) (Ω : Matrix n k 𝕜)
    (i j : n) :
    nystromApprox H Ω i j = ((H * Ω) * (Ωᴴ * H * Ω).hermitianPseudoInverse * (H * Ω)ᴴ) i j := by
  rw [nystromApprox_def]

/-- Power-range sketch `Y = (G Gᴴ)^q G Ω` (`rsvd.tex`, line 161). -/
def powerRangeSketch [DecidableEq n] (G : Matrix n n 𝕜) (Ω : Matrix n k 𝕜) (q : ℕ) :
    Matrix n k 𝕜 :=
  ((G * Gᴴ) ^ q * G) * Ω

theorem powerRangeSketch_def [DecidableEq n] (G : Matrix n n 𝕜) (Ω : Matrix n k 𝕜)
    (q : ℕ) :
    powerRangeSketch G Ω q = ((G * Gᴴ) ^ q * G) * Ω := by
  rw [powerRangeSketch]

@[simp]
theorem powerRangeSketch_zero [DecidableEq n] (G : Matrix n n 𝕜) (Ω : Matrix n k 𝕜) :
    powerRangeSketch G Ω 0 = G * Ω := by
  rw [powerRangeSketch_def, pow_zero, Matrix.one_mul]

/-- Randomised SVD scaled preconditioner `Ŝ⟨Ω⟩ = Q (I + G⟨Ω⟩) Qᵀ` (`eq:widehatS_practical`). -/
def scaledRandPrecond [Fintype k] [DecidableEq n] (Q B : Matrix n n ℝ) (Ω : Matrix n k ℝ) :
    Matrix n n ℝ :=
  Q * (1 + rangeProjApprox (scaledMat Q B * Ω) (scaledMat Q B)) * Qᵀ

theorem scaledRandPrecond_def [Fintype k] [DecidableEq n] (Q B : Matrix n n ℝ) (Ω : Matrix n k ℝ) :
    scaledRandPrecond Q B Ω =
      Q * (1 + rangeProjApprox (scaledMat Q B * Ω) (scaledMat Q B)) * Qᵀ := by
  rw [scaledRandPrecond]

/-- Randomised power-range scaled preconditioner `Ŝ⟨Ω^q⟩` (`eq:scaledrandpower`). -/
def scaledRandPowerPrecond [Fintype k] [DecidableEq n] (Q B : Matrix n n ℝ) (Ω : Matrix n k ℝ)
    (q : ℕ) : Matrix n n ℝ :=
  Q * (1 + rangeProjApprox (powerRangeSketch (scaledMat Q B) Ω q) (scaledMat Q B)) * Qᵀ

theorem scaledRandPowerPrecond_def [Fintype k] [DecidableEq n] (Q B : Matrix n n ℝ)
    (Ω : Matrix n k ℝ) (q : ℕ) :
    scaledRandPowerPrecond Q B Ω q =
      Q * (1 + rangeProjApprox (powerRangeSketch (scaledMat Q B) Ω q) (scaledMat Q B)) * Qᵀ := by
  rw [scaledRandPowerPrecond]

/-- Scaled Nyström preconditioner `Ŝ^Nys⟨Θ⟩ = Q (I + G^Nys⟨Θ⟩) Qᴴ` (`eq:scaledNys`). -/
def scaledNystromPrecond [Fintype k] [DecidableEq k] [DecidableEq n] (Q B : Matrix n n 𝕜)
    (Θ : Matrix n k 𝕜) : Matrix n n 𝕜 :=
  Q * (1 + nystromApprox (scaledMat Q B) Θ) * Qᴴ

theorem scaledNystromPrecond_def [Fintype k] [DecidableEq k] [DecidableEq n] (Q B : Matrix n n 𝕜)
    (Θ : Matrix n k 𝕜) :
    scaledNystromPrecond Q B Θ = Q * (1 + nystromApprox (scaledMat Q B) Θ) * Qᴴ := by
  rw [scaledNystromPrecond]

/-- Unscaled Nyström preconditioner `S̃^Nys⟨Θ⟩ = A + B^Nys⟨Θ⟩` (`eq:nonscaledNys`). -/
def nonscaledNystromPrecond [Fintype k] [DecidableEq k] (A B : Matrix n n 𝕜) (Θ : Matrix n k 𝕜) :
    Matrix n n 𝕜 :=
  A + nystromApprox B Θ

theorem nonscaledNystromPrecond_def [Fintype k] [DecidableEq k] (A B : Matrix n n 𝕜)
    (Θ : Matrix n k 𝕜) :
    nonscaledNystromPrecond A B Θ = A + nystromApprox B Θ := by
  rw [nonscaledNystromPrecond]

/-- Single-pass randomised SVD approximation `Θ (Θᴴ G Ω (Θᴴ Ω)⁻¹) Θᴴ`
(`eq:Gr_Theta:single_pass`, `rsvd.tex` line 218). -/
def singlePassApprox [Fintype k] [DecidableEq k] (Θ : Matrix n k 𝕜) (G : Matrix n n 𝕜)
    (Ω : Matrix n k 𝕜) : Matrix n n 𝕜 :=
  Θ * ((Θᴴ * G * Ω) * (Θᴴ * Ω)⁻¹) * Θᴴ

theorem singlePassApprox_def [Fintype k] [DecidableEq k] (Θ : Matrix n k 𝕜) (G : Matrix n n 𝕜)
    (Ω : Matrix n k 𝕜) :
    singlePassApprox Θ G Ω = Θ * ((Θᴴ * G * Ω) * (Θᴴ * Ω)⁻¹) * Θᴴ := by
  rw [singlePassApprox]

end RandomizedAndNystrom

/-! ### 5. Algebraic Preconditioners and 4D-VAR Gauss–Newton Hessian -/

section AlgebraicAndFourDVar

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Partial Cholesky block preconditioner (`numerical_results.tex`, Section 6.1):
`P_pchol = [[F₁₁, 0], [F₂₁, I]] * [[I, 0], [0, D_Schur]] * [[F₁₁ᴴ, F₂₁ᴴ], [0, I]]`. -/
def partialCholeskyPrecond {r m : Type*} [Fintype r] [DecidableEq r] [Fintype m] [DecidableEq m]
    (F₁₁ : Matrix r r 𝕜) (F₂₁ : Matrix m r 𝕜) (DSchur : Matrix m m 𝕜) :
    Matrix (r ⊕ m) (r ⊕ m) 𝕜 :=
  fromBlocks F₁₁ 0 F₂₁ 1 * fromBlocks 1 0 0 DSchur * fromBlocks F₁₁ᴴ F₂₁ᴴ 0 1

theorem partialCholeskyPrecond_def {r m : Type*} [Fintype r] [DecidableEq r] [Fintype m]
    [DecidableEq m] (F₁₁ : Matrix r r 𝕜) (F₂₁ : Matrix m r 𝕜) (DSchur : Matrix m m 𝕜) :
    partialCholeskyPrecond F₁₁ F₂₁ DSchur =
      fromBlocks F₁₁ 0 F₂₁ 1 * fromBlocks 1 0 0 DSchur * fromBlocks F₁₁ᴴ F₂₁ᴴ 0 1 := by
  rw [partialCholeskyPrecond]

/-- Symmetric Gauss–Seidel (SGS) preconditioner `P_SGS = (D + L) D⁻¹ (D + U)`
(`numerical_results.tex`, Section 6.1). -/
def sgsPrecond {n : Type*} [Fintype n] [DecidableEq n] (D L U : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  (D + L) * D⁻¹ * (D + U)

theorem sgsPrecond_def {n : Type*} [Fintype n] [DecidableEq n] (D L U : Matrix n n 𝕜) :
    sgsPrecond D L U = (D + L) * D⁻¹ * (D + U) := by
  rw [sgsPrecond]

/-- Background and model-error covariance block matrix `𝐃 = blkdiag(B, Q₁, …, Q_N)`
(`eq:boldmatrices`) indexed over `Fin (N + 1) × Fin n`. -/
def fourDVarD (N n : ℕ) (B : Matrix (Fin n) (Fin n) ℝ)
    (Q : Fin N → Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (N + 1) × Fin n) (Fin (N + 1) × Fin n) ℝ :=
  Matrix.of fun ⟨i, a⟩ ⟨j, b⟩ ↦
    if i = j then Fin.cases B Q i a b else 0

theorem fourDVarD_def (N n : ℕ) (B : Matrix (Fin n) (Fin n) ℝ)
    (Q : Fin N → Matrix (Fin n) (Fin n) ℝ) :
    fourDVarD N n B Q =
      Matrix.of fun ⟨i, a⟩ ⟨j, b⟩ ↦
        if i = j then Fin.cases B Q i a b else 0 := by
  rw [fourDVarD]

@[simp]
theorem fourDVarD_apply_eq (N n : ℕ) (B : Matrix (Fin n) (Fin n) ℝ)
    (Q : Fin N → Matrix (Fin n) (Fin n) ℝ) (i : Fin (N + 1)) (a b : Fin n) :
    fourDVarD N n B Q ⟨i, a⟩ ⟨i, b⟩ = Fin.cases B Q i a b := by
  simp [fourDVarD_def]

@[simp]
theorem fourDVarD_apply_ne (N n : ℕ) (B : Matrix (Fin n) (Fin n) ℝ)
    (Q : Fin N → Matrix (Fin n) (Fin n) ℝ) {i j : Fin (N + 1)} (h : i ≠ j) (a b : Fin n) :
    fourDVarD N n B Q ⟨i, a⟩ ⟨j, b⟩ = 0 := by
  simp [fourDVarD_def, h]

/-- Forward-propagation block lower bidiagonal matrix `𝐋` (`eq:boldmatrices`): `I` on the block
diagonal and `-M_i` on the first block subdiagonal (`i = j + 1`). -/
def fourDVarL (N n : ℕ) (M : Fin N → Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (N + 1) × Fin n) (Fin (N + 1) × Fin n) ℝ :=
  Matrix.of fun ⟨i, a⟩ ⟨j, b⟩ ↦
    if i = j then (1 : Matrix (Fin n) (Fin n) ℝ) a b
    else if h : ∃ k : Fin N, i = k.succ ∧ j = k.castSucc then
      -(M (Classical.choose h) a b)
    else 0

theorem fourDVarL_def (N n : ℕ) (M : Fin N → Matrix (Fin n) (Fin n) ℝ) :
    fourDVarL N n M =
      Matrix.of fun ⟨i, a⟩ ⟨j, b⟩ ↦
        if i = j then (1 : Matrix (Fin n) (Fin n) ℝ) a b
        else if h : ∃ k : Fin N, i = k.succ ∧ j = k.castSucc then
          -(M (Classical.choose h) a b)
        else 0 := by
  rw [fourDVarL]

@[simp]
theorem fourDVarL_apply_diag (N n : ℕ) (M : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (i : Fin (N + 1)) (a b : Fin n) :
    fourDVarL N n M ⟨i, a⟩ ⟨i, b⟩ = (1 : Matrix (Fin n) (Fin n) ℝ) a b := by
  simp [fourDVarL_def]

@[simp]
theorem fourDVarL_apply_subdiag (N n : ℕ) (M : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (k : Fin N) (a b : Fin n) :
    fourDVarL N n M ⟨k.succ, a⟩ ⟨k.castSucc, b⟩ = -(M k a b) := by
  have hne : k.succ ≠ k.castSucc := fun h ↦ by
    have := congrArg Fin.val h
    simp at this
  have hex : ∃ k' : Fin N, k.succ = k'.succ ∧ k.castSucc = k'.castSucc := ⟨k, rfl, rfl⟩
  have hch : Classical.choose hex = k := by
    have hk := (Classical.choose_spec hex).1
    exact Fin.succ_injective _ hk.symm
  simp only [fourDVarL_def, of_apply, hne, ↓reduceIte, hex, ↓reduceDIte, hch]

@[simp]
theorem fourDVarL_apply_of_ne (N n : ℕ) (M : Fin N → Matrix (Fin n) (Fin n) ℝ)
    {i j : Fin (N + 1)} (hij : i ≠ j)
    (hsub : ¬ ∃ k : Fin N, i = k.succ ∧ j = k.castSucc) (a b : Fin n) :
    fourDVarL N n M ⟨i, a⟩ ⟨j, b⟩ = 0 := by
  simp [fourDVarL_def, hij, hsub]

/-- Observation-error covariance block diagonal matrix `𝐑 = blkdiag(R₀, …, R_N)`
(`eq:boldmatrices`). -/
def fourDVarR (N m : ℕ) (R : Fin (N + 1) → Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin (N + 1) × Fin m) (Fin (N + 1) × Fin m) ℝ :=
  Matrix.of fun ⟨i, a⟩ ⟨j, b⟩ ↦
    if i = j then R i a b else 0

theorem fourDVarR_def (N m : ℕ) (R : Fin (N + 1) → Matrix (Fin m) (Fin m) ℝ) :
    fourDVarR N m R =
      Matrix.of fun ⟨i, a⟩ ⟨j, b⟩ ↦
        if i = j then R i a b else 0 := by
  rw [fourDVarR]

@[simp]
theorem fourDVarR_apply_eq (N m : ℕ) (R : Fin (N + 1) → Matrix (Fin m) (Fin m) ℝ)
    (i : Fin (N + 1)) (a b : Fin m) :
    fourDVarR N m R ⟨i, a⟩ ⟨i, b⟩ = R i a b := by
  simp [fourDVarR_def]

@[simp]
theorem fourDVarR_apply_ne (N m : ℕ) (R : Fin (N + 1) → Matrix (Fin m) (Fin m) ℝ)
    {i j : Fin (N + 1)} (h : i ≠ j) (a b : Fin m) :
    fourDVarR N m R ⟨i, a⟩ ⟨j, b⟩ = 0 := by
  simp [fourDVarR_def, h]

/-- Linearised observation block diagonal matrix `𝐇 = blkdiag(H₀, …, H_N)` (`eq:boldmatrices`). -/
def fourDVarH (N m n : ℕ) (H : Fin (N + 1) → Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin (N + 1) × Fin m) (Fin (N + 1) × Fin n) ℝ :=
  Matrix.of fun ⟨i, a⟩ ⟨j, b⟩ ↦
    if i = j then H i a b else 0

theorem fourDVarH_def (N m n : ℕ) (H : Fin (N + 1) → Matrix (Fin m) (Fin n) ℝ) :
    fourDVarH N m n H =
      Matrix.of fun ⟨i, a⟩ ⟨j, b⟩ ↦
        if i = j then H i a b else 0 := by
  rw [fourDVarH]

@[simp]
theorem fourDVarH_apply_eq (N m n : ℕ) (H : Fin (N + 1) → Matrix (Fin m) (Fin n) ℝ)
    (i : Fin (N + 1)) (a : Fin m) (b : Fin n) :
    fourDVarH N m n H ⟨i, a⟩ ⟨i, b⟩ = H i a b := by
  simp [fourDVarH_def]

@[simp]
theorem fourDVarH_apply_ne (N m n : ℕ) (H : Fin (N + 1) → Matrix (Fin m) (Fin n) ℝ)
    {i j : Fin (N + 1)} (h : i ≠ j) (a : Fin m) (b : Fin n) :
    fourDVarH N m n H ⟨i, a⟩ ⟨j, b⟩ = 0 := by
  simp [fourDVarH_def, h]

/-- The 4D-VAR Gauss–Newton Hessian `𝐒 = 𝐋ᵀ 𝐃⁻¹ 𝐋 + 𝐇ᵀ 𝐑⁻¹ 𝐇` (`eq:Schur`). -/
def fourDVarHessian (N m n : ℕ) (B : Matrix (Fin n) (Fin n) ℝ)
    (Q : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (M : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (R : Fin (N + 1) → Matrix (Fin m) (Fin m) ℝ)
    (H : Fin (N + 1) → Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin (N + 1) × Fin n) (Fin (N + 1) × Fin n) ℝ :=
  (fourDVarL N n M)ᵀ * (fourDVarD N n B Q)⁻¹ * fourDVarL N n M +
    (fourDVarH N m n H)ᵀ * (fourDVarR N m R)⁻¹ * fourDVarH N m n H

theorem fourDVarHessian_def (N m n : ℕ) (B : Matrix (Fin n) (Fin n) ℝ)
    (Q : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (M : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (R : Fin (N + 1) → Matrix (Fin m) (Fin m) ℝ)
    (H : Fin (N + 1) → Matrix (Fin m) (Fin n) ℝ) :
    fourDVarHessian N m n B Q M R H =
      (fourDVarL N n M)ᵀ * (fourDVarD N n B Q)⁻¹ * fourDVarL N n M +
        (fourDVarH N m n H)ᵀ * (fourDVarR N m R)⁻¹ * fourDVarH N m n H := by
  rw [fourDVarHessian]

end AlgebraicAndFourDVar

end Papers.arxiv_2304_12162

end
