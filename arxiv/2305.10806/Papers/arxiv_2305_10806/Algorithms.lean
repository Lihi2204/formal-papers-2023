module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quirin Aumann, Steffen W. R. Werner,
   "Adaptive choice of near-optimal expansion points for interpolation-based
   structure-preserving model reduction", arXiv:2305.10806, https://arxiv.org/abs/2305.10806,
   DOI: https://doi.org/10.1007/s10444-024-10166-z. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import Papers.arxiv_2305_10806.StructuredProjection
public import Papers.arxiv_2305_10806.LoewnerRealization
public import Papers.arxiv_2305_10806.StructuredSystems

import Mathlib.Analysis.Analytic.Constructions

/-!
# Adaptive Structured Model Reduction Algorithms: SPTF-IRKA and StrAIKA

Formalization of Sections 3.1, 3.2, and a Section 4 time-delay witness of Aumann & Werner
(`arXiv:2305.10806`): orthogonal Krylov bases, `SPTF-IRKA`, `[Re V, Im V]` realification,
`StrAIKA` region filtering, pole dominance, Erratum 4, and adaptive order selection.

## Main declarations

* `Papers.arxiv_2305_10806.rightKrylovBasis`, `Papers.arxiv_2305_10806.leftKrylovBasis`,
  `Papers.arxiv_2305_10806.exists_orthKrylovBases`,
  `Papers.arxiv_2305_10806.projection_bitangential_hermite_interp`.
* `Papers.arxiv_2305_10806.sptfirkaStep`, `Papers.arxiv_2305_10806.sptfirkaStepLiteral`,
  `Papers.arxiv_2305_10806.sptfirka_step_preserves_structure_and_interp`,
  `Papers.arxiv_2305_10806.sptfirka_fixedPoint_interpolates`,
  `Papers.arxiv_2305_10806.realifyPairMatrix`,
  `Papers.arxiv_2305_10806.sptfirka_realify_real_and_interp`,
  `Papers.arxiv_2305_10806.exists_real_orthKrylovBases`.
* `Papers.arxiv_2305_10806.unionClosedIntervals`,
  `Papers.arxiv_2305_10806.regionFilterFinset`, `Papers.arxiv_2305_10806.poleDominance`,
  `Papers.arxiv_2305_10806.poleDominance_eq_zero_iff`,
  `Papers.arxiv_2305_10806.poleDominanceSwapped`,
  `Papers.arxiv_2305_10806.erratum_poleDominance_swapped_eigenvectors_disproof`,
  `Papers.arxiv_2305_10806.straikaSelectIndices`,
  `Papers.arxiv_2305_10806.straika_step_soundness`,
  `Papers.arxiv_2305_10806.straika_realify_step_soundness`,
  `Papers.arxiv_2305_10806.straika_timeDelay_joint_witness_fin_two`.

## Source correspondence & formalization notes

* `main.tex` (`arXiv:2305.10806`): Sections 3.1
  (`\label{sec:sptfirka}`, `L904-1033`) and 3.2 (`\label{sec:straika}`, `L1036-1328`).
* **Mirror-update discrepancy (`main.tex:961`, `1117`)**: Algorithms 2–3 write `-λ_j`
  (`sptfirkaStepLiteral`) instead of the imaginary-axis mirror `-star λ_j` (`sptfirkaStep`).
* **Pole-dominance discrepancy (`eqn:dom`, `main.tex:1314`)**: Swapped `(C_L y_j)(x_jᴴ B_L)` vs
  true `(C_L x_j)(y_jᴴ B_L)` (`poleDominance`,
  `erratum_poleDominance_swapped_eigenvectors_disproof`).
-/

public section

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2305_10806

/-! ### Helper Lemmas -/

private lemma map_star_mul_alg {p q r : Type*} [Fintype q]
    (A : Matrix p q ℂ) (B : Matrix q r ℂ) : (A * B).map star = A.map star * B.map star := by
  ext i j; simp [Matrix.mul_apply, map_sum, map_mul]
private lemma map_star_inv_alg {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) :
    (M⁻¹).map star = (M.map star)⁻¹ := by
  by_cases hM : IsUnit M.det
  · refine (Matrix.inv_eq_right_inv ?_).symm; rw [← map_star_mul_alg, Matrix.mul_nonsing_inv M hM]
    ext i j; simp [Matrix.one_apply, apply_ite]
  · have hM' : ¬ IsUnit (M.map star).det := fun hu ↦ hM <| isUnit_star.mp <| by
      simpa [Complex.star_def, RingHom.map_det (starRingEnd ℂ) M] using hu
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hM, Matrix.nonsing_inv_apply_not_isUnit _ hM']
    ext i j; simp
private lemma map_star_conjTranspose_eq {p q : Type*} (M : Matrix p q ℂ) :
    (Mᴴ).map star = (M.map star)ᴴ := by ext i j; simp [conjTranspose_apply]
private lemma star_mulVec_alg {m n : Type*} [Fintype n] (A : Matrix m n ℂ) (v : n → ℂ) :
    star (A *ᵥ v) = A.map star *ᵥ star v := by ext i; simp [mulVec, dotProduct]
private lemma isUnit_conjTranspose_alg {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [CommRing 𝕜] [StarRing 𝕜] {A : Matrix n n 𝕜} (hA : IsUnit A) : IsUnit Aᴴ := by
  rw [isUnit_iff_isUnit_det, det_conjTranspose]; exact ((isUnit_iff_isUnit_det A).1 hA).star
private lemma map_ofReal_isUnitaryCols {n r : Type*} [Fintype n] [DecidableEq r]
    {M₀ : Matrix n r ℝ} (hM₀ : M₀.IsUnitaryCols) : (M₀.map Complex.ofReal).IsUnitaryCols := by
  rw [isUnitaryCols_iff] at hM₀ ⊢; ext a d
  simpa [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, Complex.conj_ofReal,
    apply_ite] using congrArg Complex.ofReal (congrFun (congrFun hM₀ a) d)
private lemma map_ofReal_range_le {n r : Type*} [Fintype r] {P Q : Matrix n r ℝ}
    (hPQ : LinearMap.range P.mulVecLin ≤ LinearMap.range Q.mulVecLin) :
    LinearMap.range (P.map Complex.ofReal).mulVecLin ≤
      LinearMap.range (Q.map Complex.ofReal).mulVecLin := by
  rintro _ ⟨x, rfl⟩
  obtain ⟨yre, hyre⟩ := hPQ (LinearMap.mem_range_self P.mulVecLin fun i ↦ (x i).re)
  obtain ⟨yim, hyim⟩ := hPQ (LinearMap.mem_range_self P.mulVecLin fun i ↦ (x i).im)
  refine ⟨fun i ↦ (yre i : ℂ) + Complex.I * (yim i : ℂ), ?_⟩; ext a
  have hre := congrFun hyre a; have him := congrFun hyim a
  simp only [mulVecLin_apply, mulVec, dotProduct, Matrix.map_apply] at hre him ⊢
  apply Complex.ext <;> simp [hre, him]

/-! ### 1. Orthogonal Krylov Bases and Subspace Projection Interpolation -/

section KrylovBases
open scoped ComplexOrder

section RightKrylovDefs
variable {F n m r 𝕜 : Type*} [Fintype n] [Fintype m] [DecidableEq n] [CommRing 𝕜]
  (K : F → Matrix n n 𝕜) (B : F → Matrix n m 𝕜) (σ : r → F) (b : r → m → 𝕜)
/-- Unnormalized right Krylov basis matrix with columns `K(σ j)⁻¹ *ᵥ (B(σ j) *ᵥ b j)`. -/
noncomputable def rightKrylovBasis : Matrix n r 𝕜 :=
  Matrix.of fun i j ↦ ((K (σ j))⁻¹ *ᵥ (B (σ j) *ᵥ b j)) i
/-- Definitional expansion of `rightKrylovBasis`. -/
theorem rightKrylovBasis_def :
    rightKrylovBasis K B σ b = Matrix.of fun i j ↦ ((K (σ j))⁻¹ *ᵥ (B (σ j) *ᵥ b j)) i := (rfl)
/-- Entrywise evaluation of `rightKrylovBasis`. -/
@[simp, grind =] theorem rightKrylovBasis_apply (i : n) (j : r) :
    rightKrylovBasis K B σ b i j = ((K (σ j))⁻¹ *ᵥ (B (σ j) *ᵥ b j)) i := (rfl)
/-- Column `j` of `rightKrylovBasis` equals `K(σ j)⁻¹ *ᵥ (B(σ j) *ᵥ b j)`. -/
theorem rightKrylovBasis_col (j : r) :
    (rightKrylovBasis K B σ b).col j = (K (σ j))⁻¹ *ᵥ (B (σ j) *ᵥ b j) := by ext i; simp
/-- Every column of `rightKrylovBasis` belongs to its column space. -/
theorem rightKrylovBasis_col_mem_range [Fintype r] (j : r) : (K (σ j))⁻¹ *ᵥ (B (σ j) *ᵥ b j) ∈
    LinearMap.range (rightKrylovBasis K B σ b).mulVecLin := by
  classical exact ⟨Pi.single j 1, by simp [Matrix.mulVec_single, rightKrylovBasis_col]⟩
end RightKrylovDefs

section LeftKrylovDefs
variable {F n p r 𝕜 : Type*} [Fintype n] [Fintype p] [DecidableEq n] [CommRing 𝕜] [StarRing 𝕜]
  (K : F → Matrix n n 𝕜) (C : F → Matrix p n 𝕜) (σ : r → F) (c : r → p → 𝕜)
/-- Unnormalized left Krylov basis matrix with columns `((K(σ j))⁻¹)ᴴ *ᵥ ((C(σ j))ᴴ *ᵥ c j)`. -/
noncomputable def leftKrylovBasis : Matrix n r 𝕜 :=
  Matrix.of fun i j ↦ (((K (σ j))⁻¹)ᴴ *ᵥ ((C (σ j))ᴴ *ᵥ c j)) i
/-- Definitional expansion of `leftKrylovBasis`. -/
theorem leftKrylovBasis_def : leftKrylovBasis K C σ c =
    Matrix.of fun i j ↦ (((K (σ j))⁻¹)ᴴ *ᵥ ((C (σ j))ᴴ *ᵥ c j)) i := (rfl)
/-- Entrywise evaluation of `leftKrylovBasis`. -/
@[simp, grind =] theorem leftKrylovBasis_apply (i : n) (j : r) :
    leftKrylovBasis K C σ c i j = (((K (σ j))⁻¹)ᴴ *ᵥ ((C (σ j))ᴴ *ᵥ c j)) i := (rfl)
/-- Column `j` of `leftKrylovBasis` equals `((K(σ j))⁻¹)ᴴ *ᵥ ((C(σ j))ᴴ *ᵥ c j)`. -/
theorem leftKrylovBasis_col (j : r) :
    (leftKrylovBasis K C σ c).col j = ((K (σ j))⁻¹)ᴴ *ᵥ ((C (σ j))ᴴ *ᵥ c j) := by ext i; simp
/-- Every column of `leftKrylovBasis` belongs to its column space. -/
theorem leftKrylovBasis_col_mem_range [Fintype r] (j : r) : ((K (σ j))⁻¹)ᴴ *ᵥ
    ((C (σ j))ᴴ *ᵥ c j) ∈ LinearMap.range (leftKrylovBasis K C σ c).mulVecLin := by
  classical exact ⟨Pi.single j 1, by simp [Matrix.mulVec_single, leftKrylovBasis_col]⟩
end LeftKrylovDefs

/-- Unitary-column basis via thin QR: any full-column rank matrix `A : Matrix n r 𝕜` over
`[RCLike 𝕜]` admits a unitary-column matrix `Q` (`Qᴴ * Q = 1`) with the same column space. -/
theorem exists_unitaryCols_eq_range {n r 𝕜 : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    [RCLike 𝕜] (hrn : Fintype.card r ≤ Fintype.card n) (A : Matrix n r 𝕜)
    (hrank : A.rank = Fintype.card r) : ∃ Q : Matrix n r 𝕜,
      Q.IsUnitaryCols ∧ LinearMap.range Q.mulVecLin = LinearMap.range A.mulVecLin := by
  let eN := (Fintype.equivFin n).symm; let eR := (Fintype.equivFin r).symm
  obtain ⟨Q', R', hQ', hR'_tri, _, hA'_eq, hR'_pos⟩ :=
    Matrix.exists_thin_qr_factorization hrn (A.submatrix eN eR)
  have hR'_unit : IsUnit R' := (isUnit_iff_isUnit_det _).2 <| by
    rw [det_of_isUpperTriangular hR'_tri, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦
      (hR'_pos (by rw [Matrix.rank_submatrix A eN eR, hrank]) j).ne'
  let Q := Q'.submatrix eN.symm eR.symm; let R := R'.submatrix eR.symm eR.symm
  have hQ : Q.IsUnitaryCols := isUnitaryCols_iff.2 <| by
    rw [show Qᴴ = Q'ᴴ.submatrix eR.symm eN.symm by ext i j; rfl, ← Matrix.submatrix_mul Q'ᴴ Q'
      eR.symm eN.symm eR.symm eN.symm.bijective, isUnitaryCols_iff.mp hQ',
      Matrix.submatrix_one_equiv eR.symm]
  have hA_eq : A = Q * R := by
    rw [show A = (A.submatrix eN eR).submatrix eN.symm eR.symm by ext i j; simp, hA'_eq,
      Matrix.submatrix_mul Q' R' eN.symm eR.symm eR.symm eR.symm.bijective]
  obtain ⟨Ri, hRi⟩ := hR'_unit.exists_right_inv
  have hR_inv : R * Ri.submatrix eR.symm eR.symm = 1 := by
    rw [← Matrix.submatrix_mul R' Ri eR.symm eR.symm eR.symm eR.symm.bijective, hRi,
      Matrix.submatrix_one_equiv eR.symm]
  refine ⟨Q, hQ, le_antisymm ?_ ?_⟩
  · rintro _ ⟨x, rfl⟩; exact ⟨Ri.submatrix eR.symm eR.symm *ᵥ x, by
      simp only [mulVecLin_apply, hA_eq, mulVec_mulVec, Matrix.mul_assoc, hR_inv, Matrix.mul_one]⟩
  · rintro _ ⟨x, rfl⟩; exact ⟨R *ᵥ x, by simp only [mulVecLin_apply, hA_eq, mulVec_mulVec]⟩

/-- Existence of orthogonal Krylov bases `orth`: when `Fintype.card r ≤ Fintype.card n` and both
raw Krylov matrices have full column rank, unitary-column matrices `V, W` span the same spaces. -/
theorem exists_orthKrylovBases {F n m p r : Type*} [Fintype n] [Fintype m] [Fintype p]
    [Fintype r] [DecidableEq n] [DecidableEq r] (hrn : Fintype.card r ≤ Fintype.card n)
    (K : F → Matrix n n ℂ) (B : F → Matrix n m ℂ) (C : F → Matrix p n ℂ) (σ : r → F)
    (b : r → m → ℂ) (c : r → p → ℂ) (hV_rank : (rightKrylovBasis K B σ b).rank = Fintype.card r)
    (hW_rank : (leftKrylovBasis K C σ c).rank = Fintype.card r) :
    ∃ V W : Matrix n r ℂ, V.IsUnitaryCols ∧ W.IsUnitaryCols ∧
      LinearMap.range V.mulVecLin = LinearMap.range (rightKrylovBasis K B σ b).mulVecLin ∧
      LinearMap.range W.mulVecLin = LinearMap.range (leftKrylovBasis K C σ c).mulVecLin :=
  let ⟨V, hVu, hVr⟩ := exists_unitaryCols_eq_range hrn (rightKrylovBasis K B σ b) hV_rank
  let ⟨W, hWu, hWr⟩ := exists_unitaryCols_eq_range hrn (leftKrylovBasis K C σ c) hW_rank
  ⟨V, W, hVu, hWu, hVr, hWr⟩

/-- Bitangential Hermite interpolation from Krylov subspace containment at `σ j`. -/
theorem projection_bitangential_hermite_interp {n m p r r' : Type*} [Fintype n] [Fintype m]
    [Fintype p] [Fintype r] [Fintype r'] [DecidableEq n] [DecidableEq m] [DecidableEq r']
    (K : ℂ → Matrix n n ℂ) (B : ℂ → Matrix n m ℂ) (C : ℂ → Matrix p n ℂ) (V W : Matrix n r' ℂ)
    (σ : r → ℂ) (b : r → m → ℂ) (c : r → p → ℂ) (hV : LinearMap.range
      (rightKrylovBasis K B σ b).mulVecLin ≤ LinearMap.range V.mulVecLin) (hW : LinearMap.range
      (leftKrylovBasis K C σ c).mulVecLin ≤ LinearMap.range W.mulVecLin) (j : r)
    (hK : IsUnit (K (σ j))) (hKr : IsUnit (projectedK K V W (σ j)))
    (hKinv : AnalyticAt ℂ (fun s ↦ (K s)⁻¹) (σ j))
    (hKrinv : AnalyticAt ℂ (fun s ↦ (projectedK K V W s)⁻¹) (σ j))
    (hB : AnalyticAt ℂ B (σ j)) (hC : AnalyticAt ℂ C (σ j)) :
    let H := structuredTransfer K B C
    let H_hat := structuredTransfer (projectedK K V W) (projectedB B W) (projectedC C V)
    H (σ j) *ᵥ b j = H_hat (σ j) *ᵥ b j ∧ star (c j) ᵥ* H (σ j) = star (c j) ᵥ* H_hat (σ j) ∧
      star (c j) ⬝ᵥ (deriv H (σ j) *ᵥ b j) = star (c j) ⬝ᵥ (deriv H_hat (σ j) *ᵥ b j) :=
  ⟨structuredTransfer_mulVec_eq_projected K B C V W (σ j) (b j) hK hKr
      (hV (rightKrylovBasis_col_mem_range K B σ b j)),
    vecMul_structuredTransfer_eq_projected K B C V W (σ j) (c j) hK hKr
      (hW (leftKrylovBasis_col_mem_range K C σ c j)),
    dotProduct_deriv_structuredTransfer_mulVec_eq_projected K B C V W (σ j) (b j) (c j) hK hKr
      hKinv hKrinv hB hC (hV (rightKrylovBasis_col_mem_range K B σ b j))
      (hW (leftKrylovBasis_col_mem_range K C σ c j))⟩

end KrylovBases

/-! ### 2. SPTF-IRKA and `[Re V, Im V]` Realness Preservation -/

section SPTFIRKA

section SPTFIRKAStepDefs
variable {n m p r : Type*} [Fintype n] [Fintype m] [Fintype p] [Fintype r] [DecidableEq r]
  (K : ℂ → Matrix n n ℂ) (B : ℂ → Matrix n m ℂ) (C : ℂ → Matrix p n ℂ) (V W : Matrix n r ℂ)
  (σ : r → ℂ) (b : r → m → ℂ) (c : r → p → ℂ) (S T : Matrix r r ℂ) (Λ : r → ℂ)
/-- One outer step of `SPTF-IRKA`: `tfirkaUpdate` on the projected model `H_hat`. -/
noncomputable def sptfirkaStep : (r → ℂ) × (r → m → ℂ) × (r → p → ℂ) :=
  let H_hat := structuredTransfer (projectedK K V W) (projectedB B W) (projectedC C V)
  tfirkaUpdate (tfirkaB H_hat σ c) (tfirkaC H_hat σ b) T S Λ
/-- Definitional expansion of `sptfirkaStep`. -/
theorem sptfirkaStep_def : sptfirkaStep K B C V W σ b c S T Λ = tfirkaUpdate
    (tfirkaB (structuredTransfer (projectedK K V W) (projectedB B W) (projectedC C V)) σ c)
    (tfirkaC (structuredTransfer (projectedK K V W) (projectedB B W) (projectedC C V)) σ b)
    T S Λ := (rfl)
/-- Updated interpolation points produced by `sptfirkaStep`. -/
@[simp, grind =] theorem sptfirkaStep_fst (j : r) : (sptfirkaStep K B C V W σ b c S T Λ).1 j =
    -star (Λ j) := by rw [sptfirkaStep_def, tfirkaUpdate_fst]
/-- Updated right tangential directions produced by `sptfirkaStep`. -/
@[simp, grind =] theorem sptfirkaStep_snd_fst (j : r) (k : m) :
    (sptfirkaStep K B C V W σ b c S T Λ).2.1 j k = ((tfirkaB (structuredTransfer
      (projectedK K V W) (projectedB B W) (projectedC C V)) σ c)ᴴ *ᵥ S.col j) k := by
  rw [sptfirkaStep_def, tfirkaUpdate_snd_fst]
/-- Updated left tangential directions produced by `sptfirkaStep`. -/
@[simp, grind =] theorem sptfirkaStep_snd_snd (j : r) (k : p) :
    (sptfirkaStep K B C V W σ b c S T Λ).2.2 j k = ((tfirkaC (structuredTransfer
      (projectedK K V W) (projectedB B W) (projectedC C V)) σ b) *ᵥ T.col j) k := by
  rw [sptfirkaStep_def, tfirkaUpdate_snd_snd]
/-- Literal un-conjugated `-Λ` parameter update written in the paper via `tfirkaUpdateLiteral`. -/
noncomputable def sptfirkaStepLiteral : (r → ℂ) × (r → m → ℂ) × (r → p → ℂ) :=
  let H_hat := structuredTransfer (projectedK K V W) (projectedB B W) (projectedC C V)
  tfirkaUpdateLiteral (tfirkaB H_hat σ c) (tfirkaC H_hat σ b) T S Λ
/-- Definitional expansion of `sptfirkaStepLiteral`. -/
theorem sptfirkaStepLiteral_def : sptfirkaStepLiteral K B C V W σ b c S T Λ = tfirkaUpdateLiteral
    (tfirkaB (structuredTransfer (projectedK K V W) (projectedB B W) (projectedC C V)) σ c)
    (tfirkaC (structuredTransfer (projectedK K V W) (projectedB B W) (projectedC C V)) σ b)
    T S Λ := (rfl)
/-- Literal updated interpolation point from `sptfirkaStepLiteral`. -/
@[simp, grind =] theorem sptfirkaStepLiteral_fst (j : r) :
    (sptfirkaStepLiteral K B C V W σ b c S T Λ).1 j = -Λ j := by
  rw [sptfirkaStepLiteral_def, tfirkaUpdateLiteral_fst]
end SPTFIRKAStepDefs

/-- `SPTF-IRKA` structure preservation and Hermite interpolation for frequency-affine systems. -/
theorem sptfirka_step_preserves_structure_and_interp {ιK ιB ιC n m p r r' : Type*}
    [Fintype ιK] [Fintype ιB] [Fintype ιC] [Fintype n] [Fintype m] [Fintype p] [Fintype r]
    [Fintype r'] [DecidableEq n] [DecidableEq m] [DecidableEq r'] (gK : ιK → ℂ → ℂ)
    (MK : ιK → Matrix n n ℂ) (gB : ιB → ℂ → ℂ) (MB : ιB → Matrix n m ℂ) (gC : ιC → ℂ → ℂ)
    (MC : ιC → Matrix p n ℂ) (V W : Matrix n r' ℂ) (σ : r → ℂ) (b : r → m → ℂ) (c : r → p → ℂ)
    (hV : LinearMap.range (rightKrylovBasis (freqAffineMatrix gK MK)
      (freqAffineMatrix gB MB) σ b).mulVecLin ≤ LinearMap.range V.mulVecLin)
    (hW : LinearMap.range (leftKrylovBasis (freqAffineMatrix gK MK)
      (freqAffineMatrix gC MC) σ c).mulVecLin ≤ LinearMap.range W.mulVecLin)
    (hK : ∀ j, IsUnit (freqAffineMatrix gK MK (σ j)))
    (hKr : ∀ j, IsUnit (projectedK (freqAffineMatrix gK MK) V W (σ j)))
    (hKinv : ∀ j, AnalyticAt ℂ (fun s ↦ (freqAffineMatrix gK MK s)⁻¹) (σ j))
    (hKrinv : ∀ j, AnalyticAt ℂ (fun s ↦ (projectedK (freqAffineMatrix gK MK) V W s)⁻¹) (σ j))
    (hB : ∀ j, AnalyticAt ℂ (freqAffineMatrix gB MB) (σ j))
    (hC : ∀ j, AnalyticAt ℂ (freqAffineMatrix gC MC) (σ j)) :
    let K := freqAffineMatrix gK MK; let B := freqAffineMatrix gB MB
    let C := freqAffineMatrix gC MC; let H := structuredTransfer K B C
    let H_hat := structuredTransfer (projectedK K V W) (projectedB B W) (projectedC C V)
    (∀ s, projectedK K V W s = freqAffineMatrix gK (fun a ↦ Wᴴ * MK a * V) s) ∧
      (∀ s, projectedB B W s = freqAffineMatrix gB (fun a ↦ Wᴴ * MB a) s) ∧
      (∀ s, projectedC C V s = freqAffineMatrix gC (fun a ↦ MC a * V) s) ∧
      ∀ j : r, H (σ j) *ᵥ b j = H_hat (σ j) *ᵥ b j ∧
        star (c j) ᵥ* H (σ j) = star (c j) ᵥ* H_hat (σ j) ∧
        star (c j) ⬝ᵥ (deriv H (σ j) *ᵥ b j) = star (c j) ⬝ᵥ (deriv H_hat (σ j) *ᵥ b j) :=
  ⟨projectedK_freqAffineMatrix gK MK V W, projectedB_freqAffineMatrix gB MB W,
    projectedC_freqAffineMatrix gC MC V, fun j ↦ projection_bitangential_hermite_interp _ _ _
      V W σ b c hV hW j (hK j) (hKr j) (hKinv j) (hKrinv j) (hB j) (hC j)⟩

/-- `SPTF-IRKA` fixed-point interpolation: at any fixed point `(σ, b, c)` of `sptfirkaStep`,
both `H_hat` and `H` satisfy `IsInterpolatoryH2Optimal` and Hermite interpolation at `-star Λ`. -/
theorem sptfirka_fixedPoint_interpolates {n m p r : Type*} [Fintype n] [Fintype m] [Fintype p]
    [Fintype r] [DecidableEq n] [DecidableEq m] [DecidableEq r] (K : ℂ → Matrix n n ℂ)
    (B : ℂ → Matrix n m ℂ) (C : ℂ → Matrix p n ℂ) (V W : Matrix n r ℂ) (σ : r → ℂ)
    (b : r → m → ℂ) (c : r → p → ℂ) (S T : Matrix r r ℂ) (Λ : r → ℂ) (hσ : Function.Injective σ)
    (hbio : IsBiorthogonalPencil (tfirkaE (structuredTransfer (projectedK K V W) (projectedB B W)
      (projectedC C V)) σ b c) (tfirkaA (structuredTransfer (projectedK K V W) (projectedB B W)
      (projectedC C V)) σ b c) S T Λ) (hne : ∀ j k : r, -star (Λ j) ≠ Λ k)
    (hfix : sptfirkaStep K B C V W σ b c S T Λ = (σ, b, c)) (hV : LinearMap.range
      (rightKrylovBasis K B σ b).mulVecLin ≤ LinearMap.range V.mulVecLin) (hW : LinearMap.range
      (leftKrylovBasis K C σ c).mulVecLin ≤ LinearMap.range W.mulVecLin)
    (hK : ∀ j, IsUnit (K (σ j))) (hKr : ∀ j, IsUnit (projectedK K V W (σ j)))
    (hKinv : ∀ j, AnalyticAt ℂ (fun s ↦ (K s)⁻¹) (σ j))
    (hKrinv : ∀ j, AnalyticAt ℂ (fun s ↦ (projectedK K V W s)⁻¹) (σ j))
    (hB : ∀ j, AnalyticAt ℂ B (σ j)) (hC : ∀ j, AnalyticAt ℂ C (σ j)) :
    let H := structuredTransfer K B C
    let H_hat := structuredTransfer (projectedK K V W) (projectedB B W) (projectedC C V)
    let E_L := tfirkaE H_hat σ b c; let A_L := tfirkaA H_hat σ b c
    let B_L := tfirkaB H_hat σ c; let C_L := tfirkaC H_hat σ b
    IsInterpolatoryH2Optimal H_hat E_L A_L B_L C_L S T Λ ∧
      IsInterpolatoryH2Optimal H E_L A_L B_L C_L S T Λ ∧ ∀ j : r,
        let σj := -star (Λ j); let bj := B_Lᴴ *ᵥ S.col j; let cj := C_L *ᵥ T.col j
        H_hat σj *ᵥ bj = H σj *ᵥ bj ∧ star cj ᵥ* H_hat σj = star cj ᵥ* H σj ∧
          star cj ⬝ᵥ (deriv H_hat σj *ᵥ bj) = star cj ⬝ᵥ (deriv H σj *ᵥ bj) := by
  intro H H_hat E_L A_L B_L C_L
  have hfix_tf : tfirkaUpdate B_L C_L T S Λ = (σ, b, c) := hfix
  have hopt := isInterpolatoryH2Optimal_of_tfirka_fixedPoint H_hat σ b c S T Λ hσ hbio hne hfix_tf
  have hi (j : r) : let σj := -star (Λ j); let bj := B_Lᴴ *ᵥ S.col j; let cj := C_L *ᵥ T.col j
      H_hat σj *ᵥ bj = H σj *ᵥ bj ∧ star cj ᵥ* H_hat σj = star cj ᵥ* H σj ∧
        star cj ⬝ᵥ (deriv H_hat σj *ᵥ bj) = star cj ⬝ᵥ (deriv H σj *ᵥ bj) := by
    intro σj bj cj
    have hσj : σj = σ j := by simpa [σj] using congrFun (congrArg Prod.fst hfix_tf) j
    have hbj : bj = b j := funext fun x ↦ by
      simpa [bj] using congrFun (congrFun (congrArg (·.2.1) hfix_tf) j) x
    have hcj : cj = c j := funext fun x ↦ by
      simpa [cj] using congrFun (congrFun (congrArg (·.2.2) hfix_tf) j) x
    obtain ⟨hr, hl, hd⟩ := projection_bitangential_hermite_interp K B C V W σ b c hV hW j
      (hK j) (hKr j) (hKinv j) (hKrinv j) (hB j) (hC j)
    rw [hσj, hbj, hcj]; exact ⟨hr.symm, hl.symm, hd.symm⟩
  refine ⟨hopt, (isInterpolatoryH2Optimal_iff H E_L A_L B_L C_L S T Λ).2 ⟨hbio, fun j ↦ ?_⟩, hi⟩
  obtain ⟨r1, l1, d1⟩ := ((isInterpolatoryH2Optimal_iff H_hat E_L A_L B_L C_L S T Λ).1 hopt).2 j
  obtain ⟨r2, l2, d2⟩ := hi j; exact ⟨r1.trans r2, l1.trans l2, d1.trans d2⟩

section Realification

/-- Elementary `2 × 2` conjugate-splitting matrix `(1 / 2) * [[1, -i], [1, i]]`. -/
noncomputable def conjSplitTwo : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • loewnerRealifyTwo
/-- Definitional expansion of `conjSplitTwo`. -/
theorem conjSplitTwo_def : conjSplitTwo = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • loewnerRealifyTwo := (rfl)
/-- Entrywise evaluation of `conjSplitTwo`. -/
@[simp, grind =] theorem conjSplitTwo_apply (i j : Fin 2) : conjSplitTwo i j =
    (2 : ℂ)⁻¹ * (if j = 0 then 1 else if i = 0 then -Complex.I else Complex.I) := by
  have hsq : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  rw [conjSplitTwo_def, Matrix.smul_apply, smul_eq_mul, loewnerRealifyTwo_apply, ← mul_assoc, hsq]
/-- Invertibility of `conjSplitTwo`. -/
theorem isUnit_conjSplitTwo : IsUnit conjSplitTwo := by
  rw [isUnit_iff_isUnit_det, show conjSplitTwo.det = (2 : ℂ)⁻¹ * Complex.I by
      rw [Matrix.det_fin_two]; simp [conjSplitTwo_apply]; ring, isUnit_iff_ne_zero]
  exact mul_ne_zero (by norm_num) Complex.I_ne_zero
/-- Block-diagonal conjugate-splitting matrix mapping `[v_i, star v_i]` to `[Re v_i, Im v_i]`. -/
noncomputable def conjSplitMatrix (k : Type*) [DecidableEq k] :
    Matrix (k × Fin 2) (k × Fin 2) ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • loewnerRealifyMatrix k
/-- Definitional expansion of `conjSplitMatrix`. -/
theorem conjSplitMatrix_def (k : Type*) [DecidableEq k] :
    conjSplitMatrix k = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • loewnerRealifyMatrix k := (rfl)
/-- Entrywise evaluation of `conjSplitMatrix`. -/
@[simp, grind =] theorem conjSplitMatrix_apply {k : Type*} [DecidableEq k] (a b : k × Fin 2) :
    conjSplitMatrix k a b = if a.1 = b.1 then conjSplitTwo a.2 b.2 else 0 := by
  rw [conjSplitMatrix_def, Matrix.smul_apply, smul_eq_mul, loewnerRealifyMatrix_apply,
    conjSplitTwo_def, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp
/-- Invertibility of `conjSplitMatrix k`. -/
theorem isUnit_conjSplitMatrix (k : Type*) [Fintype k] [DecidableEq k] :
    IsUnit (conjSplitMatrix k) := by
  obtain ⟨Jinv, hJinv⟩ := (isUnit_loewnerRealifyMatrix k).exists_right_inv
  refine isUnit_iff_exists_inv.2 ⟨((Real.sqrt 2 : ℝ)⁻¹ : ℂ)⁻¹ • Jinv, ?_⟩
  rw [conjSplitMatrix_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀
    (inv_ne_zero (Complex.ofReal_ne_zero.2 (by positivity))), one_smul, hJinv]
/-- Real matrix `[Re M, Im M]` extracting real and imaginary parts of column `(i, 0)`. -/
def realifyPairReal {n k : Type*} (M : Matrix n (k × Fin 2) ℂ) : Matrix n (k × Fin 2) ℝ :=
  Matrix.of fun r p ↦ if p.2 = 0 then (M r (p.1, 0)).re else (M r (p.1, 0)).im
/-- Definitional expansion of `realifyPairReal`. -/
theorem realifyPairReal_def {n k : Type*} (M : Matrix n (k × Fin 2) ℂ) : realifyPairReal M =
    Matrix.of fun r p ↦ if p.2 = 0 then (M r (p.1, 0)).re else (M r (p.1, 0)).im := (rfl)
/-- Entrywise evaluation of `realifyPairReal`. -/
@[simp, grind =] theorem realifyPairReal_apply {n k : Type*} (M : Matrix n (k × Fin 2) ℂ) (r : n)
    (p : k × Fin 2) :
    realifyPairReal M r p = if p.2 = 0 then (M r (p.1, 0)).re else (M r (p.1, 0)).im := (rfl)
/-- Complex-valued realified basis matrix `[Re V, Im V]` lifted from `(i, 0)` of `M`. -/
def realifyPairMatrix {n k : Type*} (M : Matrix n (k × Fin 2) ℂ) : Matrix n (k × Fin 2) ℂ :=
  Matrix.of fun r p ↦ if p.2 = 0 then ((M r (p.1, 0)).re : ℂ) else ((M r (p.1, 0)).im : ℂ)
/-- Definitional expansion of `realifyPairMatrix`. -/
theorem realifyPairMatrix_def {n k : Type*} (M : Matrix n (k × Fin 2) ℂ) : realifyPairMatrix M =
    Matrix.of fun r p ↦
      if p.2 = 0 then ((M r (p.1, 0)).re : ℂ) else ((M r (p.1, 0)).im : ℂ) := (rfl)
/-- Entrywise evaluation of `realifyPairMatrix`. -/
@[simp, grind =] theorem realifyPairMatrix_apply {n k : Type*} (M : Matrix n (k × Fin 2) ℂ)
    (r : n) (p : k × Fin 2) : realifyPairMatrix M r p =
      if p.2 = 0 then ((M r (p.1, 0)).re : ℂ) else ((M r (p.1, 0)).im : ℂ) := (rfl)
/-- `realifyPairMatrix M` equals `(realifyPairReal M).map Complex.ofReal`. -/
theorem realifyPairMatrix_eq_map_ofReal {n k : Type*} (M : Matrix n (k × Fin 2) ℂ) :
    realifyPairMatrix M = (realifyPairReal M).map Complex.ofReal := by
  ext r p; by_cases hp : p.2 = 0 <;> simp [realifyPairMatrix, realifyPairReal, hp]
/-- Every entry of `realifyPairMatrix M` is purely real (`im = 0`). -/
theorem realifyPairMatrix_im_eq_zero {n k : Type*} (M : Matrix n (k × Fin 2) ℂ) (r : n)
    (p : k × Fin 2) : (realifyPairMatrix M r p).im = 0 := by
  by_cases hp : p.2 = 0 <;> simp [realifyPairMatrix, hp]

/-- Conjugate-pair splitting identity: `realifyPairMatrix M = M * conjSplitMatrix k`. -/
theorem realifyPairMatrix_eq_mul_conjSplitMatrix {n k : Type*} [Fintype k] [DecidableEq k]
    (M : Matrix n (k × Fin 2) ℂ) (hconj : ∀ r i, M r (i, 1) = star (M r (i, 0))) :
    realifyPairMatrix M = M * conjSplitMatrix k := by
  ext r ⟨i, bi⟩; rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp only [Fin.sum_univ_two, conjSplitMatrix_apply, ↓reduceIte, hconj]
    fin_cases bi <;> [simp only [realifyPairMatrix_apply, ↓reduceIte, conjSplitTwo_apply];
      simp only [realifyPairMatrix_apply, (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte,
        conjSplitTwo_apply]] <;> (apply Complex.ext <;> simp; ring)
  · exact fun c _ hci ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [conjSplitMatrix_apply, hci]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

/-- When `M` is conjugate-paired on `k × Fin 2`, `realifyPairMatrix M` has the same range. -/
theorem range_realifyPairMatrix_eq {n k : Type*} [Fintype k]
    (M : Matrix n (k × Fin 2) ℂ) (hconj : ∀ r i, M r (i, 1) = star (M r (i, 0))) :
    LinearMap.range (realifyPairMatrix M).mulVecLin = LinearMap.range M.mulVecLin := by
  classical
  rw [realifyPairMatrix_eq_mul_conjSplitMatrix M hconj]
  have hu := (isUnit_iff_isUnit_det _).1 (isUnit_conjSplitMatrix k)
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩; exact ⟨conjSplitMatrix k *ᵥ x, mulVec_mulVec x M (conjSplitMatrix k)⟩
  · rintro _ ⟨x, rfl⟩; exact ⟨(conjSplitMatrix k)⁻¹ *ᵥ x, by
      simp [mulVec_mulVec, Matrix.mul_nonsing_inv _ hu]⟩

/-- Under reflection and `HasConjugatePairs`, `rightKrylovBasis K B σ b` is conjugate-paired. -/
theorem rightKrylovBasis_conj_of_hasConjugatePairs {n m k : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] (K : ℂ → Matrix n n ℂ) (B : ℂ → Matrix n m ℂ) (σ : k × Fin 2 → ℂ)
    (b : k × Fin 2 → m → ℂ) (hK : HasReflectionPrinciple K) (hB : HasReflectionPrinciple B)
    (hσb : HasConjugatePairs σ b) (r : n) (i : k) :
    rightKrylovBasis K B σ b r (i, 1) = star (rightKrylovBasis K B σ b r (i, 0)) := by
  have hσ := (hasConjugatePairs_iff σ b).1 hσb
  rw [rightKrylovBasis_apply, rightKrylovBasis_apply, hσ.1 i,
    ← (hasReflectionPrinciple_iff K).1 hK _, ← (hasReflectionPrinciple_iff B).1 hB _,
    ← map_star_inv_alg, show b (i, 1) = star (b (i, 0)) from funext (hσ.2 i),
    ← star_mulVec_alg, ← star_mulVec_alg]; rfl

/-- Under reflection and `HasConjugatePairs`, `leftKrylovBasis K C σ c` is conjugate-paired. -/
theorem leftKrylovBasis_conj_of_hasConjugatePairs {n p k : Type*} [Fintype n] [Fintype p]
    [DecidableEq n] (K : ℂ → Matrix n n ℂ) (C : ℂ → Matrix p n ℂ) (σ : k × Fin 2 → ℂ)
    (c : k × Fin 2 → p → ℂ) (hK : HasReflectionPrinciple K) (hC : HasReflectionPrinciple C)
    (hσc : HasConjugatePairs σ c) (r : n) (i : k) :
    leftKrylovBasis K C σ c r (i, 1) = star (leftKrylovBasis K C σ c r (i, 0)) := by
  have hσ := (hasConjugatePairs_iff σ c).1 hσc
  rw [leftKrylovBasis_apply, leftKrylovBasis_apply, hσ.1 i,
    ← (hasReflectionPrinciple_iff K).1 hK _, ← (hasReflectionPrinciple_iff C).1 hC _,
    ← map_star_inv_alg, ← map_star_conjTranspose_eq, ← map_star_conjTranspose_eq,
    show c (i, 1) = star (c (i, 0)) from funext (hσ.2 i),
    ← star_mulVec_alg, ← star_mulVec_alg]; rfl

/-- Realness preservation and Hermite interpolation for `[Re V, Im V]` projection. -/
theorem sptfirka_realify_real_and_interp {n m p k : Type*} [Fintype n] [Fintype m] [Fintype p]
    [Fintype k] [DecidableEq n] [DecidableEq m] [DecidableEq k] (K : ℂ → Matrix n n ℂ)
    (B : ℂ → Matrix n m ℂ) (C : ℂ → Matrix p n ℂ) (σ : k × Fin 2 → ℂ) (b : k × Fin 2 → m → ℂ)
    (c : k × Fin 2 → p → ℂ) (hK_refl : HasReflectionPrinciple K)
    (hB_refl : HasReflectionPrinciple B) (hC_refl : HasReflectionPrinciple C)
    (hσb : HasConjugatePairs σ b) (hσc : HasConjugatePairs σ c) :
    let V_raw := rightKrylovBasis K B σ b; let W_raw := leftKrylovBasis K C σ c
    let V_R := realifyPairMatrix V_raw; let W_R := realifyPairMatrix W_raw
    let H := structuredTransfer K B C
    let H_hat := structuredTransfer (projectedK K V_R W_R) (projectedB B W_R) (projectedC C V_R)
    (∀ a q, (V_R a q).im = 0) ∧ (∀ a q, (W_R a q).im = 0) ∧
      LinearMap.range V_R.mulVecLin = LinearMap.range V_raw.mulVecLin ∧
      LinearMap.range W_R.mulVecLin = LinearMap.range W_raw.mulVecLin ∧
      HasReflectionPrinciple H_hat ∧ ∀ j : k × Fin 2, IsUnit (K (σ j)) →
        IsUnit (projectedK K V_R W_R (σ j)) → AnalyticAt ℂ (fun s ↦ (K s)⁻¹) (σ j) →
        AnalyticAt ℂ (fun s ↦ (projectedK K V_R W_R s)⁻¹) (σ j) → AnalyticAt ℂ B (σ j) →
        AnalyticAt ℂ C (σ j) → H (σ j) *ᵥ b j = H_hat (σ j) *ᵥ b j ∧
          star (c j) ᵥ* H (σ j) = star (c j) ᵥ* H_hat (σ j) ∧
          star (c j) ⬝ᵥ (deriv H (σ j) *ᵥ b j) = star (c j) ⬝ᵥ (deriv H_hat (σ j) *ᵥ b j) := by
  intro V_raw W_raw V_R W_R H H_hat; have hVr := range_realifyPairMatrix_eq V_raw
    (rightKrylovBasis_conj_of_hasConjugatePairs K B σ b hK_refl hB_refl hσb)
  have hWr := range_realifyPairMatrix_eq W_raw
    (leftKrylovBasis_conj_of_hasConjugatePairs K C σ c hK_refl hC_refl hσc)
  refine ⟨realifyPairMatrix_im_eq_zero V_raw, realifyPairMatrix_im_eq_zero W_raw, hVr, hWr, ?_,
    fun j hK hKr hKi hKri hB hC ↦ projection_bitangential_hermite_interp K B C V_R W_R σ b c
      hVr.ge hWr.ge j hK hKr hKi hKri hB hC⟩
  simpa only [H_hat, V_R, W_R, realifyPairMatrix_eq_map_ofReal] using
    hasReflectionPrinciple_projected_structuredTransfer_ofReal _ _ hK_refl hB_refl hC_refl

/-- Real orthogonal Krylov bases via thin QR applied to `realifyPairReal`. -/
theorem exists_real_orthKrylovBases {n m p k : Type*} [Fintype n] [Fintype m] [Fintype p]
    [Fintype k] [DecidableEq n] [DecidableEq k] (hkn : Fintype.card (k × Fin 2) ≤ Fintype.card n)
    (K : ℂ → Matrix n n ℂ) (B : ℂ → Matrix n m ℂ) (C : ℂ → Matrix p n ℂ) (σ : k × Fin 2 → ℂ)
    (b : k × Fin 2 → m → ℂ) (c : k × Fin 2 → p → ℂ) (hK_refl : HasReflectionPrinciple K)
    (hB_refl : HasReflectionPrinciple B) (hC_refl : HasReflectionPrinciple C)
    (hσb : HasConjugatePairs σ b) (hσc : HasConjugatePairs σ c)
    (hV_rank : (realifyPairReal (rightKrylovBasis K B σ b)).rank = Fintype.card (k × Fin 2))
    (hW_rank : (realifyPairReal (leftKrylovBasis K C σ c)).rank = Fintype.card (k × Fin 2)) :
    ∃ V₀ W₀ : Matrix n (k × Fin 2) ℝ, V₀.IsUnitaryCols ∧ W₀.IsUnitaryCols ∧
      (V₀.map Complex.ofReal).IsUnitaryCols ∧ (W₀.map Complex.ofReal).IsUnitaryCols ∧
      LinearMap.range (V₀.map Complex.ofReal).mulVecLin =
        LinearMap.range (rightKrylovBasis K B σ b).mulVecLin ∧
      LinearMap.range (W₀.map Complex.ofReal).mulVecLin =
        LinearMap.range (leftKrylovBasis K C σ c).mulVecLin := by
  let V_raw := rightKrylovBasis K B σ b; let W_raw := leftKrylovBasis K C σ c
  obtain ⟨V₀, hV₀_u, hV₀_r⟩ := exists_unitaryCols_eq_range hkn (realifyPairReal V_raw) hV_rank
  obtain ⟨W₀, hW₀_u, hW₀_r⟩ := exists_unitaryCols_eq_range hkn (realifyPairReal W_raw) hW_rank
  have hV_c := range_realifyPairMatrix_eq V_raw
    (rightKrylovBasis_conj_of_hasConjugatePairs K B σ b hK_refl hB_refl hσb)
  have hW_c := range_realifyPairMatrix_eq W_raw
    (leftKrylovBasis_conj_of_hasConjugatePairs K C σ c hK_refl hC_refl hσc)
  rw [realifyPairMatrix_eq_map_ofReal] at hV_c hW_c
  exact ⟨V₀, W₀, hV₀_u, hW₀_u, map_ofReal_isUnitaryCols hV₀_u, map_ofReal_isUnitaryCols hW₀_u,
    (le_antisymm (map_ofReal_range_le hV₀_r.le) (map_ofReal_range_le hV₀_r.ge)).trans hV_c,
    (le_antisymm (map_ofReal_range_le hW₀_r.le) (map_ofReal_range_le hW₀_r.ge)).trans hW_c⟩

end Realification

end SPTFIRKA

/-! ### 3. StrAIKA: Region Filter, Pole Dominance, Erratum 4, and Order Truncation -/

section StrAIKA

section RegionAndDominance

/-- Union of closed frequency intervals `⋃ j, [ω₁ j, ω₂ j]`. -/
def unionClosedIntervals {ι : Type*} (ω₁ ω₂ : ι → ℝ) : Set ℝ := ⋃ j : ι, Set.Icc (ω₁ j) (ω₂ j)
/-- Definitional expansion of `unionClosedIntervals`. -/
theorem unionClosedIntervals_def {ι : Type*} (ω₁ ω₂ : ι → ℝ) :
    unionClosedIntervals ω₁ ω₂ = ⋃ j : ι, Set.Icc (ω₁ j) (ω₂ j) := (rfl)
/-- Membership characterization for `unionClosedIntervals`. -/
@[simp, grind =] theorem mem_unionClosedIntervals {ι : Type*} (ω₁ ω₂ : ι → ℝ) (x : ℝ) :
    x ∈ unionClosedIntervals ω₁ ω₂ ↔ ∃ j : ι, ω₁ j ≤ x ∧ x ≤ ω₂ j := by
  simp [unionClosedIntervals_def]
/-- Frequency-region pole filter `{ j | |(Λ j).im| ∈ Ω }`. -/
def regionFilter {k : Type*} (Λ : k → ℂ) (Ω : Set ℝ) : Set k := { j | |(Λ j).im| ∈ Ω }
/-- Definitional expansion of `regionFilter`. -/
theorem regionFilter_def {k : Type*} (Λ : k → ℂ) (Ω : Set ℝ) :
    regionFilter Λ Ω = { j | |(Λ j).im| ∈ Ω } := (rfl)
/-- Membership characterization for `regionFilter`. -/
@[simp, grind =] theorem mem_regionFilter {k : Type*} (Λ : k → ℂ) (Ω : Set ℝ) (j : k) :
    j ∈ regionFilter Λ Ω ↔ |(Λ j).im| ∈ Ω := Iff.rfl
/-- Finite subset of indices whose imaginary parts satisfy `|(Λ j).im| ∈ Ω`. -/
noncomputable def regionFilterFinset {k : Type*} [Fintype k] (Λ : k → ℂ) (Ω : Set ℝ) :
    Finset k := @Finset.filter k (fun j ↦ |(Λ j).im| ∈ Ω) (Classical.decPred _) Finset.univ
/-- Definitional expansion of `regionFilterFinset`. -/
theorem regionFilterFinset_def {k : Type*} [Fintype k] (Λ : k → ℂ) (Ω : Set ℝ) :
    regionFilterFinset Λ Ω = @Finset.filter k (fun j ↦ |(Λ j).im| ∈ Ω)
      (Classical.decPred _) Finset.univ := (rfl)
/-- Membership characterization for `regionFilterFinset`. -/
@[simp, grind =] theorem mem_regionFilterFinset {k : Type*} [Fintype k] (Λ : k → ℂ)
    (Ω : Set ℝ) (j : k) : j ∈ regionFilterFinset Λ Ω ↔ |(Λ j).im| ∈ Ω := by
  classical simp [regionFilterFinset]
/-- `regionFilter` is invariant under complex conjugation of eigenvalues. -/
theorem regionFilter_star {k : Type*} (Λ : k → ℂ) (Ω : Set ℝ) :
    regionFilter (fun j ↦ star (Λ j)) Ω = regionFilter Λ Ω := by ext j; simp [regionFilter]
/-- `regionFilter` is invariant under imaginary-axis reflection `-star (Λ j)`. -/
theorem regionFilter_neg_star {k : Type*} (Λ : k → ℂ) (Ω : Set ℝ) :
    regionFilter (fun j ↦ -star (Λ j)) Ω = regionFilter Λ Ω := by ext j; simp [regionFilter]
/-- Boundary-extension monotonicity for `regionFilter`. -/
theorem regionFilter_mono {k : Type*} (Λ : k → ℂ) {Ω₁ Ω₂ : Set ℝ} (hΩ : Ω₁ ⊆ Ω₂) :
    regionFilter Λ Ω₁ ⊆ regionFilter Λ Ω₂ := fun _ hj ↦ hΩ hj
/-- Boundary-extension monotonicity for `regionFilterFinset`. -/
theorem regionFilterFinset_mono {k : Type*} [Fintype k] (Λ : k → ℂ) {Ω₁ Ω₂ : Set ℝ}
    (hΩ : Ω₁ ⊆ Ω₂) : regionFilterFinset Λ Ω₁ ⊆ regionFilterFinset Λ Ω₂ :=
  fun _ hj ↦ (mem_regionFilterFinset _ _ _).2 (hΩ ((mem_regionFilterFinset _ _ _).1 hj))
/-- Conjugate pairs are accepted or rejected together by `regionFilterFinset`. -/
theorem regionFilterFinset_conj_pair_iff {k : Type*} [Fintype k] (Λ : k × Fin 2 → ℂ)
    (hconj : ∀ i, Λ (i, 1) = star (Λ (i, 0))) (Ω : Set ℝ) (i : k) :
    (i, (1 : Fin 2)) ∈ regionFilterFinset Λ Ω ↔ (i, (0 : Fin 2)) ∈ regionFilterFinset Λ Ω := by
  simp [mem_regionFilterFinset, hconj i]

section DominanceDefs
variable {r m p : Type*} [Fintype r] [Fintype m] [Fintype p] [DecidableEq m]
/-- True modal dominance `‖Λ j • vecMulVec (C *ᵥ T.col j) (star (Bᴴ *ᵥ S.col j))‖₂ / |Re Λ j|`. -/
noncomputable def poleDominance (_E _A : Matrix r r ℂ) (B : Matrix r m ℂ) (C : Matrix p r ℂ)
    (S T : Matrix r r ℂ) (Λ : r → ℂ) (j : r) : ℝ :=
  ‖Λ j • vecMulVec (C *ᵥ T.col j) (star (Bᴴ *ᵥ S.col j))‖ / |(Λ j).re|
/-- Definitional expansion of `poleDominance`. -/
theorem poleDominance_def (E A : Matrix r r ℂ) (B : Matrix r m ℂ) (C : Matrix p r ℂ)
    (S T : Matrix r r ℂ) (Λ : r → ℂ) (j : r) : poleDominance E A B C S T Λ j =
      ‖Λ j • vecMulVec (C *ᵥ T.col j) (star (Bᴴ *ᵥ S.col j))‖ / |(Λ j).re| := (rfl)
/-- Exact evaluation of `poleDominance` via `Matrix.l2_opNorm_smul_vecMulVec_star`. -/
theorem poleDominance_eq (E A : Matrix r r ℂ) (B : Matrix r m ℂ) (C : Matrix p r ℂ)
    (S T : Matrix r r ℂ) (Λ : r → ℂ) (j : r) : poleDominance E A B C S T Λ j = (‖Λ j‖ *
      ‖WithLp.toLp 2 (C *ᵥ T.col j)‖ * ‖WithLp.toLp 2 (Bᴴ *ᵥ S.col j)‖) / |(Λ j).re| := by
  rw [poleDominance_def, Matrix.l2_opNorm_smul_vecMulVec_star]
/-- Modal dominance is always nonnegative. -/
theorem poleDominance_nonneg (E A : Matrix r r ℂ) (B : Matrix r m ℂ) (C : Matrix p r ℂ)
    (S T : Matrix r r ℂ) (Λ : r → ℂ) (j : r) : 0 ≤ poleDominance E A B C S T Λ j :=
  div_nonneg (norm_nonneg _) (abs_nonneg _)
/-- Away from the imaginary axis (`(Λ j).re ≠ 0`), `poleDominance` vanishes iff the right or
left modal residue factor vanishes. -/
theorem poleDominance_eq_zero_iff (E A : Matrix r r ℂ) (B : Matrix r m ℂ)
    (C : Matrix p r ℂ) (S T : Matrix r r ℂ) (Λ : r → ℂ) (j : r) (hre : (Λ j).re ≠ 0) :
    poleDominance E A B C S T Λ j = 0 ↔ C *ᵥ T.col j = 0 ∨ Bᴴ *ᵥ S.col j = 0 := by
  have hlam : Λ j ≠ 0 := fun h0 ↦ hre (by simp [h0])
  rw [poleDominance_eq, div_eq_zero_iff]
  simp only [abs_eq_zero, hre, or_false, mul_eq_zero, norm_eq_zero, hlam, false_or]
  constructor
  · rintro (h | h)
    · exact Or.inl (congrArg WithLp.ofLp h)
    · exact Or.inr (congrArg WithLp.ofLp h)
  · rintro (h | h) <;> simp [h]
/-- Guarded zero characterization for `poleDominance` away from the imaginary axis when a modal
residue factor vanishes. -/
theorem poleDominance_eq_zero_of_degenerate (E A : Matrix r r ℂ) (B : Matrix r m ℂ)
    (C : Matrix p r ℂ) (S T : Matrix r r ℂ) (Λ : r → ℂ) (j : r) (hre : (Λ j).re ≠ 0)
    (h : C *ᵥ T.col j = 0 ∨ Bᴴ *ᵥ S.col j = 0) :
    poleDominance E A B C S T Λ j = 0 :=
  (poleDominance_eq_zero_iff E A B C S T Λ j hre).2 h
/-- Guarded strict positivity of `poleDominance`. -/
theorem poleDominance_pos (E A : Matrix r r ℂ) (B : Matrix r m ℂ) (C : Matrix p r ℂ)
    (S T : Matrix r r ℂ) (Λ : r → ℂ) (j : r) (hre : (Λ j).re ≠ 0) (hlam : Λ j ≠ 0)
    (hC : C *ᵥ T.col j ≠ 0) (hB : Bᴴ *ᵥ S.col j ≠ 0) : 0 < poleDominance E A B C S T Λ j := by
  rw [poleDominance_eq]; exact div_pos (mul_pos (mul_pos (norm_pos_iff.2 hlam)
    (norm_pos_iff.2 fun hz ↦ hC (congrArg WithLp.ofLp hz)))
    (norm_pos_iff.2 fun hz ↦ hB (congrArg WithLp.ofLp hz))) (abs_pos.2 hre)
/-- Literal swapped pole dominance replacing `T.col j` and `S.col j`. -/
noncomputable def poleDominanceSwapped (_E _A : Matrix r r ℂ) (B : Matrix r m ℂ)
    (C : Matrix p r ℂ) (S T : Matrix r r ℂ) (Λ : r → ℂ) (j : r) : ℝ :=
  ‖Λ j • vecMulVec (C *ᵥ S.col j) (star (Bᴴ *ᵥ T.col j))‖ / |(Λ j).re|
/-- Definitional expansion of `poleDominanceSwapped`. -/
theorem poleDominanceSwapped_def (E A : Matrix r r ℂ) (B : Matrix r m ℂ) (C : Matrix p r ℂ)
    (S T : Matrix r r ℂ) (Λ : r → ℂ) (j : r) : poleDominanceSwapped E A B C S T Λ j =
      ‖Λ j • vecMulVec (C *ᵥ S.col j) (star (Bᴴ *ᵥ T.col j))‖ / |(Λ j).re| := (rfl)
/-- Exact evaluation of `poleDominanceSwapped`. -/
theorem poleDominanceSwapped_eq (E A : Matrix r r ℂ) (B : Matrix r m ℂ) (C : Matrix p r ℂ)
    (S T : Matrix r r ℂ) (Λ : r → ℂ) (j : r) : poleDominanceSwapped E A B C S T Λ j = (‖Λ j‖ *
      ‖WithLp.toLp 2 (C *ᵥ S.col j)‖ * ‖WithLp.toLp 2 (Bᴴ *ᵥ T.col j)‖) / |(Λ j).re| := by
  rw [poleDominanceSwapped_def, Matrix.l2_opNorm_smul_vecMulVec_star]
end DominanceDefs

section SelectIndicesDefs
variable {k : Type*} [DecidableEq k]
/-- Adaptive order-selection truncation keeping `min candidates.card r_max` largest `dom`. -/
noncomputable def straikaSelectIndices (candidates : Finset k) (dom : k → ℝ) (r_max : ℕ) :
    Finset k := ((candidates.toList.mergeSort
    (fun a b ↦ @decide (dom b ≤ dom a) (Classical.propDecidable _))).take r_max).toFinset
/-- Definitional expansion of `straikaSelectIndices`. -/
theorem straikaSelectIndices_def (candidates : Finset k) (dom : k → ℝ) (r_max : ℕ) :
    straikaSelectIndices candidates dom r_max = ((candidates.toList.mergeSort (fun a b ↦
      @decide (dom b ≤ dom a) (Classical.propDecidable _))).take r_max).toFinset := (rfl)
/-- Selected indices are always a subset of `candidates`. -/
theorem straikaSelectIndices_subset (candidates : Finset k) (dom : k → ℝ) (r_max : ℕ) :
    straikaSelectIndices candidates dom r_max ⊆ candidates := fun _ hx ↦ by
  rw [straikaSelectIndices_def, List.mem_toFinset] at hx
  have hmem := List.mem_of_mem_take hx
  rwa [(List.mergeSort_perm candidates.toList _).mem_iff, Finset.mem_toList] at hmem
/-- Exact cardinality `(straikaSelectIndices candidates dom r_max).card`. -/
theorem straikaSelectIndices_card (candidates : Finset k) (dom : k → ℝ) (r_max : ℕ) :
    (straikaSelectIndices candidates dom r_max).card = min candidates.card r_max := by
  let le : k → k → Bool := fun a b ↦ @decide (dom b ≤ dom a) (Classical.propDecidable _)
  have hp := List.mergeSort_perm candidates.toList le
  rw [straikaSelectIndices_def, List.toFinset_card_of_nodup
    ((hp.nodup_iff.2 candidates.nodup_toList).take), List.length_take, hp.length_eq,
    Finset.length_toList, min_comm]
/-- Selected cardinality never exceeds `r_max`. -/
theorem straikaSelectIndices_card_le (candidates : Finset k) (dom : k → ℝ) (r_max : ℕ) :
    (straikaSelectIndices candidates dom r_max).card ≤ r_max := by
  rw [straikaSelectIndices_card]; exact min_le_right _ _
/-- When `candidates.card ≤ r_max`, `straikaSelectIndices` keeps all of `candidates`. -/
theorem straikaSelectIndices_eq_self_of_card_le (candidates : Finset k) (dom : k → ℝ)
    {r_max : ℕ} (hcard : candidates.card ≤ r_max) :
    straikaSelectIndices candidates dom r_max = candidates :=
  Finset.eq_of_subset_of_card_le (straikaSelectIndices_subset candidates dom r_max)
    (by rw [straikaSelectIndices_card, min_eq_left hcard])
/-- Optimality of `straikaSelectIndices`: every selected `a` dominates every rejected `b`. -/
theorem straikaSelectIndices_optimal (candidates : Finset k) (dom : k → ℝ) (r_max : ℕ)
    {a b : k} (ha : a ∈ straikaSelectIndices candidates dom r_max)
    (hb : b ∈ candidates \ straikaSelectIndices candidates dom r_max) : dom b ≤ dom a := by
  let le : k → k → Bool := fun x y ↦ @decide (dom y ≤ dom x) (Classical.propDecidable _)
  let sorted := candidates.toList.mergeSort le
  have hperm : sorted.Perm candidates.toList := List.mergeSort_perm candidates.toList le
  have ha' : a ∈ sorted.take r_max := by rwa [straikaSelectIndices_def, List.mem_toFinset] at ha
  have hb' : b ∈ sorted.drop r_max := by
    have hm : b ∈ sorted := hperm.mem_iff.2 (Finset.mem_toList.2 (Finset.mem_sdiff.1 hb).1)
    rw [← List.take_append_drop r_max sorted, List.mem_append] at hm
    exact hm.resolve_left fun h ↦
      (Finset.mem_sdiff.1 hb).2 (by rw [straikaSelectIndices_def, List.mem_toFinset]; exact h)
  have hpair : List.Pairwise (fun x y ↦ le x y = true)
      (sorted.take r_max ++ sorted.drop r_max) := by
    rw [List.take_append_drop]; exact List.pairwise_mergeSort (le := le)
      (fun _ _ _ h1 h2 ↦ by simp only [le, decide_eq_true_iff] at h1 h2 ⊢; exact h2.trans h1)
      (fun _ _ ↦ by simp only [le, Bool.or_eq_true, decide_eq_true_iff]; exact le_total _ _) _
  simpa only [le, decide_eq_true_iff] using (List.pairwise_append.1 hpair).2.2 a ha' b hb'
end SelectIndicesDefs

/-- Erratum 4 disproof: on a concrete non-normal real-entry Hurwitz `Fin 2` biorthogonal
descriptor realization `(E_L, A_L, B_L, C_L)`, pole `0` has nonzero true modal residue and
strictly dominates pole `1` under `poleDominance`, whereas `poleDominanceSwapped` evaluates pole
`0` to `0` and ranks it below pole `1`, reversing `straikaSelectIndices`. -/
theorem erratum_poleDominance_swapped_eigenvectors_disproof :
    let E_L : Matrix (Fin 2) (Fin 2) ℂ := 1
    let A_L : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ if i = 0 then -1 else if j = 0 then 0 else -2
    let B_L : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 0 then 4 else 1
    let C_L : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of fun _ _ ↦ 1
    let T : Matrix (Fin 2) (Fin 2) ℂ := of fun i j ↦ if i = 0 then 1 else if j = 0 then 0 else 1
    let S : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else 0) else if j = 0 then -1 else 1
    let Λ : Fin 2 → ℂ := ![-1, -2]; let Ω : Set ℝ := Set.Icc 0 5
    A_L * A_Lᴴ ≠ A_Lᴴ * A_L ∧ IsBiorthogonalPencil E_L A_L S T Λ ∧ IsHurwitzPencil E_L A_L ∧
      (Λ 0).re ≠ 0 ∧ (Λ 1).re ≠ 0 ∧ regionFilterFinset Λ Ω = Finset.univ ∧
      vecMulVec (C_L *ᵥ T.col 0) (star (B_Lᴴ *ᵥ S.col 0)) ≠ 0 ∧ C_L *ᵥ S.col 0 = 0 ∧
      poleDominance E_L A_L B_L C_L S T Λ 1 < poleDominance E_L A_L B_L C_L S T Λ 0 ∧
      poleDominanceSwapped E_L A_L B_L C_L S T Λ 0 = 0 ∧
      poleDominanceSwapped E_L A_L B_L C_L S T Λ 0 <
        poleDominanceSwapped E_L A_L B_L C_L S T Λ 1 ∧
      straikaSelectIndices (regionFilterFinset Λ Ω) (poleDominance E_L A_L B_L C_L S T Λ) 1 =
        {0} ∧ straikaSelectIndices (regionFilterFinset Λ Ω)
        (poleDominanceSwapped E_L A_L B_L C_L S T Λ) 1 = {1} := by
  intro E_L A_L B_L C_L T S Λ Ω; have hnonnorm : A_L * A_Lᴴ ≠ A_Lᴴ * A_L := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0; simp [A_L, Matrix.mul_apply] at h00
  have hbio : IsBiorthogonalPencil E_L A_L S T Λ := (isBiorthogonalPencil_iff ..).2 ⟨by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [S, E_L, T, Matrix.mul_apply, conjTranspose_apply],
    by ext i j; fin_cases i <;> fin_cases j <;>
      simp [S, A_L, T, Λ, Matrix.mul_apply, conjTranspose_apply]; ring⟩
  have hhur : IsHurwitzPencil E_L A_L :=
    (isHurwitzPencil_iff_re_neg hbio).2 fun k ↦ by fin_cases k <;> simp [Λ]
  have hreg : regionFilterFinset Λ Ω = Finset.univ := by
    ext k; fin_cases k <;> simp [Ω, Λ, mem_regionFilterFinset]
  have hmv (M : Matrix (Fin 1) (Fin 2) ℂ) (v : Fin 2 → ℂ) (a : ℂ)
      (h : M 0 0 * v 0 + M 0 1 * v 1 = a) : M *ᵥ v = ![a] := by
    ext i; fin_cases i; simpa [mulVec, dotProduct, Fin.sum_univ_two] using h
  have hCT0 : C_L *ᵥ T.col 0 = ![1] := hmv _ _ _ (by simp [C_L, T])
  have hBS0 : B_Lᴴ *ᵥ S.col 0 = ![3] := hmv _ _ _ (by simp [B_L, S]; norm_num)
  have hCS0 : C_L *ᵥ S.col 0 = 0 := by ext i; fin_cases i; simp [C_L, S, mulVec, dotProduct]
  have hres0 : vecMulVec (C_L *ᵥ T.col 0) (star (B_Lᴴ *ᵥ S.col 0)) ≠ 0 := fun h0 ↦ by
    have h00 := congrFun (congrFun h0 0) 0; rw [vecMulVec_apply, hCT0, hBS0] at h00; simp at h00
  have lp_norm (a : ℂ) : ‖WithLp.toLp 2 (![a] : Fin 1 → ℂ)‖ = ‖a‖ := by simp [PiLp.norm_eq_of_L2]
  have hdom0 : poleDominance E_L A_L B_L C_L S T Λ 0 = 3 := by
    rw [poleDominance_eq, hCT0, hBS0, lp_norm, lp_norm]; simp [Λ]
  have hdom1 : poleDominance E_L A_L B_L C_L S T Λ 1 = 2 := by
    rw [poleDominance_eq, hmv C_L (T.col 1) 2 (by simp [C_L, T]; norm_num),
      hmv B_Lᴴ (S.col 1) 1 (by simp [B_L, S]), lp_norm, lp_norm]; simp [Λ]
  have hsw0 : poleDominanceSwapped E_L A_L B_L C_L S T Λ 0 = 0 := by
    rw [poleDominanceSwapped_eq, hCS0]; simp
  have hsw1 : poleDominanceSwapped E_L A_L B_L C_L S T Λ 1 = 5 := by
    rw [poleDominanceSwapped_eq, hmv C_L (S.col 1) 1 (by simp [C_L, S]),
      hmv B_Lᴴ (T.col 1) 5 (by simp [B_L, T]; norm_num), lp_norm, lp_norm]; simp [Λ]
  have hsel_eq (dom : Fin 2 → ℝ) (i j : Fin 2) (hdom : dom j < dom i) :
      straikaSelectIndices (regionFilterFinset Λ Ω) dom 1 = {i} := by
    have hc : (straikaSelectIndices (regionFilterFinset Λ Ω) dom 1).card = 1 := by
      rw [straikaSelectIndices_card, hreg]; simp
    obtain ⟨x, hx⟩ := Finset.card_eq_one.1 hc; by_cases hxi : x = i; · exact hxi ▸ hx
    · have hxj : x = j := by fin_cases i <;> fin_cases j <;> fin_cases x <;> simp_all
      have hopt := straikaSelectIndices_optimal (regionFilterFinset Λ Ω) dom 1 (a := x) (b := i)
        (by rw [hx]; simp) (by rw [hx, hreg]; simp [Ne.symm hxi]); rw [hxj] at hopt; linarith
  exact ⟨hnonnorm, hbio, hhur, by simp [Λ], by simp [Λ], hreg, hres0, hCS0, by linarith, hsw0,
    by linarith, hsel_eq _ 0 1 (by linarith), hsel_eq _ 1 0 (by linarith)⟩

end RegionAndDominance

section CompleteStrAIKAStep

private lemma loewnerPencil_isUnit {q m p : Type*} [Fintype q] [DecidableEq q] [Fintype m]
    [Fintype p] {μ κ : q → ℂ} {l : q → p → ℂ} {v r_dir : q → m → ℂ} {w : q → p → ℂ}
    {S T : Matrix q q ℂ} {Λ : q → ℂ}
    (hbio : IsBiorthogonalPencil (loewnerE μ κ l v r_dir w) (loewnerA μ κ l v r_dir w) S T Λ)
    {z : ℂ} (hz : ∀ k, z ≠ Λ k) : IsUnit
      (tangentialShiftedLoewner μ κ l v r_dir w - z • tangentialLoewner μ κ l v r_dir w) := by
  have hpen := (isUnit_pencil_iff_forall_ne hbio z).2 hz
  rwa [loewnerE_def, loewnerA_def, smul_neg, sub_neg_eq_add, neg_add_eq_sub] at hpen

section SurrogateDef
variable {n m p r q : Type*} [Fintype n] [Fintype m] [Fintype p] [Fintype r] [Fintype q]
  [DecidableEq r] [DecidableEq q] (K : ℂ → Matrix n n ℂ) (B : ℂ → Matrix n m ℂ)
  (C : ℂ → Matrix p n ℂ) (V W : Matrix n r ℂ) (μ κ : q → ℂ) (l : q → p → ℂ) (r_dir : q → m → ℂ)
/-- Transfer function of the sampled Loewner surrogate constructed in `StrAIKA`. -/
noncomputable def straikaSurrogateTransfer (s : ℂ) : Matrix p m ℂ :=
  let H_hat := structuredTransfer (projectedK K V W) (projectedB B W) (projectedC C V)
  loewnerTransfer μ κ l (loewnerLeftData H_hat μ l) r_dir (loewnerRightData H_hat κ r_dir) s
/-- Definitional expansion of `straikaSurrogateTransfer`. -/
theorem straikaSurrogateTransfer_def (s : ℂ) : straikaSurrogateTransfer K B C V W μ κ l r_dir s =
    loewnerTransfer μ κ l (loewnerLeftData (structuredTransfer (projectedK K V W)
      (projectedB B W) (projectedC C V)) μ l) r_dir (loewnerRightData (structuredTransfer
      (projectedK K V W) (projectedB B W) (projectedC C V)) κ r_dir) s := (rfl)
/-- Entrywise evaluation of `straikaSurrogateTransfer`. -/
@[simp, grind =] theorem straikaSurrogateTransfer_apply (s : ℂ) (a : p) (d : m) :
    straikaSurrogateTransfer K B C V W μ κ l r_dir s a d = loewnerTransfer μ κ l (loewnerLeftData
      (structuredTransfer (projectedK K V W) (projectedB B W) (projectedC C V)) μ l) r_dir
      (loewnerRightData (structuredTransfer (projectedK K V W) (projectedB B W) (projectedC C V))
      κ r_dir) s a d := (rfl)
end SurrogateDef

/-- Complete `StrAIKA` step soundness: Hermite interpolation of `H_hat`, tangential Loewner
interpolation by `straikaSurrogateTransfer`, and optimal dominance truncation on `Ω`. -/
theorem straika_step_soundness {n m p r r' q : Type*} [Fintype n] [Fintype m] [Fintype p]
    [Fintype r] [Fintype r'] [Fintype q] [DecidableEq n] [DecidableEq m] [DecidableEq r']
    [DecidableEq q] (K : ℂ → Matrix n n ℂ) (B : ℂ → Matrix n m ℂ) (C : ℂ → Matrix p n ℂ)
    (V W : Matrix n r' ℂ) (σ : r → ℂ) (b : r → m → ℂ) (c : r → p → ℂ) (μ κ : q → ℂ)
    (l : q → p → ℂ) (r_dir : q → m → ℂ) (S T : Matrix q q ℂ) (Λ : q → ℂ) (Ω : Set ℝ) (r_max : ℕ)
    (hV : LinearMap.range (rightKrylovBasis K B σ b).mulVecLin ≤ LinearMap.range V.mulVecLin)
    (hW : LinearMap.range (leftKrylovBasis K C σ c).mulVecLin ≤ LinearMap.range W.mulVecLin)
    (hK : ∀ j, IsUnit (K (σ j))) (hKr : ∀ j, IsUnit (projectedK K V W (σ j)))
    (hKinv : ∀ j, AnalyticAt ℂ (fun s ↦ (K s)⁻¹) (σ j))
    (hKrinv : ∀ j, AnalyticAt ℂ (fun s ↦ (projectedK K V W s)⁻¹) (σ j))
    (hBa : ∀ j, AnalyticAt ℂ B (σ j)) (hCa : ∀ j, AnalyticAt ℂ C (σ j)) (hne : ∀ j i, μ j ≠ κ i)
    (hbio : let H_hat := structuredTransfer (projectedK K V W) (projectedB B W) (projectedC C V)
      let v := loewnerLeftData H_hat μ l; let w := loewnerRightData H_hat κ r_dir
      IsBiorthogonalPencil (loewnerE μ κ l v r_dir w) (loewnerA μ κ l v r_dir w) S T Λ)
    (hreg_κ : ∀ i k, κ i ≠ Λ k) (hreg_μ : ∀ j k, μ j ≠ Λ k) :
    let H := structuredTransfer K B C
    let H_hat := structuredTransfer (projectedK K V W) (projectedB B W) (projectedC C V)
    let v := loewnerLeftData H_hat μ l; let w := loewnerRightData H_hat κ r_dir
    let E_L := loewnerE μ κ l v r_dir w; let A_L := loewnerA μ κ l v r_dir w
    let B_L := loewnerB v; let C_L := loewnerC w
    let H_L := straikaSurrogateTransfer K B C V W μ κ l r_dir
    let selected :=
      straikaSelectIndices (regionFilterFinset Λ Ω) (poleDominance E_L A_L B_L C_L S T Λ) r_max
    (∀ j : r, H (σ j) *ᵥ b j = H_hat (σ j) *ᵥ b j ∧
        star (c j) ᵥ* H (σ j) = star (c j) ᵥ* H_hat (σ j) ∧
        star (c j) ⬝ᵥ (deriv H (σ j) *ᵥ b j) = star (c j) ⬝ᵥ (deriv H_hat (σ j) *ᵥ b j)) ∧
      (∀ i : q, H_L (κ i) *ᵥ r_dir i = H_hat (κ i) *ᵥ r_dir i) ∧
      (∀ j : q, star (l j) ᵥ* H_L (μ j) = star (l j) ᵥ* H_hat (μ j)) ∧
      selected.card = min (regionFilterFinset Λ Ω).card r_max ∧
      selected.card ≤ r_max ∧ (∀ j ∈ selected, |(-star (Λ j)).im| ∈ Ω) ∧
      (∀ a ∈ selected, ∀ u ∈ regionFilterFinset Λ Ω \ selected,
        poleDominance E_L A_L B_L C_L S T Λ u ≤ poleDominance E_L A_L B_L C_L S T Λ a) := by
  intro H H_hat v w E_L A_L B_L C_L H_L selected
  refine ⟨fun j ↦ projection_bitangential_hermite_interp K B C V W σ b c hV hW j
      (hK j) (hKr j) (hKinv j) (hKrinv j) (hBa j) (hCa j),
    fun i ↦ loewnerTransfer_interp_right H_hat μ κ l r_dir (fun j ↦ hne j i)
      (loewnerPencil_isUnit hbio (hreg_κ i)),
    fun j ↦ loewnerTransfer_interp_left H_hat μ κ l r_dir (fun i ↦ hne j i)
      (loewnerPencil_isUnit hbio (hreg_μ j)),
    straikaSelectIndices_card _ _ _, straikaSelectIndices_card_le _ _ _, fun j hj ↦ ?_,
    fun a ha u hu ↦ straikaSelectIndices_optimal _ _ _ ha hu⟩
  simpa using (mem_regionFilterFinset Λ Ω j).1 (straikaSelectIndices_subset _ _ _ hj)

/-- Realified `StrAIKA` soundness: `[Re V, Im V]` projection preserves reflection and Loewner
realification yields entrywise real `(E_R, A_R, B_R, C_R)` matching `straikaSurrogateTransfer`. -/
theorem straika_realify_step_soundness {n m p k q₀ : Type*} [Fintype n] [Fintype m] [Fintype p]
    [Fintype k] [Fintype q₀] [DecidableEq n] [DecidableEq k] [DecidableEq q₀]
    (K : ℂ → Matrix n n ℂ) (B : ℂ → Matrix n m ℂ) (C : ℂ → Matrix p n ℂ) (σ : k × Fin 2 → ℂ)
    (b : k × Fin 2 → m → ℂ) (c : k × Fin 2 → p → ℂ) (μ κ : q₀ × Fin 2 → ℂ)
    (l : q₀ × Fin 2 → p → ℂ) (r_dir : q₀ × Fin 2 → m → ℂ) (hK_refl : HasReflectionPrinciple K)
    (hB_refl : HasReflectionPrinciple B) (hC_refl : HasReflectionPrinciple C)
    (hσb : HasConjugatePairs σ b) (hσc : HasConjugatePairs σ c) (hμl : HasConjugatePairs μ l)
    (hκr : HasConjugatePairs κ r_dir) (hne : ∀ j i, μ j ≠ κ i) :
    let V_R := realifyPairMatrix (rightKrylovBasis K B σ b)
    let W_R := realifyPairMatrix (leftKrylovBasis K C σ c)
    let H_hat := structuredTransfer (projectedK K V_R W_R) (projectedB B W_R) (projectedC C V_R)
    let v := loewnerLeftData H_hat μ l; let w := loewnerRightData H_hat κ r_dir
    let J := loewnerRealifyMatrix q₀
    let E_R := Jᴴ * loewnerE μ κ l v r_dir w * J; let A_R := Jᴴ * loewnerA μ κ l v r_dir w * J
    let B_R := Jᴴ * loewnerB v; let C_R := loewnerC w * J
    HasReflectionPrinciple H_hat ∧ (∀ a d, (E_R a d).im = 0) ∧ (∀ a d, (A_R a d).im = 0) ∧
      (∀ a x, (B_R a x).im = 0) ∧ (∀ y d, (C_R y d).im = 0) ∧
      (∀ s : ℂ, pencilTransfer E_R A_R B_R C_R s =
        straikaSurrogateTransfer K B C V_R W_R μ κ l r_dir s) ∧
      (∀ i : q₀ × Fin 2, IsUnit (tangentialShiftedLoewner μ κ l v r_dir w -
          κ i • tangentialLoewner μ κ l v r_dir w) →
        pencilTransfer E_R A_R B_R C_R (κ i) *ᵥ r_dir i = H_hat (κ i) *ᵥ r_dir i) ∧
      (∀ j : q₀ × Fin 2, IsUnit (tangentialShiftedLoewner μ κ l v r_dir w -
          μ j • tangentialLoewner μ κ l v r_dir w) →
        star (l j) ᵥ* pencilTransfer E_R A_R B_R C_R (μ j) = star (l j) ᵥ* H_hat (μ j)) := by
  intro V_R W_R H_hat v w J E_R A_R B_R C_R; classical
  obtain ⟨_, _, _, _, hH_hat_refl, _⟩ :=
    sptfirka_realify_real_and_interp K B C σ b c hK_refl hB_refl hC_refl hσb hσc
  obtain ⟨hE, hA, hB, hC, htf, hiR, hiL⟩ := loewnerRealify_real_and_interp H_hat
    (fun s ↦ ((hasReflectionPrinciple_iff H_hat).1 hH_hat_refl s).symm) μ κ l r_dir hμl hκr
  exact ⟨hH_hat_refl, hE, hA, hB, hC, htf,
    fun i hu ↦ hiR i (fun j ↦ hne j i) hu, fun j hu ↦ hiL j (fun i ↦ hne j i) hu⟩

end CompleteStrAIKAStep

end StrAIKA

/-! ### 4. End-to-End Joint Witness on a Time-Delay System (Section 4) -/

section TimeDelayWitness

private noncomputable abbrev tdW : ℂ := 2 * (Real.pi : ℂ) * Complex.I
private def tdAeff : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then -1 else if i = 0 then 3 else -3
private def tde12 : Fin 2 ≃ Fin 1 × Fin 2 :=
  ⟨fun x ↦ (0, x), fun p ↦ p.2, fun _ ↦ rfl, fun ⟨x, _⟩ ↦ Subsingleton.elim x 0 ▸ rfl⟩
private def tde0 : Fin 2 → ℂ := fun j ↦ if j = 0 then 1 else 0
private lemma td_hasConjPairs_e0 (f : Fin 1 × Fin 2 → ℂ)
    (hf : ∀ i : Fin 1, f (i, 1) = star (f (i, 0))) : HasConjugatePairs f (fun _ ↦ tde0) :=
  (hasConjugatePairs_iff _ _).2 ⟨hf, fun i x ↦ by fin_cases i; fin_cases x <;> simp [tde0]⟩
private lemma td_im_pi_ne {m : ℤ} (hm : m ≠ 0) : ((m : ℂ) * tdW + 1).im ≠ 0 := by
  rw [show ((m : ℂ) * tdW + 1).im = 2 * (m : ℝ) * Real.pi by simp [tdW, Complex.mul_im]; ring]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (Int.cast_ne_zero.2 hm)) Real.pi_pos.ne'
private lemma two_by_two_im_pi_det_ne {k : ℤ} (hk : k ≠ 0) :
    (((k : ℂ) * tdW + 1) ^ 2 + 9 : ℂ) ≠ 0 := fun h ↦ by
  have him := congrArg Complex.im h; rw [Complex.add_im, pow_two, Complex.mul_im,
    show ((k : ℂ) * tdW + 1).re = 1 by simp [tdW, Complex.mul_re]] at him
  simp only [Complex.im_ofNat, Complex.zero_im] at him; exact td_im_pi_ne hk (by linarith)
private lemma tdAeff_sub_eq (m : ℤ) : ((m : ℂ) * tdW) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - tdAeff =
    Matrix.of fun i j : Fin 2 ↦ if i = j then (m : ℂ) * tdW + 1 else if i = 0 then -3 else 3 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [tdAeff]
private lemma tdAeff_sub_isUnit {m : ℤ} (hm : m ≠ 0) :
    IsUnit (((m : ℂ) * tdW) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - tdAeff) := by
  rw [tdAeff_sub_eq, isUnit_iff_isUnit_det, Matrix.det_fin_two, isUnit_iff_ne_zero]
  simp only [Matrix.of_apply, ↓reduceIte, (by decide : (0 : Fin 2) ≠ 1),
    (by decide : (1 : Fin 2) ≠ 0), show ∀ z : ℂ, z * z - (-3 : ℂ) * 3 = z ^ 2 + 9 from
      fun _ ↦ by ring]; exact two_by_two_im_pi_det_ne hm
private lemma tdAeff_sub_inv {m : ℤ} (hm : m ≠ 0) :
    (((m : ℂ) * tdW) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - tdAeff)⁻¹ =
      (((m : ℂ) * tdW + 1) ^ 2 + 9)⁻¹ • Matrix.of fun i j : Fin 2 ↦
        if i = j then (m : ℂ) * tdW + 1 else if i = 0 then 3 else -3 := by
  rw [tdAeff_sub_eq]; refine Matrix.inv_eq_right_inv ?_
  have hz := two_by_two_im_pi_det_ne hm; generalize (m : ℂ) * tdW + 1 = z at hz ⊢
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp <;> ring
private lemma tdAeff_sub_conj_inv (z : ℂ) : (star z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - tdAeff)⁻¹ =
    (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - tdAeff)⁻¹.map star := by
  rw [map_star_inv_alg]; congr 1; ext i j
  fin_cases i <;> fin_cases j <;> simp [tdAeff, map_ofNat]
private lemma td_K_two_pi {E A0 Ad : Matrix (Fin 2) (Fin 2) ℂ} (hE : E = 1)
    (hAAd : A0 + Ad = tdAeff) (m : ℤ) : timeDelayK 1 E A0 Ad ((m : ℂ) * tdW) =
      ((m : ℂ) * tdW) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - tdAeff := by
  rw [timeDelayK_def, show Complex.exp (-(((1 : ℝ) : ℂ) * ((m : ℂ) * tdW))) = 1 by
    simpa [show -(((1 : ℝ) : ℂ) * ((m : ℂ) * tdW)) = ((-m : ℤ) : ℂ) * tdW by simp [tdW]] using
      Complex.exp_int_mul_two_pi_mul_I (-m), one_smul, sub_sub, hE, hAAd]
private lemma td_conj_sub_isUnit {m : ℤ} (hm : m ≠ 0) {r : ℝ} (hr : r ≠ 0)
    {M : Matrix (Fin 2) (Fin 2) ℂ}
    (h00 : M 0 0 = (((m : ℂ) * tdW + 1) ^ 2 + 9)⁻¹ * ((m : ℂ) * tdW + 1))
    (h10 : M 1 0 = (((m : ℂ) * tdW + 1) ^ 2 + 9)⁻¹ * (r : ℂ))
    (h01 : M 0 1 = star (M 0 0)) (h11 : M 1 1 = star (M 1 0)) : IsUnit M := by
  let z := (m : ℂ) * tdW + 1; let d := (z ^ 2 + 9)⁻¹
  rw [isUnit_iff_isUnit_det, Matrix.det_fin_two, isUnit_iff_ne_zero, h01, h11, h00, h10,
    show (d * z) * star (d * (r : ℂ)) - star (d * z) * (d * (r : ℂ)) =
      (d * star d * (r : ℂ)) * (z - star z) by
      simp only [star_mul', Complex.star_def, Complex.conj_ofReal]; ring]
  have hd : d ≠ 0 := inv_ne_zero (two_by_two_im_pi_det_ne hm)
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero hd (star_ne_zero.2 hd))
    (Complex.ofReal_ne_zero.2 hr)) fun h ↦ td_im_pi_ne hm ?_
  have him := congrArg Complex.im h
  simp only [Complex.sub_im, Complex.star_def, Complex.conj_im, Complex.zero_im] at him; linarith
private lemma rank_two_of_isUnit_submatrix {α : Type*} [Fintype α] (e : Fin 2 ≃ α)
    {M : Matrix (Fin 2) α ℂ} (hU : IsUnit (M.submatrix id e)) : M.rank = 2 := by
  rw [← Matrix.rank_submatrix M (Equiv.refl _) e, Equiv.coe_refl, Matrix.rank,
    LinearMap.range_eq_top.2 (mulVec_surjective_iff_isUnit.2 hU), finrank_top,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
private lemma isUnit_of_submatrix_equiv {α : Type*} [Fintype α] [DecidableEq α] (e : Fin 2 ≃ α)
    {M : Matrix α α ℂ} (hU : IsUnit (M.submatrix e e)) : IsUnit M := by
  obtain ⟨Minv, hMinv⟩ := hU.exists_right_inv
  exact isUnit_iff_exists_inv.2 ⟨Minv.submatrix e.symm e.symm, by
    rw [show M = (M.submatrix e e).submatrix e.symm e.symm by ext; simp, ← Matrix.submatrix_mul
      (M.submatrix e e) Minv e.symm e.symm e.symm e.symm.bijective, hMinv,
      Matrix.submatrix_one_equiv e.symm]⟩

private lemma loewner_cauchy_a_eff {q : Type*} (A_eff : Matrix (Fin 2) (Fin 2) ℂ)
    (H_hat : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (μ κ : q → ℂ) (l r_dir : q → Fin 2 → ℂ)
    (hne : ∀ j i, μ j ≠ κ i) (hμ_unit : ∀ j, IsUnit (μ j • 1 - A_eff))
    (hκ_unit : ∀ i, IsUnit (κ i • 1 - A_eff)) (hHμ : ∀ j, H_hat (μ j) = (μ j • 1 - A_eff)⁻¹)
    (hHκ : ∀ i, H_hat (κ i) = (κ i • 1 - A_eff)⁻¹) :
    let v := loewnerLeftData H_hat μ l; let w := loewnerRightData H_hat κ r_dir
    let O_mat := Matrix.of fun j a ↦ (star (l j) ᵥ* (μ j • 1 - A_eff)⁻¹) a
    let R_mat := Matrix.of fun a i ↦ ((κ i • 1 - A_eff)⁻¹ *ᵥ r_dir i) a
    loewnerE μ κ l v r_dir w = O_mat * R_mat ∧
      loewnerA μ κ l v r_dir w = O_mat * A_eff * R_mat := by
  intro v w O_mat R_mat; have hnum (α β : ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ) (j i : q)
      (hX : α • (κ i • 1 - A_eff) - β • (μ j • 1 - A_eff) = -((μ j - κ i) • X)) :
      -((α * (star (v j) ⬝ᵥ r_dir i) - β * (star (l j) ⬝ᵥ w i)) / (μ j - κ i)) =
        (O_mat * X * R_mat) j i := by
    let M1 := μ j • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A_eff; let M2 := κ i • 1 - A_eff
    have hdiff : α • M1⁻¹ - β • M2⁻¹ = -((μ j - κ i) • (M1⁻¹ * X * M2⁻¹)) := by
      calc α • M1⁻¹ - β • M2⁻¹ = α • (M1⁻¹ * (M2 * M2⁻¹)) - β • ((M1⁻¹ * M1) * M2⁻¹) := by
            rw [Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 (hκ_unit i)),
              Matrix.mul_one, Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 (hμ_unit j)),
              Matrix.one_mul]
        _ = M1⁻¹ * (α • M2 - β • M1) * M2⁻¹ := by simp only [Matrix.mul_sub, Matrix.sub_mul,
            Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
        _ = -((μ j - κ i) • (M1⁻¹ * X * M2⁻¹)) := by rw [hX]; simp [Matrix.mul_assoc]
    have hquad : star (l j) ⬝ᵥ ((M1⁻¹ * X * M2⁻¹) *ᵥ r_dir i) = (O_mat * X * R_mat) j i := by
      simp [O_mat, R_mat, M1, M2, Matrix.mul_apply, mulVec, vecMul, dotProduct, Fin.sum_univ_two]
      ring
    rw [neg_eq_iff_eq_neg, div_eq_iff (sub_ne_zero.2 (hne j i)),
      show star (v j) = star (l j) ᵥ* M1⁻¹ by simp [v, star_loewnerLeftData, hHμ j, M1],
      show w i = M2⁻¹ *ᵥ r_dir i by simp [w, loewnerRightData_def, hHκ i, M2],
      ← dotProduct_mulVec, ← smul_eq_mul, ← dotProduct_smul, ← smul_mulVec, ← smul_eq_mul,
      ← dotProduct_smul, ← smul_mulVec, ← dotProduct_sub, ← sub_mulVec, hdiff, neg_mulVec,
      smul_mulVec, dotProduct_neg, dotProduct_smul, smul_eq_mul, hquad]; ring
  constructor <;> ext j i
  · simpa [loewnerE_apply] using hnum 1 1 1 j i (by ext a b; by_cases hab : a = b <;> simp [hab])
  · simpa [loewnerA_apply] using
      hnum (μ j) (κ i) A_eff j i (by ext a b; by_cases hab : a = b <;> simp [hab] <;> ring)

private lemma td_realify_sub_isUnit (M : Matrix (Fin 2) (Fin 1 × Fin 2) ℂ)
    (hc : ∀ r i, M r (i, 1) = star (M r (i, 0))) (hu : IsUnit (M.submatrix id tde12)) :
    IsUnit ((realifyPairMatrix M).submatrix id tde12) := by
  rw [show (realifyPairMatrix M).submatrix id tde12 = M.submatrix id tde12 *
      (conjSplitMatrix (Fin 1)).submatrix tde12 tde12 by
    rw [realifyPairMatrix_eq_mul_conjSplitMatrix M hc,
      Matrix.submatrix_mul M (conjSplitMatrix (Fin 1)) id tde12 tde12 tde12.bijective]]
  refine hu.mul ((isUnit_iff_isUnit_det _).2 ?_)
  rw [Matrix.det_fin_two, isUnit_iff_ne_zero]; intro h; have him := congrArg Complex.im h
  dsimp [tde12] at him; simp [conjSplitMatrix_apply, conjSplitTwo_apply] at him
private lemma td_obs_unit {m : ℤ} (hm : m ≠ 0) (μ : Fin 1 × Fin 2 → ℂ)
    (h0 : μ (0, 0) = (m : ℂ) * tdW) (h1 : μ (0, 1) = star (μ (0, 0))) :
    IsUnit ((Matrix.of fun j a ↦ (star tde0 ᵥ*
      (μ j • (1 : Matrix (Fin 2) (Fin 2) ℂ) - tdAeff)⁻¹) a).submatrix tde12 id) := by
  have hM0 (k) : (star tde0 ᵥ* (μ (0, 0) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - tdAeff)⁻¹) k =
      (((m : ℂ) * tdW + 1) ^ 2 + 9)⁻¹ * (if k = 0 then (m : ℂ) * tdW + 1 else 3) := by
    fin_cases k <;> (rw [h0, tdAeff_sub_inv hm]; simp [tde0, vecMul, dotProduct])
  have hM1 (k) : (star tde0 ᵥ* (μ (0, 1) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - tdAeff)⁻¹) k =
      star ((star tde0 ᵥ* (μ (0, 0) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - tdAeff)⁻¹) k) := by
    rw [h1, tdAeff_sub_conj_inv]; simp [tde0, vecMul, dotProduct]
  rw [isUnit_iff_isUnit_det, ← det_transpose, ← isUnit_iff_isUnit_det]
  exact td_conj_sub_isUnit hm (by norm_num : (3 : ℝ) ≠ 0) (hM0 0) (hM0 1) (hM1 0) (hM1 1)
private lemma td_ctrl_unit {m : ℤ} (hm : m ≠ 0) (κ : Fin 1 × Fin 2 → ℂ)
    (h0 : κ (0, 0) = (m : ℂ) * tdW) (h1 : κ (0, 1) = star (κ (0, 0))) :
    IsUnit ((Matrix.of fun a i ↦ ((κ i • (1 : Matrix (Fin 2) (Fin 2) ℂ) - tdAeff)⁻¹ *ᵥ
      tde0) a).submatrix id tde12) := by
  have hM0 (k) : ((κ (0, 0) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - tdAeff)⁻¹ *ᵥ tde0) k =
      (((m : ℂ) * tdW + 1) ^ 2 + 9)⁻¹ * (if k = 0 then (m : ℂ) * tdW + 1 else (-3 : ℝ)) := by
    fin_cases k <;> (rw [h0, tdAeff_sub_inv hm]; simp [tde0, mulVec, dotProduct])
  have hM1 (k) : ((κ (0, 1) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - tdAeff)⁻¹ *ᵥ tde0) k =
      star (((κ (0, 0) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - tdAeff)⁻¹ *ᵥ tde0) k) := by
    rw [h1, tdAeff_sub_conj_inv]; simp [tde0, mulVec, dotProduct]
  exact td_conj_sub_isUnit hm (by norm_num : (-3 : ℝ) ≠ 0) (hM0 0) (hM0 1) (hM1 0) (hM1 1)

private lemma td_loewner_biorth (E_L A_L : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℂ)
    (O_mat : Matrix (Fin 1 × Fin 2) (Fin 2) ℂ) (R_mat : Matrix (Fin 2) (Fin 1 × Fin 2) ℂ)
    (Λ : Fin 1 × Fin 2 → ℂ) (hΛ0 : Λ (0, 0) = -1 + 3 * Complex.I)
    (hΛ1 : Λ (0, 1) = -1 - 3 * Complex.I) (hEL : E_L = O_mat * R_mat)
    (hAL : A_L = O_mat * tdAeff * R_mat) (hUO : IsUnit (O_mat.submatrix tde12 id))
    (hUR : IsUnit (R_mat.submatrix id tde12)) :
    ∃ S T : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℂ,
      IsBiorthogonalPencil E_L A_L S T Λ ∧ IsHurwitzPencil E_L A_L := by
  let U_O := O_mat.submatrix tde12 id; let U_R := R_mat.submatrix id tde12
  let T_eff : Matrix (Fin 2) (Fin 2) ℂ :=
    of fun i j ↦ if i = 0 then 1 else if j = 0 then Complex.I else -Complex.I
  let S_eff : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • T_eff
  let S2 := (U_O⁻¹)ᴴ * S_eff; let T2 := U_R⁻¹ * T_eff
  let S := S2.submatrix tde12.symm tde12.symm; let T := T2.submatrix tde12.symm tde12.symm
  have hST : S_effᴴ * T_eff = 1 := by ext i j; fin_cases i <;> fin_cases j <;>
    simp [S_eff, T_eff, Matrix.mul_apply, conjTranspose_apply, map_ofNat] <;> ring_nf <;>
    simp [Complex.I_sq] <;> ring
  have hSAT : S_effᴴ * tdAeff * T_eff = diagonal (fun j : Fin 2 ↦ Λ (tde12 j)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S_eff, T_eff, tdAeff, Matrix.mul_apply,
      conjTranspose_apply, map_ofNat, tde12, hΛ0, hΛ1] <;> ring_nf <;>
      simp [Complex.I_sq] <;> ring
  have hsand (X : Matrix (Fin 2) (Fin 2) ℂ) : Sᴴ * (O_mat * X * R_mat) * T =
      (S_effᴴ * X * T_eff).submatrix tde12.symm tde12.symm := by
    have hM : O_mat * X * R_mat = (U_O * X * U_R).submatrix tde12.symm tde12.symm := by
      ext ⟨i₀, i₁⟩ ⟨j₀, j₁⟩; fin_cases i₀; fin_cases j₀; simp [U_O, U_R, Matrix.mul_apply, tde12]
    rw [hM, show Sᴴ = S2ᴴ.submatrix tde12.symm tde12.symm by ext; simp [S, conjTranspose_apply],
      ← submatrix_mul S2ᴴ _ tde12.symm tde12.symm tde12.symm tde12.symm.bijective,
      ← submatrix_mul (S2ᴴ * _) T2 tde12.symm tde12.symm tde12.symm tde12.symm.bijective]
    congr 1; simp only [S2, T2, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U_O⁻¹ U_O, Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hUO),
      Matrix.one_mul, ← Matrix.mul_assoc U_R,
      Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hUR), Matrix.one_mul]
  have hbio : IsBiorthogonalPencil E_L A_L S T Λ := (isBiorthogonalPencil_iff ..).2 ⟨by
    rw [hEL, ← Matrix.mul_one O_mat, hsand 1, Matrix.mul_one, hST,
      Matrix.submatrix_one_equiv tde12.symm], by
    rw [hAL, hsand tdAeff, hSAT]; ext ⟨i₀, i₁⟩ ⟨j₀, j₁⟩
    fin_cases i₀; fin_cases j₀; fin_cases i₁ <;> fin_cases j₁ <;> simp [tde12]⟩
  exact ⟨S, T, hbio, (isHurwitzPencil_iff_re_neg hbio).2 fun ⟨k₀, k₁⟩ ↦ by
    fin_cases k₀; fin_cases k₁ <;> simp [hΛ0, hΛ1]⟩

/-- End-to-end joint `StrAIKA` witness on a non-degenerate `Fin 2` real time-delay system
(`τ = 1`) with conjugate-paired initial points, `[Re V, Im V]` realification, Loewner surrogate
realization, Hurwitz stability, and adaptive region/dominance selection. -/
theorem straika_timeDelay_joint_witness_fin_two :
    let τ : ℝ := 1; let E₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let A₀₀ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = j then 0 else if i = 0 then 3 else -3
    let Ad₀ : Matrix (Fin 2) (Fin 2) ℝ := -1; let B₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let C₀ : Matrix (Fin 2) (Fin 2) ℝ := 1; let E := E₀.map Complex.ofReal
    let A0 := A₀₀.map Complex.ofReal; let Ad := Ad₀.map Complex.ofReal
    let B := B₀.map Complex.ofReal; let C := C₀.map Complex.ofReal
    let K := timeDelayK τ E A0 Ad; let H := structuredTransfer K (fun _ ↦ B) (fun _ ↦ C)
    let σ : Fin 1 × Fin 2 → ℂ := fun p ↦
      if p.2 = 0 then 2 * (Real.pi : ℂ) * Complex.I else -(2 * (Real.pi : ℂ) * Complex.I)
    let b : Fin 1 × Fin 2 → Fin 2 → ℂ := fun _ j ↦ if j = 0 then 1 else 0
    let c : Fin 1 × Fin 2 → Fin 2 → ℂ := fun _ j ↦ if j = 0 then 1 else 0
    let V_raw := rightKrylovBasis K (fun _ ↦ B) σ b
    let W_raw := leftKrylovBasis K (fun _ ↦ C) σ c
    let V_R := realifyPairMatrix V_raw; let W_R := realifyPairMatrix W_raw
    let H_hat := structuredTransfer (projectedK K V_R W_R)
      (projectedB (fun _ ↦ B) W_R) (projectedC (fun _ ↦ C) V_R)
    let μ : Fin 1 × Fin 2 → ℂ := fun p ↦ if p.2 = 0 then (2 : ℂ) * (2 * (Real.pi : ℂ) *
      Complex.I) else -((2 : ℂ) * (2 * (Real.pi : ℂ) * Complex.I))
    let κ : Fin 1 × Fin 2 → ℂ := fun p ↦ if p.2 = 0 then (3 : ℂ) * (2 * (Real.pi : ℂ) *
      Complex.I) else -((3 : ℂ) * (2 * (Real.pi : ℂ) * Complex.I))
    let l : Fin 1 × Fin 2 → Fin 2 → ℂ := fun _ j ↦ if j = 0 then 1 else 0
    let r_dir : Fin 1 × Fin 2 → Fin 2 → ℂ := fun _ j ↦ if j = 0 then 1 else 0
    let v := loewnerLeftData H_hat μ l; let w := loewnerRightData H_hat κ r_dir
    let E_L := loewnerE μ κ l v r_dir w; let A_L := loewnerA μ κ l v r_dir w
    let B_L := loewnerB v; let C_L := loewnerC w; let J := loewnerRealifyMatrix (Fin 1)
    let E_R := Jᴴ * E_L * J; let A_R := Jᴴ * A_L * J; let B_R := Jᴴ * B_L; let C_R := C_L * J
    let Λ : Fin 1 × Fin 2 → ℂ := fun p ↦
      if p.2 = 0 then -1 + 3 * Complex.I else -1 - 3 * Complex.I
    let Ω : Set ℝ := unionClosedIntervals (fun _ : Fin 1 ↦ (2 : ℝ)) (fun _ ↦ 5)
    Ad₀ ≠ 0 ∧ HasReflectionPrinciple H ∧ HasConjugatePairs σ b ∧ HasConjugatePairs σ c ∧
      (∀ r i, V_raw r (i, 1) = star (V_raw r (i, 0))) ∧
      (∀ r i, W_raw r (i, 1) = star (W_raw r (i, 0))) ∧
      (∃ V_o W_o : Matrix (Fin 2) (Fin 1 × Fin 2) ℂ, V_o.IsUnitaryCols ∧ W_o.IsUnitaryCols ∧
        LinearMap.range V_o.mulVecLin = LinearMap.range V_raw.mulVecLin ∧
        LinearMap.range W_o.mulVecLin = LinearMap.range W_raw.mulVecLin) ∧
      (∀ a q, (V_R a q).im = 0) ∧ (∀ a q, (W_R a q).im = 0) ∧
      LinearMap.range V_R.mulVecLin = LinearMap.range V_raw.mulVecLin ∧
      LinearMap.range W_R.mulVecLin = LinearMap.range W_raw.mulVecLin ∧
      (∀ s, H_hat s = timeDelayTransfer τ (W_Rᴴ * E * V_R) (W_Rᴴ * A0 * V_R)
        (W_Rᴴ * Ad * V_R) (W_Rᴴ * B) (C * V_R) s) ∧ HasReflectionPrinciple H_hat ∧
      (∀ j, H (σ j) *ᵥ b j = H_hat (σ j) *ᵥ b j ∧ star (c j) ᵥ* H (σ j) = star (c j) ᵥ*
          H_hat (σ j) ∧ star (c j) ⬝ᵥ (deriv H (σ j) *ᵥ b j) =
          star (c j) ⬝ᵥ (deriv H_hat (σ j) *ᵥ b j)) ∧ (∀ j i, μ j ≠ κ i) ∧
      (∃ S T : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℂ, IsBiorthogonalPencil E_L A_L S T Λ ∧
        IsHurwitzPencil E_L A_L ∧ (straikaSelectIndices (regionFilterFinset Λ Ω)
          (poleDominance E_L A_L B_L C_L S T Λ) 2).card = 2 ∧
        (straikaSelectIndices (regionFilterFinset Λ Ω)
          (poleDominance E_L A_L B_L C_L S T Λ) 1).card = 1) ∧
      (∀ a d, (E_R a d).im = 0) ∧ (∀ a d, (A_R a d).im = 0) ∧ (∀ a x, (B_R a x).im = 0) ∧
      (∀ y d, (C_R y d).im = 0) ∧ (∀ s, pencilTransfer E_R A_R B_R C_R s =
        straikaSurrogateTransfer K (fun _ ↦ B) (fun _ ↦ C) V_R W_R μ κ l r_dir s) ∧
      (∀ i, pencilTransfer E_R A_R B_R C_R (κ i) *ᵥ r_dir i = H_hat (κ i) *ᵥ r_dir i) ∧
      (∀ j, star (l j) ᵥ* pencilTransfer E_R A_R B_R C_R (μ j) = star (l j) ᵥ* H_hat (μ j)) := by
  intro τ E₀ A₀₀ Ad₀ B₀ C₀ E A0 Ad B C K H σ b c V_raw W_raw V_R W_R H_hat
    μ κ l r_dir v w E_L A_L B_L C_L J E_R A_R B_R C_R Λ Ω
  have hAd_ne : Ad₀ ≠ 0 := fun h0 ↦ by simpa [Ad₀] using congrFun (congrFun h0 0) 0
  have hK_refl := hasReflectionPrinciple_timeDelayK_ofReal τ E₀ A₀₀ Ad₀
  have hBC := hasReflectionPrinciple_const_ofReal (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hH_refl := hasReflectionPrinciple_structuredTransfer hK_refl hBC hBC
  have hσb := td_hasConjPairs_e0 σ fun i ↦ by fin_cases i; simp [σ, Complex.conj_ofReal]
  have hμl := td_hasConjPairs_e0 μ fun i ↦ by fin_cases i; simp [μ, Complex.conj_ofReal]
  have hκr := td_hasConjPairs_e0 κ fun i ↦ by fin_cases i; simp [κ, Complex.conj_ofReal]
  have hV_conj := rightKrylovBasis_conj_of_hasConjugatePairs K _ σ b hK_refl hBC hσb
  have hW_conj := leftKrylovBasis_conj_of_hasConjugatePairs K _ σ c hK_refl hBC hσb
  have h1m : (1 : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hE_eq : E = 1 := h1m; have hB_eq : B = 1 := h1m; have hC_eq : C = 1 := h1m
  have hA0Ad : A0 + Ad = tdAeff := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A0, Ad, A₀₀, Ad₀, tdAeff]
  have hK_m (m : ℤ) : K ((m : ℂ) * tdW) = ((m : ℂ) * tdW) • 1 - tdAeff :=
    td_K_two_pi hE_eq hA0Ad m
  have hσ_m (j : Fin 1 × Fin 2) : ∃ m : ℤ, m ≠ 0 ∧ σ j = (m : ℂ) * tdW := by
    rcases j with ⟨j₀, j₁⟩; fin_cases j₀; fin_cases j₁ <;>
      [exact ⟨1, by decide, by simp [σ, tdW]⟩; exact ⟨-1, by decide, by simp [σ, tdW]⟩]
  have hK_σ_eq (j) : K (σ j) = σ j • 1 - tdAeff := let ⟨m, _, hm⟩ := hσ_m j; hm ▸ hK_m m
  have hK_σ (j) : IsUnit (K (σ j)) :=
    let ⟨m, hm, hmj⟩ := hσ_m j; hmj ▸ hK_m m ▸ tdAeff_sub_isUnit hm
  have hV_sub_unit : IsUnit (V_raw.submatrix id tde12) := by
    rw [show V_raw = of fun a j ↦ ((σ j • 1 - tdAeff)⁻¹ *ᵥ b j) a by
      ext a j; simp [V_raw, hK_σ_eq, hB_eq]]
    exact td_ctrl_unit (m := 1) (by decide) σ
      (by simp [σ, tdW]) (by simp [σ, Complex.conj_ofReal])
  have hW_sub_unit : IsUnit (W_raw.submatrix id tde12) := by
    rw [show W_raw.submatrix id tde12 = ((Matrix.of fun j a ↦ (star tde0 ᵥ*
        (σ j • (1 : Matrix (Fin 2) (Fin 2) ℂ) - tdAeff)⁻¹) a).submatrix tde12 id)ᴴ by
      ext; simp [W_raw, hK_σ_eq, hC_eq, c, tde0, mulVec, vecMul, dotProduct, conjTranspose_apply]]
    exact isUnit_conjTranspose_alg
      (td_obs_unit (m := 1) (by decide) σ (by simp [σ, tdW]) (by simp [σ, Complex.conj_ofReal]))
  have horth := exists_orthKrylovBases (by simp) K (fun _ ↦ B) (fun _ ↦ C) σ b c
    (by rw [rank_two_of_isUnit_submatrix tde12 hV_sub_unit]; simp)
    (by rw [rank_two_of_isUnit_submatrix tde12 hW_sub_unit]; simp)
  obtain ⟨hV_im, hW_im, hVr, hWr, hH_hat_refl, _⟩ :=
    sptfirka_realify_real_and_interp K (fun _ ↦ B) (fun _ ↦ C) σ b c hK_refl hBC hBC hσb hσb
  have hVR_sub := td_realify_sub_isUnit V_raw hV_conj hV_sub_unit
  have hWR_sub := td_realify_sub_isUnit W_raw hW_conj hW_sub_unit
  have hKr_eq_H (s : ℂ) (hs : IsUnit (K s)) :
      IsUnit (projectedK K V_R W_R s) ∧ H_hat s = H s := by
    have hKr : IsUnit (projectedK K V_R W_R s) := isUnit_of_submatrix_equiv tde12 <| by
      rw [show (projectedK K V_R W_R s).submatrix tde12 tde12 = (W_R.submatrix id tde12)ᴴ *
          K s * (V_R.submatrix id tde12) by
        ext i j; simp [projectedK_def, Matrix.mul_apply, conjTranspose_apply]]
      exact ((isUnit_conjTranspose_alg hWR_sub).mul hs).mul hVR_sub
    have hfull : LinearMap.range V_R.mulVecLin = ⊤ := LinearMap.range_eq_top.2 fun y ↦
      let ⟨x, hx⟩ := mulVec_surjective_iff_isUnit.2 hVR_sub y
      ⟨fun p ↦ x (tde12.symm p), by ext i; rw [← congrFun hx i]; simp [V_R, mulVec, dotProduct,
        Fintype.sum_prod_type, tde12]⟩
    exact ⟨hKr, (structuredTransfer_eq_projected_right K (fun _ ↦ B) (fun _ ↦ C) V_R W_R s hs
      hKr (hfull ▸ le_top)).symm⟩
  have hne_μκ : ∀ j i : Fin 1 × Fin 2, μ j ≠ κ i := fun ⟨j₀, j₁⟩ ⟨i₀, i₁⟩ ↦ by
    fin_cases j₀; fin_cases i₀; fin_cases j₁ <;> fin_cases i₁ <;> intro h <;>
      have him := congrArg Complex.im h <;> simp [μ, κ] at him <;> linarith [Real.pi_pos]
  have hpt_pair {f : Fin 1 × Fin 2 → ℂ} {m : ℤ} (hm : m ≠ 0) (hf0 : f (0, 0) = (m : ℂ) * tdW)
      (hf1 : f (0, 1) = ((-m : ℤ) : ℂ) * tdW) (j : Fin 1 × Fin 2) :
      IsUnit (f j • (1 : Matrix (Fin 2) (Fin 2) ℂ) - tdAeff) ∧
        H_hat (f j) = (f j • 1 - tdAeff)⁻¹ := by
    have h1 {k : ℤ} (hk : k ≠ 0) : IsUnit (((k : ℂ) * tdW) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        tdAeff) ∧ H_hat ((k : ℂ) * tdW) = (((k : ℂ) * tdW) • 1 - tdAeff)⁻¹ :=
      ⟨tdAeff_sub_isUnit hk, by
        rw [(hKr_eq_H _ (hK_m k ▸ tdAeff_sub_isUnit hk)).2]
        simp only [H, structuredTransfer_def, hB_eq, hC_eq, Matrix.one_mul, Matrix.mul_one,
          hK_m k]⟩
    rcases j with ⟨j₀, j₁⟩; fin_cases j₀; fin_cases j₁
    exacts [hf0 ▸ h1 hm, hf1 ▸ h1 (Int.neg_ne_zero.mpr hm)]
  have hμ_pt := hpt_pair (f := μ) (m := 2) (by decide) (by simp [μ, tdW]) (by simp [μ, tdW])
  have hκ_pt := hpt_pair (f := κ) (m := 3) (by decide) (by simp [κ, tdW]) (by simp [κ, tdW])
  obtain ⟨hEL_eq, hAL_eq⟩ := loewner_cauchy_a_eff tdAeff H_hat μ κ l r_dir hne_μκ
    (fun j ↦ (hμ_pt j).1) (fun i ↦ (hκ_pt i).1) (fun j ↦ (hμ_pt j).2) (fun i ↦ (hκ_pt i).2)
  obtain ⟨S, T, hbio, hhur⟩ := td_loewner_biorth E_L A_L _ _ Λ rfl rfl hEL_eq hAL_eq
    (td_obs_unit (m := 2) (by decide) μ (by simp [μ, tdW]) (by simp [μ, Complex.conj_ofReal]))
    (td_ctrl_unit (m := 3) (by decide) κ (by simp [κ, tdW]) (by simp [κ, Complex.conj_ofReal]))
  have hreg_all : regionFilterFinset Λ Ω = Finset.univ := by
    ext ⟨k₀, k₁⟩; fin_cases k₀; fin_cases k₁ <;> simp [mem_regionFilterFinset, Λ, Ω] <;> norm_num
  have hcard (n : ℕ) (hn : n ≤ 2) : (straikaSelectIndices (regionFilterFinset Λ Ω)
      (poleDominance E_L A_L B_L C_L S T Λ) n).card = n := by
    rw [straikaSelectIndices_card, hreg_all]; simpa using hn
  obtain ⟨_, hE_im, hA_im, hB_im, hC_im, htf_real, hiR, hiL⟩ := straika_realify_step_soundness
    K _ _ σ b c μ κ l r_dir hK_refl hBC hBC hσb hσb hμl hκr hne_μκ
  have hre_z {f : Fin 1 × Fin 2 → ℂ} (hf : ∀ i, (f i).re = 0) (i : Fin 1 × Fin 2) :
      ∀ k, f i ≠ Λ k := fun ⟨k₀, k₁⟩ heq ↦ by
    have h := congrArg Complex.re heq; fin_cases k₀; fin_cases k₁ <;> simp [hf, Λ] at h
  exact ⟨hAd_ne, hH_refl, hσb, hσb, hV_conj, hW_conj, horth, hV_im, hW_im, hVr, hWr,
    fun s ↦ by simpa [H_hat, K] using projected_timeDelayTransfer τ E A0 Ad B C V_R W_R s,
    hH_hat_refl, fun j ↦ projection_bitangential_hermite_interp K _ _ V_R W_R σ b c hVr.ge
      hWr.ge j (hK_σ j) (hKr_eq_H (σ j) (hK_σ j)).1 (analyticAt_timeDelayK_inv τ E A0 Ad
      (hK_σ j)) (analyticAt_matrix_inv (hKr_eq_H (σ j) (hK_σ j)).1 ((funext
        (projectedK_timeDelayK τ E A0 Ad V_R W_R)).symm ▸ analyticAt_timeDelayK τ _ _ _ (σ j)))
      analyticAt_const analyticAt_const, hne_μκ, ⟨S, T, hbio, hhur, hcard 2 le_rfl,
      hcard 1 (by decide)⟩, hE_im, hA_im, hB_im, hC_im, htf_real, fun i ↦ hiR i
      (loewnerPencil_isUnit hbio (hre_z (fun ⟨a, b⟩ ↦ by
        fin_cases a; fin_cases b <;> simp [κ, Complex.mul_re]) i)), fun j ↦ hiL j
      (loewnerPencil_isUnit hbio (hre_z (fun ⟨a, b⟩ ↦ by
        fin_cases a; fin_cases b <;> simp [μ, Complex.mul_re]) j))⟩

end TimeDelayWitness

end Papers.arxiv_2305_10806
